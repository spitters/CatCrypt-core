/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCOracleGame
public import CatCryptCore.Crypto.KVAC.AlgMac
public import CatCryptCore.Crypto.Constructions.ECBCPRFFlag

/-!
# The MAC games with corruption

CryptoVerif's macros `uf_cma_corrupt` (`strong = false`) and `suf_cma_corrupt` (`strong = true`)
for an algebraic MAC `M` (`AlgMac`), as a pair of keyed games over the queries `tag(m)`,
`check(m, t)` and `corrupt`. The state is the log of the tagging queries with their answers and
the corruption flag:

```
real:   tag(m)      := t <- mac(k, m); L += (m, t); t
        check(m, t) := verify(k, m, t)
        corrupt()   := f := true; k
ideal:  the same, except check(m, t) := if f then verify(k, m, t)
                                        else logged(m, t) && verify(k, m, t)
```

A check is logged when its message was tagged (`strong = false`) or when its pair was an answer of
the tagging oracle (`strong = true`). The two games agree until a check before corruption whose
answers differ. The forger `macForger` answers tagging queries from the cmva oracle, outputs the
first check that verifies at an unlogged message (pair) and stops at a corruption. The advantage
between the games is at most the forging probability of the reduction `macRed`, with no factor.
For `strong = true` the bound needs the correctness `AlgMac.Correct` of the MAC.

## Main results

* `MacQ`, `MacA`, `macCheckAns`, `macOracle`, `macCmaGame`: the queries, the answers, the answer
  of a check, the oracle and the keyed games.
* `macForger`, `macRed`, `macCmvaAdvantage`: the forger, the reduction and its advantage.
* `macCma_adv_le`: the advantage between the games is at most the forging probability of the
  reduction.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.MacCma

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.KVAC
open scoped ENNReal

/-- The queries of the MAC games with corruption. -/
inductive MacQ (Msg Tag : Type)
  | tag (m : Msg)
  | check (m : Msg) (t : Tag)
  | corrupt

/-- The answers of the MAC games with corruption. -/
inductive MacA (Key Tag : Type)
  | tag (t : Tag)
  | bool (b : Bool)
  | key (k : Key)

variable (M : AlgMac)

/-- The freshness test of the games: the pair is no answer (`strong`) or its message was not
tagged. -/
def macFreshB (strong : Bool) (out : M.Msg × M.Tag) (log : M.Log) : Bool :=
  bif strong then M.strongFresh out log else M.weakFresh out log

/-- The answer to a check: the ideal side before corruption accepts only logged entries that
verify (at `strong = false`, logged messages that verify). -/
def macCheckAns (strong ideal : Bool) (par : M.Par) (k : M.Key) (s : M.Log × Bool) (m : M.Msg)
    (t : M.Tag) : Bool :=
  if ideal && !s.2 then !macFreshB M strong (m, t) s.1 && (strong || M.verify par k m t)
  else M.verify par k m t

/-- The oracle of the MAC games with corruption at the key `k`, on the log and the flag. -/
noncomputable def macOracle (strong ideal : Bool) (par : M.Par) (k : M.Key) (s : M.Log × Bool) :
    MacQ M.Msg M.Tag → PMF (MacA M.Key M.Tag × (M.Log × Bool))
  | .tag m => (M.macStep par k s.1 m).map fun x => (.tag x.1, x.2, s.2)
  | .check m t => PMF.pure (.bool (macCheckAns M strong ideal par k s m t), s)
  | .corrupt => PMF.pure (.key k, (s.1, true))

/-- **The MAC games with corruption**: uniform parameters and key coins, the empty log and the
flag cleared. -/
noncomputable def macCmaGame (strong ideal : Bool) :
    KeyedGame (MacQ M.Msg M.Tag) (MacA M.Key M.Tag) where
  Key := M.Par × M.KeyCoins
  State := M.Log × Bool
  keyDist := M.setup
  oracle x := macOracle M strong ideal x.1 (M.keyGen x.1 x.2)
  init := ([], false)

/-- **The forger** with the log of its tagging queries and their answers: it forwards the tagging
queries to the cmva oracle, outputs the first check that verifies at an unlogged message (pair)
and stops at a corruption; it outputs `default` when it stops without a forgery. -/
def macForger (strong : Bool) [Inhabited M.Msg] [Inhabited M.Tag] :
    OracleAdv (MacQ M.Msg M.Tag) (MacA M.Key M.Tag) Bool → M.Log →
      OracleAdv M.CmvaQ M.CmvaA (M.Msg × M.Tag)
  | .ret _, _ => .ret default
  | .rand p f, log => .rand p fun x => macForger strong (f x) log
  | .query (.tag m) f, log => .query (.inl m) fun
      | .inl t => macForger strong (f (.tag t)) ((m, t) :: log)
      | .inr _ => .ret default
  | .query (.check m t) f, log => .query (.inr (m, t)) fun
      | .inr b =>
        if b && macFreshB M strong (m, t) log then .ret (m, t)
        else macForger strong (f (.bool b)) log
      | .inl _ => .ret default
  | .query .corrupt _, _ => .ret default

/-- **The reduction**: the forger of `B` from the empty log. -/
def macRed (strong : Bool) [Inhabited M.Msg] [Inhabited M.Tag]
    (B : OracleAdv (MacQ M.Msg M.Tag) (MacA M.Key M.Tag) Bool) :
    M.Par → M.PK → OracleAdv M.CmvaQ M.CmvaA (M.Msg × M.Tag) :=
  fun _ _ => macForger M strong B []

/-- The unforgeability advantage of an adaptive forger: the suf-cmva advantage at
`strong = true`, the forging probability at the weak freshness test at `strong = false`. -/
noncomputable def macCmvaAdvantage (strong : Bool)
    (A : M.Par → M.PK → OracleAdv M.CmvaQ M.CmvaA (M.Msg × M.Tag)) : ℝ≥0∞ :=
  bif strong then M.SUFCMVA_Advantage A
  else prTrue (M.forgeGame M.cmvaOracle M.weakFresh A) Heap.empty

/-! ## Identical until bad -/

/-- The bad event: a check before corruption whose answer differs between the sides. -/
def macBad (strong : Bool) (par : M.Par) (k : M.Key) (s : M.Log × Bool) :
    MacQ M.Msg M.Tag → Bool
  | .check m t => !s.2 && xor (M.verify par k m t) (macCheckAns M strong true par k s m t)
  | _ => false

/-- The oracle of a side with a flag set at the bad event. -/
noncomputable def macFlagOracle (strong ideal : Bool) (par : M.Par) (k : M.Key)
    (s : (M.Log × Bool) × Bool) (d : MacQ M.Msg M.Tag) :
    PMF (MacA M.Key M.Tag × ((M.Log × Bool) × Bool)) :=
  (macOracle M strong ideal par k s.1 d).map fun x =>
    (x.1, (x.2, s.2 || macBad M strong par k s.1 d))

/-- After corruption the ideal check is the verification. -/
theorem macCheckAns_corrupted (strong ideal : Bool) (par : M.Par) (k : M.Key) (log : M.Log)
    (m : M.Msg) (t : M.Tag) :
    macCheckAns M strong ideal par k (log, true) m t = M.verify par k m t := by
  simp [macCheckAns]

/-- Without the bad event, the real and the ideal oracles agree. -/
theorem macOracle_eq_of_bad_false (strong : Bool) (par : M.Par) (k : M.Key)
    (s : M.Log × Bool) (d : MacQ M.Msg M.Tag) (h : macBad M strong par k s d = false) :
    macOracle M strong false par k s d = macOracle M strong true par k s d := by
  cases d with
  | check m t =>
    simp only [macBad] at h
    simp only [macOracle]
    have : macCheckAns M strong false par k s m t = macCheckAns M strong true par k s m t := by
      rcases s with ⟨l, c⟩
      cases c
      · have h' : M.verify par k m t = macCheckAns M strong true par k (l, false) m t := by
          revert h
          cases M.verify par k m t <;> cases macCheckAns M strong true par k (l, false) m t <;>
            simp
        rw [← h']
        simp [macCheckAns]
      · rw [macCheckAns_corrupted, macCheckAns_corrupted]
    rw [this]
  | _ => rfl

/-- The flag stays set. -/
theorem macFlagOracle_true_false (strong ideal : Bool) (par : M.Par) (k : M.Key)
    (t : M.Log × Bool) (d : MacQ M.Msg M.Tag) (a : MacA M.Key M.Tag) (t' : M.Log × Bool) :
    macFlagOracle M strong ideal par k (t, true) d (a, (t', false)) = 0 := by
  simp [macFlagOracle, PMF.map_apply]

/-- The flagged real and ideal oracles agree on every transition that leaves the flag clear. -/
theorem macFlagOracle_false_eq (strong : Bool) (par : M.Par) (k : M.Key)
    (s : (M.Log × Bool) × Bool) (d : MacQ M.Msg M.Tag) (a : MacA M.Key M.Tag)
    (t' : M.Log × Bool) :
    macFlagOracle M strong false par k s d (a, (t', false)) =
      macFlagOracle M strong true par k s d (a, (t', false)) := by
  by_cases hb : (s.2 || macBad M strong par k s.1 d) = true
  · simp [macFlagOracle, PMF.map_apply, hb]
  · have hb' : macBad M strong par k s.1 d = false := by grind
    simp only [macFlagOracle, macOracle_eq_of_bad_false M strong par k s.1 d hb']

/-- A MAC game accepts as the flagged oracle accepts. -/
theorem accept_macCmaGame (strong ideal : Bool)
    (B : OracleAdv (MacQ M.Msg M.Tag) (MacA M.Key M.Tag) Bool) :
    (macCmaGame M strong ideal).accept B =
      ((M.setup.bind fun x =>
        OracleAdv.run (macFlagOracle M strong ideal x.1 (M.keyGen x.1 x.2))
          B (([], false), false)).map Prod.fst) true := by
  simp only [KeyedGame.accept, macCmaGame, PMF.map_bind]
  refine congrArg (fun p : PMF Bool => p true) (congrArg _ (funext fun x => ?_))
  rw [← OracleAdv.run_map_state (macFlagOracle M strong ideal x.1 (M.keyGen x.1 x.2))
    (macOracle M strong ideal x.1 (M.keyGen x.1 x.2)) Prod.fst ?_ B (([], false), false),
    PMF.map_comp]
  · rfl
  · intro s d
    rw [macFlagOracle, PMF.map_comp]
    exact (congrArg (fun g => PMF.map g _) (funext fun x => rfl)).trans (PMF.map_id _)

/-- **The games agree until the bad event.** -/
theorem macCma_adv_le_bad (strong : Bool)
    (B : OracleAdv (MacQ M.Msg M.Tag) (MacA M.Key M.Tag) Bool) :
    KeyedGame.advantage (macCmaGame M strong false) (macCmaGame M strong true) B ≤
      ((M.setup.bind fun x =>
        OracleAdv.run (macFlagOracle M strong false x.1 (M.keyGen x.1 x.2))
          B (([], false), false)).map fun z => z.2.2) true := by
  rw [KeyedGame.advantage, accept_macCmaGame, accept_macCmaGame]
  set p₁ := M.setup.bind fun x =>
    OracleAdv.run (macFlagOracle M strong false x.1 (M.keyGen x.1 x.2)) B (([], false), false)
  set p₂ := M.setup.bind fun x =>
    OracleAdv.run (macFlagOracle M strong true x.1 (M.keyGen x.1 x.2)) B (([], false), false)
  have h : ∀ a t, p₁ (a, (t, false)) = p₂ (a, (t, false)) := by
    intro a t
    simp only [p₁, p₂, PMF.bind_apply]
    refine tsum_congr fun x => congrArg _ ?_
    exact OracleAdv.run_apply_flag_false_eq _ _
      (macFlagOracle_true_false M strong false x.1 (M.keyGen x.1 x.2))
      (macFlagOracle_true_false M strong true x.1 (M.keyGen x.1 x.2))
      (macFlagOracle_false_eq M strong x.1 (M.keyGen x.1 x.2)) B _ a t
  have e : ∀ p : PMF (Bool × ((M.Log × Bool) × Bool)),
      p.map Prod.fst true = p.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} := fun p => by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  have hF : p₁.map (fun x => x.2.2) true = p₁.toOuterMeasure {x | x.2.2 = true} := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  rw [e, e, hF]
  refine max_le (tsub_le_iff_left.mpr ?_) (tsub_le_iff_left.mpr ?_)
  · rw [Constructions.ECBCPRF.toOuterMeasure_flag_eq p₁ p₂ h]
    exact Constructions.ECBCPRF.toOuterMeasure_le_add_flag p₁ p₂ h _
  · exact Constructions.ECBCPRF.toOuterMeasure_le_add_flag p₂ p₁ (fun a t => (h a t).symm) _

/-- After corruption the flag is never set. -/
theorem macFlag_corrupted (strong ideal : Bool) (par : M.Par) (k : M.Key)
    (B : OracleAdv (MacQ M.Msg M.Tag) (MacA M.Key M.Tag) Bool) (log : M.Log) :
    ((OracleAdv.run (macFlagOracle M strong ideal par k) B ((log, true), false)).map
      fun z => z.2.2) true = 0 := by
  rw [PMF.apply_eq_zero_iff, PMF.support_map]
  rintro ⟨z, hz, hzt⟩
  have := OracleAdv.run_support_inv (macFlagOracle M strong ideal par k)
    (fun s => s.1.2 = true ∧ s.2 = false) ?_ B ((log, true), false) ⟨rfl, rfl⟩ z hz
  · grind
  · rintro ⟨⟨l, c⟩, b⟩ d x ⟨hc, hb⟩ hx
    simp only at hc hb
    subst hc hb
    cases d <;> simp_all [macFlagOracle, macOracle, macBad]
    grind

section Forger

variable [Inhabited M.Msg] [Inhabited M.Tag]

/-- Logged entries verify, as the entries logged by the tagging oracle do under correctness. -/
def macLogInv (strong : Bool) (par : M.Par) (k : M.Key) (log : M.Log) : Prop :=
  strong = true → ∀ e ∈ log, M.verify par k e.1 e.2 = true

/-- **The bad event and the forger.** From a log before corruption that satisfies the invariant,
the flagged real oracle sets its flag with probability at most the forging probability of the
forger of `B` against the cmva oracle from that log. -/
theorem macCma_bad_le_forger (strong : Bool) (hc : strong = true → M.Correct) (par : M.Par)
    (kc : M.KeyCoins) :
    ∀ (B : OracleAdv (MacQ M.Msg M.Tag) (MacA M.Key M.Tag) Bool) (log : M.Log),
      macLogInv M strong par (M.keyGen par kc) log →
      ((OracleAdv.run (macFlagOracle M strong false par (M.keyGen par kc)) B
          ((log, false), false)).map fun z => z.2.2) true ≤
        ((OracleAdv.run (M.cmvaOracle par (M.keyGen par kc)) (macForger M strong B log) log).map
          fun y => M.verify par (M.keyGen par kc) y.1.1 y.1.2 &&
            macFreshB M strong y.1 y.2) true := by
  intro B
  induction B with
  | ret a => intro log _; simp [PMF.pure_map, macForger]
  | rand p k ih =>
    intro log hl
    simp only [macForger, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply]
    exact tsum_le_tsum fun b => by gcongr; exact ih b log hl
  | query d k ih =>
    intro log hl
    cases d with
    | tag m =>
      simp only [macForger, OracleAdv.run_query, macFlagOracle, macOracle, macBad,
        AlgMac.cmvaOracle, AlgMac.macStep, PMF.map_comp, PMF.bind_map, PMF.map_bind,
        PMF.bind_apply, Function.comp_def, Bool.or_false]
      refine tsum_le_tsum fun r => ?_
      gcongr
      refine ih _ _ ?_
      intro hs e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hc hs par kc m r
      · exact hl hs e he
    | check m t =>
      by_cases hv : (M.verify par (M.keyGen par kc) m t && macFreshB M strong (m, t) log) = true
      · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hv
        refine (PMF.coe_le_one _ _).trans (le_of_eq ?_)
        simp [macForger, h1, h2, PMF.pure_map, AlgMac.cmvaOracle]
      · have hb : macBad M strong par (M.keyGen par kc) (log, false) (.check m t) = false := by
          have key : strong = true → macFreshB M strong (m, t) log = false →
              M.verify par (M.keyGen par kc) m t = true := by
            intro hs hf
            subst hs
            simp only [macFreshB, AlgMac.strongFresh, Bool.cond_true, decide_eq_false_iff_not,
              not_not] at hf
            exact hl rfl _ hf
          simp only [macBad, macCheckAns, Bool.not_false, Bool.true_and, Bool.and_true]
          grind
        have ha : macCheckAns M strong false par (M.keyGen par kc) (log, false) m t =
            M.verify par (M.keyGen par kc) m t := by
          simp [macCheckAns]
        simp only [macForger, hv, OracleAdv.run_query, macFlagOracle, macOracle, AlgMac.cmvaOracle,
          PMF.pure_map, PMF.pure_bind, hb, ha, Bool.or_false]
        exact ih _ _ hl
    | corrupt =>
      simp only [OracleAdv.run_query, macFlagOracle, macOracle, macBad,
        PMF.pure_map, PMF.pure_bind, Bool.or_false, macForger]
      rw [macFlag_corrupted]
      exact bot_le

/-- **The bad event is a forgery.** -/
theorem macCma_bad_le_forge (strong : Bool) (hc : strong = true → M.Correct)
    (B : OracleAdv (MacQ M.Msg M.Tag) (MacA M.Key M.Tag) Bool) :
    ((M.setup.bind fun x =>
        OracleAdv.run (macFlagOracle M strong false x.1 (M.keyGen x.1 x.2))
          B (([], false), false)).map fun z => z.2.2) true ≤
      macCmvaAdvantage M strong (macRed M strong B) := by
  have hrhs : macCmvaAdvantage M strong (macRed M strong B) =
      ((M.setup.bind fun x =>
        (OracleAdv.run (M.cmvaOracle x.1 (M.keyGen x.1 x.2))
          (macRed M strong B x.1 (M.pk x.1 (M.keyGen x.1 x.2))) []).map
          fun y => M.verify x.1 (M.keyGen x.1 x.2) y.1.1 y.1.2 && macFreshB M strong y.1 y.2))
        true := by
    cases strong <;>
      simp [macCmvaAdvantage, AlgMac.SUFCMVA_Advantage, AlgMac.sufCmvaGame, AlgMac.forgeGame,
        prTrue_liftPMF, macFreshB]
  rw [hrhs, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun x => ?_
  gcongr
  exact macCma_bad_le_forger M strong hc x.1 x.2 B [] (by intro _ e he; simp at he)

/-- **The MAC corruption bound.** For every adversary `B`, the advantage between the real and the
ideal MAC games with corruption is at most the unforgeability advantage of the reduction. -/
theorem macCma_adv_le (strong : Bool)
    (hc : strong = true → M.Correct)
    (B : OracleAdv (MacQ M.Msg M.Tag) (MacA M.Key M.Tag) Bool) :
    KeyedGame.advantage (macCmaGame M strong false) (macCmaGame M strong true) B ≤
      macCmvaAdvantage M strong (macRed M strong B) :=
  (macCma_adv_le_bad M strong B).trans (macCma_bad_le_forge M strong hc B)

end Forger

end CatCrypt.Crypto.MacCma

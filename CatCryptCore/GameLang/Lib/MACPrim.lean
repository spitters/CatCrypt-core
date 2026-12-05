/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.MACGame
public import CatCryptCore.Crypto.SecurityDefs
public import CatCryptCore.Crypto.EUFCheck
public import CatCryptCore.Crypto.MAC.SUFCMVA
/-!
# The MAC games with corruption at a deterministic MAC

The games `macCmaGame` at the algebraic MAC `macOfScheme M` of a deterministic `MACScheme` `M`
with canonical verification. Two bounds on the advantage between the real and the ideal game, for
every adversary:

* `macCma_adv_le_eufcma` — at most `qv` times the EUF-CMA advantage of the single-forgery
  adversary `EUFCheck.guessRed id x₀ (macCheckAdv B) qv`, when `B` makes at most `qv` checks.
* `macCma_adv_le_sufcmva` — at most the SUF-CMVA advantage `MAC_SUF_CMVA_Advantage` of the
  adversary `macFlagAdv B []`.

## Main results

* `macOfScheme` — the algebraic MAC of a `MACScheme`.
* `macCheckAdv`, `macCheckCost` — the adversary against the tagging oracle with checks, and the
  check count of a query.
* `macFlagAdv` — the SUF-CMVA adversary of `B`, which answers the checks at logged pairs itself.
* `macCma_adv_le_eufcma` — the guessing bound.
* `macCma_adv_le_sufcmva` — the SUF-CMVA bound.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.MacCma

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.KVAC
open CatCrypt.Crypto.SecurityDefs
open scoped ENNReal

/-- The algebraic MAC of a deterministic `MACScheme`: no parameters, the key as its own coins,
no tag coins. -/
@[reducible] def macOfScheme (M : MACScheme) [DecidableEq M.Message] : AlgMac where
  Par := Unit
  KeyCoins := M.Key
  Key := M.Key
  PK := Unit
  Msg := M.Message
  MacCoins := Unit
  Tag := M.Tag
  HelpQ := Empty
  keyGen _ k := k
  pk _ _ := ()
  mac _ k m _ := M.mac k m
  verify _ k m t := M.verify k m t
  help _ _ q := q.elim

variable {M : MACScheme} [DecidableEq M.Message]

/-- The check count of a query: one for a check, zero otherwise. -/
def macCheckCost {X Tag : Type} : MacQ X Tag → ℕ
  | .check _ _ => 1
  | _ => 0

/-- The adversary against the tagging oracle with checks that runs `B`, forwarding its tagging
queries and checks and stopping at a corruption. -/
def macCheckAdv : OracleAdv (MacQ M.Message M.Tag) (MacA M.Key M.Tag) Bool →
    OracleAdv (SquirrelLogic.RFCheck.Query M.Message M.Tag) (Option M.Tag) Unit
  | .ret _ => .ret ()
  | .rand p f => .rand p fun x => macCheckAdv (f x)
  | .query (.tag m) f => .query (.inl m) fun
      | some t => macCheckAdv (f (.tag t))
      | none => .ret ()
  | .query (.check m t) f => .query (.inr (m, t)) fun r => macCheckAdv (f (.bool r.isSome))
  | .query .corrupt _ => .ret ()

/-- A uniform choice from a singleton is deterministic. -/
theorem uniformFintype_unit_map {α : Type} (f : Unit → α) :
    (PMF.uniformFintype Unit).map f = PMF.pure (f ()) := by
  ext a
  simp only [PMF.map_apply, PMF.uniformFintype_apply, PMF.pure_apply]
  simp [Finset.filter_singleton]
  split_ifs <;> simp

/-- A run against the tagging oracle with checks from a set flag ends flagged. -/
theorem realOracle_flag_one {D R E α : Type} [DecidableEq D] [DecidableEq E] (f : D → R)
    (enc : R → E) (A : OracleAdv (SquirrelLogic.RFCheck.Query D E) (Option R) α) (rev : List D) :
    ((OracleAdv.run (SquirrelLogic.EUFCheck.realOracle f enc) A (rev, true)).map
      fun x => x.2.2) true = 1 := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine AEAD.AESCBC_HMAC.run_flag_prob_one_of_true _ ?_ A rev
  intro t d r t'
  rcases d with d | q <;>
    simp [SquirrelLogic.EUFCheck.realOracle, SquirrelLogic.EUFCheck.Rec.reveal,
      SquirrelLogic.EUFCheck.Rec.check, PMF.pure_apply]

/-- The flag probability of the real game at a clear flag and a log of the key's tags is at most
that of the tagging oracle with checks. -/
theorem macFlag_le_realOracle (strong : Bool)
    (hv : ∀ k m t, M.verify k m t = (t == M.mac k m)) (k : M.Key) :
    ∀ (B : OracleAdv (MacQ M.Message M.Tag) (MacA M.Key M.Tag) Bool)
      (log : List (M.Message × M.Tag)), (∀ e ∈ log, e.2 = M.mac k e.1) →
      ((OracleAdv.run (macFlagOracle (macOfScheme M) strong false () k) B
          ((log, false), false)).map fun z => z.2.2) true ≤
        ((OracleAdv.run (SquirrelLogic.EUFCheck.realOracle (M.mac k) id) (macCheckAdv B)
          (log.map Prod.fst, false)).map fun x => x.2.2) true := by
  intro B
  induction B with
  | ret a => intro log _; simp [PMF.pure_map]
  | rand p f ih =>
    intro log hl
    simp only [macCheckAdv, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply]
    exact tsum_le_tsum fun b => by gcongr; exact ih b log hl
  | query d f ih =>
    intro log hl
    cases d with
    | tag m =>
      simp only [macCheckAdv, OracleAdv.run_query, macFlagOracle, macOracle, macBad,
        AlgMac.macStep, uniformFintype_unit_map, PMF.pure_map, PMF.pure_bind,
        SquirrelLogic.EUFCheck.realOracle, SquirrelLogic.EUFCheck.Rec.reveal, Bool.or_false]
      refine ih _ ((m, M.mac k m) :: log) ?_
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact hl e he
    | check m t =>
      have key : (macBad (macOfScheme M) strong () k (log, false) (.check m t) = true ↔
          (m ∉ log.map Prod.fst ∧ M.mac k m = t)) := by
        cases strong <;>
          simp [macBad, macCheckAns, macFreshB, AlgMac.weakFresh, AlgMac.strongFresh, hv] <;> grind
      by_cases hb : macBad (macOfScheme M) strong () k (log, false) (.check m t) = true
      · obtain ⟨h1, h2⟩ := key.mp hb
        simp only [macCheckAdv, OracleAdv.run_query, SquirrelLogic.EUFCheck.realOracle,
          PMF.pure_bind, SquirrelLogic.EUFCheck.Rec.check, id, h2]
        grind [realOracle_flag_one, PMF.coe_le_one]
      · have hb' : macBad (macOfScheme M) strong () k (log, false) (.check m t) = false := by
          simpa using hb
        by_cases hmt : M.mac k m = t
        · simp only [macCheckAdv, OracleAdv.run_query, SquirrelLogic.EUFCheck.realOracle,
            macFlagOracle, macOracle, PMF.pure_bind, PMF.pure_map, SquirrelLogic.EUFCheck.Rec.check,
            id, hmt, hb', Bool.or_false]
          have hnot : m ∈ log.map Prod.fst := by
            by_contra hn
            exact hb (key.mpr ⟨hn, hmt⟩)
          have hv' : macCheckAns (macOfScheme M) strong false () k (log, false) m t = true := by
            simp [macCheckAns, hv, hmt]
          rw [hv']
          simpa [hnot] using ih (.bool true) log hl
        · have hv' : macCheckAns (macOfScheme M) strong false () k (log, false) m t = false := by
            simp [macCheckAns, hv, Ne.symm hmt]
          simp only [macCheckAdv, OracleAdv.run_query, SquirrelLogic.EUFCheck.realOracle,
            macFlagOracle, macOracle, PMF.pure_bind, PMF.pure_map, SquirrelLogic.EUFCheck.Rec.check,
            id, hmt, hb', Bool.or_false, hv']
          simpa using ih (.bool false) log hl
    | corrupt =>
      simp only [OracleAdv.run_query, macFlagOracle, macOracle, macBad, PMF.pure_map,
        PMF.pure_bind, Bool.or_false]
      rw [macFlag_corrupted]
      exact bot_le

/-- A uniform choice from a singleton is deterministic, in a bind. -/
theorem uniformFintype_unit_bind {α : Type} (f : Unit → PMF α) :
    (PMF.uniformFintype Unit).bind f = f () := by
  ext a
  simp only [PMF.bind_apply, PMF.uniformFintype_apply]
  simp

omit [DecidableEq M.Message] in
/-- The check count of `B` bounds the check count of `macCheckAdv B`. -/
theorem macCheckAdv_isQueryBoundBy :
    ∀ (B : OracleAdv (MacQ M.Message M.Tag) (MacA M.Key M.Tag) Bool) (n : ℕ),
      B.IsQueryBoundBy macCheckCost n →
        (macCheckAdv B).IsQueryBoundBy SquirrelLogic.RFCheck.cost n := by
  intro B
  induction B with
  | ret a => intro n _; trivial
  | rand p f ih => intro n hB b; exact ih b n (hB b)
  | query d f ih =>
    intro n hB
    cases d with
    | tag m =>
      simp only [macCheckAdv, OracleAdv.IsQueryBoundBy]
      refine ⟨by simp [SquirrelLogic.RFCheck.cost], fun r => ?_⟩
      cases r with
      | none => trivial
      | some t =>
        simpa [SquirrelLogic.RFCheck.cost, macCheckCost] using
          ih (.tag t) n (by simpa [macCheckCost] using hB.2 (.tag t))
    | check m t =>
      simp only [macCheckAdv, OracleAdv.IsQueryBoundBy]
      refine ⟨by simpa [SquirrelLogic.RFCheck.cost, macCheckCost] using hB.1, fun r => ?_⟩
      simpa [SquirrelLogic.RFCheck.cost, macCheckCost] using
        ih (.bool r.isSome) (n - 1) (by simpa [macCheckCost] using hB.2 (.bool r.isSome))
    | corrupt => simp [macCheckAdv, OracleAdv.IsQueryBoundBy]

/-- The flagged real run over the setup of `macOfScheme M` is the run over a uniform key. -/
theorem setup_flag_run (strong : Bool)
    (B : OracleAdv (MacQ M.Message M.Tag) (MacA M.Key M.Tag) Bool) :
    (macOfScheme M).setup.bind (fun x =>
      OracleAdv.run (macFlagOracle (macOfScheme M) strong false x.1
        ((macOfScheme M).keyGen x.1 x.2)) B (([], false), false)) =
      (PMF.uniformFintype M.Key).bind fun k =>
        OracleAdv.run (macFlagOracle (macOfScheme M) strong false () k) B (([], false), false) := by
  simp only [AlgMac.setup, PMF.bind_map, Function.comp_def,
    uniformFintype_unit_bind]

/-- **The check oracle by guessing.** For an adversary `B` with at most `qv`
checks, the advantage between the real and the ideal MAC games with corruption is at most `qv`
times the EUF-CMA advantage of the single-forgery adversary of `macCheckAdv B`. -/
theorem macCma_adv_le_eufcma (strong : Bool)
    (hv : ∀ k m t, M.verify k m t = (t == M.mac k m)) (x₀ : M.Message × M.Tag)
    (B : OracleAdv (MacQ M.Message M.Tag) (MacA M.Key M.Tag) Bool) (qv : ℕ)
    (hB : B.IsQueryBoundBy macCheckCost qv) :
    KeyedGame.advantage (macCmaGame (macOfScheme M) strong false)
      (macCmaGame (macOfScheme M) strong true) B ≤
        qv * EUF_CMA_Adv M (SquirrelLogic.EUFCheck.guessRed id x₀ (macCheckAdv B) qv) := by
  refine (macCma_adv_le_bad (macOfScheme M) strong B).trans ?_
  rw [setup_flag_run]
  have h2 := SquirrelLogic.EUFCheck.flag_le_guessRed (F := M.mac) id Function.injective_id x₀
    (macCheckAdv B) qv (macCheckAdv_isQueryBoundBy B qv hB)
  refine le_trans ?_ (h2.trans (le_of_eq ?_))
  · rw [PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
    exact tsum_le_tsum fun k => by
      gcongr
      exact macFlag_le_realOracle strong hv k B [] (by simp)
  · have ho : ∀ κ, macTagOracle M κ = fun log m => PMF.pure (M.mac κ m, m :: log) :=
      fun _ => rfl
    simp [EUF_CMA_Adv, EUF_CMA_Real, ho, hv, beq_eq_decide]

/-- The SUF-CMVA adversary of `B`: it logs the tagging answers, answers a check at a logged pair
with `true` itself, forwards the other checks and stops at a corruption. -/
def macFlagAdv : OracleAdv (MacQ M.Message M.Tag) (MacA M.Key M.Tag) Bool →
    List (M.Message × M.Tag) →
    OracleAdv (M.Message ⊕ (M.Message × M.Tag)) (M.Tag ⊕ Bool) Unit
  | .ret _, _ => .ret ()
  | .rand p f, log => .rand p fun x => macFlagAdv (f x) log
  | .query (.tag m) f, log => .query (.inl m) fun
      | .inl t => macFlagAdv (f (.tag t)) ((m, t) :: log)
      | .inr _ => .ret ()
  | .query (.check m t) f, log =>
    if (m, t) ∈ log then macFlagAdv (f (.bool true)) log
    else .query (.inr (m, t)) fun
      | .inr b => macFlagAdv (f (.bool b)) log
      | .inl _ => .ret ()
  | .query .corrupt _, _ => .ret ()

/-- A run against the SUF-CMVA oracle from a set flag ends flagged. -/
theorem sufOracle_flag_one {X Tag α : Type} [DecidableEq X] [DecidableEq Tag] (f : X → Tag)
    (A : OracleAdv (X ⊕ (X × Tag)) (Tag ⊕ Bool) α) (log : List (X × Tag)) :
    ((OracleAdv.run (AEAD.AESCBC_HMAC.macOracle f) A (log, true)).map
      fun x => x.2.2) true = 1 := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact AEAD.AESCBC_HMAC.run_flag_prob_one_of_true _
    (AEAD.AESCBC_HMAC.macOracle_apply_true_false f) A log

/-- At a check of a pair that is not logged, the bad event is the validity of the pair. -/
theorem macBad_check_of_not_mem (strong : Bool)
    (hv : ∀ k m t, M.verify k m t = (t == M.mac k m)) (k : M.Key)
    (log : List (M.Message × M.Tag)) (hl : ∀ e ∈ log, e.2 = M.mac k e.1) (m : M.Message)
    (t : M.Tag) (hn : (m, t) ∉ log) :
    macBad (macOfScheme M) strong () k (log, false) (.check m t) = decide (M.mac k m = t) := by
  cases strong <;>
    simp [macBad, macCheckAns, macFreshB, AlgMac.weakFresh, AlgMac.strongFresh, hv, hn] <;>
    grind

/-- At a check of a logged pair, the bad event does not occur. -/
theorem macBad_check_of_mem (strong : Bool)
    (hv : ∀ k m t, M.verify k m t = (t == M.mac k m)) (k : M.Key)
    (log : List (M.Message × M.Tag)) (hl : ∀ e ∈ log, e.2 = M.mac k e.1) (m : M.Message)
    (t : M.Tag) (hn : (m, t) ∈ log) :
    macBad (macOfScheme M) strong () k (log, false) (.check m t) = false := by
  have := hl _ hn
  cases strong <;>
    simp_all [macBad, macCheckAns, macFreshB, AlgMac.weakFresh, AlgMac.strongFresh]
  grind

/-- The flag probability of the real game at a clear flag and a log of the key's tags is at most
that of the SUF-CMVA oracle on `macFlagAdv`. -/
theorem macFlag_le_sufOracle (strong : Bool)
    (hv : ∀ k m t, M.verify k m t = (t == M.mac k m)) (k : M.Key) :
    ∀ (B : OracleAdv (MacQ M.Message M.Tag) (MacA M.Key M.Tag) Bool)
      (log : List (M.Message × M.Tag)), (∀ e ∈ log, e.2 = M.mac k e.1) →
      ((OracleAdv.run (macFlagOracle (macOfScheme M) strong false () k) B
          ((log, false), false)).map fun z => z.2.2) true ≤
        ((OracleAdv.run (AEAD.AESCBC_HMAC.macOracle (M.mac k)) (macFlagAdv B log)
          (log, false)).map fun x => x.2.2) true := by
  intro B
  induction B with
  | ret a => intro log _; simp [PMF.pure_map]
  | rand p f ih =>
    intro log hl
    simp only [macFlagAdv, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply]
    exact tsum_le_tsum fun b => by gcongr; exact ih b log hl
  | query d f ih =>
    intro log hl
    cases d with
    | tag m =>
      simp only [macFlagAdv, OracleAdv.run_query, macFlagOracle, macOracle, macBad,
        AlgMac.macStep, uniformFintype_unit_map, PMF.pure_map, PMF.pure_bind,
        AEAD.AESCBC_HMAC.macOracle, Bool.or_false]
      refine ih _ ((m, M.mac k m) :: log) ?_
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · exact hl e he
    | check m t =>
      by_cases hin : (m, t) ∈ log
      · have hb := macBad_check_of_mem strong hv k log hl m t hin
        have hv' : macCheckAns (macOfScheme M) strong false () k (log, false) m t = true := by
          have ht : t = M.mac k m := hl _ hin
          simp [macCheckAns, hv, ht]
        simp only [macFlagAdv, hin, ite_true, OracleAdv.run_query, macFlagOracle, macOracle,
          PMF.pure_bind, PMF.pure_map, hb, hv', Bool.or_false]
        exact ih _ log hl
      · have hb := macBad_check_of_not_mem strong hv k log hl m t hin
        by_cases hmt : M.mac k m = t
        · have hv' : macCheckAns (macOfScheme M) strong false () k (log, false) m t = true := by
            simp [macCheckAns, hv, hmt]
          simp only [macFlagAdv, hin, ite_false, OracleAdv.run_query, macFlagOracle, macOracle,
            PMF.pure_bind, PMF.pure_map, hb, hv', AEAD.AESCBC_HMAC.macOracle,
            AEAD.AESCBC_HMAC.macFresh, hmt]
          have e2 : (false || !decide False && decide True) = true := by simp
          rw [e2, sufOracle_flag_one]
          exact PMF.coe_le_one _ _
        · have hv' : macCheckAns (macOfScheme M) strong false () k (log, false) m t = false := by
            simp [macCheckAns, hv, Ne.symm hmt]
          simp only [macFlagAdv, hin, ite_false, OracleAdv.run_query, macFlagOracle, macOracle,
            PMF.pure_bind, PMF.pure_map, hb, hv', AEAD.AESCBC_HMAC.macOracle,
            AEAD.AESCBC_HMAC.macFresh, hmt]
          simpa using ih (.bool false) log hl
    | corrupt =>
      simp only [OracleAdv.run_query, macFlagOracle, macOracle, macBad, PMF.pure_map,
        PMF.pure_bind, Bool.or_false]
      rw [macFlag_corrupted]
      exact bot_le

/-- **The MAC games with corruption by SUF-CMVA.** The advantage between the real and the ideal
MAC games with corruption is at most the SUF-CMVA advantage of `macFlagAdv B []`. -/
theorem macCma_adv_le_sufcmva (strong : Bool)
    (hv : ∀ k m t, M.verify k m t = (t == M.mac k m))
    (B : OracleAdv (MacQ M.Message M.Tag) (MacA M.Key M.Tag) Bool) :
    KeyedGame.advantage (macCmaGame (macOfScheme M) strong false)
      (macCmaGame (macOfScheme M) strong true) B ≤
        AEAD.AESCBC_HMAC.MAC_SUF_CMVA_Advantage M.mac (macFlagAdv B []) := by
  refine (macCma_adv_le_bad (macOfScheme M) strong B).trans ?_
  rw [setup_flag_run, AEAD.AESCBC_HMAC.MAC_SUF_CMVA_Advantage, AEAD.AESCBC_HMAC.macGame,
    prTrue_liftPMF, PMF.map_bind, PMF.bind_apply, PMF.bind_apply]
  exact tsum_le_tsum fun k => by
    gcongr
    exact macFlag_le_sufOracle strong hv k B [] (by simp)

end CatCrypt.Crypto.MacCma

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.RFWorld
public import CatCryptCore.Crypto.EUFCheck
public import CatCryptCore.Crypto.SecurityDefs
public import CatCryptCore.GameLang.Pass.Sim

/-!
# The `euf` rule of Squirrel's logic with concrete bounds

A protocol in which the name symbol `k` occurs only as the key of a hash `h₀` evaluates every
hash `h₀(m, k[i])` either as a reveal of the point `(i, m)` or, at a check site
`eq g (h₀(m, k[i]))`, as a check of the guess `g` at that point (`STm.evalC`). The formula
`SqProto.eufFml` states that at an executed instance every successful check is at a point revealed
before it. Its bad event is computed by the protocol over the keyed function with checks
(`EUFCheck.realOracle`), whose state records the revealed points and the flag of a successful
check at a point not revealed (`SqProto.prBad_eufFml_le`). The probability of the flag is bounded
in two ways.

* Guessing form: the reduction `EUFCheck.guessRed` guesses the index of the first successful
  check among the `t * c` checks of the run, answers the earlier checks at points not revealed
  by `none`, and outputs the guessed check as a forgery against the tagging oracle.
* PRF form: the reduction `EUFCheck.prfAdv` simulates the checks by queries to the keyed
  function and outputs the flag; against the random function the flag has probability at most
  `t * c / |R|` (`RFCheck.run_bad_le`).

## Main results

* `EUFCheck.flag_le_guessRed` — the flag has probability at most `n` times the EUF-CMA forgery
  probability of `guessRed` against the tagging oracle, for an adversary with `n` checks.
* `EUFCheck.flag_le_prf` — the flag has probability at most the PRF advantage of `prfAdv` plus
  `n / |R|`.
* `STm.run_evalC_real`, `SqProto.run_stepC_real` — evaluation and steps against the keyed
  function with checks are the evaluation and the steps at the valuation with the key set.
* `SqProto.prBad_eufFml_le` — the bad event of `eufFml` is bounded by the flag of the check
  adversary `SqProto.eufAdv` over a uniform key.
* `euf_rule` — `eufFml` holds with error
  `t * c * EUF_CMA_Adv (hashMAC G) (eufRed P k enc Z (t * c))`.
* `euf_rule_prf` — `eufFml` holds with error `PRF_q_Advantage G (prfAdv enc (eufAdv P k enc Z)) +
  t * c / |R|`.
* `Examples.basicHash_euf`, `Examples.basicHash_euf_prf` — the reader's test `wa_R` of
  BasicHash (`Examples.bhWaR`) in both forms, with `c = k * m`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.PRPPRF CatCrypt.NonUniform
open CatCrypt.Crypto.SecurityDefs
open scoped ENNReal

/-! ## The events of a protocol with checks -/

open EUFCheck

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-- Events of the hash under `k` with checks. -/
abbrev CEv (F : FunSig N) (k : N.Sym) := HQuery F k ⊕ (HQuery F k × Bool)

namespace STm

open Classical in
/-- The events of the evaluation of a term at the valuation `ν` and the values `ρ` of its
variables, in the order of `STm.evalC`: a reveal `(i, m)` at every hash `h(m, k[i])` outside a
check site, a check `((i, m), b)` at every check site `eq g (h(m, k[i]))`, of success `b`. -/
noncomputable def chkLog {V : Type} (k : N.Sym) (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F) :
    STm N F V → List (CEv F k)
  | fn _ t => t.chkLog k ν inp ρ
  | hash _ t u => t.chkLog k ν inp ρ ++ match u.keyIdx k with
    | some i => [.inl (i, t.eval ν inp ρ)]
    | none => u.chkLog k ν inp ρ
  | pair t u => t.chkLog k ν inp ρ ++ u.chkLog k ν inp ρ
  | fst t => t.chkLog k ν inp ρ
  | snd t => t.chkLog k ν inp ρ
  | ite c t e => c.chkLog k ν inp ρ ++
      if (c.eval ν inp ρ).isTrue then t.chkLog k ν inp ρ else e.chkLog k ν inp ρ
  | eq t (hash h t' w) => t.chkLog k ν inp ρ ++ t'.chkLog k ν inp ρ ++ match w.keyIdx k with
    | some i => [.inr ((i, t'.eval ν inp ρ),
        decide (F.hash h (t'.eval ν inp ρ) (w.eval ν inp ρ) = t.eval ν inp ρ))]
    | none => w.chkLog k ν inp ρ
  | eq t u => t.chkLog k ν inp ρ ++ u.chkLog k ν inp ρ
  | _ => []

end STm

end CatCrypt.Crypto.SquirrelLogic

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.PRPPRF CatCrypt.NonUniform
open CatCrypt.Crypto.SecurityDefs EUFCheck
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig}

namespace STm

variable {R V : Type} [Nonempty R]

open Classical in
/-- `evalC` at an equation whose right side is not a hash. -/
theorem evalC_eq_of_not_hash (k : N.Sym) (enc : R → SqMsg F) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) (t u : STm N F V) (hu : ∀ h t' w, u ≠ hash h t' w) :
    (eq t u).evalC k enc ν inp ρ = (t.evalC k enc ν inp ρ).bind fun g =>
      (u.evalC k enc ν inp ρ).bind fun m' => .ret (.bool (decide (g = m'))) := by
  cases u <;> first | rfl | exact absurd rfl (hu _ _ _)

/-- `chkLog` at an equation whose right side is not a hash. -/
theorem chkLog_eq_of_not_hash (k : N.Sym) (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F)
    (t u : STm N F V) (hu : ∀ h t' w, u ≠ hash h t' w) :
    (eq t u).chkLog k ν inp ρ = t.chkLog k ν inp ρ ++ u.chkLog k ν inp ρ := by
  cases u <;> first | rfl | exact absurd rfl (hu _ _ _)

open Classical in
/-- **Evaluation against the keyed function with checks.** For a term in which `k` occurs only
in key position of `h₀`, with `h₀(m, k[κ i]) = enc (G κ (i, m))`, the run of `evalC` against
`G κ` with checks returns the value of the term at the valuation with the names of symbol `k`
set to `κ` and the values `ρ` of its variables, and the record after its events. -/
theorem run_evalC_real [DecidableEq F.Hs] (k : N.Sym) (h₀ : F.Hs) (enc : R → SqMsg F)
    (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) (κ : N.Idx k → N.Val k)
    (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F) :
    ∀ t : STm N F V,
      (t.KeyPos k h₀ = true → ∀ s,
        OracleAdv.run (realOracle (G κ) enc) (t.evalC k enc ν inp ρ) s =
          PMF.pure (t.eval (Function.update ν k κ) inp ρ,
            Rec.foldLog (t.chkLog k (Function.update ν k κ) inp ρ) s)) ∧
      ∀ h t' w, t = hash h t' w →
        (t'.KeyPos k h₀ = true → ∀ s,
          OracleAdv.run (realOracle (G κ) enc) (t'.evalC k enc ν inp ρ) s =
            PMF.pure (t'.eval (Function.update ν k κ) inp ρ,
              Rec.foldLog (t'.chkLog k (Function.update ν k κ) inp ρ) s)) ∧
        (w.KeyPos k h₀ = true → ∀ s,
          OracleAdv.run (realOracle (G κ) enc) (w.evalC k enc ν inp ρ) s =
            PMF.pure (w.eval (Function.update ν k κ) inp ρ,
              Rec.foldLog (w.chkLog k (Function.update ν k κ) inp ρ) s)) := by
  intro t
  induction t with
  | name s i =>
    refine ⟨fun ht st => ?_, fun _ _ _ e => by cases e⟩
    have hs : s ≠ k := by simpa [KeyPos] using ht
    simp [evalC, eval, chkLog, Rec.foldLog, Function.update_of_ne hs]
  | cst d => exact ⟨fun _ _ => by simp [evalC, eval, chkLog, Rec.foldLog],
      fun _ _ _ e => by cases e⟩
  | bool b => exact ⟨fun _ _ => by simp [evalC, eval, chkLog, Rec.foldLog],
      fun _ _ _ e => by cases e⟩
  | input => exact ⟨fun _ _ => by simp [evalC, eval, chkLog, Rec.foldLog],
      fun _ _ _ e => by cases e⟩
  | var x => exact ⟨fun _ _ => by simp [evalC, eval, chkLog, Rec.foldLog],
      fun _ _ _ e => by cases e⟩
  | fn f t ih =>
    refine ⟨fun ht s => ?_, fun _ _ _ e => by cases e⟩
    simp only [KeyPos] at ht
    simp [evalC, eval, chkLog, OracleAdv.run_bind, ih.1 ht]
  | fst t ih =>
    refine ⟨fun ht s => ?_, fun _ _ _ e => by cases e⟩
    simp only [KeyPos] at ht
    simp [evalC, eval, chkLog, OracleAdv.run_bind, ih.1 ht]
  | snd t ih =>
    refine ⟨fun ht s => ?_, fun _ _ _ e => by cases e⟩
    simp only [KeyPos] at ht
    simp [evalC, eval, chkLog, OracleAdv.run_bind, ih.1 ht]
  | pair t u iht ihu =>
    refine ⟨fun ht s => ?_, fun _ _ _ e => by cases e⟩
    simp only [KeyPos, Bool.and_eq_true] at ht
    simp [evalC, eval, chkLog, OracleAdv.run_bind, iht.1 ht.1, ihu.1 ht.2, Rec.foldLog_append]
  | ite c t e ihc iht ihe =>
    refine ⟨fun ht s => ?_, fun _ _ _ e => by cases e⟩
    simp only [KeyPos, Bool.and_eq_true] at ht
    simp only [evalC, eval, chkLog, OracleAdv.run_bind, ihc.1 ht.1.1, PMF.pure_bind,
      Rec.foldLog_append]
    split_ifs
    · exact iht.1 ht.1.2 _
    · exact ihe.1 ht.2 _
  | hash h t u iht ihu =>
    refine ⟨fun ht s => ?_, fun h' t' w e => by cases e; exact ⟨iht.1, ihu.1⟩⟩
    simp only [KeyPos, Bool.and_eq_true] at ht
    simp only [evalC, eval, chkLog, OracleAdv.run_bind, iht.1 ht.1, PMF.pure_bind,
      Rec.foldLog_append]
    rcases hu : u.keyIdx k with _ | i
    · rw [hu] at ht
      simp only at ht
      simp [OracleAdv.run_bind, ihu.1 ht.2]
    · rw [hu] at ht
      have hh : h = h₀ := by simpa using ht.2
      subst hh
      obtain rfl := eq_name_of_keyIdx hu
      simp [realOracle, eval, hG, Rec.foldLog, Rec.apply]
  | eq t u iht ihu =>
    refine ⟨fun ht s => ?_, fun _ _ _ e => by cases e⟩
    simp only [KeyPos, Bool.and_eq_true] at ht
    obtain ⟨ht1, ht2⟩ := ht
    by_cases hnh : ∃ h t' w, u = hash h t' w
    · obtain ⟨h, t', w, rfl⟩ := hnh
      obtain ⟨ht', hw⟩ := ihu.2 h t' w rfl
      simp only [KeyPos, Bool.and_eq_true] at ht2
      rcases hwk : w.keyIdx k with _ | i
      · rw [hwk] at ht2
        simp only at ht2
        simp only [evalC, eval, chkLog, hwk, OracleAdv.run_bind, iht.1 ht1, PMF.pure_bind,
          Rec.foldLog_append, ht' ht2.1, hw ht2.2]
        rfl
      · rw [hwk] at ht2
        have hh : h = h₀ := by simpa using ht2.2
        subst hh
        obtain rfl := eq_name_of_keyIdx hwk
        simp only [evalC, eval, chkLog, hwk, OracleAdv.run_bind, iht.1 ht1, PMF.pure_bind,
          Rec.foldLog_append, ht' ht2.1]
        simp only [OracleAdv.run_query, realOracle, PMF.pure_bind, OracleAdv.run_ret,
          Function.update_self, hG, Rec.foldLog, Rec.apply, List.foldl_cons, List.foldl_nil]
        congr 3
        grind
    · simp only [not_exists] at hnh
      rw [evalC_eq_of_not_hash k enc ν inp ρ t u hnh,
        chkLog_eq_of_not_hash k (Function.update ν k κ) inp ρ t u hnh]
      simp [eval, OracleAdv.run_bind, iht.1 ht1, ihu.1 ht2, Rec.foldLog_append]

/-- A term in which no name of symbol `k` occurs has `k` only as the key of `h₀`. -/
theorem keyPos_of_occurs [DecidableEq F.Hs] (k : N.Sym) (h₀ : F.Hs) (t : STm N F V)
    (ht : ∀ i, t.occurs k i = false) : t.KeyPos k h₀ = true := by
  induction t with
  | name s i =>
    by_cases hs : s = k
    · subst hs
      have := ht i
      simp [occurs] at this
    · simp [KeyPos, hs]
  | hash h t u iht ihu =>
    simp only [occurs, Bool.or_eq_false_iff, forall_and] at ht
    simp only [KeyPos, iht ht.1, Bool.true_and]
    rcases hu : u.keyIdx k with _ | i
    · exact ihu ht.2
    · obtain rfl := eq_name_of_keyIdx hu
      have := ht.2 i
      simp [occurs] at this
  | _ => simp_all [occurs, KeyPos, forall_and]

/-- A term in which no name of symbol `k` occurs has no check site at `k`. -/
theorem chkCount_of_occurs (k : N.Sym) (t : STm N F V) (ht : ∀ i, t.occurs k i = false) :
    t.chkCount k = 0 := by
  induction t with
  | eq t u iht ihu =>
    simp only [occurs, Bool.or_eq_false_iff, forall_and] at ht
    cases u with
    | hash h t' w =>
      simp only [occurs, Bool.or_eq_false_iff, forall_and] at ht ihu
      have h2 := ihu ⟨ht.2.1, ht.2.2⟩
      have h1 := iht ht.1
      simp only [chkCount] at h2 ⊢
      rcases hw : w.keyIdx k with _ | i
      · simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        omega
      · obtain rfl := eq_name_of_keyIdx hw
        have := ht.2.2 i
        simp [occurs] at this
    | _ => simp_all [chkCount]
  | _ => simp_all [occurs, chkCount, forall_and]

open Classical in
/-- A term in which no name of symbol `k` occurs has no event at `k`. -/
theorem chkLog_of_occurs (k : N.Sym) (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F)
    (t : STm N F V) (ht : ∀ i, t.occurs k i = false) : t.chkLog k ν inp ρ = [] := by
  induction t with
  | hash h t u iht ihu =>
    simp only [occurs, Bool.or_eq_false_iff, forall_and] at ht
    rcases hu : u.keyIdx k with _ | i
    · simp [chkLog, hu, iht ht.1, ihu ht.2]
    · obtain rfl := eq_name_of_keyIdx hu
      have := ht.2 i
      simp [occurs] at this
  | eq t u iht ihu =>
    simp only [occurs, Bool.or_eq_false_iff, forall_and] at ht
    cases u with
    | hash h t' w =>
      simp only [occurs, Bool.or_eq_false_iff, forall_and] at ht ihu
      have h2 := ihu ⟨ht.2.1, ht.2.2⟩
      rcases hw : w.keyIdx k with _ | i
      · simp only [chkLog, hw, List.append_eq_nil_iff] at h2 ⊢
        exact ⟨⟨iht ht.1, h2.1⟩, h2.2⟩
      · obtain rfl := eq_name_of_keyIdx hw
        have := ht.2.2 i
        simp [occurs] at this
    | _ => simp_all [chkLog, occurs]
  | _ => simp_all [occurs, chkLog, forall_and]

open Classical in
/-- An event of a chain of conditionals is an event of one of its conditions, branches or
base. -/
theorem mem_chkLog_foldr {J : Type} (k : N.Sym) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) (c t : J → STm N F V) (b : STm N F V) (x : CEv F k) :
    ∀ l : List J, x ∈ (l.foldr (fun j r => .ite (c j) (t j) r) b).chkLog k ν inp ρ →
      (∃ j, x ∈ (c j).chkLog k ν inp ρ ∨ x ∈ (t j).chkLog k ν inp ρ) ∨
        x ∈ b.chkLog k ν inp ρ
  | [], h => Or.inr h
  | j :: l, h => by
    simp only [List.foldr_cons, chkLog, List.mem_append] at h
    rcases h with h | h
    · exact Or.inl ⟨j, Or.inl h⟩
    · split at h
      · exact Or.inl ⟨j, Or.inr h⟩
      · exact mem_chkLog_foldr k ν inp ρ c t b x l h

end STm

namespace SqProto

/-- The events of an executed instance: those of its condition, then, when `exec` holds after
it, those of its output. -/
noncomputable def entLog (P : SqProto N F A) (k : N.Sym) (ν : NameVal N)
    (x : Entry A (SqMsg F)) : List (CEv F k) :=
  (P.cond x.act x.ix).chkLog k ν x.inp Empty.elim ++
    if x.exec then (P.out x.act x.ix).chkLog k ν x.inp Empty.elim else []

open Classical in
/-- The record after a history, the oldest entry first. -/
noncomputable def histSt (P : SqProto N F A) (k : N.Sym) (ν : NameVal N) :
    SqHist F A → Rec (HQuery F k)
  | [] => ([], false)
  | x :: h => Rec.foldLog (P.entLog k ν x) (P.histSt k ν h)

open Classical in
/-- **The local formula of `euf`.** At the executed instance `x` with the history `pre` before
it, every check `g = h(m, k[i])` that succeeds at `x` is at a point `(i, m)` revealed before it:
by a hash `h(m, k[i])` outside a check site in an earlier instance, or earlier at `x`. -/
noncomputable def eufFml (P : SqProto N F A) (k : N.Sym) (ν : NameVal N) (pre : SqHist F A)
    (x : Entry A (SqMsg F)) : Bool :=
  !(Rec.foldLog (P.entLog k ν x) ((P.histSt k ν pre).1, false)).2

open Classical in
/-- A history falsifying the formula of `euf` at some entry has a set flag. -/
theorem histSt_of_locBadH (P : SqProto N F A) (k : N.Sym) (ν : NameVal N) :
    ∀ h : SqHist F A, locBadH (P.eufFml k) (some ν, h) = true → (P.histSt k ν h).2 = true := by
  intro h
  induction h with
  | nil => simp [locBadH]
  | cons x h ih =>
    intro H
    have hsplit := Rec.foldLog_split (P.entLog k ν x) (P.histSt k ν h).1 (P.histSt k ν h).2
    rw [Prod.mk.eta] at hsplit
    simp only [histSt, hsplit, Bool.or_eq_true]
    simp only [locBadH, List.any_cons, Bool.or_eq_true, List.any_eq_true] at H
    rcases H with H | ⟨y, hy, H⟩
    · rw [histBefore_cons_self] at H
      simp only [eufFml, Bool.not_eq_eq_eq_not, Bool.not_true] at H
      exact Or.inr (by simpa [eufFml] using H)
    · by_cases hyx : y = x
      · subst hyx
        rw [histBefore_cons_self] at H
        exact Or.inr (by simpa [eufFml] using H)
      · rw [histBefore_cons_of_ne h hyx] at H
        refine Or.inl (ih ?_)
        simp only [locBadH, List.any_eq_true]
        exact ⟨y, hy, H⟩

variable {R : Type} [Nonempty R]

open Classical in
/-- **A step against the keyed function with checks.** From the record of the history, the run
of `stepC` against `G κ` with checks is the step at the valuation with the names of symbol `k`
set to `κ`, with the record of the new history. -/
theorem run_stepC_real [DecidableEq F.Hs] (P : SqProto N F A) (k : N.Sym) (h₀ : F.Hs)
    (hP : P.KeyPos k h₀) (enc : R → SqMsg F) (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) (κ : N.Idx k → N.Val k)
    (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) :
    OracleAdv.run (realOracle (G κ) enc) (P.stepC k enc ν h e)
        (P.histSt k (Function.update ν k κ) h) =
      PMF.pure (P.stepK (Function.update ν k κ) h e,
        P.histSt k (Function.update ν k κ) (P.stepK (Function.update ν k κ) h e).1) := by
  have hc := (STm.run_evalC_real k h₀ enc G hG κ ν e.inp Empty.elim _).1 (hP e.act e.ix).1
  have ho := (STm.run_evalC_real k h₀ enc G hG κ ν e.inp Empty.elim _).1 (hP e.act e.ix).2
  unfold stepC stepK
  by_cases he : P.Enabled h e.act e.ix
  · simp only [he, ite_true, OracleAdv.run_bind, hc, PMF.pure_bind]
    cases hx : histExec h <;>
      cases hcv : (STm.eval (Function.update ν k κ) e.inp Empty.elim (P.cond e.act e.ix)).isTrue <;>
      simp [hcv, condVal, outVal, histSt, entLog, Rec.foldLog_append, OracleAdv.run_bind, ho]
  · simp [he]

/-- **The bad event of a protocol, averaged over the valuations.** For a bad event of
valuations and histories that is false at the empty history, its probability in the run of the
protocol, read at the Squirrel state of a configuration (`SqProtoS.absS`), is the average over
the valuations `ν` of its probability in the run of the protocol keyed by `ν`. -/
theorem prBad_sys_eq (P : SqProto N F A) (bad : SqState F A → Bool)
    (h0 : ∀ o, bad (o, []) = false) {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad P.sys (fun c => bad ((P.toS.absS c).1, (P.toS.absS c).2.1)) Z =
      ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
        prBad (P.keyed.withKey ν) (fun h => bad (some ν, h)) Z := by
  refine (P.toS.prBad_sysS_eq (fun s => bad (s.1, s.2.1)) (fun o => h0 o) Z).trans
    (Finset.sum_congr rfl fun ν _ => ?_)
  congr 1
  refine prBad_eq_of_stepMap_on (P.toS.stepSys ν) (P.keyed.withKey ν) (fun _ => True) Prod.fst
    (fun t => bad (some ν, t.1)) (fun h => bad (some ν, h)) trivial rfl (fun _ _ => rfl)
    (fun t e _ => ⟨Unit, SPComp.pure (), fun _ => P.toS.stepKS ν t e,
      by rw [SPComp.pure_bind]; rfl, fun _ => trivial⟩) (fun t e _ => ?_) Z
  rcases t with ⟨h, w⟩
  simp only [SqProtoS.stepSys, SPComp.map_pure, SqProto.toS_stepKS, KeyedSys.withKey_step,
    SqProto.keyed]

/-- The protocol over the hash with checks started at the valuation `ν` of the other names. -/
noncomputable def toOProtAt (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F)
    (ν : NameVal N) :
    OProt (Option (NameVal N) × SqHist F A) (SqEv F A) (SqOut F) (CQuery F k) (Option R) :=
  { P.toOProtC k enc with init := (some ν, []) }

open Classical in
/-- At the valuation `ν`, the run of the protocol with the flag of its record has the views of
the protocol over the keyed function with checks at the key `ν k`, with the record as the
oracle state. -/
theorem prBad_withKey_eq [DecidableEq F.Hs] (P : SqProto N F A) (k : N.Sym) (h₀ : F.Hs)
    (hP : P.KeyPos k h₀) (enc : R → SqMsg F) (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) (ν : NameVal N)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad (P.keyed.withKey ν) (fun h => (P.histSt k ν h).2) Z =
      prBad ((P.toOProtAt k enc (Function.update ν k (Classical.arbitrary _))).plug
        (realOracle (G (ν k)) enc) ([], false)) (fun st => st.2.2) Z := by
  have hνν : Function.update (Function.update ν k (Classical.arbitrary _)) k (ν k) = ν := by
    simp
  rw [prBad_eq_flagEnv _ _ rfl, prBad_eq_flagEnv _ _ rfl]
  congr 2
  refine view_eq_of_stepMap _ _
    (fun h => ((some (Function.update ν k (Classical.arbitrary _)), h), P.histSt k ν h)) rfl ?_ _
  intro h e
  have hs := P.run_stepC_real k h₀ hP enc G hG (ν k)
    (Function.update ν k (Classical.arbitrary _)) h e
  rw [hνν] at hs
  simp [withBad, KeyedSys.withKey, SqProto.keyed, OProt.plugStep, toOProtAt, toOProtC,
    OracleAdv.run_bind, hs, sampleFrom_ofPMF_pure, SPComp.map, SPComp.pure_bind]

/-- **The check adversary of `euf`**: it draws the names, with a fixed value for those of symbol
`k`, and runs the environment `Z` against the protocol over the hash with checks; its output is
`true` unless `Z` fails. -/
noncomputable def eufAdv (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) : OracleAdv (CQuery F k) (Option R) Bool :=
  .rand (PMF.uniformFintype (NameVal N)) fun ν =>
    (P.toOProtC k enc).reduce Z.input (fun _ => SPComp.pure true) Z.input.rounds Z.input.init
      (some (Function.update ν k (Classical.arbitrary _)), []) Z.heap

/-- `reduce` reads the protocol only through its steps. -/
theorem reduce_toOProtAt (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F) (ν : NameVal N)
    {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)) (dist : ζ → SPComp Bool) :
    ∀ n z t h, (P.toOProtAt k enc ν).reduce Z dist n z t h =
      (P.toOProtC k enc).reduce Z dist n z t h
  | 0, _, _, _ => rfl
  | n + 1, z, t, h => by
    simp only [OProt.reduce]
    congr 1
    funext o
    rcases o with _ | ⟨⟨z₁, e⟩, h₁⟩
    · rfl
    · simp only [toOProtAt]
      congr 1
      funext p
      congr 1
      funext o'
      rcases o' with _ | ⟨z₂, h₂⟩
      · rfl
      · exact reduce_toOProtAt P k enc ν Z dist n z₂ p.1 h₂

/-- Averaging over the valuations is averaging over the names of symbol `k` and over the
valuations with those names set to `d₀`. -/
theorem sum_update_eq (k : N.Sym) (d₀ : N.Idx k → N.Val k)
    (X : (N.Idx k → N.Val k) → NameVal N → ℝ≥0∞) :
    ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ * X (ν k) (Function.update ν k d₀) =
      ∑ κ : N.Idx k → N.Val k, (Fintype.card (N.Idx k → N.Val k) : ℝ≥0∞)⁻¹ *
        ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ * X κ (Function.update ν k d₀) := by
  let e : NameVal N × (N.Idx k → N.Val k) ≃ NameVal N × (N.Idx k → N.Val k) :=
    { toFun := fun p => (Function.update p.1 k p.2, p.1 k)
      invFun := fun p => (Function.update p.1 k p.2, p.1 k)
      left_inv := fun p => Prod.ext (by simp) (by simp)
      right_inv := fun p => Prod.ext (by simp) (by simp) }
  set cK := (Fintype.card (N.Idx k → N.Val k) : ℝ≥0∞)⁻¹
  set cN := (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹
  have h1 : ∑ κ : N.Idx k → N.Val k, cK * ∑ ν : NameVal N, cN * X κ (Function.update ν k d₀) =
      ∑ p : NameVal N × (N.Idx k → N.Val k), cK * (cN * X p.2 (Function.update p.1 k d₀)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have h2 := (Equiv.sum_comp e fun p => cK * (cN * X p.2 (Function.update p.1 k d₀))).symm
  rw [h1, h2, Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, Function.update_idem, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

open Classical in
/-- **The real world of `euf`.** If `k` occurs in `P` only as the key of `h₀`, the probability
that some executed instance falsifies the formula of `euf` is at most the probability that the
check adversary `eufAdv` sets the flag against `G κ` with checks, for a uniform key `κ`. -/
theorem prBad_eufFml_le [DecidableEq F.Hs] (P : SqProto N F A) (k : N.Sym) (h₀ : F.Hs)
    (hP : P.KeyPos k h₀) (enc : R → SqMsg F) (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad P.sys (fun c => locBadH (P.eufFml k) ((P.toS.absS c).1, (P.toS.absS c).2.1)) Z ≤
      ((PMF.uniformFintype (N.Idx k → N.Val k)).bind fun κ =>
        (OracleAdv.run (realOracle (G κ) enc) (P.eufAdv k enc Z) ([], false)).map
          fun x => x.2.2) true := by
  have hstick : ∀ (κ : N.Idx k → N.Val k) (s : Rec (HQuery F k)) (q : CQuery F k) x,
      x ∈ (realOracle (G κ) enc s q).support → s.2 = true → x.2.2 = true := by
    intro κ s q x hx hs
    rcases q with d | q <;>
      simp_all [realOracle, Rec.reveal, Rec.check]
  rw [prBad_sys_eq P (locBadH (P.eufFml k)) (fun o => by cases o <;> rfl) Z]
  refine (Finset.sum_le_sum fun ν _ => mul_le_mul_right
    (prBad_mono _ (fun h hh => P.histSt_of_locBadH k ν h hh) Z) _).trans ?_
  simp_rw [P.prBad_withKey_eq k h₀ hP enc G hG _ Z]
  refine (Finset.sum_le_sum fun ν _ => mul_le_mul_right
    (prBad_plug_le _ _ _ (fun s : Rec (HQuery F k) => s.2) rfl (hstick (ν k)) Z) _).trans
      (le_of_eq ?_)
  simp only [reduce_toOProtAt]
  simp only [toOProtAt]
  rw [sum_update_eq k (Classical.arbitrary _) fun κ ν₀ =>
    ((OracleAdv.run (realOracle (G κ) enc) ((P.toOProtC k enc).reduce Z.input
      (fun _ => SPComp.pure true) Z.input.rounds Z.input.init (some ν₀, []) Z.heap)
        ([], false)).map fun x => x.2.2) true]
  simp only [eufAdv, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply, PMF.uniformFintype_apply,
    tsum_fintype]

/-- The checks of `eufAdv` are at most the check sites of the activations of the environment. -/
theorem isQueryBoundBy_eufAdv (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F) (c : ℕ)
    (hc : ∀ a i, (P.cond a i).chkCount k + (P.out a i).chkCount k ≤ c) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    (P.eufAdv k enc Z).IsQueryBoundBy RFCheck.cost (Z.input.rounds * c) := fun _ =>
  OProt.isQueryBoundBy_reduce _ _ _ _ (P.isQueryBoundBy_step k enc c hc) _ _ _ _

end SqProto

/-! ## The `euf` rule -/

/-- The MAC of the keyed function `G`: the tag of `m` under the key `κ` is `G κ m`. -/
noncomputable def hashMAC {K D R : Type} [Fintype K] [Nonempty K] [Fintype R] [Nonempty R]
    [DecidableEq R] (G : K → D → R) : MACScheme where
  Key := K
  Message := D
  Tag := R
  mac := G

variable {R : Type} [Fintype R] [Nonempty R]

open Classical in
/-- **The EUF-CMA reduction of `euf`**: the guessing simulation of the check adversary
`eufAdv`, with a uniform target among `n` checks. -/
noncomputable def eufRed (P : SqProto N F A) (k : N.Sym) [Nonempty (N.Idx k)]
    (enc : R → SqMsg F) {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (n : ℕ) :
    OracleAdv (HQuery F k) R (HQuery F k × R) :=
  EUFCheck.guessRed enc ((Classical.arbitrary _, .empty), Classical.arbitrary R)
    (P.eufAdv k enc Z) n

open Classical in
/-- **The `euf` rule, guessing form.** If the name symbol `k` occurs in `P` only as the key of
the hash `h₀`, with `h₀(m, k[κ i]) = enc (G κ (i, m))` for an injective `enc`, and each action
has at most `c` check sites `eq g (h₀(u, k[i]))`, then at every executed instance every
successful check is at a point revealed before it (`eufFml`), except with probability at most
`t * c` times the EUF-CMA advantage of `eufRed` against the MAC `G`, `t` the number of
activations of the environment. -/
theorem euf_rule [DecidableEq F.Hs] [DecidableEq R] (P : SqProto N F A)
    (k : N.Sym) [Nonempty (N.Idx k)] (h₀ : F.Hs) (hP : P.KeyPos k h₀) (enc : R → SqMsg F)
    (henc : Function.Injective enc) (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) (c : ℕ)
    (hc : ∀ a i, (P.cond a i).chkCount k + (P.out a i).chkCount k ≤ c) :
    SqHoldsH P (P.eufFml k) fun _ Z =>
      ((Z.input.rounds * c : ℕ) : ℝ≥0∞) *
        EUF_CMA_Adv (hashMAC G) (eufRed P k enc Z (Z.input.rounds * c)) := by
  intro ζ Z
  refine (P.prBad_eufFml_le k h₀ hP enc G hG Z).trans ?_
  refine (EUFCheck.flag_le_guessRed G enc henc
    ((Classical.arbitrary _, .empty), Classical.arbitrary R) _ _
    (P.isQueryBoundBy_eufAdv k enc c hc Z)).trans (le_of_eq ?_)
  simp only [EUF_CMA_Adv, EUF_CMA_Real, hashMAC, eufRed, Bool.beq_eq_decide_eq]
  congr
  funext κ
  congr 1
  funext r
  congr 1
  exact decide_eq_decide.mpr Iff.rfl

open Classical in
/-- **The `euf` rule, PRF form.** Under the hypotheses of `euf_rule`, the formula `eufFml` holds
except with probability at most the PRF advantage of `EUFCheck.prfAdv` of the check adversary
against `G`, plus `t * c / |R|`. -/
theorem euf_rule_prf [DecidableEq F.Hs] (P : SqProto N F A) (k : N.Sym) (h₀ : F.Hs)
    (hP : P.KeyPos k h₀) (enc : R → SqMsg F) (henc : Function.Injective enc)
    (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) (c : ℕ)
    (hc : ∀ a i, (P.cond a i).chkCount k + (P.out a i).chkCount k ≤ c) :
    SqHoldsH P (P.eufFml k) fun _ Z =>
      PRF_q_Advantage G (EUFCheck.prfAdv enc (P.eufAdv k enc Z)) +
        ((Z.input.rounds * c : ℕ) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ := by
  intro ζ Z
  exact (P.prBad_eufFml_le k h₀ hP enc G hG Z).trans
    (EUFCheck.flag_le_prf G enc henc _ _ (P.isQueryBoundBy_eufAdv k enc c hc Z))

/-- A point revealed after the events `L` was revealed before them or is revealed by them. -/
theorem EUFCheck.Rec.mem_foldLog {D : Type} [DecidableEq D] {d : D} :
    ∀ (L : List (D ⊕ (D × Bool))) (s : EUFCheck.Rec D),
      d ∈ (EUFCheck.Rec.foldLog L s).1 → d ∈ s.1 ∨ Sum.inl d ∈ L := by
  intro L
  induction L with
  | nil => intro s h; exact Or.inl h
  | cons e L ih =>
    intro s h
    rcases ih _ h with h' | h'
    · rcases e with d' | q
      · simp only [EUFCheck.Rec.apply, EUFCheck.Rec.reveal, List.mem_cons] at h'
        rcases h' with rfl | h'
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h'
      · exact Or.inl h'
    · exact Or.inr (List.mem_cons_of_mem _ h')

/-! ## BasicHash: the reader's test -/

namespace Examples

variable {k m : ℕ} {V R : Type} [Fintype V] [Nonempty V]

/-- **The reader's test of BasicHash (`wa_R` of basic-hash.sp).** The local formula of the
correspondence `bhCorr` of the flow of BasicHash: at an accepting branch of the reader whose
condition holds, some tag session `T(i, j)` executed before it, and the input is the pair
`⟨n[i, j], h(n[i, j], key[i])⟩` that `T(i, j)` outputs. -/
noncomputable def bhWaR (H : V → Msg (bhNames k m V) R → R) :
    NameVal (bhNames k m V) → SqHist (bhFun k m V R H) (bhActs k m) →
      Entry (bhActs k m) (SqMsg (bhFun k m V R H)) → Bool :=
  (bhCorr _ _ : Corr (basicHashFlow (bhFun k m V R H) ())).comp

open Classical in
/-- The events of the reader's condition are checks of the input at the points
`(i, fst(input))`, until the first that succeeds. -/
theorem bh_flag_anyOf (H : V → Msg (bhNames k m V) R → R) (ν : NameVal (bhNames k m V))
    (inp : SqMsg (bhFun k m V R H)) :
    ∀ (L : List (Fin k × Fin m)) (r : List (HQuery (bhFun k m V R H) BHSym.key)),
      (L.any fun a => ((bhCheck (F := bhFun k m V R H) () a.1).eval ν inp Empty.elim).isTrue) →
      (EUFCheck.Rec.foldLog ((STm.anyOf L fun a => bhCheck (F := bhFun k m V R H) () a.1).chkLog
        BHSym.key ν inp Empty.elim) (r, false)).2 = false →
      ∃ a ∈ L, ((bhCheck (F := bhFun k m V R H) () a.1).eval ν inp Empty.elim).isTrue ∧
        (a.1, inp.fst) ∈ r := by
  intro L
  induction L with
  | nil => intro r h; simp at h
  | cons a L ih =>
    intro r hany hfl
    have hc : (bhCheck (F := bhFun k m V R H) () a.1).chkLog BHSym.key ν inp Empty.elim =
        [.inr ((a.1, inp.fst), decide ((bhFun k m V R H).hash () inp.fst
          (.name BHSym.key (ν BHSym.key a.1)) = inp.snd))] := by
      simp only [bhCheck, STm.chkLog, STm.keyIdx, STm.eval, List.nil_append, dite_true]
      congr
    simp only [STm.anyOf, List.foldr_cons] at hfl ⊢
    by_cases hb : ((bhCheck (F := bhFun k m V R H) () a.1).eval ν inp Empty.elim).isTrue
    · refine ⟨a, List.mem_cons_self, hb, ?_⟩
      simp only [STm.chkLog, hc, hb, ite_true, List.append_nil, EUFCheck.Rec.foldLog,
        List.foldl_cons, List.foldl_nil, EUFCheck.Rec.apply, EUFCheck.Rec.check] at hfl
      simp only [bhCheck, STm.eval, Msg.isTrue] at hb
      by_contra hn
      simp [hn] at hfl
      grind
    · have hb' : decide ((bhFun k m V R H).hash () inp.fst
          (.name BHSym.key (ν BHSym.key a.1)) = inp.snd) = false := by
        simp only [bhCheck, STm.eval, Msg.isTrue] at hb
        simpa [eq_comm] using hb
      simp only [STm.chkLog, hc, hb, Bool.false_eq_true, ite_false, EUFCheck.Rec.foldLog,
        List.foldl_cons, List.cons_append, List.nil_append, EUFCheck.Rec.apply,
        EUFCheck.Rec.check, hb', Bool.and_false, Bool.or_false] at hfl
      simp only [List.any_cons, hb, Bool.false_or] at hany
      obtain ⟨a', ha', h1, h2⟩ := ih r hany hfl
      exact ⟨a', List.mem_cons_of_mem _ ha', h1, h2⟩

open Classical in
/-- The reader's condition reveals no point. -/
theorem bh_not_inl_anyOf (H : V → Msg (bhNames k m V) R → R) (ν : NameVal (bhNames k m V))
    (inp : SqMsg (bhFun k m V R H)) (d : HQuery (bhFun k m V R H) BHSym.key) :
    ∀ L : List (Fin k × Fin m),
      Sum.inl d ∉ (STm.anyOf L fun a => bhCheck (F := bhFun k m V R H) () a.1).chkLog
        BHSym.key ν inp Empty.elim := by
  intro L
  induction L with
  | nil => simp [STm.anyOf, STm.chkLog]
  | cons a L ih =>
    simp only [STm.anyOf, List.foldr_cons] at ih ⊢
    simp only [STm.chkLog]
    split_ifs <;> simp_all [bhCheck, STm.chkLog, STm.keyIdx]

open Classical in
/-- The points revealed by a history of BasicHash are those of the executed tag sessions. -/
theorem bh_mem_histSt (H : V → Msg (bhNames k m V) R → R) (ν : NameVal (bhNames k m V))
    (d : HQuery (bhFun k m V R H) BHSym.key) :
    ∀ pre : SqHist (bhFun k m V R H) (bhActs k m),
      d ∈ ((basicHash (bhFun k m V R H) ()).histSt BHSym.key ν pre).1 →
      ∃ y ∈ pre, ∃ (i : Fin k) (j : Fin m), y.key = ⟨BHAct.tag, (i, j)⟩ ∧ y.exec = true ∧
        d = (i, .name BHSym.nonce (ν BHSym.nonce (i, j))) := by
  intro pre
  induction pre with
  | nil => simp [SqProto.histSt]
  | cons y pre ih =>
    intro hd
    rcases EUFCheck.Rec.mem_foldLog _ _ hd with h | h
    · obtain ⟨y', hy', i, j, h1, h2, h3⟩ := ih h
      exact ⟨y', List.mem_cons_of_mem _ hy', i, j, h1, h2, h3⟩
    · obtain ⟨act, ix, inp, ex, out⟩ := y
      cases act with
      | tag =>
        obtain ⟨i, j⟩ := ix
        cases ex
        · simp [SqProto.entLog, STm.chkLog] at h
        · refine ⟨_, List.mem_cons_self, i, j, rfl, rfl, ?_⟩
          simpa [SqProto.entLog, STm.chkLog, STm.keyIdx, STm.eval] using h
      | accept =>
        exfalso
        simp only [SqProto.entLog, basicHash_cond_accept, basicHash_out_accept,
          List.mem_append] at h
        rcases h with h | h
        · exact bh_not_inl_anyOf H ν inp d _ h
        · split_ifs at h <;> simp [STm.chkLog] at h
      | reject =>
        exfalso
        simp only [SqProto.entLog, basicHash_cond_reject, basicHash_out_reject,
          List.mem_append] at h
        rcases h with h | h
        · simp only [STm.chkLog, List.mem_append] at h
          rcases h with h | h
          · exact bh_not_inl_anyOf H ν inp d _ h
          · split_ifs at h <;> simp at h
        · split_ifs at h <;> simp [STm.chkLog] at h

open Classical in
/-- The formula of `euf` gives the reader's test of BasicHash. -/
theorem bh_waR_of_eufFml (H : V → Msg (bhNames k m V) R → R) (ν : NameVal (bhNames k m V))
    (pre : SqHist (bhFun k m V R H) (bhActs k m))
    (x : Entry (bhActs k m) (SqMsg (bhFun k m V R H)))
    (hx : (basicHash (bhFun k m V R H) ()).eufFml BHSym.key ν pre x = true) :
    bhWaR H ν pre x = true := by
  apply bhCorr_comp
  obtain ⟨act, ix, inp, ex, out⟩ := x
  intro hact hcond
  simp only at hact hcond ⊢
  subst hact
  change (basicHash (bhFun k m V R H) ()).condVal ν .accept ix inp = true at hcond
  have hlog : (basicHash (bhFun k m V R H) ()).entLog BHSym.key ν ⟨.accept, ix, inp, ex, out⟩ =
      (bhExists (F := bhFun k m V R H) ()).chkLog BHSym.key ν inp Empty.elim := by
    cases ex <;> simp [SqProto.entLog, STm.chkLog]
  simp only [SqProto.eufFml, hlog, Bool.not_eq_eq_eq_not, Bool.not_true] at hx
  simp only [SqProto.condVal, basicHash_cond_accept, bhExists] at hcond
  rw [STm.isTrue_eval_anyOf] at hcond
  obtain ⟨a, -, hb, hmem⟩ := bh_flag_anyOf H ν inp _ _ hcond hx
  obtain ⟨y, hy, i, j, h1, h2, h3⟩ := bh_mem_histSt H ν _ pre hmem
  refine ⟨y, hy, h2, (i, j), h1, ?_⟩
  change inp = .pair (.name BHSym.nonce (ν BHSym.nonce (i, j)))
    (.dat (H (ν BHSym.key i) (.name BHSym.nonce (ν BHSym.nonce (i, j)))))
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, h3⟩ := h3
  simp only [bhCheck, STm.eval, Msg.isTrue] at hb
  cases inp with
  | pair u w => simp_all [Msg.fst, Msg.snd]
  | _ => simp [Msg.fst] at h3

variable [Fintype R] [Nonempty R]

open Classical in
/-- **The reader's test of BasicHash by `euf`, guessing form.** The reader accepts at `j` only
if some tag session `T(i, j')` output its input earlier (`wa_R`), except with probability at most
`t * k * m` times the EUF-CMA advantage of `eufRed` against the MAC `(κ, (i, x)) ↦ H (κ i) x`. -/
theorem basicHash_euf [NeZero k] [DecidableEq R] (H : V → Msg (bhNames k m V) R → R) :
    SqHoldsH (basicHash (bhFun k m V R H) ()) (bhWaR H) fun _ Z =>
      ((Z.input.rounds * (k * m) : ℕ) : ℝ≥0∞) *
        EUF_CMA_Adv (hashMAC fun (κ : Fin k → V)
            (q : HQuery (bhFun k m V R H) BHSym.key) => H (κ q.1) q.2)
          (eufRed (basicHash (bhFun k m V R H) ()) BHSym.key Msg.dat Z
            (Z.input.rounds * (k * m))) :=
  SqHoldsH.mono (bh_waR_of_eufFml H)
    (euf_rule (basicHash (bhFun k m V R H) ()) BHSym.key () (basicHash_keyPos H) Msg.dat
      (fun _ _ h => Msg.dat.inj h)
      (fun (κ : Fin k → V) (q : HQuery (bhFun k m V R H) BHSym.key) => H (κ q.1) q.2)
      (fun _ _ _ => rfl) (k * m) (basicHash_chkCount H))

open Classical in
/-- **The reader's test of BasicHash by `euf`, PRF form.** The reader accepts at `j` only if some
tag session `T(i, j')` output its input earlier (`wa_R`), except with probability at most the PRF
advantage of `EUFCheck.prfAdv` against `(κ, (i, x)) ↦ H (κ i) x` plus `t * k * m / |R|`. -/
theorem basicHash_euf_prf (H : V → Msg (bhNames k m V) R → R) :
    SqHoldsH (basicHash (bhFun k m V R H) ()) (bhWaR H) fun _ Z =>
      PRF_q_Advantage
          (fun (κ : Fin k → V) (q : HQuery (bhFun k m V R H) BHSym.key) => H (κ q.1) q.2)
          (EUFCheck.prfAdv Msg.dat ((basicHash (bhFun k m V R H) ()).eufAdv BHSym.key Msg.dat Z)) +
        ((Z.input.rounds * (k * m) : ℕ) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ :=
  SqHoldsH.mono (bh_waR_of_eufFml H)
    (euf_rule_prf (basicHash (bhFun k m V R H) ()) BHSym.key () (basicHash_keyPos H) Msg.dat
      (fun _ _ h => Msg.dat.inj h)
      (fun (κ : Fin k → V) (q : HQuery (bhFun k m V R H) BHSym.key) => H (κ q.1) q.2)
      (fun _ _ _ => rfl) (k * m) (basicHash_chkCount H))

end Examples

end CatCrypt.Crypto.SquirrelLogic

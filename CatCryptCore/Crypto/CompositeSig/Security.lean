/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CompositeSig.Scheme

/-!
# Security of composite signatures (RFC 10073, §9.2)

Concrete reductions for the composite scheme `compositeSig` of
`CatCrypt.Crypto.CompositeSig.Scheme`.

* EUF-CMA (RFC 10073, §9.2.1): a composite forger yields a forger against either component
  or a collision of the pre-hash. `composite_euf_cma_left` bounds the composite advantage by
  the EUF-CMA advantage of `compRedL A` against `S₁` plus the collision advantage of
  `crRed A`; `composite_euf_cma_right` is the bound through `S₂`, under the hypothesis that
  the key generation of `S₁` does not read the heap.
* Weak non-separability (RFC 10073, §9.2.3; RFC 9955, §1.3.3): an adversary with the
  composite signing oracle outputs a message and a signature of one component; it wins when
  the component signature verifies and the message carries no `Prefix ‖ Label` artefact of
  the composite (`CarriesLabel`). `composite_wns_left` and `composite_wns_right` bound its
  advantage by the EUF-CMA advantage of an explicit forger against the component.

Each reduction draws the pre-hash key and the key pair of the other component itself, runs
the composite adversary, and answers every composite signing query by one query to its own
signing oracle on the encoded representative and one signature of the generated component.
The collision finder `crRed` runs the composite game and returns a logged message with the
context and the digest of the forgery message, when there is one.

## Main definitions

* `jointRun` — key generation and the logged run of a composite adversary
* `redL`, `redR` — the forgers against the components; `compRedL`, `compRedR` for EUF-CMA,
  `wnsRedL`, `wnsRedR` for weak non-separability
* `collisionOf`, `crRed` — the collision finder
* `CarriesLabel`, `wnsGameL`, `wnsGameR`, `wnsAdvantageL`, `wnsAdvantageR` — the weak
  non-separability games

## Main results

* `composite_euf_cma_left`, `composite_euf_cma_right`
* `composite_wns_left`, `composite_wns_right`

## References

* RFC 10073, §9.2.1, §9.2.3
* RFC 9955, *Hybrid signature spectrums*, §1.3.3
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CompositeSig

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.Assumptions
open scoped ENNReal

variable {M₁ M₂ PK₁ SK₁ Sig₁ PK₂ SK₂ Sig₂ α : Type} (P : CompositeParams M₁ M₂)
  (S₁ : SigScheme M₁ PK₁ SK₁ Sig₁) (S₂ : SigScheme M₂ PK₂ SK₂ Sig₂)

/-! ## The joint run -/

/-- Key generation of the composite scheme followed by the run of the composite adversary
    program `B` with the logged composite signing oracle. -/
noncomputable def jointRun (B : P.H.Key × PK₁ × PK₂ → OracleProg P.Msg (Sig₁ × Sig₂) α) :
    SPComp (P.H.Key × (PK₁ × SK₁) × (PK₂ × SK₂) × (α × List (P.Msg × (Sig₁ × Sig₂)))) :=
  SPComp.bind (SPComp.sample P.H.Key) fun k =>
    SPComp.bind S₁.keygen fun kp₁ =>
      SPComp.bind S₂.keygen fun kp₂ =>
        SPComp.bind ((B (k, kp₁.1, kp₂.1)).runLog (compositeSign P S₁ S₂ (k, kp₁.2, kp₂.2)))
          fun out => SPComp.pure (k, kp₁, kp₂, out)

/-! ## The forgers against the components -/

/-- The answer of the `S₁` forger to a composite signing query `q`: a query to its oracle on
    `e₁ (rep k q)` and an `S₂` signature on `e₂ (rep k q)` under `sk₂`. -/
noncomputable def handlerL (k : P.H.Key) (sk₂ : SK₂) (q : P.Msg) :
    OracleProg M₁ Sig₁ (Sig₁ × Sig₂) :=
  (OracleProg.ask (P.e₁ (P.rep k q))).bind fun σ₁ =>
    (OracleProg.step (S₂.sign sk₂ (P.e₂ (P.rep k q)))).bind fun σ₂ =>
      OracleProg.pure (σ₁, σ₂)

/-- The answer of the `S₂` forger to a composite signing query `q`: an `S₁` signature on
    `e₁ (rep k q)` under `sk₁` and a query to its oracle on `e₂ (rep k q)`. -/
noncomputable def handlerR (k : P.H.Key) (sk₁ : SK₁) (q : P.Msg) :
    OracleProg M₂ Sig₂ (Sig₁ × Sig₂) :=
  (OracleProg.step (S₁.sign sk₁ (P.e₁ (P.rep k q)))).bind fun σ₁ =>
    (OracleProg.ask (P.e₂ (P.rep k q))).bind fun σ₂ =>
      OracleProg.pure (σ₁, σ₂)

/-- The forger against `S₁` built from the composite adversary program `B` and the output
    map `f`: it draws the pre-hash key and a key pair of `S₂`, runs `B` with the queries
    answered by `handlerL`, and outputs `f k` of the result of `B`. -/
noncomputable def redL (f : P.H.Key → α → M₁ × Sig₁)
    (B : P.H.Key × PK₁ × PK₂ → OracleProg P.Msg (Sig₁ × Sig₂) α) :
    EUFCMAAdversary M₁ PK₁ SK₁ Sig₁ where
  run pk₁ :=
    (OracleProg.step (SPComp.sample P.H.Key)).bind fun k =>
      (OracleProg.step S₂.keygen).bind fun kp₂ =>
        (OracleProg.bindQueries (handlerL P S₂ k kp₂.2) (B (k, pk₁, kp₂.1))).bind fun a =>
          OracleProg.pure (f k a)

/-- The forger against `S₂`, symmetric to `redL`: it draws the pre-hash key and a key pair
    of `S₁` and answers the queries by `handlerR`. -/
noncomputable def redR (f : P.H.Key → α → M₂ × Sig₂)
    (B : P.H.Key × PK₁ × PK₂ → OracleProg P.Msg (Sig₁ × Sig₂) α) :
    EUFCMAAdversary M₂ PK₂ SK₂ Sig₂ where
  run pk₂ :=
    (OracleProg.step (SPComp.sample P.H.Key)).bind fun k =>
      (OracleProg.step S₁.keygen).bind fun kp₁ =>
        (OracleProg.bindQueries (handlerR P S₁ k kp₁.2) (B (k, kp₁.1, pk₂))).bind fun a =>
          OracleProg.pure (f k a)

/-- The log entry of the `S₁` oracle for a composite log entry. -/
def logL (k : P.H.Key) (e : P.Msg × (Sig₁ × Sig₂)) : M₁ × Sig₁ :=
  (P.e₁ (P.rep k e.1), e.2.1)

/-- The log entry of the `S₂` oracle for a composite log entry. -/
def logR (k : P.H.Key) (e : P.Msg × (Sig₁ × Sig₂)) : M₂ × Sig₂ :=
  (P.e₂ (P.rep k e.1), e.2.2)

/-- The winning condition of `redL f B` in the EUF-CMA game of `S₁`, on the joint run. -/
noncomputable def winL [DecidableEq M₁] (f : P.H.Key → α → M₁ × Sig₁)
    (x : P.H.Key × (PK₁ × SK₁) × (PK₂ × SK₂) × (α × List (P.Msg × (Sig₁ × Sig₂)))) : Bool :=
  S₁.verify x.2.1.1 (f x.1 x.2.2.2.1).1 (f x.1 x.2.2.2.1).2 &&
    !((x.2.2.2.2.map (logL P x.1)).map Prod.fst).contains (f x.1 x.2.2.2.1).1

/-- The winning condition of `redR f B` in the EUF-CMA game of `S₂`, on the joint run. -/
noncomputable def winR [DecidableEq M₂] (f : P.H.Key → α → M₂ × Sig₂)
    (x : P.H.Key × (PK₁ × SK₁) × (PK₂ × SK₂) × (α × List (P.Msg × (Sig₁ × Sig₂)))) : Bool :=
  S₂.verify x.2.2.1.1 (f x.1 x.2.2.2.1).1 (f x.1 x.2.2.2.1).2 &&
    !((x.2.2.2.2.map (logR P x.1)).map Prod.fst).contains (f x.1 x.2.2.2.1).1

/-- Running `p` with its queries answered by `handlerL` against the logged `S₁` oracle is
    running `p` against the logged composite oracle, with each log entry mapped by `logL`. -/
theorem runWith_logging_handlerL (k : P.H.Key) (sk₁ : SK₁) (sk₂ : SK₂)
    (p : OracleProg P.Msg (Sig₁ × Sig₂) α) :
    OracleProg.runWith (OracleProg.logging (S₁.sign sk₁))
        (OracleProg.bindQueries (handlerL P S₂ k sk₂) p) =
      SPComp.bind (p.runLog (compositeSign P S₁ S₂ (k, sk₁, sk₂))) fun al =>
        SPComp.pure (al.1, al.2.map (logL P k)) := by
  rw [OracleProg.runWith_bindQueries, OracleProg.runLog, ← OracleProg.runWith_mapLog]
  congr 1
  funext q
  simp [handlerL, OracleProg.logging, compositeSign, logL, SPComp.bind_assoc, SPComp.pure_bind]

/-- Running `p` with its queries answered by `handlerR` against the logged `S₂` oracle is
    running `p` against the logged composite oracle, with each log entry mapped by `logR`. -/
theorem runWith_logging_handlerR (k : P.H.Key) (sk₁ : SK₁) (sk₂ : SK₂)
    (p : OracleProg P.Msg (Sig₁ × Sig₂) α) :
    OracleProg.runWith (OracleProg.logging (S₂.sign sk₂))
        (OracleProg.bindQueries (handlerR P S₁ k sk₁) p) =
      SPComp.bind (p.runLog (compositeSign P S₁ S₂ (k, sk₁, sk₂))) fun al =>
        SPComp.pure (al.1, al.2.map (logR P k)) := by
  rw [OracleProg.runWith_bindQueries, OracleProg.runLog, ← OracleProg.runWith_mapLog]
  congr 1
  funext q
  simp [handlerR, OracleProg.logging, compositeSign, logR, SPComp.bind_assoc, SPComp.pure_bind]

/-- The EUF-CMA game of `S₁` against `redL f B` is the joint run followed by `winL`. -/
theorem eufcmaGame_redL [DecidableEq M₁] (f : P.H.Key → α → M₁ × Sig₁)
    (B : P.H.Key × PK₁ × PK₂ → OracleProg P.Msg (Sig₁ × Sig₂) α) :
    eufcmaGame S₁ (redL P S₂ f B) =
      SPComp.bind (jointRun P S₁ S₂ B) fun x => SPComp.pure (winL P S₁ f x) := by
  unfold eufcmaGame redL jointRun
  simp only [OracleProg.runLog, OracleProg.step_bind, OracleProg.runWith_lift,
    OracleProg.runWith_bind, runWith_logging_handlerL, OracleProg.runWith_pure,
    SPComp.bind_assoc, SPComp.pure_bind, List.append_nil]
  rw [SPComp.isPure_bind_comm_left (SPComp.sample P.H.Key) S₁.keygen _
    (SPComp.sample_isPure _)]
  rfl

/-- The EUF-CMA game of `S₂` against `redR f B` is the joint run followed by `winR`, when
    the key generation of `S₁` does not read the heap. -/
theorem eufcmaGame_redR [DecidableEq M₂] (h₁ : SPComp.IsPure S₁.keygen)
    (f : P.H.Key → α → M₂ × Sig₂)
    (B : P.H.Key × PK₁ × PK₂ → OracleProg P.Msg (Sig₁ × Sig₂) α) :
    eufcmaGame S₂ (redR P S₁ f B) =
      SPComp.bind (jointRun P S₁ S₂ B) fun x => SPComp.pure (winR P S₂ f x) := by
  unfold eufcmaGame redR jointRun
  simp only [OracleProg.runLog, OracleProg.step_bind, OracleProg.runWith_lift,
    OracleProg.runWith_bind, runWith_logging_handlerR, OracleProg.runWith_pure,
    SPComp.bind_assoc, SPComp.pure_bind, List.append_nil]
  simp only [SPComp.isPure_bind_comm_left S₁.keygen S₂.keygen _ h₁]
  rw [SPComp.isPure_bind_comm_left (SPComp.sample P.H.Key) S₂.keygen _
    (SPComp.sample_isPure _)]
  rfl

/-! ## The collision finder -/

/-- The collision candidate of a run under the pre-hash key `k`: the input of the forgery
    message and the input of the first logged message with the same context, the same digest
    and a different input; the input of the forgery message twice when there is none. -/
def collisionOf {β : Type} (k : P.H.Key) (out : (P.Msg × β) × List (P.Msg × β)) :
    P.H.Input × P.H.Input :=
  match out.2.find? (fun e => decide (e.1.1 = out.1.1.1 ∧
      P.H.hash k e.1.2 = P.H.hash k out.1.1.2 ∧ e.1.2 ≠ out.1.1.2)) with
  | some e => (out.1.1.2, e.1.2)
  | none => (out.1.1.2, out.1.1.2)

/-- The collision finder against the pre-hash: on the key `k`, it generates both component
    key pairs, runs the composite adversary `A` with the logged composite signing oracle and
    returns `collisionOf k` of the run. -/
noncomputable def crRed
    (A : EUFCMAAdversary P.Msg (P.H.Key × PK₁ × PK₂) (P.H.Key × SK₁ × SK₂) (Sig₁ × Sig₂)) :
    CR_Search_Adversary P.H := fun k =>
  SPComp.bind S₁.keygen fun kp₁ =>
    SPComp.bind S₂.keygen fun kp₂ =>
      SPComp.bind ((A.run (k, kp₁.1, kp₂.1)).runLog (compositeSign P S₁ S₂ (k, kp₁.2, kp₂.2)))
        fun out => SPComp.pure (collisionOf P k out)

/-- The collision condition on the joint run. -/
def crWin {β γ : Type} (x : P.H.Key × β × γ × ((P.Msg × (Sig₁ × Sig₂)) ×
    List (P.Msg × (Sig₁ × Sig₂)))) : Bool :=
  decide (P.H.hash x.1 (collisionOf P x.1 x.2.2.2).1 = P.H.hash x.1 (collisionOf P x.1 x.2.2.2).2 ∧
    (collisionOf P x.1 x.2.2.2).1 ≠ (collisionOf P x.1 x.2.2.2).2)

/-- The collision game against `crRed A` is the joint run followed by `crWin`. -/
theorem crGame_crRed
    (A : EUFCMAAdversary P.Msg (P.H.Key × PK₁ × PK₂) (P.H.Key × SK₁ × SK₂) (Sig₁ × Sig₂)) :
    CR_Search_Game P.H (crRed P S₁ S₂ A) =
      SPComp.bind (jointRun P S₁ S₂ A.run) fun x => SPComp.pure (crWin P x) := by
  unfold CR_Search_Game crRed jointRun
  simp only [SPComp.bind_assoc, SPComp.pure_bind]
  (simp only [CatCrypt.Core.SPComp.monad_bind_eq]; bind_vcgen)

/-! ## EUF-CMA (RFC 10073, §9.2.1) -/

/-- The forgery of a composite run as a forgery against `S₁`. -/
def forgeL (k : P.H.Key) (out : (P.Msg × (Sig₁ × Sig₂)) × List (P.Msg × (Sig₁ × Sig₂))) :
    M₁ × Sig₁ :=
  (P.e₁ (P.rep k out.1.1), out.1.2.1)

/-- The forgery of a composite run as a forgery against `S₂`. -/
def forgeR (k : P.H.Key) (out : (P.Msg × (Sig₁ × Sig₂)) × List (P.Msg × (Sig₁ × Sig₂))) :
    M₂ × Sig₂ :=
  (P.e₂ (P.rep k out.1.1), out.1.2.2)

/-- The EUF-CMA forger against `S₁` from a composite forger `A`. -/
noncomputable def compRedL
    (A : EUFCMAAdversary P.Msg (P.H.Key × PK₁ × PK₂) (P.H.Key × SK₁ × SK₂) (Sig₁ × Sig₂)) :
    EUFCMAAdversary M₁ PK₁ SK₁ Sig₁ :=
  redL P S₂ (fun k (a : P.Msg × (Sig₁ × Sig₂)) => (P.e₁ (P.rep k a.1), a.2.1)) A.run

/-- The EUF-CMA forger against `S₂` from a composite forger `A`. -/
noncomputable def compRedR
    (A : EUFCMAAdversary P.Msg (P.H.Key × PK₁ × PK₂) (P.H.Key × SK₁ × SK₂) (Sig₁ × Sig₂)) :
    EUFCMAAdversary M₂ PK₂ SK₂ Sig₂ :=
  redR P S₁ (fun k (a : P.Msg × (Sig₁ × Sig₂)) => (P.e₂ (P.rep k a.1), a.2.2)) A.run

/-- A composite forgery whose representative was signed by `S₁` before is a collision. -/
theorem crWin_of_win_left [DecidableEq M₁] {β γ : Type}
    (x : P.H.Key × β × γ × ((P.Msg × (Sig₁ × Sig₂)) × List (P.Msg × (Sig₁ × Sig₂))))
    (hfresh : (x.2.2.2.2.map Prod.fst).contains x.2.2.2.1.1 = false)
    (hin : ((x.2.2.2.2.map (logL P x.1)).map Prod.fst).contains
      (P.e₁ (P.rep x.1 x.2.2.2.1.1)) = true) :
    crWin P x = true := by
  grind only [usr List.contains_iff_exists_mem_beq, = List.contains_eq_mem,
    = List.contains_map, usr List.map_map, !Function.Embedding.injective, crWin.eq_def,
    collisionOf, = List.mem_map, = List.any_eq, → List.find?_some, logL.eq_def,
    CompositeParams.rep_eq_iff, = List.find?_eq_none]

/-- A composite forgery whose representative was signed by `S₂` before is a collision. -/
theorem crWin_of_win_right [DecidableEq M₂] {β γ : Type}
    (x : P.H.Key × β × γ × ((P.Msg × (Sig₁ × Sig₂)) × List (P.Msg × (Sig₁ × Sig₂))))
    (hfresh : (x.2.2.2.2.map Prod.fst).contains x.2.2.2.1.1 = false)
    (hin : ((x.2.2.2.2.map (logR P x.1)).map Prod.fst).contains
      (P.e₂ (P.rep x.1 x.2.2.2.1.1)) = true) :
    crWin P x = true := by
  grind only [usr List.contains_iff_exists_mem_beq, = List.contains_eq_mem,
    = List.contains_map, usr List.map_map, !Function.Embedding.injective, crWin.eq_def,
    collisionOf, = List.mem_map, = List.any_eq, → List.find?_some, logR.eq_def,
    CompositeParams.rep_eq_iff, = List.find?_eq_none]

/-- The win of a pure Boolean is bounded by the sum of the wins of two Booleans whenever
    the first implies the disjunction of the other two. -/
theorem prTrue_pure_le_add (a b c : Bool) (h : a = true → b = true ∨ c = true) (hp : Heap) :
    prTrue (SPComp.pure a) hp ≤ prTrue (SPComp.pure b) hp + prTrue (SPComp.pure c) hp := by
  simp only [ForkingLemma.prTrue_pure_bool]
  cases a <;> cases b <;> cases c <;> simp_all

/-- EUF-CMA of the composite through its first component (RFC 10073, §9.2.1): the advantage
    of a composite forger `A` is at most the EUF-CMA advantage of `compRedL A` against `S₁`
    plus the collision advantage of `crRed A` against the pre-hash. -/
theorem composite_euf_cma_left [DecidableEq M₁]
    (A : EUFCMAAdversary P.Msg (P.H.Key × PK₁ × PK₂) (P.H.Key × SK₁ × SK₂) (Sig₁ × Sig₂)) :
    eufcmaAdvantage (compositeSig P S₁ S₂) A ≤
      eufcmaAdvantage S₁ (compRedL P S₂ A) + CR_Search_Advantage P.H (crRed P S₁ S₂ A) := by
  have hgame : eufcmaGame (compositeSig P S₁ S₂) A =
      SPComp.bind (jointRun P S₁ S₂ A.run) fun x => SPComp.pure
        ((compositeSig P S₁ S₂).verify (x.1, x.2.1.1, x.2.2.1.1) x.2.2.2.1.1 x.2.2.2.1.2 &&
          !(x.2.2.2.2.map Prod.fst).contains x.2.2.2.1.1) := by
    unfold eufcmaGame compositeSig jointRun
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
    grind
  unfold eufcmaAdvantage CR_Search_Advantage compRedL
  rw [hgame, eufcmaGame_redL, crGame_crRed]
  refine ForkingLemma.prTrue_bind_le_add _ _ _ _ _ fun x hp => prTrue_pure_le_add _ _ _ ?_ hp
  intro hw
  simp only [compositeSig, Bool.and_eq_true, Bool.not_eq_true'] at hw
  by_cases hin : ((x.2.2.2.2.map (logL P x.1)).map Prod.fst).contains
      (P.e₁ (P.rep x.1 x.2.2.2.1.1)) = true
  · exact Or.inr (crWin_of_win_left P x hw.2 hin)
  · left
    simp only [winL, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨hw.1.1, by simpa using hin⟩

/-- EUF-CMA of the composite through its second component (RFC 10073, §9.2.1): the
    advantage of a composite forger `A` is at most the EUF-CMA advantage of `compRedR A`
    against `S₂` plus the collision advantage of `crRed A`, when the key generation of `S₁`
    does not read the heap. -/
theorem composite_euf_cma_right [DecidableEq M₂]
    (h₁ : SPComp.IsPure S₁.keygen)
    (A : EUFCMAAdversary P.Msg (P.H.Key × PK₁ × PK₂) (P.H.Key × SK₁ × SK₂) (Sig₁ × Sig₂)) :
    eufcmaAdvantage (compositeSig P S₁ S₂) A ≤
      eufcmaAdvantage S₂ (compRedR P S₁ A) + CR_Search_Advantage P.H (crRed P S₁ S₂ A) := by
  have hgame : eufcmaGame (compositeSig P S₁ S₂) A =
      SPComp.bind (jointRun P S₁ S₂ A.run) fun x => SPComp.pure
        ((compositeSig P S₁ S₂).verify (x.1, x.2.1.1, x.2.2.1.1) x.2.2.2.1.1 x.2.2.2.1.2 &&
          !(x.2.2.2.2.map Prod.fst).contains x.2.2.2.1.1) := by
    unfold eufcmaGame compositeSig jointRun
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
    grind
  unfold eufcmaAdvantage CR_Search_Advantage compRedR
  rw [hgame, eufcmaGame_redR P S₁ S₂ h₁, crGame_crRed]
  refine ForkingLemma.prTrue_bind_le_add _ _ _ _ _ fun x hp => prTrue_pure_le_add _ _ _ ?_ hp
  intro hw
  simp only [compositeSig, Bool.and_eq_true, Bool.not_eq_true'] at hw
  by_cases hin : ((x.2.2.2.2.map (logR P x.1)).map Prod.fst).contains
      (P.e₂ (P.rep x.1 x.2.2.2.1.1)) = true
  · exact Or.inr (crWin_of_win_right P x hw.2 hin)
  · left
    simp only [winR, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨hw.1.2, by simpa using hin⟩

/-! ## Weak non-separability (RFC 10073, §9.2.3) -/

/-- The component message `m` carries the composite artefact: it is the encoding under `e`
    of a byte string that starts with `Prefix ‖ label`. -/
def CarriesLabel {M : Type} (e : List UInt8 ↪ M) (label : List UInt8) (m : M) : Prop :=
  ∃ bs, e bs = m ∧ compositePrefix ++ label <+: bs

/-- Every encoded representative carries the label. -/
theorem carriesLabel_rep {M : Type} (e : List UInt8 ↪ M) (k : P.H.Key) (q : P.Msg) :
    CarriesLabel e P.label (e (P.rep k q)) :=
  ⟨_, rfl, msgRep_prefix _ _ _⟩

open Classical in
/-- The weak non-separability game for the first component: the adversary `A` receives the
    composite public key and the composite signing oracle and outputs a message and a
    signature of `S₁`; it wins when the signature verifies under the `S₁` public key and the
    message does not carry the composite label. -/
noncomputable def wnsGameL
    (A : P.H.Key × PK₁ × PK₂ → OracleProg P.Msg (Sig₁ × Sig₂) (M₁ × Sig₁)) : SPComp Bool :=
  SPComp.bind (compositeSig P S₁ S₂).keygen fun ks =>
    SPComp.bind ((A ks.1).runLog ((compositeSig P S₁ S₂).sign ks.2)) fun out =>
      SPComp.pure (S₁.verify ks.1.2.1 out.1.1 out.1.2 &&
        !decide (CarriesLabel P.e₁ P.label out.1.1))

open Classical in
/-- The weak non-separability game for the second component, symmetric to `wnsGameL`. -/
noncomputable def wnsGameR
    (A : P.H.Key × PK₁ × PK₂ → OracleProg P.Msg (Sig₁ × Sig₂) (M₂ × Sig₂)) : SPComp Bool :=
  SPComp.bind (compositeSig P S₁ S₂).keygen fun ks =>
    SPComp.bind ((A ks.1).runLog ((compositeSig P S₁ S₂).sign ks.2)) fun out =>
      SPComp.pure (S₂.verify ks.1.2.2 out.1.1 out.1.2 &&
        !decide (CarriesLabel P.e₂ P.label out.1.1))

/-- Weak non-separability advantage for the first component. -/
noncomputable def wnsAdvantageL
    (A : P.H.Key × PK₁ × PK₂ → OracleProg P.Msg (Sig₁ × Sig₂) (M₁ × Sig₁)) : ℝ≥0∞ :=
  prTrue (wnsGameL P S₁ S₂ A) Heap.empty

/-- Weak non-separability advantage for the second component. -/
noncomputable def wnsAdvantageR
    (A : P.H.Key × PK₁ × PK₂ → OracleProg P.Msg (Sig₁ × Sig₂) (M₂ × Sig₂)) : ℝ≥0∞ :=
  prTrue (wnsGameR P S₁ S₂ A) Heap.empty

/-- The EUF-CMA forger against `S₁` from a weak non-separability adversary: it outputs the
    component forgery of `A`. -/
noncomputable def wnsRedL
    (A : P.H.Key × PK₁ × PK₂ → OracleProg P.Msg (Sig₁ × Sig₂) (M₁ × Sig₁)) :
    EUFCMAAdversary M₁ PK₁ SK₁ Sig₁ :=
  redL P S₂ (fun _ a => a) A

/-- The EUF-CMA forger against `S₂` from a weak non-separability adversary. -/
noncomputable def wnsRedR
    (A : P.H.Key × PK₁ × PK₂ → OracleProg P.Msg (Sig₁ × Sig₂) (M₂ × Sig₂)) :
    EUFCMAAdversary M₂ PK₂ SK₂ Sig₂ :=
  redR P S₁ (fun _ a => a) A

/-- Weak non-separability for the first component (RFC 10073, §9.2.3): a component
    signature without the composite label, obtained with the composite signing oracle, is an
    EUF-CMA forgery against `S₁`. -/
theorem composite_wns_left [DecidableEq M₁]
    (A : P.H.Key × PK₁ × PK₂ → OracleProg P.Msg (Sig₁ × Sig₂) (M₁ × Sig₁)) :
    wnsAdvantageL P S₁ S₂ A ≤ eufcmaAdvantage S₁ (wnsRedL P S₂ A) := by
  classical
  unfold wnsAdvantageL eufcmaAdvantage wnsRedL
  rw [eufcmaGame_redL]
  have hgame : wnsGameL P S₁ S₂ A = SPComp.bind (jointRun P S₁ S₂ A) fun x =>
      SPComp.pure (S₁.verify x.2.1.1 x.2.2.2.1.1 x.2.2.2.1.2 &&
        !decide (CarriesLabel P.e₁ P.label x.2.2.2.1.1)) := by
    unfold wnsGameL compositeSig jointRun
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
  rw [hgame]
  refine ForkingLemma.prTrue_bind_mono _ _ _ _ fun x hp => ?_
  have himp : (S₁.verify x.2.1.1 x.2.2.2.1.1 x.2.2.2.1.2 &&
      !decide (CarriesLabel P.e₁ P.label x.2.2.2.1.1)) = true →
      winL P S₁ (fun _ a => a) x = true := by
    simp only [winL, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    rintro ⟨hv, hc⟩
    refine ⟨hv, ?_⟩
    rw [Bool.eq_false_iff]
    intro hm
    simp only [List.contains_eq_mem, List.map_map, decide_eq_true_eq, List.mem_map,
      Function.comp_apply, logL] at hm
    obtain ⟨e, -, he⟩ := hm
    exact hc (he ▸ carriesLabel_rep P P.e₁ x.1 e.1)
  simp only [ForkingLemma.prTrue_pure_bool]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (himp h1) h2
  · exact bot_le
  · exact le_rfl

/-- Weak non-separability for the second component (RFC 10073, §9.2.3), when the key
    generation of `S₁` does not read the heap. -/
theorem composite_wns_right [DecidableEq M₂] (h₁ : SPComp.IsPure S₁.keygen)
    (A : P.H.Key × PK₁ × PK₂ → OracleProg P.Msg (Sig₁ × Sig₂) (M₂ × Sig₂)) :
    wnsAdvantageR P S₁ S₂ A ≤ eufcmaAdvantage S₂ (wnsRedR P S₁ A) := by
  classical
  unfold wnsAdvantageR eufcmaAdvantage wnsRedR
  rw [eufcmaGame_redR P S₁ S₂ h₁]
  have hgame : wnsGameR P S₁ S₂ A = SPComp.bind (jointRun P S₁ S₂ A) fun x =>
      SPComp.pure (S₂.verify x.2.2.1.1 x.2.2.2.1.1 x.2.2.2.1.2 &&
        !decide (CarriesLabel P.e₂ P.label x.2.2.2.1.1)) := by
    unfold wnsGameR compositeSig jointRun
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
  rw [hgame]
  refine ForkingLemma.prTrue_bind_mono _ _ _ _ fun x hp => ?_
  have himp : (S₂.verify x.2.2.1.1 x.2.2.2.1.1 x.2.2.2.1.2 &&
      !decide (CarriesLabel P.e₂ P.label x.2.2.2.1.1)) = true →
      winR P S₂ (fun _ a => a) x = true := by
    simp only [winR, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    rintro ⟨hv, hc⟩
    refine ⟨hv, ?_⟩
    rw [Bool.eq_false_iff]
    intro hm
    simp only [List.contains_eq_mem, List.map_map, decide_eq_true_eq, List.mem_map,
      Function.comp_apply, logR] at hm
    obtain ⟨e, -, he⟩ := hm
    exact hc (he ▸ carriesLabel_rep P P.e₂ x.1 e.1)
  simp only [ForkingLemma.prTrue_pure_bool]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (himp h1) h2
  · exact bot_le
  · exact le_rfl

end CatCrypt.Crypto.CompositeSig

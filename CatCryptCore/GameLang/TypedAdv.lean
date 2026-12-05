/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoEquiv

/-!
# Equivalences of side packages against typed adversaries

CryptoVerif's calculus is typed: an oracle receives only values of the types of its arguments,
and an equivalence `L ≈ R` is claimed against well-typed contexts. The values of the game
language are dynamically typed (`Val S`), so an adversary against the replications of an
equivalence (`CvEquiv.adv_le`) may send values of other types; at a signature of typed
primitives (`PrimSig.toCvSig`) a function symbol is the default element of its result type on
such values, and two sides that agree on typed queries, a function applied to the argument on one
side and a lookup of the argument on the other, differ there.

This module reads an equivalence against the adversaries of CryptoVerif: an adversary is typed
(`OracleAdv.Typed`) when, on every path whose answers have the result types of their operations,
every query has values of the argument types of its operation (`OracleAdv.SafeQ`, safety of the
queries along the paths whose answers satisfy a predicate). A `CvEquiv` whose bound is
`typedBound b`, the bound `b` at typed adversaries and `⊤` at the others, is an equivalence
against typed adversaries: its `adv_le` asks the bound `b` only of typed adversaries
(`adv_le_typedBound`). The `crypto` step with such an equivalence at a context whose reduction is
a typed adversary has the bound `b` (`crypto_sound_typed`); the reduction of a well-typed context
is typed (`GameLang/TypedAdvSound.lean`).

## Main results

* `OracleAdv.SafeQ`, `OracleAdv.SafeQ.mono`, `OracleAdv.SafeQ.bind`, `OracleAdv.SafeQ.of_forall`,
  `OracleAdv.SafeQ.imp` — safety of the queries along answered paths, its closure under
  weakening and sequencing, and its instances.
* `OracleAdv.run_map_fst_eq_of_safeQ` — two stateless oracles that agree on the safe queries and
  answer them by answers the paths admit give a safe adversary the same outputs;
  `OracleAdv.run_map_state_budget_of_safeQ` — a state map that commutes with the calls at safe
  queries commutes with the runs of a safe adversary within a budget.
* `OracleAdv.Typed` — typed adversaries against the replications of an equivalence.
* `typedBound`, `typedBound_mono`, `adv_le_typedBound` — the bound of an equivalence against
  typed adversaries.
* `crypto_sound_typed` — the `crypto` step with an equivalence against typed adversaries.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.OracleAdv

variable {D R α β : Type}

/-! ## Safety of queries along answered paths -/

/-- **Safety of the queries of `A` along the paths whose answers satisfy `Pa`.** Every query of a
path whose earlier answers satisfy `Pa` at their queries satisfies `Pq`, and every output of such
a path satisfies `post`; a draw continues at the values of its support. -/
def SafeQ (Pq : D → Prop) (Pa : D → R → Prop) (post : α → Prop) : OracleAdv D R α → Prop
  | ret a => post a
  | rand p k => ∀ b ∈ p.support, SafeQ Pq Pa post (k b)
  | query d k => Pq d ∧ ∀ r, Pa d r → SafeQ Pq Pa post (k r)

variable {Pq : D → Prop} {Pa : D → R → Prop}

/-- Safety of the queries is monotone in the postcondition. -/
theorem SafeQ.mono {post post' : α → Prop} (hpost : ∀ a, post a → post' a) :
    ∀ {A : OracleAdv D R α}, A.SafeQ Pq Pa post → A.SafeQ Pq Pa post'
  | ret a, h => hpost a h
  | rand _ _, h => fun b hb => SafeQ.mono hpost (h b hb)
  | query _ _, h => ⟨h.1, fun r hr => SafeQ.mono hpost (h.2 r hr)⟩

/-- **Safety of a sequence.** `A.bind f` is safe with the postcondition `post` when `A` is safe
with a postcondition `mid` from which each continuation is safe with `post`. -/
theorem SafeQ.bind {mid : α → Prop} {post : β → Prop} {f : α → OracleAdv D R β}
    (hf : ∀ a, mid a → (f a).SafeQ Pq Pa post) :
    ∀ {A : OracleAdv D R α}, A.SafeQ Pq Pa mid → (A.bind f).SafeQ Pq Pa post
  | ret a, h => hf a h
  | rand _ _, h => fun b hb => SafeQ.bind hf (h b hb)
  | query _ _, h => ⟨h.1, fun r hr => SafeQ.bind hf (h.2 r hr)⟩

/-- An adversary whose queries all satisfy `Pq` and whose outputs all satisfy `post` is safe. -/
theorem SafeQ.of_forall {post : α → Prop} (hq : ∀ d, Pq d) (hpost : ∀ a, post a) :
    ∀ A : OracleAdv D R α, A.SafeQ Pq Pa post
  | ret a => hpost a
  | rand _ k => fun b _ => SafeQ.of_forall hq hpost (k b)
  | query d k => ⟨hq d, fun r _ => SafeQ.of_forall hq hpost (k r)⟩

/-- Safety of the queries for a weaker query predicate and a stronger answer predicate. -/
theorem SafeQ.imp {Pq' : D → Prop} {Pa' : D → R → Prop} {post : α → Prop}
    (hq : ∀ d, Pq d → Pq' d) (ha : ∀ d r, Pa' d r → Pa d r) :
    ∀ {A : OracleAdv D R α}, A.SafeQ Pq Pa post → A.SafeQ Pq' Pa' post
  | ret _, h => h
  | rand _ _, h => fun b hb => SafeQ.imp hq ha (h b hb)
  | query d _, h => ⟨hq d h.1, fun r hr => SafeQ.imp hq ha (h.2 r (ha d r hr))⟩

/-- **Runs of a safe adversary against two stateless oracles that agree on its queries.** When
the oracles answer each safe query alike, by an answer the paths admit, a safe adversary has the
same outputs against both. -/
theorem run_map_fst_eq_of_safeQ {σ₁ σ₂ : Type} {post : α → Prop} (O₁ : σ₁ → D → PMF (R × σ₁))
    (O₂ : σ₂ → D → PMF (R × σ₂)) (a₁ a₂ : D → R) (h₁ : ∀ s d, O₁ s d = PMF.pure (a₁ d, s))
    (h₂ : ∀ s d, O₂ s d = PMF.pure (a₂ d, s)) (ha : ∀ d, Pq d → a₁ d = a₂ d ∧ Pa d (a₁ d)) :
    ∀ (B : OracleAdv D R α), B.SafeQ Pq Pa post → ∀ (s₁ : σ₁) (s₂ : σ₂),
      (OracleAdv.run O₁ B s₁).map Prod.fst = (OracleAdv.run O₂ B s₂).map Prod.fst
  | ret b, _, s₁, s₂ => by simp [PMF.pure_map]
  | rand p k, hB, s₁, s₂ => by
    simp only [OracleAdv.run_rand, PMF.map_bind]
    refine PMF.ext fun x => ?_
    simp only [PMF.bind_apply]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ p.support
    · rw [run_map_fst_eq_of_safeQ O₁ O₂ a₁ a₂ h₁ h₂ ha (k b) (hB b hb) s₁ s₂]
    · rw [(PMF.apply_eq_zero_iff p b).2 hb, zero_mul, zero_mul]
  | query d k, hB, s₁, s₂ => by
    obtain ⟨he, hp⟩ := ha d hB.1
    simp only [OracleAdv.run_query, h₁, h₂, PMF.pure_bind, he]
    exact run_map_fst_eq_of_safeQ O₁ O₂ a₁ a₂ h₁ h₂ ha (k (a₂ d)) (hB.2 _ (he ▸ hp)) s₁ s₂

/-- **State maps within a budget, for a safe adversary.** A state map `f` that commutes with one
call of the oracle at a safe query from the states of the invariant `Inv r` at a budget `r` with
room for the slot of the call, whose calls at a safe query answer by answers the paths admit and
move the invariant to the budget less that call, commutes with every run of a safe adversary
within the budget. -/
theorem run_map_state_budget_of_safeQ {σ σ' Sl : Type} [DecidableEq Sl] {post : α → Prop}
    (slot : D → Sl) (O : σ → D → PMF (R × σ)) (O' : σ' → D → PMF (R × σ')) (f : σ → σ')
    (Inv : (Sl → ℕ) → σ → Prop)
    (hstep : ∀ r s d, Inv r s → 0 < r (slot d) → Pq d →
      (O s d).map (Prod.map id f) = O' (f s) d)
    (hpres : ∀ r s d, Inv r s → 0 < r (slot d) → Pq d → ∀ z ∈ (O s d).support,
      Pa d z.1 ∧ Inv (Function.update r (slot d) (r (slot d) - 1)) z.2)
    (B : OracleAdv D R α) : ∀ (r : Sl → ℕ) (s : σ), B.IsSlotBound slot r →
      B.SafeQ Pq Pa post → Inv r s → (run O B s).map (Prod.map id f) = run O' B (f s) := by
  induction B with
  | ret a => intro r s _ _ _; simp [PMF.pure_map]
  | rand p k ih =>
    intro r s hB hB' hs
    simp only [run_rand, PMF.map_bind]
    exact PMF.bind_congr_support _ _ _ fun b hb => ih b r s (fun t => hB t b) (hB' b hb) hs
  | query d k ih =>
    intro r s hB hB' hs
    have hpos : 0 < r (slot d) := by
      have h1 := (hB (slot d)).1
      simp only [↓reduceIte] at h1
      omega
    have hk : ∀ a, (k a).IsSlotBound slot (Function.update r (slot d) (r (slot d) - 1)) := by
      intro a t
      have h2 := (hB t).2 a
      by_cases ht : slot d = t
      · subst ht
        simpa using h2
      · simpa [ht, Function.update_of_ne (Ne.symm ht)] using h2
    rw [run_query, PMF.map_bind,
      PMF.bind_congr_support _ _ _ (fun z hz => ih z.1 _ z.2 (hk z.1)
        (hB'.2 z.1 (hpres r s d hs hpos hB'.1 z hz).1) (hpres r s d hs hpos hB'.1 z hz).2),
      run_query, ← hstep r s d hs hpos hB'.1, PMF.bind_map]
    rfl

end CatCrypt.Crypto.OracleAdv

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {S : CvSig} {Op : Type}

/-! ## Typed adversaries -/

/-- **A typed adversary** against the replications of an equivalence with the argument types
`argTy` and the result types `resTy`: on every path whose answers have the result types of their
operations, every query has values of the argument types of its operation. -/
def OracleAdv.Typed {α : Type} (argTy resTy : Op → List S.Ty)
    (B : OracleAdv (Op × List (Val S)) (List (Val S)) α) : Prop :=
  B.SafeQ (fun d => d.2.map Sigma.fst = argTy d.1) (fun d r => r.map Sigma.fst = resTy d.1)
    fun _ => True

open Classical in
/-- **The bound of an equivalence against typed adversaries**: the bound `b` at a typed
adversary, `⊤` at the others. A `CvEquiv` with this bound asks the bound `b` of its replications
only against typed adversaries. -/
noncomputable def typedBound (argTy resTy : Op → List S.Ty)
    (b : (Op → ℕ) → OracleAdv (Op × List (Val S)) (List (Val S)) Bool → ℝ≥0∞) :
    (Op → ℕ) → OracleAdv (Op × List (Val S)) (List (Val S)) Bool → ℝ≥0∞ :=
  fun q B => if OracleAdv.Typed argTy resTy B then b q B else ⊤

/-- The bound against typed adversaries at a typed adversary. -/
theorem typedBound_of_typed {argTy resTy : Op → List S.Ty}
    {b : (Op → ℕ) → OracleAdv (Op × List (Val S)) (List (Val S)) Bool → ℝ≥0∞} (q : Op → ℕ)
    {B : OracleAdv (Op × List (Val S)) (List (Val S)) Bool} (hB : OracleAdv.Typed argTy resTy B) :
    typedBound argTy resTy b q B = b q B := by
  simp [typedBound, hB]

/-- The bound against typed adversaries is monotone in the grade when `b` is. -/
theorem typedBound_mono (argTy resTy : Op → List S.Ty)
    {b : (Op → ℕ) → OracleAdv (Op × List (Val S)) (List (Val S)) Bool → ℝ≥0∞}
    (hb : ∀ B, Monotone fun q => b q B) (B : OracleAdv (Op × List (Val S)) (List (Val S)) Bool) :
    Monotone fun q => typedBound argTy resTy b q B := by
  intro q q' hq
  by_cases hB : OracleAdv.Typed argTy resTy B
  · simp only [typedBound, hB, ↓reduceIte]
    exact hb B hq
  · simp [typedBound, hB]

/-- **The bound against typed adversaries is the bound `b` asked of typed adversaries.** -/
theorem adv_le_typedBound {argTy resTy : Op → List S.Ty}
    {b : (Op → ℕ) → OracleAdv (Op × List (Val S)) (List (Val S)) Bool → ℝ≥0∞} {x : ℝ≥0∞}
    (q : Op → ℕ) (B : OracleAdv (Op × List (Val S)) (List (Val S)) Bool)
    (h : OracleAdv.Typed argTy resTy B → x ≤ b q B) : x ≤ typedBound argTy resTy b q B := by
  by_cases hB : OracleAdv.Typed argTy resTy B
  · rw [typedBound_of_typed q hB]
    exact h hB
  · simp [typedBound, hB]

/-! ## The `crypto` step against typed adversaries -/

variable {I : CvIface}

/-- **Soundness of the `crypto` step with an equivalence against typed adversaries.** When the
bound of `E` is `typedBound b` and the reduction of every environment against the context `C` is
a typed adversary, the game `G` realizes `crypto E C G` with the bound `b` at the call bound of
the context and the reduction. -/
theorem crypto_sound_typed (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc] {E : CvEquiv S}
    {b : (E.Op → ℕ) → OracleAdv (E.Op × List (Val S)) (List (Val S)) Bool → ℝ≥0∞}
    (hb : E.bound = typedBound E.argTy E.resTy b) {C : CryptoCtx S E I} {G G' : Game S I}
    (h : crypto E C G = some G')
    (hC : ∀ (ζ : Type) (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ),
      OracleAdv.Typed E.argTy E.resTy ((C.den ρ enc).prot.reduction Z)) :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys
      fun _ Z => b (C.callBound ρ enc) ((C.den ρ enc).prot.reduction Z) := by
  refine Realizes.mono (crypto_sound ρ enc h) fun ζ Z => ?_
  simp only [cryptoBound, hb]
  exact (typedBound_of_typed (b := b) _ (hC ζ Z)).le

end CatCrypt.GameLang

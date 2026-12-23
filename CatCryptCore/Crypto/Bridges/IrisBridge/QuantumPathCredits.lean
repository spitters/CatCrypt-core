/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Bridges.IrisBridge.QuantumPathWPIProp
public import CatCryptCore.Crypto.Bridges.IrisBridge.ErrorCredit
public import CatCryptCore.Quantum.QHLTotal

@[expose] public section

set_option autoImplicit false

/-!
# A credit-carrying weakest precondition for QPL in `IProp GF`

The weakest precondition `qwpE p Q` combines the path-wise reading of
`QuantumPathWPIProp` with the error credits `↯ ε` of `ErrorCredit`. A global resource
owns `ecFrag r` credits, the fragment at the ghost name of the credit camera. The
weakest precondition is defined by recursion on the program, against every frame `f`
such that `x • f` is valid and has a full positive semidefinite unit-trace state `M`:
a gate steps to the unitary image of `M` without gaining credits; a measurement of
qubit `i` chooses credits `e b` for its two outcomes with
`tr(M_true) · e true + tr(M_false) · e false ≤ ecFrag x` and continues on each outcome
of nonzero trace from the normalised branch state with at most `e b` credits; every
node holds once the resource owns one credit.

Adequacy follows by induction on the program: the trace mass sent to outcomes
satisfying `Φ` is at least `1 − ecFrag x`. With `ε` credits and ownership of the full
register as precondition this is Ying's total-correctness triple
`{(1 − ε) · I} denote p {1_Φ}`.

## Main definitions

* `QReg.ecFrag r` — the credits owned by a global resource.
* `QReg.creditStep`, `QReg.measClause` — a step to a full state with a credit bound, and
  the measurement clause with credits split by branch trace.
* `QReg.qwpEH`, `QReg.qwpE p Q` — the credit-carrying weakest precondition on raw
  resources and in `IProp GF`.
* `QReg.succMass Φ C M` — the trace mass of `C` from `M` on outcomes satisfying `Φ`.
* `QReg.oneSubEff d ε`, `QReg.indEff d Φ` — the effects `(1 − ε) · I` and `1_Φ`.

## Main results

* `QReg.qwpE_pure`, `QReg.qwpE_bind`, `QReg.qwpE_mono`, `QReg.qwpE_frame` — the monad
  and frame rules.
* `QReg.ec_one_qwpE` — one credit proves the weakest precondition of every program.
* `QReg.qwpE_gate_intro`, `QReg.qwpE_meas_intro` — the gate rule and the measurement
  rule with credits split by branch trace.
* `QReg.qwpEH_adequacy` — the mass on `Φ` is at least one minus the credits owned.
* `QReg.qTotal_of_qwpE` — `↯ ε ∗ qownSt univ ⊤ ⊢ qwpE p ⌜Φ⌝` gives
  `qTotal ((1 − ε) · I) (denote p) 1_Φ`.
-/

namespace CatCrypt.Crypto.IrisBridge.QReg

open Iris Iris.BI Iris.CMRA Auth
open CatCrypt.Quantum CatCrypt.Quantum.QPL
open scoped ComplexOrder NNReal Matrix

variable {n : ℕ} {α β : Type} {GF : BundledGFunctors} [G : QStGS n GF] [EC : ErrGS GF]

/-! ## The credit component of a global resource -/

/-- The error credits owned by a global resource: the fragment at the ghost name of the
credit supply, and `0` when that name is unallocated. -/
def ecFrag (r : IResUR GF) : ErrCredit :=
  match (r EC.err_elem.τ).car EC.err_name with
  | none => 0
  | some v => View.frag (EC.err_elem.unbundle (IProp.foldi v))

/-- The credits of a resource whose entry at the credit ghost name is `v` are the fragment
of `v`. -/
theorem ecFrag_of_some {r : IResUR GF} {v : GF.api EC.err_elem.τ (IPre GF)}
    (h : (r EC.err_elem.τ).car EC.err_name = some v) :
    ecFrag (EC := EC) r = View.frag (EC.err_elem.unbundle (IProp.foldi v)) := by
  unfold ecFrag
  rw [h]

/-- The credits owned by a composite resource are the sum of those owned by the parts. -/
theorem ecFrag_op (r s : IResUR GF) :
    ecFrag (EC := EC) (r • s) = ecFrag (EC := EC) r + ecFrag (EC := EC) s := by
  have h : ((r • s) EC.err_elem.τ).car EC.err_name =
      (r EC.err_elem.τ).car EC.err_name • (s EC.err_elem.τ).car EC.err_name :=
    iResUR_op_eval r s
  unfold ecFrag
  rw [h]
  generalize (r EC.err_elem.τ).car EC.err_name = u
  generalize (s EC.err_elem.τ).car EC.err_name = v
  cases u <;> cases v
  · exact (zero_add 0).symm
  · exact (zero_add _).symm
  · exact (add_zero _).symm
  · rename_i u v
    show View.frag (EC.err_elem.unbundle (IProp.foldi (CMRA.op u v))) = _
    rw [IProp.foldi_op, unbundle_op]
    rfl

/-- The credits owned are invariant under the step-indexed equivalence of resources. -/
theorem ecFrag_dist {k : ℕ} {r s : IResUR GF} (h : r ≡{k}≡ s) :
    ecFrag (EC := EC) r = ecFrag (EC := EC) s := by
  have h1 : (r EC.err_elem.τ).car EC.err_name ≡{k}≡ (s EC.err_elem.τ).car EC.err_name :=
    h _ _
  unfold ecFrag
  generalize (r EC.err_elem.τ).car EC.err_name = u at h1 ⊢
  generalize (s EC.err_elem.τ).car EC.err_name = v at h1 ⊢
  match u, v, h1 with
  | none, none, _ => rfl
  | some _, some _, h1 => exact (ElemG.unbundle_foldi_ne.ne h1).2

/-- The credits owned are monotone along step-indexed resource inclusion. -/
theorem ecFrag_incN {k : ℕ} {r s : IResUR GF} (h : r ≼{k} s) :
    ecFrag (EC := EC) r ≤ ecFrag (EC := EC) s := by
  obtain ⟨m, hm⟩ := h
  rw [ecFrag_dist hm, ecFrag_op]
  exact le_self_add

/-- The singleton resource at the credit ghost name with fragment `ε` owns exactly `ε` credits. -/
theorem ecFrag_iSingleton (ε : ErrCredit) :
    ecFrag (EC := EC)
      (iSingleton (AuthURF (constOF ErrCredit)) EC.err_name (◯ ε : Auth ErrCredit)) = ε := by
  have h : ((iSingleton (AuthURF (constOF ErrCredit)) EC.err_name (◯ ε : Auth ErrCredit))
      EC.err_elem.τ).car EC.err_name =
      some (IProp.unfoldi (EC.err_elem.bundle (◯ ε : Auth ErrCredit))) := by
    simp [iSingleton, GenMap.singleton_map_in]
  rw [ecFrag_of_some h, IProp.foldi_unfoldi, ElemG.unbundle_bundle]

/-! ## The weakest precondition -/

/-- A step of the credit-carrying weakest precondition: some resource `x'` makes
`x' • f` `j`-valid with the full state `σ` as its component, owns at most `e` credits,
and satisfies `W j`. -/
def creditStep (W : ℕ → IResUR GF → Prop) (j : ℕ) (f : IResUR GF) (σ : FMat n)
    (e : ErrCredit) : Prop :=
  ∃ x' : IResUR GF, ✓{j} (x' • f) ∧ IsFull (qproj (G := G) (x' • f)) σ ∧
    ecFrag (EC := EC) x' ≤ e ∧ W j x'

/-- The measurement clause of the credit-carrying weakest precondition: credits `e b`
for the two outcomes of measuring qubit `i` in `M`, whose average under the outcome
traces is at most `c`, and on each outcome of nonzero trace a step to the normalised
branch state with at most `e b` credits. -/
def measClause (Wt Wf : ℕ → IResUR GF → Prop) (i : Fin n) (j : ℕ) (f : IResUR GF)
    (M : FMat n) (c : ErrCredit) : Prop :=
  ∃ e : Bool → ErrCredit,
    ((QPL.measQubit i).branch true M).trace.re * (e true : ℝ) +
        ((QPL.measQubit i).branch false M).trace.re * (e false : ℝ) ≤ (c : ℝ) ∧
    (((QPL.measQubit i).branch true M).trace ≠ 0 →
      creditStep (G := G) (EC := EC) Wt j f
        (((QPL.measQubit i).branch true M).trace⁻¹ • (QPL.measQubit i).branch true M)
        (e true)) ∧
    (((QPL.measQubit i).branch false M).trace ≠ 0 →
      creditStep (G := G) (EC := EC) Wf j f
        (((QPL.measQubit i).branch false M).trace⁻¹ • (QPL.measQubit i).branch false M)
        (e false))

/-- The credit-carrying weakest precondition on raw resources, by recursion on the
program. Every node holds when the resource owns at least one credit. Otherwise, at
every smaller step index and every frame making the state full: a return satisfies the
postcondition; a gate moves to the unitary image without gaining credits; a measurement
chooses credits `e b` for the two outcomes whose average under the outcome traces is at
most the credits owned, and continues on each outcome of nonzero trace from the
normalised branch state with at most `e b` credits; `fail` holds only by the credits. -/
def qwpEH (Q : α → IProp GF) : QPL n α → ℕ → IResUR GF → Prop
  | .ret a, k, x => 1 ≤ ecFrag (EC := EC) x ∨ ∃ hx : ✓{k} x, (Q a).holds k ⟨x, hx⟩
  | .gate g c, k, x => 1 ≤ ecFrag (EC := EC) x ∨
      ∀ j, j ≤ k → ∀ (f : IResUR GF) (M : FMat n), ✓{j} (x • f) →
        IsFull (qproj (G := G) (x • f)) M →
        creditStep (G := G) (EC := EC) (fun j x' => qwpEH Q c j x') j f
          ((GateUnitarity.denoteGateU g).branch () M) (ecFrag (EC := EC) x)
  | .meas i kt kf, k, x => 1 ≤ ecFrag (EC := EC) x ∨
      ∀ j, j ≤ k → ∀ (f : IResUR GF) (M : FMat n), ✓{j} (x • f) →
        IsFull (qproj (G := G) (x • f)) M →
        measClause (G := G) (EC := EC) (fun j x' => qwpEH Q kt j x')
          (fun j x' => qwpEH Q kf j x') i j f M (ecFrag (EC := EC) x)
  | .fail, _, x => 1 ≤ ecFrag (EC := EC) x

/-- A resource owning at least one credit satisfies the raw weakest precondition of every
program. -/
theorem qwpEH_of_one_le (Q : α → IProp GF) (p : QPL n α) (k : ℕ) {x : IResUR GF}
    (h : 1 ≤ ecFrag (EC := EC) x) : qwpEH (G := G) Q p k x := by
  cases p with
  | custom e => exact e.elim
  | ret a => exact Or.inl h
  | gate g c => exact Or.inl h
  | meas i kt kf => exact Or.inl h
  | fail => exact h

/-! ## Monotonicity and framing of steps -/

/-- The two outcome traces of a qubit measurement add up to the input trace. -/
theorem measQubit_trace_add (i : Fin n) (M : FMat n) :
    ((QPL.measQubit i).branch true M).trace + ((QPL.measQubit i).branch false M).trace =
      M.trace := by
  have h := (QPL.measQubitPM i).completeness
  rw [Fintype.sum_bool] at h
  show ((QPL.measQubitPM i).op true * M * ((QPL.measQubitPM i).op true)ᴴ).trace +
      ((QPL.measQubitPM i).op false * M * ((QPL.measQubitPM i).op false)ᴴ).trace = _
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle (A := (QPL.measQubitPM i).op false),
    ← Matrix.trace_add, ← Matrix.add_mul, h, Matrix.one_mul]

/-- The trace of a measurement branch of a positive semidefinite matrix has nonnegative real
part. -/
theorem measQubit_trace_re_nonneg (i : Fin n) (b : Bool) {M : FMat n} (hM : M.PosSemidef) :
    0 ≤ ((QPL.measQubit i).branch b M).trace.re :=
  (Complex.nonneg_iff.1 ((QPL.measQubit i).branch_psd b M hM).trace_nonneg).1

/-- A step taken against the frame `m • f` is a step against `f` from `x' • m`, with the
credits of `m` added to the bound. -/
theorem creditStep_frame {W W' : ℕ → IResUR GF → Prop} {j : ℕ} {f m : IResUR GF}
    {σ : FMat n} {e : ErrCredit}
    (h : creditStep (G := G) (EC := EC) W j (m • f) σ e)
    (hW : ∀ x', ✓{j} (x' • m) → W j x' → W' j (x' • m)) :
    creditStep (G := G) (EC := EC) W' j f σ (e + ecFrag (EC := EC) m) := by
  obtain ⟨x', hx, hF, he, hx'⟩ := h
  rw [CMRA.assoc] at hx hF
  refine ⟨x' • m, hx, hF, ?_, hW x' (CMRA.validN_op_left hx) hx'⟩
  rw [ecFrag_op]
  gcongr

/-- The measurement clause against the frame `m • f` gives the clause against `f` from
`x' • m`, with the credits of `m` added to the bound. -/
theorem measClause_frame {Wt Wf Wt' Wf' : ℕ → IResUR GF → Prop} {i : Fin n} {M : FMat n}
    {j : ℕ} {f m : IResUR GF} {c : ErrCredit} (hM : M.PosSemidef) (htr : M.trace = 1)
    (h : measClause (G := G) (EC := EC) Wt Wf i j (m • f) M c)
    (ht : ∀ x', ✓{j} (x' • m) → Wt j x' → Wt' j (x' • m))
    (hf : ∀ x', ✓{j} (x' • m) → Wf j x' → Wf' j (x' • m)) :
    measClause (G := G) (EC := EC) Wt' Wf' i j f M (c + ecFrag (EC := EC) m) := by
  obtain ⟨e, hsum, h1, h2⟩ := h
  refine ⟨fun b => e b + ecFrag (EC := EC) m, ?_, fun hb => creditStep_frame (h1 hb) ht,
    fun hb => creditStep_frame (h2 hb) hf⟩
  have hadd := congrArg Complex.re (measQubit_trace_add i M)
  rw [Complex.add_re, htr, Complex.one_re] at hadd
  have hm : (0 : ℝ) ≤ ecFrag (EC := EC) m := (ecFrag (EC := EC) m).2
  have ht0 := measQubit_trace_re_nonneg i true hM
  have hf0 := measQubit_trace_re_nonneg i false hM
  simp only [NNReal.coe_add]
  nlinarith

/-- Monotonicity of the raw weakest precondition: downward in the step index and upward
in the resource. -/
theorem qwpEH_mono (Q : α → IProp GF) :
    ∀ (p : QPL n α) {k₁ k₂ : ℕ} {x₁ x₂ : IResUR GF}, qwpEH (G := G) (EC := EC) Q p k₁ x₁ →
      x₁ ≼{k₂} x₂ → k₂ ≤ k₁ → ✓{k₂} x₂ → qwpEH (G := G) (EC := EC) Q p k₂ x₂
  | p, k₁, k₂, x₁, x₂, H, hinc, hk, hv₂ => by
    rcases le_or_gt 1 (ecFrag (EC := EC) x₁) with h1 | h1
    · exact qwpEH_of_one_le Q p k₂ (h1.trans (ecFrag_incN hinc))
    obtain ⟨m, hm⟩ := hinc
    have hc : ecFrag (EC := EC) x₂ = ecFrag (EC := EC) x₁ + ecFrag (EC := EC) m := by
      rw [ecFrag_dist hm, ecFrag_op]
    cases p with
    | custom e => exact e.elim
    | ret a =>
      rcases H with H | ⟨_, H⟩
      · exact absurd H (not_le.2 h1)
      · exact Or.inr ⟨hv₂, (Q a).mono H ⟨m, hm⟩ hk⟩
    | gate g c =>
      rcases H with H | H
      · exact absurd H (not_le.2 h1)
      refine Or.inr fun j hj f M hv hfull => ?_
      have hd : x₂ • f ≡{j}≡ x₁ • (m • f) :=
        ((hm.le hj).op_l).trans (OFE.Dist.of_eq CMRA.assoc.symm)
      rw [qproj_dist hd] at hfull
      rw [hc]
      exact creditStep_frame (H j (hj.trans hk) (m • f) M (CMRA.validN_ne hd hv) hfull)
        fun x' hx' hW => qwpEH_mono Q c hW ⟨m, .rfl⟩ le_rfl hx'
    | meas i kt kf =>
      rcases H with H | H
      · exact absurd H (not_le.2 h1)
      refine Or.inr fun j hj f M hv hfull => ?_
      have hd : x₂ • f ≡{j}≡ x₁ • (m • f) :=
        ((hm.le hj).op_l).trans (OFE.Dist.of_eq CMRA.assoc.symm)
      rw [qproj_dist hd] at hfull
      rw [hc]
      exact measClause_frame hfull.posSemidef hfull.trace_eq_one
        (H j (hj.trans hk) (m • f) M (CMRA.validN_ne hd hv) hfull)
        (fun x' hx' hW => qwpEH_mono Q kt hW ⟨m, .rfl⟩ le_rfl hx')
        (fun x' hx' hW => qwpEH_mono Q kf hW ⟨m, .rfl⟩ le_rfl hx')
    | fail => exact absurd H (not_le.2 h1)

/-- A credit step is monotone in the continuation predicate. -/
theorem creditStep_mono {W W' : ℕ → IResUR GF → Prop} {j : ℕ} {f : IResUR GF}
    {σ : FMat n} {e : ErrCredit} (h : creditStep (G := G) (EC := EC) W j f σ e)
    (hW : ∀ x', W j x' → W' j x') : creditStep (G := G) (EC := EC) W' j f σ e := by
  obtain ⟨x', hx, hF, he, hx'⟩ := h
  exact ⟨x', hx, hF, he, hW x' hx'⟩

/-- The raw weakest precondition is monotone in the postcondition. -/
theorem qwpEH_post_mono {Q Q' : α → IProp GF} (h : ∀ a, Q a ⊢ Q' a) :
    ∀ (p : QPL n α) (k : ℕ) (x : IResUR GF), qwpEH (G := G) (EC := EC) Q p k x →
      qwpEH (G := G) (EC := EC) Q' p k x
  | .ret a, k, x, H => H.imp id fun ⟨hx, hQ⟩ => ⟨hx, h a k _ hQ⟩
  | .gate g c, k, x, H => H.imp id fun H j hj f M hv hfull =>
      creditStep_mono (H j hj f M hv hfull) fun x' => qwpEH_post_mono h c j x'
  | .meas i kt kf, k, x, H => H.imp id fun H j hj f M hv hfull => by
      obtain ⟨e, hs, h1, h2⟩ := H j hj f M hv hfull
      exact ⟨e, hs, fun hb => creditStep_mono (h1 hb) fun x' => qwpEH_post_mono h kt j x',
        fun hb => creditStep_mono (h2 hb) fun x' => qwpEH_post_mono h kf j x'⟩
  | .fail, _, _, H => H

/-! ## The weakest precondition in `IProp GF` and its rules -/

/-- The credit-carrying path-wise weakest precondition of a QPL program in `IProp GF`. -/
def qwpE (p : QPL n α) (Q : α → IProp GF) : IProp GF where
  holds k x := qwpEH (G := G) (EC := EC) Q p k x.val
  mono {_ _ _ x₂} H hinc hk := qwpEH_mono Q p H hinc hk x₂.property

/-- The postcondition at `a` entails the weakest precondition of `ret a`. -/
theorem qwpE_pure (a : α) (Q : α → IProp GF) :
    Q a ⊢ qwpE (G := G) (EC := EC) (XQPL.ret a) Q :=
  fun _ x hQ => Or.inr ⟨x.property, hQ⟩

/-- The weakest precondition `qwpE` is monotone in the postcondition. -/
theorem qwpE_mono (p : QPL n α) {Q Q' : α → IProp GF} (h : ∀ a, Q a ⊢ Q' a) :
    qwpE (G := G) (EC := EC) p Q ⊢ qwpE (G := G) (EC := EC) p Q' :=
  fun k x H => qwpEH_post_mono h p k x.val H

/-- The raw weakest precondition of a bind follows from that of the first program with the
weakest precondition of the continuation as postcondition. -/
theorem qwpEH_bind (f : α → QPL n β) (Q : β → IProp GF) :
    ∀ (m : QPL n α) (k : ℕ) (x : IResUR GF),
      qwpEH (G := G) (EC := EC) (fun a => qwpE (G := G) (EC := EC) (f a) Q) m k x →
        qwpEH (G := G) (EC := EC) Q (m.bind f) k x
  | .ret a, k, x, H => by
    rcases H with H | ⟨_, H⟩
    · exact qwpEH_of_one_le Q (f a) k H
    · exact H
  | .gate g c, k, x, H => H.imp id fun H j hj g' M hv hfull =>
      creditStep_mono (H j hj g' M hv hfull) fun x' => qwpEH_bind f Q c j x'
  | .meas i kt kf, k, x, H => H.imp id fun H j hj g' M hv hfull => by
      obtain ⟨e, hs, h1, h2⟩ := H j hj g' M hv hfull
      exact ⟨e, hs, fun hb => creditStep_mono (h1 hb) fun x' => qwpEH_bind f Q kt j x',
        fun hb => creditStep_mono (h2 hb) fun x' => qwpEH_bind f Q kf j x'⟩
  | .fail, _, _, H => H

/-- The bind rule: the weakest precondition of `m` with postcondition the weakest precondition
of the continuation entails that of `m.bind f`. -/
theorem qwpE_bind (m : QPL n α) (f : α → QPL n β) (Q : β → IProp GF) :
    qwpE (G := G) (EC := EC) m (fun a => qwpE (G := G) (EC := EC) (f a) Q) ⊢
      qwpE (G := G) (EC := EC) (m.bind f) Q :=
  fun k x H => qwpEH_bind f Q m k x.val H

/-- The raw weakest precondition is stable under composition with a resource satisfying the
frame assertion. -/
theorem qwpEH_frame (Q : α → IProp GF) (R : IProp GF) :
    ∀ (c : QPL n α) (k : ℕ) (x₁ x₂ : IResUR GF) (hv : ✓{k} (x₁ • x₂)),
      qwpEH (G := G) (EC := EC) Q c k x₁ → R.holds k ⟨x₂, CMRA.validN_op_right hv⟩ →
        qwpEH (G := G) (EC := EC) (fun a => iprop(Q a ∗ R)) c k (x₁ • x₂)
  | c, k, x₁, x₂, hv, H, hR => by
    rcases le_or_gt 1 (ecFrag (EC := EC) x₁) with h1 | h1
    · refine qwpEH_of_one_le _ c k (h1.trans ?_)
      rw [ecFrag_op]
      exact le_self_add
    cases c with
    | custom e => exact e.elim
    | ret a =>
      rcases H with H | ⟨_, H⟩
      · exact absurd H (not_le.2 h1)
      · exact Or.inr ⟨hv, x₁, x₂, .rfl, H, hR⟩
    | gate g c =>
      rcases H with H | H
      · exact absurd H (not_le.2 h1)
      refine Or.inr fun j hj f M hv' hfull => ?_
      rw [← CMRA.assoc] at hv' hfull
      rw [ecFrag_op]
      exact creditStep_frame (H j hj (x₂ • f) M hv' hfull) fun x' hx' hW =>
        qwpEH_frame Q R c j x' x₂ hx' hW (R.mono hR (CMRA.incN_refl _) hj)
    | meas i kt kf =>
      rcases H with H | H
      · exact absurd H (not_le.2 h1)
      refine Or.inr fun j hj f M hv' hfull => ?_
      rw [← CMRA.assoc] at hv' hfull
      rw [ecFrag_op]
      exact measClause_frame hfull.posSemidef hfull.trace_eq_one (H j hj (x₂ • f) M hv' hfull)
        (fun x' hx' hW => qwpEH_frame Q R kt j x' x₂ hx' hW (R.mono hR (CMRA.incN_refl _) hj))
        (fun x' hx' hW => qwpEH_frame Q R kf j x' x₂ hx' hW (R.mono hR (CMRA.incN_refl _) hj))
    | fail => exact absurd H (not_le.2 h1)

/-- The frame rule for `qwpE`. -/
theorem qwpE_frame (c : QPL n α) (Q : α → IProp GF) (R : IProp GF) :
    qwpE (G := G) (EC := EC) c Q ∗ R ⊢ qwpE (G := G) (EC := EC) c (fun a => iprop(Q a ∗ R)) := by
  rintro k x ⟨x₁, x₂, Hx, H₁, H₂⟩
  have hv : ✓{k} (x₁ • x₂) := CMRA.validN_ne Hx x.property
  exact qwpEH_mono _ c (qwpEH_frame Q R c k x₁ x₂ hv H₁ H₂)
    (CMRA.incN_of_dist_of_incN Hx.symm (CMRA.incN_refl _)) le_rfl x.property

/-- **One credit pays for any program.** -/
theorem ec_one_qwpE (p : QPL n α) (Q : α → IProp GF) :
    (↯ 1 : IProp GF) ⊢ qwpE (G := G) (EC := EC) p Q := by
  intro k x h
  refine qwpEH_of_one_le Q p k ?_
  have h' : iSingleton (AuthURF (constOF ErrCredit)) EC.err_name
      (◯ (1 : ErrCredit) : Auth ErrCredit) ≼{k} x.val := h
  exact (ecFrag_iSingleton 1).symm.le.trans (ecFrag_incN h')

/-- **The gate rule.** A precondition whose resources, against every frame making the
state full, step to the unitary image without gaining credits and satisfy the weakest
precondition of the continuation, proves the weakest precondition of the gate. -/
theorem qwpE_gate_intro (P : IProp GF) (g : QCircuit.Gate n) (c : QPL n α)
    (Q : α → IProp GF)
    (h : ∀ k (x : ValidAt (IResUR GF) k), P.holds k x → ∀ j, j ≤ k →
      ∀ (f : IResUR GF) (M : FMat n), ✓{j} (x.val • f) → IsFull (qproj (G := G) (x.val • f)) M →
        creditStep (G := G) (EC := EC) (fun j x' => qwpEH (G := G) (EC := EC) Q c j x') j f
          ((GateUnitarity.denoteGateU g).branch () M) (ecFrag (EC := EC) x.val)) :
    P ⊢ qwpE (G := G) (EC := EC) (XQPL.gate g c) Q :=
  fun k x hP => Or.inr (h k x hP)

/-- **The measurement rule, with the credits split by branch trace.** A precondition
whose resources, against every frame making the state full `M`, choose credits `e b`
for the two outcomes with `tr(M_true) · e true + tr(M_false) · e false` at most the
credits owned, and step on each outcome of nonzero trace to the normalised branch state
with at most `e b` credits and the weakest precondition of that branch, proves the
weakest precondition of the measurement. -/
theorem qwpE_meas_intro (P : IProp GF) (i : Fin n) (kt kf : QPL n α) (Q : α → IProp GF)
    (h : ∀ k (x : ValidAt (IResUR GF) k), P.holds k x → ∀ j, j ≤ k →
      ∀ (f : IResUR GF) (M : FMat n), ✓{j} (x.val • f) → IsFull (qproj (G := G) (x.val • f)) M →
        measClause (G := G) (EC := EC) (fun j x' => qwpEH (G := G) (EC := EC) Q kt j x')
          (fun j x' => qwpEH (G := G) (EC := EC) Q kf j x') i j f M
          (ecFrag (EC := EC) x.val)) :
    P ⊢ qwpE (G := G) (EC := EC) (XQPL.meas i kt kf) Q :=
  fun k x hP => Or.inr (h k x hP)

/-! ## Adequacy: the lost mass is bounded by the credits -/

/-- The trace mass that an instrument sends from `M` to outcomes satisfying `Φ`. -/
noncomputable def succMass [Fintype α] (Φ : α → Prop) [DecidablePred Φ]
    (C : QComp (2 ^ n) α) (M : FMat n) : ℝ :=
  ∑ a, if Φ a then (C.branch a M).trace.re else 0

/-- The mass sent to outcomes satisfying `Φ` from a positive semidefinite matrix is nonnegative. -/
theorem succMass_nonneg [Fintype α] (Φ : α → Prop) [DecidablePred Φ] (C : QComp (2 ^ n) α)
    {M : FMat n} (hM : M.PosSemidef) : 0 ≤ succMass Φ C M :=
  Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact (Complex.nonneg_iff.1 (C.branch_psd a M hM).trace_nonneg).1
    · exact le_rfl

/-- The mass sent to outcomes satisfying `Φ` is homogeneous under real scaling of the input. -/
theorem succMass_smul [Fintype α] (Φ : α → Prop) [DecidablePred Φ] (C : QComp (2 ^ n) α)
    (r : ℝ) (M : FMat n) : succMass Φ C ((r : ℂ) • M) = r * succMass Φ C M := by
  simp only [succMass, map_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    Finset.mul_sum, mul_ite, mul_zero]

/-- A positive semidefinite matrix of nonzero trace is its trace times its
normalisation, and the mass scales accordingly. -/
theorem succMass_eq_trace_mul [Fintype α] (Φ : α → Prop) [DecidablePred Φ]
    (C : QComp (2 ^ n) α) {σ : FMat n} (hσ : σ.PosSemidef) (h0 : σ.trace ≠ 0) :
    succMass Φ C σ = σ.trace.re * succMass Φ C (σ.trace⁻¹ • σ) := by
  obtain ⟨_, him⟩ := Complex.nonneg_iff.1 hσ.trace_nonneg
  have hcast : σ.trace = ((σ.trace.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
  rw [← succMass_smul, ← hcast, smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- The branch of the denotation of `ret b` at `a` is the identity when `a = b` and zero
otherwise. -/
theorem denote_ret_branch [DecidableEq α] (b a : α) (M : FMat n) :
    (XQPL.ret b : QPL n α).denote.branch a M = if a = b then M else 0 := by
  by_cases hab : a = b
  · subst hab
    simp [XQPL.denote, QComp.qpure]
  · simp [XQPL.denote, QComp.qpure, hab]

/-- The branch of the denotation of a gate followed by `c` is that of `c` on the unitary image
of the input. -/
theorem denote_gate_branch (g : QCircuit.Gate n) (c : QPL n α) (a : α) (M : FMat n) :
    (XQPL.gate g c).denote.branch a M =
      c.denote.branch a ((GateUnitarity.denoteGateU g).branch () M) := by
  show (∑' u : Unit, _) = _
  rw [tsum_fintype, Fintype.sum_unique]

/-- The branch of the denotation of a measurement is the sum of the continuation branches on the
two outcome states. -/
theorem denote_meas_branch (i : Fin n) (kt kf : QPL n α) (a : α) (M : FMat n) :
    (XQPL.meas i kt kf).denote.branch a M =
      kt.denote.branch a ((QPL.measQubit i).branch true M) +
        kf.denote.branch a ((QPL.measQubit i).branch false M) := by
  show (∑' b : Bool, _) = _
  rw [tsum_fintype, Fintype.sum_bool]
  rfl

/-- One outcome of a measurement contributes at least its trace times the credit
deficit of its continuation. -/
theorem succMass_branch_ge [Fintype α] (Φ : α → Prop) [DecidablePred Φ]
    (C : QComp (2 ^ n) α) {σ : FMat n} (hσ : σ.PosSemidef) (e : ℝ)
    (h : σ.trace ≠ 0 → 1 - e ≤ succMass Φ C (σ.trace⁻¹ • σ)) :
    σ.trace.re * (1 - e) ≤ succMass Φ C σ := by
  by_cases h0 : σ.trace = 0
  · rw [h0, Complex.zero_re, zero_mul]
    exact succMass_nonneg Φ C hσ
  · rw [succMass_eq_trace_mul Φ C hσ h0]
    exact mul_le_mul_of_nonneg_left (h h0) (Complex.nonneg_iff.1 hσ.trace_nonneg).1

/-- **Adequacy on raw resources.** From a resource owning `c` credits whose state with
the frame is the full state `M`, the weakest precondition with a postcondition entailing
`Φ` sends mass at least `1 - c` to outcomes satisfying `Φ`. -/
theorem qwpEH_adequacy [Fintype α] (Φ : α → Prop) [DecidablePred Φ] (Q : α → IProp GF)
    (hQ : ∀ a k y, (Q a).holds k y → Φ a) :
    ∀ (p : QPL n α) (k : ℕ) (x f : IResUR GF) (M : FMat n), ✓{k} (x • f) →
      IsFull (qproj (G := G) (x • f)) M → qwpEH (G := G) (EC := EC) Q p k x →
        1 - (ecFrag (EC := EC) x : ℝ) ≤ succMass Φ p.denote M
  | p, k, x, f, M, hv, hfull, H => by
    classical
    have hM := hfull.posSemidef
    rcases le_or_gt 1 (ecFrag (EC := EC) x) with h1 | h1
    · have h1' : (1 : ℝ) ≤ ecFrag (EC := EC) x := by exact_mod_cast h1
      linarith [succMass_nonneg Φ p.denote hM]
    cases p with
    | custom e => exact e.elim
    | ret b =>
      rcases H with H | ⟨_, H⟩
      · exact absurd H (not_le.2 h1)
      have hb : Φ b := hQ b k _ H
      have hm : succMass Φ (XQPL.ret b : QPL n α).denote M = 1 := by
        simp only [succMass, denote_ret_branch]
        rw [Finset.sum_eq_single b (fun a _ hab => by simp [hab]) (by simp)]
        simp [hb, hfull.trace_eq_one]
      rw [hm]
      have h0 : (0 : ℝ) ≤ ecFrag (EC := EC) x := (ecFrag (EC := EC) x).2
      linarith
    | gate g c =>
      rcases H with H | H
      · exact absurd H (not_le.2 h1)
      obtain ⟨x', hv', hF', he, H'⟩ := H k le_rfl f M hv hfull
      have ih := qwpEH_adequacy Φ Q hQ c k x' f _ hv' hF' H'
      have he' : (ecFrag (EC := EC) x' : ℝ) ≤ ecFrag (EC := EC) x := by exact_mod_cast he
      have hm : succMass Φ (XQPL.gate g c).denote M =
          succMass Φ c.denote ((GateUnitarity.denoteGateU g).branch () M) := by
        simp only [succMass, denote_gate_branch]
      rw [hm]
      linarith
    | meas i kt kf =>
      rcases H with H | H
      · exact absurd H (not_le.2 h1)
      obtain ⟨e, hsum, ht, hf⟩ := H k le_rfl f M hv hfull
      have hmt := succMass_branch_ge Φ kt.denote ((QPL.measQubit i).branch_psd true M hM)
        (e true) fun h0 => by
          obtain ⟨x', hv', hF', he, H'⟩ := ht h0
          have ih := qwpEH_adequacy Φ Q hQ kt k x' f _ hv' hF' H'
          have he' : (ecFrag (EC := EC) x' : ℝ) ≤ e true := by exact_mod_cast he
          linarith
      have hmf := succMass_branch_ge Φ kf.denote ((QPL.measQubit i).branch_psd false M hM)
        (e false) fun h0 => by
          obtain ⟨x', hv', hF', he, H'⟩ := hf h0
          have ih := qwpEH_adequacy Φ Q hQ kf k x' f _ hv' hF' H'
          have he' : (ecFrag (EC := EC) x' : ℝ) ≤ e false := by exact_mod_cast he
          linarith
      have hm : succMass Φ (XQPL.meas i kt kf).denote M =
          succMass Φ kt.denote ((QPL.measQubit i).branch true M) +
            succMass Φ kf.denote ((QPL.measQubit i).branch false M) := by
        simp only [succMass, denote_meas_branch, Matrix.trace_add, Complex.add_re,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
      have hadd := congrArg Complex.re (measQubit_trace_add i M)
      rw [Complex.add_re, hfull.trace_eq_one, Complex.one_re] at hadd
      rw [hm]
      linarith
    | fail => exact absurd H (not_le.2 h1)

/-! ## Adequacy into total correctness -/

/-- The scalar effect `(1 − ε) · I`, with truncated subtraction in `ℝ≥0`. -/
noncomputable def oneSubEff (d : ℕ) (ε : ErrCredit) : QHL.Effect d where
  val := (((1 - ε : ℝ≥0) : ℝ) : ℂ) • 1
  psd := Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (1 - ε).2)
  le_one := by
    have h : (1 : Matrix (Fin d) (Fin d) ℂ) - (((1 - ε : ℝ≥0) : ℝ) : ℂ) • 1 =
        (((1 : ℝ) - ((1 - ε : ℝ≥0) : ℝ) : ℝ) : ℂ) • 1 := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [h]
    refine Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 ?_)
    have : ((1 - ε : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast tsub_le_self
    linarith

/-- The indicator effect of an outcome predicate: the identity on outcomes satisfying
`Φ` and zero elsewhere. -/
noncomputable def indEff (d : ℕ) (Φ : α → Prop) [DecidablePred Φ] (a : α) : QHL.Effect d :=
  if Φ a then QHL.Effect.one else QHL.Effect.zero

/-- The trace of the indicator effect against `X` is `tr X` on outcomes satisfying `Φ` and zero
otherwise. -/
theorem indEff_trace (d : ℕ) (Φ : α → Prop) [DecidablePred Φ] (a : α)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    ((indEff d Φ a).val * X).trace = if Φ a then X.trace else 0 := by
  unfold indEff
  split_ifs <;> simp [QHL.Effect.one, QHL.Effect.zero]

/-- `qproj` of the credit singleton is the unit when the two ghost types differ. -/
theorem qproj_iSingleton_err (hτ : G.qst_elem.τ ≠ EC.err_elem.τ) (b : Auth ErrCredit) :
    qproj (G := G) (iSingleton (AuthURF (constOF ErrCredit)) EC.err_name b) = PCam.unit := by
  have h : ((iSingleton (GF := GF) (AuthURF (constOF ErrCredit)) EC.err_name b)
      G.qst_elem.τ).car
      G.qst_name = none := by
    rw [iSingleton_ne_eq_unit hτ]
    rfl
  unfold qproj
  rw [h]

/-- `ecFrag` of the state singleton is zero when the two ghost types differ. -/
theorem ecFrag_iSingleton_qst (hτ : G.qst_elem.τ ≠ EC.err_elem.τ) (c : PCam n) :
    ecFrag (EC := EC) (iSingleton (constOF (PCam n)) G.qst_name c) = 0 := by
  have h : ((iSingleton (GF := GF) (constOF (PCam n)) G.qst_name c) EC.err_elem.τ).car
      EC.err_name = none := by
    rw [iSingleton_ne_eq_unit hτ.symm]
    rfl
  unfold ecFrag
  rw [h]

/-- **Adequacy of the credit-carrying weakest precondition.** If `ε` credits together
with ownership of the full register prove the weakest precondition of `p` with the pure
postcondition `Φ`, then `p` terminates in an outcome satisfying `Φ` with probability at
least `1 − ε`: Ying's total-correctness triple `{(1 − ε) · I} denote p {1_Φ}`. The
hypothesis `hτ` says that the state camera and the credit camera sit at different
positions of the functor list `GF`. -/
theorem qTotal_of_qwpE [Fintype α] (Φ : α → Prop) [DecidablePred Φ]
    (hτ : G.qst_elem.τ ≠ EC.err_elem.τ) (ε : ErrCredit) (p : QPL n α)
    (h : iprop(↯ ε ∗ qownSt (G := G) Finset.univ fun _ => True) ⊢
      qwpE (G := G) (EC := EC) p fun a => iprop(⌜Φ a⌝)) :
    QHLTotal.qTotal (oneSubEff (2 ^ n) ε) p.denote (indEff (2 ^ n) Φ) := by
  -- the mass bound at every unit-trace state
  have hunit : ∀ M : FMat n, M.PosSemidef → M.trace = 1 →
      1 - (ε : ℝ) ≤ succMass Φ p.denote M := by
    intro M hM htr
    let ρU : QSt (Finset.univ : Finset (Fin n)) := (univStEquiv n).symm M
    have hρ1 : ρU.trace = 1 := by rw [trace_univStEquiv_symm, htr]
    have hρpsd : ρU.PosSemidef := by
      simp only [ρU, univStEquiv, Matrix.reindex_symm, Matrix.reindex_apply]
      exact (Matrix.posSemidef_submatrix_equiv _).2 hM
    let se : IResUR GF := iSingleton (AuthURF (constOF ErrCredit)) EC.err_name
      (◯ ε : Auth ErrCredit)
    let sq : IResUR GF := iSingleton (constOF (PCam n)) G.qst_name
      (PCam.ok ⟨Finset.univ, ρU, hρ1⟩)
    have hsq : ✓{0} sq := validN_iSingleton.2 trivial
    have hv : ✓{0} (se • sq) := by
      refine validN_iSingleton_op hsq (Auth.frag_validN.2 trivial) ?_
      show (sq EC.err_elem.τ).car EC.err_name = none
      rw [iSingleton_ne_eq_unit hτ.symm]
      rfl
    have hpre : (iprop(↯ ε ∗ qownSt (G := G) Finset.univ fun _ => True) : IProp GF).holds 0
        ⟨se • sq, hv⟩ := by
      refine ⟨se, sq, .rfl, CMRA.incN_refl _, ?_⟩
      rw [qownSt_holds]
      exact ⟨ρU, hρ1, ⟨hρpsd, trivial⟩, CMRA.incN_refl _⟩
    have H := h 0 ⟨se • sq, hv⟩ hpre
    have hv' : ✓{0} ((se • sq) • (UCMRA.unit : IResUR GF)) := by
      rw [CMRA.unit_right_id]
      exact hv
    have hfull : IsFull (qproj (G := G) ((se • sq) • (UCMRA.unit : IResUR GF))) M := by
      rw [CMRA.unit_right_id, qproj_op, qproj_iSingleton_err hτ, qproj_iSingleton,
        show ((PCam.unit : PCam n) • PCam.ok ⟨Finset.univ, ρU, hρ1⟩) =
          PCam.ok ⟨Finset.univ, ρU, hρ1⟩ from PCam.unit_op _]
      exact ⟨_, rfl, rfl, rfl, hM⟩
    have hadq := qwpEH_adequacy Φ (fun a => iprop(⌜Φ a⌝)) (fun _ _ _ h => h) p 0 _ _ M hv'
      hfull H
    rwa [ecFrag_op, ecFrag_iSingleton, ecFrag_iSingleton_qst hτ, add_zero] at hadq
  -- scaling to every positive semidefinite input
  intro ρ hρ
  have hrhs : (∑' a, ((indEff (2 ^ n) Φ a).val * p.denote.branch a ρ).trace).re =
      succMass Φ p.denote ρ := by
    rw [tsum_fintype, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [indEff_trace]
    split_ifs <;> simp
  have hlhs : ((oneSubEff (2 ^ n) ε).val * ρ).trace.re = ((1 - ε : ℝ≥0) : ℝ) * ρ.trace.re := by
    simp only [oneSubEff, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
  rw [hrhs, hlhs]
  by_cases h0 : ρ.trace = 0
  · rw [h0, Complex.zero_re, mul_zero]
    exact succMass_nonneg Φ p.denote hρ
  · have hM : (ρ.trace⁻¹ • ρ).PosSemidef := by
      obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 hρ.trace_nonneg
      have hcast : ρ.trace = ((ρ.trace.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
      refine hρ.smul ?_
      rw [hcast, ← Complex.ofReal_inv]
      exact Complex.zero_le_real.2 (inv_nonneg.2 hre)
    have htr : (ρ.trace⁻¹ • ρ).trace = 1 := by
      rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ h0]
    have hb := hunit _ hM htr
    have hnn := succMass_nonneg Φ p.denote hM
    have hcoef : ((1 - ε : ℝ≥0) : ℝ) ≤ succMass Φ p.denote (ρ.trace⁻¹ • ρ) := by
      rcases le_total ε 1 with hε | hε
      · rw [NNReal.coe_sub hε, NNReal.coe_one]
        exact hb
      · rw [tsub_eq_zero_of_le hε, NNReal.coe_zero]
        exact hnn
    rw [succMass_eq_trace_mul Φ p.denote hρ h0, mul_comm]
    exact mul_le_mul_of_nonneg_left hcoef (Complex.nonneg_iff.1 hρ.trace_nonneg).1

end CatCrypt.Crypto.IrisBridge.QReg

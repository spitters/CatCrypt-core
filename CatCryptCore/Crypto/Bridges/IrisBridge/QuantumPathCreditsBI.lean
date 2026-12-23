/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Bridges.IrisBridge.QuantumPathCredits

@[expose] public section

set_option autoImplicit false

/-!
# A measurement rule that mints credits, as a BI entailment

The weakest precondition `qwpS p Q` is the credit-carrying weakest precondition of
`QuantumPathCredits` with its frames restricted: it quantifies over the frames `f` such
that the global resource `x • f` holds no authoritative credit supply at the ghost name
of the credit camera (`ecNoSupply`), and every step returns a resource whose composite
with the frame again holds no supply. Under this restriction the credit fragment is
replaceable by any other fragment without breaking validity, so a measurement can hand
each branch credits `e b` larger than the credits owned, as long as the average
`tr(M_true) · e true + tr(M_false) · e false` is at most the credits owned. The credit
accounting of the steps (`creditStep`, `measClause`) is the one of `qwpE`, and adequacy
follows from it as for `qwpE`.

The restriction is placed on the composite `x • f`, so the frame rule `qwpS_frame`
holds for every frame assertion `R`: a resource of `R` that owns the supply makes every
composite with a supply, and the weakest precondition then constrains no step.
Adequacy needs no supply: it is applied at the resource owning `↯ ε` and the full
register, whose composite with the unit frame holds no supply.

## Main definitions

* `QReg.ecNoSupply r` — the global resource `r` holds no authoritative credit supply.
* `QReg.qwpSH`, `QReg.qwpS p Q` — the credit-carrying weakest precondition over
  supply-free composites, on raw resources and in `IProp GF`.
* `QReg.qownFull M` — ownership of the full register in the state `M`.
* `QReg.measOut i b M` — the normalised state after outcome `b` of measuring qubit `i`.

## Main results

* `QReg.qwpS_pure`, `QReg.qwpS_bind`, `QReg.qwpS_mono`, `QReg.qwpS_frame` — the monad
  and frame rules.
* `QReg.ec_one_qwpS` — one credit proves the weakest precondition of every program.
* `QReg.qwpS_meas` — the measurement rule: from `↯ ε`, ownership of the full register in
  state `M`, and for each outcome `b` a continuation consuming `↯ (e b)` and the
  normalised outcome state, the measurement holds when
  `tr(M_true) · e true + tr(M_false) · e false ≤ ε`.
* `QReg.qwpSH_adequacy` — the mass on `Φ` is at least one minus the credits owned.
* `QReg.qTotal_of_qwpS` — `↯ ε ∗ qownSt univ ⊤ ⊢ qwpS p ⌜Φ⌝` gives
  `qTotal ((1 − ε) · I) (denote p) 1_Φ`.
-/

namespace CatCrypt.Crypto.IrisBridge.QReg

open Iris Iris.BI Iris.CMRA Auth
open CatCrypt.Quantum CatCrypt.Quantum.QPL
open scoped ComplexOrder NNReal Matrix

variable {n : ℕ} {α β : Type} {GF : BundledGFunctors} [G : QStGS n GF] [EC : ErrGS GF]

/-! ## Resources without a credit supply -/

/-- The global resource `r` holds no authoritative credit supply: its entry at the
ghost name of the credit camera is absent or has no authoritative part. -/
def ecNoSupply (r : IResUR GF) : Prop :=
  ∀ v, (r EC.err_elem.τ).car EC.err_name = some v →
    View.auth (EC.err_elem.unbundle (IProp.foldi v)) = none

/-- The composite of two options is `none` exactly when both are `none`. -/
theorem option_op_eq_none_iff {A : Type _} [CMRA A] {a b : Option A} :
    a • b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [CMRA.op, optionOp]

/-- A composite resource holds no credit supply exactly when both parts hold none. -/
theorem ecNoSupply_op {r s : IResUR GF} :
    ecNoSupply (EC := EC) (r • s) ↔ ecNoSupply (EC := EC) r ∧ ecNoSupply (EC := EC) s := by
  have h : ((r • s) EC.err_elem.τ).car EC.err_name =
      (r EC.err_elem.τ).car EC.err_name • (s EC.err_elem.τ).car EC.err_name :=
    iResUR_op_eval r s
  unfold ecNoSupply
  rw [h]
  generalize (r EC.err_elem.τ).car EC.err_name = u
  generalize (s EC.err_elem.τ).car EC.err_name = v
  cases u <;> cases v
  · simp [CMRA.op, optionOp]
  · simp [CMRA.op, optionOp]
  · simp [CMRA.op, optionOp]
  · rename_i u v
    have he : View.auth (EC.err_elem.unbundle (IProp.foldi (CMRA.op u v))) =
        View.auth (EC.err_elem.unbundle (IProp.foldi u)) •
          View.auth (EC.err_elem.unbundle (IProp.foldi v)) := by
      rw [IProp.foldi_op, unbundle_op]
      rfl
    have hs : (some u • some v : Option _) = some (CMRA.op u v) := rfl
    rw [hs]
    simp only [Option.some.injEq, forall_eq', he, option_op_eq_none_iff]

/-- Holding no credit supply is invariant under the step-indexed equivalence of resources. -/
theorem ecNoSupply_dist {k : ℕ} {r s : IResUR GF} (h : r ≡{k}≡ s) :
    ecNoSupply (EC := EC) r ↔ ecNoSupply (EC := EC) s := by
  have h1 : (r EC.err_elem.τ).car EC.err_name ≡{k}≡ (s EC.err_elem.τ).car EC.err_name :=
    h _ _
  unfold ecNoSupply
  generalize (r EC.err_elem.τ).car EC.err_name = u at h1 ⊢
  generalize (s EC.err_elem.τ).car EC.err_name = v at h1 ⊢
  match u, v, h1 with
  | none, none, _ => exact Iff.rfl
  | some u, some v, h1 =>
    have h2 := (ElemG.unbundle_foldi_ne (E := EC.err_elem)).ne h1
    have h3 : View.auth (EC.err_elem.unbundle (IProp.foldi u)) ≡{k}≡
        View.auth (EC.err_elem.unbundle (IProp.foldi v)) := h2.1
    simp only [Option.some.injEq, forall_eq']
    generalize View.auth (EC.err_elem.unbundle (IProp.foldi u)) = a at h3 ⊢
    generalize View.auth (EC.err_elem.unbundle (IProp.foldi v)) = b at h3 ⊢
    cases a <;> cases b <;> simp_all [OFE.Dist, Option.Forall₂]

/-- The singleton of a credit fragment holds no supply. -/
theorem ecNoSupply_ecSingleton (ε : ErrCredit) :
    ecNoSupply (EC := EC)
      (iSingleton (AuthURF (constOF ErrCredit)) EC.err_name (◯ ε : Auth ErrCredit)) := by
  intro v hv
  have h : ((iSingleton (AuthURF (constOF ErrCredit)) EC.err_name (◯ ε : Auth ErrCredit))
      EC.err_elem.τ).car EC.err_name =
      some (IProp.unfoldi (EC.err_elem.bundle (◯ ε : Auth ErrCredit))) := by
    simp [iSingleton, GenMap.singleton_map_in]
  rw [h, Option.some.injEq] at hv
  subst hv
  rw [IProp.foldi_unfoldi, ElemG.unbundle_bundle]

/-- The singleton of a state holds no supply when the two ghost types differ. -/
theorem ecNoSupply_qstSingleton (hτ : G.qst_elem.τ ≠ EC.err_elem.τ) (c : PCam n) :
    ecNoSupply (EC := EC) (iSingleton (constOF (PCam n)) G.qst_name c) := by
  intro v hv
  have h : ((iSingleton (GF := GF) (constOF (PCam n)) G.qst_name c) EC.err_elem.τ).car
      EC.err_name = none := by
    rw [iSingleton_ne_eq_unit hτ.symm]
    rfl
  rw [h] at hv
  cases hv

/-- The unit resource holds no credit supply. -/
theorem ecNoSupply_unit : ecNoSupply (EC := EC) (UCMRA.unit : IResUR GF) := by
  intro v hv
  cases hv

/-- Against a remainder without a supply, a credit fragment can be replaced by any
other credit fragment. -/
theorem validN_ecSingleton_replace {k : ℕ} {T : IResUR GF} {ε ε' : ErrCredit}
    (hv : ✓{k} (iSingleton (AuthURF (constOF ErrCredit)) EC.err_name (◯ ε : Auth ErrCredit) • T))
    (hT : ecNoSupply (EC := EC) T) :
    ✓{k} (iSingleton (AuthURF (constOF ErrCredit)) EC.err_name (◯ ε' : Auth ErrCredit) • T) := by
  cases hT' : (T EC.err_elem.τ).car EC.err_name with
  | none =>
    have hTv := (iSingleton_op_validN_free hv hT').2
    exact validN_iSingleton_op hTv (Auth.frag_validN.2 trivial) hT'
  | some v =>
    intro τ'
    by_cases h_tau : τ' = EC.err_elem.τ
    · subst h_tau
      refine validN_iSingleton_op_notfree hv hT' ?_
      have ha := hT v hT'
      generalize EC.err_elem.unbundle (IProp.foldi v) = w at ha ⊢
      obtain ⟨wa, wf⟩ := w
      simp only at ha
      subst ha
      exact Auth.frag_op_validN.2 trivial
    · have h_frame_valid := hv τ'
      simp [CMRA.op, iSingleton, h_tau] at h_frame_valid ⊢
      exact h_frame_valid

/-- A state on a register set is replaceable by any state on the same register set. -/
theorem pcam_update_of_dom {p q : PSt n} (h : p.dom = q.dom) :
    (PCam.ok p : PCam n) ~~> PCam.ok q := by
  intro k mz hv
  cases mz with
  | none => exact trivial
  | some z =>
    cases z with
    | bot => exact absurd hv (by simp [CMRA.op?, PCam.cmra_op_eq]; exact id)
    | ok r =>
      change PCam.Valid (PCam.op (PCam.ok p) (PCam.ok r)) at hv
      change PCam.Valid (PCam.op (PCam.ok q) (PCam.ok r))
      by_cases hd : Disjoint p.dom r.dom
      · rw [PCam.op_ok_ok (h ▸ hd)]
        trivial
      · rw [PCam.op_ok_ok_of_not hd] at hv
        exact hv.elim

omit EC in
/-- Against any remainder, a state singleton can be replaced by a state singleton on the
same register set. -/
theorem validN_qstSingleton_replace {k : ℕ} {T : IResUR GF} {p q : PSt n} (h : p.dom = q.dom)
    (hv : ✓{k} (iSingleton (constOF (PCam n)) G.qst_name (PCam.ok p) • T)) :
    ✓{k} (iSingleton (constOF (PCam n)) G.qst_name (PCam.ok q) • T) := by
  obtain ⟨_, ⟨_, rfl, rfl⟩, hy⟩ := singleton_updateP (F := constOF (PCam n)) (γ := G.qst_name)
    (UpdateP.of_update (pcam_update_of_dom h)) k (some T) hv
  exact hy

/-! ## The weakest precondition over supply-free composites -/

/-- The credit-carrying weakest precondition over supply-free composites, on raw
resources, by recursion on the program. It is `qwpEH` with the frames `f` restricted to
those making `x • f` free of a credit supply, and each step returning a resource `x'`
with `x' • f` free of a supply. -/
def qwpSH (Q : α → IProp GF) : QPL n α → ℕ → IResUR GF → Prop
  | .ret a, k, x => 1 ≤ ecFrag (EC := EC) x ∨ ∃ hx : ✓{k} x, (Q a).holds k ⟨x, hx⟩
  | .gate g c, k, x => 1 ≤ ecFrag (EC := EC) x ∨
      ∀ j, j ≤ k → ∀ (f : IResUR GF) (M : FMat n), ✓{j} (x • f) →
        ecNoSupply (EC := EC) (x • f) → IsFull (qproj (G := G) (x • f)) M →
        creditStep (G := G) (EC := EC)
          (fun j x' => ecNoSupply (EC := EC) (x' • f) ∧ qwpSH Q c j x') j f
          ((GateUnitarity.denoteGateU g).branch () M) (ecFrag (EC := EC) x)
  | .meas i kt kf, k, x => 1 ≤ ecFrag (EC := EC) x ∨
      ∀ j, j ≤ k → ∀ (f : IResUR GF) (M : FMat n), ✓{j} (x • f) →
        ecNoSupply (EC := EC) (x • f) → IsFull (qproj (G := G) (x • f)) M →
        measClause (G := G) (EC := EC)
          (fun j x' => ecNoSupply (EC := EC) (x' • f) ∧ qwpSH Q kt j x')
          (fun j x' => ecNoSupply (EC := EC) (x' • f) ∧ qwpSH Q kf j x') i j f M
          (ecFrag (EC := EC) x)
  | .fail, _, x => 1 ≤ ecFrag (EC := EC) x

/-- A resource owning at least one credit satisfies the raw supply-free weakest precondition of
every program. -/
theorem qwpSH_of_one_le (Q : α → IProp GF) (p : QPL n α) (k : ℕ) {x : IResUR GF}
    (h : 1 ≤ ecFrag (EC := EC) x) : qwpSH (G := G) Q p k x := by
  cases p with
  | custom e => exact e.elim
  | ret a => exact Or.inl h
  | gate g c => exact Or.inl h
  | meas i kt kf => exact Or.inl h
  | fail => exact h

/-- Monotonicity of the raw weakest precondition: downward in the step index and upward
in the resource. -/
theorem qwpSH_mono (Q : α → IProp GF) :
    ∀ (p : QPL n α) {k₁ k₂ : ℕ} {x₁ x₂ : IResUR GF}, qwpSH (G := G) (EC := EC) Q p k₁ x₁ →
      x₁ ≼{k₂} x₂ → k₂ ≤ k₁ → ✓{k₂} x₂ → qwpSH (G := G) (EC := EC) Q p k₂ x₂
  | p, k₁, k₂, x₁, x₂, H, hinc, hk, hv₂ => by
    rcases le_or_gt 1 (ecFrag (EC := EC) x₁) with h1 | h1
    · exact qwpSH_of_one_le Q p k₂ (h1.trans (ecFrag_incN hinc))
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
      refine Or.inr fun j hj f M hv hns hfull => ?_
      have hd : x₂ • f ≡{j}≡ x₁ • (m • f) :=
        ((hm.le hj).op_l).trans (OFE.Dist.of_eq CMRA.assoc.symm)
      rw [qproj_dist hd] at hfull
      rw [hc]
      exact creditStep_frame (H j (hj.trans hk) (m • f) M (CMRA.validN_ne hd hv)
        ((ecNoSupply_dist hd).1 hns) hfull) fun x' hx' hW =>
          ⟨by rw [← CMRA.assoc]; exact hW.1, qwpSH_mono Q c hW.2 ⟨m, .rfl⟩ le_rfl hx'⟩
    | meas i kt kf =>
      rcases H with H | H
      · exact absurd H (not_le.2 h1)
      refine Or.inr fun j hj f M hv hns hfull => ?_
      have hd : x₂ • f ≡{j}≡ x₁ • (m • f) :=
        ((hm.le hj).op_l).trans (OFE.Dist.of_eq CMRA.assoc.symm)
      rw [qproj_dist hd] at hfull
      rw [hc]
      exact measClause_frame hfull.posSemidef hfull.trace_eq_one
        (H j (hj.trans hk) (m • f) M (CMRA.validN_ne hd hv) ((ecNoSupply_dist hd).1 hns) hfull)
        (fun x' hx' hW =>
          ⟨by rw [← CMRA.assoc]; exact hW.1, qwpSH_mono Q kt hW.2 ⟨m, .rfl⟩ le_rfl hx'⟩)
        (fun x' hx' hW =>
          ⟨by rw [← CMRA.assoc]; exact hW.1, qwpSH_mono Q kf hW.2 ⟨m, .rfl⟩ le_rfl hx'⟩)
    | fail => exact absurd H (not_le.2 h1)

/-- The raw supply-free weakest precondition is monotone in the postcondition. -/
theorem qwpSH_post_mono {Q Q' : α → IProp GF} (h : ∀ a, Q a ⊢ Q' a) :
    ∀ (p : QPL n α) (k : ℕ) (x : IResUR GF), qwpSH (G := G) (EC := EC) Q p k x →
      qwpSH (G := G) (EC := EC) Q' p k x
  | .ret a, k, x, H => H.imp id fun ⟨hx, hQ⟩ => ⟨hx, h a k _ hQ⟩
  | .gate g c, k, x, H => H.imp id fun H j hj f M hv hns hfull =>
      creditStep_mono (H j hj f M hv hns hfull) fun x' hx' =>
        ⟨hx'.1, qwpSH_post_mono h c j x' hx'.2⟩
  | .meas i kt kf, k, x, H => H.imp id fun H j hj f M hv hns hfull => by
      obtain ⟨e, hs, h1, h2⟩ := H j hj f M hv hns hfull
      exact ⟨e, hs,
        fun hb => creditStep_mono (h1 hb) fun x' hx' => ⟨hx'.1, qwpSH_post_mono h kt j x' hx'.2⟩,
        fun hb => creditStep_mono (h2 hb) fun x' hx' => ⟨hx'.1, qwpSH_post_mono h kf j x' hx'.2⟩⟩
  | .fail, _, _, H => H

/-- The credit-carrying weakest precondition over supply-free composites, in
`IProp GF`. -/
def qwpS (p : QPL n α) (Q : α → IProp GF) : IProp GF where
  holds k x := qwpSH (G := G) (EC := EC) Q p k x.val
  mono {_ _ _ x₂} H hinc hk := qwpSH_mono Q p H hinc hk x₂.property

/-- The postcondition at `a` entails the weakest precondition `qwpS` of `ret a`. -/
theorem qwpS_pure (a : α) (Q : α → IProp GF) :
    Q a ⊢ qwpS (G := G) (EC := EC) (XQPL.ret a) Q :=
  fun _ x hQ => Or.inr ⟨x.property, hQ⟩

/-- The weakest precondition `qwpS` is monotone in the postcondition. -/
theorem qwpS_mono (p : QPL n α) {Q Q' : α → IProp GF} (h : ∀ a, Q a ⊢ Q' a) :
    qwpS (G := G) (EC := EC) p Q ⊢ qwpS (G := G) (EC := EC) p Q' :=
  fun k x H => qwpSH_post_mono h p k x.val H

/-- The raw supply-free weakest precondition of a bind follows from that of the first program
with the weakest precondition of the continuation as postcondition. -/
theorem qwpSH_bind (f : α → QPL n β) (Q : β → IProp GF) :
    ∀ (m : QPL n α) (k : ℕ) (x : IResUR GF),
      qwpSH (G := G) (EC := EC) (fun a => qwpS (G := G) (EC := EC) (f a) Q) m k x →
        qwpSH (G := G) (EC := EC) Q (m.bind f) k x
  | .ret a, k, x, H => by
    rcases H with H | ⟨_, H⟩
    · exact qwpSH_of_one_le Q (f a) k H
    · exact H
  | .gate g c, k, x, H => H.imp id fun H j hj g' M hv hns hfull =>
      creditStep_mono (H j hj g' M hv hns hfull) fun x' hx' =>
        ⟨hx'.1, qwpSH_bind f Q c j x' hx'.2⟩
  | .meas i kt kf, k, x, H => H.imp id fun H j hj g' M hv hns hfull => by
      obtain ⟨e, hs, h1, h2⟩ := H j hj g' M hv hns hfull
      exact ⟨e, hs,
        fun hb => creditStep_mono (h1 hb) fun x' hx' => ⟨hx'.1, qwpSH_bind f Q kt j x' hx'.2⟩,
        fun hb => creditStep_mono (h2 hb) fun x' hx' => ⟨hx'.1, qwpSH_bind f Q kf j x' hx'.2⟩⟩
  | .fail, _, _, H => H

/-- The bind rule for `qwpS`. -/
theorem qwpS_bind (m : QPL n α) (f : α → QPL n β) (Q : β → IProp GF) :
    qwpS (G := G) (EC := EC) m (fun a => qwpS (G := G) (EC := EC) (f a) Q) ⊢
      qwpS (G := G) (EC := EC) (m.bind f) Q :=
  fun k x H => qwpSH_bind f Q m k x.val H

/-- The raw supply-free weakest precondition is stable under composition with a resource
satisfying the frame assertion. -/
theorem qwpSH_frame (Q : α → IProp GF) (R : IProp GF) :
    ∀ (c : QPL n α) (k : ℕ) (x₁ x₂ : IResUR GF) (hv : ✓{k} (x₁ • x₂)),
      qwpSH (G := G) (EC := EC) Q c k x₁ → R.holds k ⟨x₂, CMRA.validN_op_right hv⟩ →
        qwpSH (G := G) (EC := EC) (fun a => iprop(Q a ∗ R)) c k (x₁ • x₂)
  | c, k, x₁, x₂, hv, H, hR => by
    rcases le_or_gt 1 (ecFrag (EC := EC) x₁) with h1 | h1
    · refine qwpSH_of_one_le _ c k (h1.trans ?_)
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
      refine Or.inr fun j hj f M hv' hns hfull => ?_
      rw [← CMRA.assoc] at hv' hns hfull
      rw [ecFrag_op]
      exact creditStep_frame (H j hj (x₂ • f) M hv' hns hfull) fun x' hx' hW =>
        ⟨by rw [← CMRA.assoc]; exact hW.1,
          qwpSH_frame Q R c j x' x₂ hx' hW.2 (R.mono hR (CMRA.incN_refl _) hj)⟩
    | meas i kt kf =>
      rcases H with H | H
      · exact absurd H (not_le.2 h1)
      refine Or.inr fun j hj f M hv' hns hfull => ?_
      rw [← CMRA.assoc] at hv' hns hfull
      rw [ecFrag_op]
      exact measClause_frame hfull.posSemidef hfull.trace_eq_one
        (H j hj (x₂ • f) M hv' hns hfull)
        (fun x' hx' hW => ⟨by rw [← CMRA.assoc]; exact hW.1,
          qwpSH_frame Q R kt j x' x₂ hx' hW.2 (R.mono hR (CMRA.incN_refl _) hj)⟩)
        (fun x' hx' hW => ⟨by rw [← CMRA.assoc]; exact hW.1,
          qwpSH_frame Q R kf j x' x₂ hx' hW.2 (R.mono hR (CMRA.incN_refl _) hj)⟩)
    | fail => exact absurd H (not_le.2 h1)

/-- **The frame rule**, for every frame assertion `R`. -/
theorem qwpS_frame (c : QPL n α) (Q : α → IProp GF) (R : IProp GF) :
    qwpS (G := G) (EC := EC) c Q ∗ R ⊢ qwpS (G := G) (EC := EC) c (fun a => iprop(Q a ∗ R)) := by
  rintro k x ⟨x₁, x₂, Hx, H₁, H₂⟩
  have hv : ✓{k} (x₁ • x₂) := CMRA.validN_ne Hx x.property
  exact qwpSH_mono _ c (qwpSH_frame Q R c k x₁ x₂ hv H₁ H₂)
    (CMRA.incN_of_dist_of_incN Hx.symm (CMRA.incN_refl _)) le_rfl x.property

/-- **One credit pays for any program.** -/
theorem ec_one_qwpS (p : QPL n α) (Q : α → IProp GF) :
    (↯ 1 : IProp GF) ⊢ qwpS (G := G) (EC := EC) p Q := by
  intro k x h
  refine qwpSH_of_one_le Q p k ?_
  have h' : iSingleton (AuthURF (constOF ErrCredit)) EC.err_name
      (◯ (1 : ErrCredit) : Auth ErrCredit) ≼{k} x.val := h
  exact (ecFrag_iSingleton 1).symm.le.trans (ecFrag_incN h')

/-! ## The measurement rule -/

/-- Composition of global resources is associative, as an instance for `ac_rfl`. -/
local instance iResUR_op_assoc :
    Std.Associative (CMRA.op : IResUR GF → IResUR GF → IResUR GF) :=
  ⟨fun _ _ _ => CMRA.assoc.symm⟩

/-- Composition of global resources is commutative, as an instance for `ac_rfl`. -/
local instance iResUR_op_comm : Std.Commutative (CMRA.op : IResUR GF → IResUR GF → IResUR GF) :=
  ⟨fun _ _ => CMRA.comm⟩

/-- Ownership of the full register in the state `M`. -/
def qownFull (M : FMat n) : IProp GF :=
  qownSt (G := G) Finset.univ fun ρ => ρ = (univStEquiv n).symm M

/-- The normalised state after outcome `b` of measuring qubit `i` in `M`. -/
noncomputable def measOut (i : Fin n) (b : Bool) (M : FMat n) : FMat n :=
  ((QPL.measQubit i).branch b M).trace⁻¹ • (QPL.measQubit i).branch b M

/-- The embedding of full states into cylinders is injective. -/
theorem fullC_injective : Function.Injective (fullC (n := n)) := fun _ _ h =>
  (univStEquiv n).symm.injective (cyl_injective _ h)

/-- A full state composed with a partial state is full only when the partial state is
the unit, and then it is the full state. -/
theorem isFull_ok_op {p : PSt n} {t : PCam n} {M M' : FMat n} (hp : p.dom = Finset.univ)
    (hc : p.c = fullC M) (h : IsFull (PCam.ok p • t) M') : t = PCam.unit ∧ M' = M := by
  obtain ⟨r, hr, _, hrc, _⟩ := h
  obtain ⟨p', u, hd, hp', rfl, rfl⟩ := PCam.op_eq_ok hr
  cases hp'
  have hu : u.dom = ∅ := by
    rw [hp] at hd
    exact Finset.disjoint_self_iff_empty _ |>.1 (hd.mono_left (Finset.subset_univ _))
  have hu' := PSt.eq_unitSt_of_dom hu
  subst hu'
  refine ⟨rfl, fullC_injective ?_⟩
  rw [← hrc, ← hc, PSt.mul_comm, PSt.unitSt_mul]

/-- The unit-trace state on the full register, as a resource, is full with underlying matrix
`M`. -/
theorem isFull_univ {M : FMat n} (hM : M.PosSemidef) (h1 : ((univStEquiv n).symm M).trace = 1) :
    IsFull (PCam.ok ⟨Finset.univ, (univStEquiv n).symm M, h1⟩) M :=
  ⟨_, rfl, rfl, rfl, hM⟩

/-- The normalised outcome state of a measurement is positive semidefinite. -/
theorem measOut_posSemidef (i : Fin n) (b : Bool) {M : FMat n} (hM : M.PosSemidef) :
    (measOut i b M).PosSemidef := by
  have hρ := (QPL.measQubit i).branch_psd b M hM
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 hρ.trace_nonneg
  have hcast : ((QPL.measQubit i).branch b M).trace =
      ((((QPL.measQubit i).branch b M).trace.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
  refine hρ.smul ?_
  rw [hcast, ← Complex.ofReal_inv]
  exact Complex.zero_le_real.2 (inv_nonneg.2 hre)

/-- The normalised outcome state of a measurement of nonzero trace has unit trace. -/
theorem measOut_trace (i : Fin n) (b : Bool) (M : FMat n)
    (h0 : ((QPL.measQubit i).branch b M).trace ≠ 0) : (measOut i b M).trace = 1 := by
  rw [measOut, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ h0]

/-- **The measurement rule, minting credits by branch.** From `↯ ε`, ownership of the
full register in the state `M`, and for each outcome `b` a continuation that consumes
`↯ (e b)` and ownership of the normalised outcome state, the measurement of qubit `i`
holds, provided `tr(M_true) · e true + tr(M_false) · e false ≤ ε`. The hypothesis `hτ`
says that the state camera and the credit camera sit at different positions of the
functor list `GF`. -/
theorem qwpS_meas (hτ : G.qst_elem.τ ≠ EC.err_elem.τ) (i : Fin n) (kt kf : QPL n α)
    (Q : α → IProp GF) (M : FMat n) (ε : ErrCredit) (e : Bool → ErrCredit)
    (hε : ((QPL.measQubit i).branch true M).trace.re * (e true : ℝ) +
        ((QPL.measQubit i).branch false M).trace.re * (e false : ℝ) ≤ (ε : ℝ)) :
    iprop(↯ ε ∗ qownFull (G := G) M ∗
      ((↯ (e true) -∗ qownFull (G := G) (measOut i true M) -∗ qwpS (G := G) (EC := EC) kt Q) ∧
        (↯ (e false) -∗ qownFull (G := G) (measOut i false M) -∗
          qwpS (G := G) (EC := EC) kf Q))) ⊢
      qwpS (G := G) (EC := EC) (XQPL.meas i kt kf) Q := by
  intro k x hP
  refine Or.inr fun j hj f M' hv hns hfull => ?_
  obtain ⟨x1, x23, Hx, ⟨m1, hm1⟩, x2, x3, Hx23, hs, hW⟩ := hP
  rw [qownFull, qownSt_holds] at hs
  obtain ⟨ρ, hρ1, ⟨_, rfl⟩, m2, hm2⟩ := hs
  let sc : ErrCredit → IResUR GF := fun a =>
    iSingleton (AuthURF (constOF ErrCredit)) EC.err_name (◯ a : Auth ErrCredit)
  let ss : PSt n → IResUR GF := fun p => iSingleton (constOF (PCam n)) G.qst_name (PCam.ok p)
  let p0 : PSt n := ⟨Finset.univ, (univStEquiv n).symm M, hρ1⟩
  let T : IResUR GF := m1 • (m2 • (x3 • f))
  have h1 : x.val ≡{k}≡ (sc ε • m1) • ((ss p0 • m2) • x3) :=
    Hx.trans (hm1.op_l.trans (Hx23.trans hm2.op_l).op_r)
  have hxf : x.val • f ≡{j}≡ sc ε • (ss p0 • T) :=
    (h1.le hj).op_l.trans (OFE.Dist.of_eq (by simp only [T]; ac_rfl))
  have hv1 : ✓{j} (sc ε • (ss p0 • T)) := CMRA.validN_ne hxf hv
  have hns1 : ecNoSupply (EC := EC) (sc ε • (ss p0 • T)) := (ecNoSupply_dist hxf).1 hns
  have hnsT : ecNoSupply (EC := EC) T := (ecNoSupply_op.1 (ecNoSupply_op.1 hns1).2).2
  have hunit : ∀ y : PCam n, CMRA.op PCam.unit y = y := PCam.unit_op
  rw [qproj_dist hxf, qproj_op, qproj_op, qproj_iSingleton_err hτ, qproj_iSingleton,
    hunit] at hfull
  obtain ⟨hT, hMM⟩ := isFull_ok_op (p := p0) rfl rfl hfull
  subst M'
  let r : ErrCredit := ecFrag (EC := EC) m1 + ecFrag (EC := EC) m2 + ecFrag (EC := EC) x3
  have hfrag : ecFrag (EC := EC) x.val = ε + r := by
    rw [ecFrag_dist h1]
    simp only [sc, ss, ecFrag_op, ecFrag_iSingleton, ecFrag_iSingleton_qst hτ, r]
    ring
  have step : ∀ (b : Bool) (c : QPL n α) (hx3 : ✓{k} x3),
      (iprop(↯ (e b) -∗ qownFull (G := G) (measOut i b M) -∗
        qwpS (G := G) (EC := EC) c Q) : IProp GF).holds k ⟨x3, hx3⟩ →
      ((QPL.measQubit i).branch b M).trace ≠ 0 →
      creditStep (G := G) (EC := EC)
        (fun j x' => ecNoSupply (EC := EC) (x' • f) ∧ qwpSH (G := G) (EC := EC) Q c j x') j f
        (measOut i b M) (e b + r) := by
    intro b c hx3 hWb h0
    have hq1 : ((univStEquiv n).symm (measOut i b M)).trace = 1 := by
      rw [trace_univStEquiv_symm, measOut_trace i b M h0]
    let q : PSt n := ⟨Finset.univ, (univStEquiv n).symm (measOut i b M), hq1⟩
    have hv2 : ✓{j} (sc (e b) • (ss p0 • T)) :=
      validN_ecSingleton_replace hv1 (ecNoSupply_op.2 ⟨ecNoSupply_qstSingleton hτ _, hnsT⟩)
    have hv3 : ✓{j} (ss p0 • (sc (e b) • T)) := by
      rwa [show ss p0 • (sc (e b) • T) = sc (e b) • (ss p0 • T) by ac_rfl]
    have hv4 : ✓{j} (ss q • (sc (e b) • T)) := validN_qstSingleton_replace (p := p0) (q := q) rfl hv3
    have heq : (((x3 • sc (e b)) • ss q) • (m1 • m2)) • f = sc (e b) • (ss q • T) := by
      simp only [T]; ac_rfl
    have hN : ✓{j} ((((x3 • sc (e b)) • ss q) • (m1 • m2)) • f) := by
      rw [heq, show sc (e b) • (ss q • T) = ss q • (sc (e b) • T) by ac_rfl]
      exact hv4
    have hx' := CMRA.validN_op_left hN
    have hx'' := CMRA.validN_op_left hx'
    have hx''' := CMRA.validN_op_left hx''
    have hcred : (↯ (e b) : IProp GF).holds j ⟨sc (e b), CMRA.validN_op_right hx'''⟩ :=
      CMRA.incN_refl _
    have hown : (qownFull (G := G) (measOut i b M)).holds j ⟨ss q, CMRA.validN_op_right hx''⟩ :=
      (qownSt_holds _ _ _ _).2 ⟨_, hq1, ⟨by
        simp only [univStEquiv, Matrix.reindex_symm, Matrix.reindex_apply]
        exact (Matrix.posSemidef_submatrix_equiv _).2
          (measOut_posSemidef i b hfull.posSemidef), rfl⟩, CMRA.incN_refl _⟩
    have hwp := hWb j (sc (e b)) hj hx''' hcred j (ss q) le_rfl hx'' hown
    refine ⟨_, hN, ?_, ?_, ?_, qwpSH_mono Q c hwp ⟨m1 • m2, .rfl⟩ le_rfl hx'⟩
    · rw [heq, qproj_op, qproj_op, qproj_iSingleton_err hτ, qproj_iSingleton, hT, hunit]
      rw [show CMRA.op (PCam.ok q) PCam.unit = PCam.ok q from PCam.op_unit _]
      exact isFull_univ (measOut_posSemidef i b hfull.posSemidef) hq1
    · simp only [sc, ss, ecFrag_op, ecFrag_iSingleton, ecFrag_iSingleton_qst hτ, r]
      exact le_of_eq (by ring)
    · rw [heq]
      exact ecNoSupply_op.2 ⟨ecNoSupply_ecSingleton _,
        ecNoSupply_op.2 ⟨ecNoSupply_qstSingleton hτ _, hnsT⟩⟩
  refine ⟨fun b => e b + r, ?_, step true kt _ hW.1, step false kf _ hW.2⟩
  have hadd := congrArg Complex.re (measQubit_trace_add i M)
  rw [Complex.add_re, hfull.trace_eq_one, Complex.one_re] at hadd
  have h3 : ((QPL.measQubit i).branch true M).trace.re * (r : ℝ) +
      ((QPL.measQubit i).branch false M).trace.re * (r : ℝ) = r := by
    rw [← add_mul, hadd, one_mul]
  rw [hfrag]
  simp only [NNReal.coe_add, mul_add]
  linarith

/-! ## Adequacy -/

/-- **Adequacy on raw resources.** From a resource owning `c` credits whose composite
with the frame holds no supply and has the full state `M`, the weakest precondition with
a postcondition entailing `Φ` sends mass at least `1 - c` to outcomes satisfying `Φ`. -/
theorem qwpSH_adequacy [Fintype α] (Φ : α → Prop) [DecidablePred Φ] (Q : α → IProp GF)
    (hQ : ∀ a k y, (Q a).holds k y → Φ a) :
    ∀ (p : QPL n α) (k : ℕ) (x f : IResUR GF) (M : FMat n), ✓{k} (x • f) →
      ecNoSupply (EC := EC) (x • f) → IsFull (qproj (G := G) (x • f)) M →
        qwpSH (G := G) (EC := EC) Q p k x →
          1 - (ecFrag (EC := EC) x : ℝ) ≤ succMass Φ p.denote M
  | p, k, x, f, M, hv, hns, hfull, H => by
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
      obtain ⟨x', hv', hF', he, hns', H'⟩ := H k le_rfl f M hv hns hfull
      have ih := qwpSH_adequacy Φ Q hQ c k x' f _ hv' hns' hF' H'
      have he' : (ecFrag (EC := EC) x' : ℝ) ≤ ecFrag (EC := EC) x := by exact_mod_cast he
      have hm : succMass Φ (XQPL.gate g c).denote M =
          succMass Φ c.denote ((GateUnitarity.denoteGateU g).branch () M) := by
        simp only [succMass, denote_gate_branch]
      rw [hm]
      linarith
    | meas i kt kf =>
      rcases H with H | H
      · exact absurd H (not_le.2 h1)
      obtain ⟨e, hsum, ht, hf⟩ := H k le_rfl f M hv hns hfull
      have hmt := succMass_branch_ge Φ kt.denote ((QPL.measQubit i).branch_psd true M hM)
        (e true) fun h0 => by
          obtain ⟨x', hv', hF', he, hns', H'⟩ := ht h0
          have ih := qwpSH_adequacy Φ Q hQ kt k x' f _ hv' hns' hF' H'
          have he' : (ecFrag (EC := EC) x' : ℝ) ≤ e true := by exact_mod_cast he
          linarith
      have hmf := succMass_branch_ge Φ kf.denote ((QPL.measQubit i).branch_psd false M hM)
        (e false) fun h0 => by
          obtain ⟨x', hv', hF', he, hns', H'⟩ := hf h0
          have ih := qwpSH_adequacy Φ Q hQ kf k x' f _ hv' hns' hF' H'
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

/-- **Adequacy of the weakest precondition over supply-free composites.** If `ε`
credits together with ownership of the full register prove the weakest precondition of
`p` with the pure postcondition `Φ`, then `p` terminates in an outcome satisfying `Φ`
with probability at least `1 − ε`: Ying's total-correctness triple
`{(1 − ε) · I} denote p {1_Φ}`. The hypothesis `hτ` says that the state camera and the
credit camera sit at different positions of the functor list `GF`. -/
theorem qTotal_of_qwpS [Fintype α] (Φ : α → Prop) [DecidablePred Φ]
    (hτ : G.qst_elem.τ ≠ EC.err_elem.τ) (ε : ErrCredit) (p : QPL n α)
    (h : iprop(↯ ε ∗ qownSt (G := G) Finset.univ fun _ => True) ⊢
      qwpS (G := G) (EC := EC) p fun a => iprop(⌜Φ a⌝)) :
    QHLTotal.qTotal (oneSubEff (2 ^ n) ε) p.denote (indEff (2 ^ n) Φ) := by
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
    have hns : ecNoSupply (EC := EC) ((se • sq) • (UCMRA.unit : IResUR GF)) :=
      ecNoSupply_op.2 ⟨ecNoSupply_op.2 ⟨ecNoSupply_ecSingleton ε,
        ecNoSupply_qstSingleton hτ _⟩, ecNoSupply_unit⟩
    have hfull : IsFull (qproj (G := G) ((se • sq) • (UCMRA.unit : IResUR GF))) M := by
      rw [CMRA.unit_right_id, qproj_op, qproj_iSingleton_err hτ, qproj_iSingleton,
        show ((PCam.unit : PCam n) • PCam.ok ⟨Finset.univ, ρU, hρ1⟩) =
          PCam.ok ⟨Finset.univ, ρU, hρ1⟩ from PCam.unit_op _]
      exact ⟨_, rfl, rfl, rfl, hM⟩
    have hadq := qwpSH_adequacy Φ (fun a => iprop(⌜Φ a⌝)) (fun _ _ _ h => h) p 0 _ _ M hv'
      hns hfull H
    rwa [ecFrag_op, ecFrag_iSingleton, ecFrag_iSingleton_qst hτ, add_zero] at hadq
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

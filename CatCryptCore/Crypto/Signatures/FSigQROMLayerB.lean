/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Signatures.FSigQROM
public import CatCryptCore.Quantum.QROM.SigGameStratNF
public import CatCryptCore.Quantum.QROM.ProtocolStratView

/-!
# The signature functionality over a global quantum random oracle: the flags as a forgery

The real signer of a scheme realizes `F_SIG` over the quantum random oracle up to the mass of
the forgery flag and of the inconsistency flag (`qRealSig_realizesSimQB_qFSig`). This file
bounds the two masses.

The forgery flag: an environment `Z` with quantum memory `K`, run against the real signer, is
the forger `forger` of the EUF-CMA game of a strategy (`qEUFCMAStrat`). The forger holds the
register of `Z`, its memory, a reference register and a scratch query register in its work
register. It answers key generation by the public key, a signing request by a round with a tag
of its own, a query by a query, and a verification by the reads of the verifier (`VerifyReads`),
and it records the first pair that the verifier accepts under the public key on a message never
submitted. After the record it issues queries on the scratch register only, so the recorded
message is not in the log of the game.

The inconsistency flag has mass `0` for a scheme whose signatures verify at every oracle table
(`Complete`).

## Main definitions

* `tabSig`: a scheme over a hash `X → Y` as a scheme over oracle tables.
* `VerifyReads`: the verifier as a test of the values read at adaptively chosen points.
* `forger`, `forgerInit`, `forgerForge`, `forgerAdv`: the forger of an environment and the
  supremum of its advantages over reference registers and initial states.
* `forgerRun`: the run of the logged forger against the challenger with fresh coins.
* `fixSig`, `fixReal`: the scheme and the real signer at a fixed key pair and table.

## Main results

* `flagMass_forged_le`: the mass of the forgery flag is at most `forgerAdv`.
* `flagMass_incons_eq_zero`: the inconsistency flag of a complete scheme has mass `0`.
* `qRealSig_realizesSimQB_qFSig_eufcma`, `qRealSig_realizesSimQB_qFSig_of_complete`: the real
  signer realizes `F_SIG` up to the advantage of the forger.
* `cpDist_qRealSig_qFSig_le_of_forger`: for a complete scheme and one environment, a bound on
  the advantage of its forger bounds the distance of the views.

## References

* [Canetti — Universally Composable Signature, Certification, and Authentication, CSFW 2004]
* [Camenisch, Drijvers, Gagliardoni, Lehmann, Neven — The Wonderful World of Global Random
  Oracles, EUROCRYPT 2018]
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Crypto.Signatures.FSigQROM

open _root_.Quantum CatCrypt.Prob CatCrypt.Quantum CatCrypt.Quantum.ReactiveUC
open CatCrypt.Quantum.QROM CatCrypt.Quantum.UnitaryChannel
open CatCrypt.Crypto.Signatures.FSigSys CatCrypt.Crypto.Signatures.FSigRO
open CatCrypt.Crypto.FiatShamirROM
open scoped ENNReal Matrix ComplexOrder

/-! ## Schemes over tables and verifiers that read -/

section Reads

variable {m n : ℕ} {Msg PK SK Sig X Y : Type}

/-- The scheme `S` over oracle tables: signing and verification at the hash of the table. -/
def tabSig (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m) (eY : Y ≃ Fin n) :
    QROMSigV Msg PK SK Sig (Fin m) (Fin n) where
  Coins := S.Coins
  keygen := S.keygen
  sign H := S.sign (hashOf eX eY H)
  verify H := S.verify (hashOf eX eY H)

/-- The verifier of `S` as `V` reads of the oracle table: the point of a read is `key` at the
values read before, and the result is `test` at the values read. -/
structure VerifyReads (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m) (eY : Y ≃ Fin n) where
  /-- The number of reads. -/
  V : ℕ
  /-- The point of the next read at the values read so far. -/
  key : PK → Msg → Sig → List (Fin n) → Fin m
  /-- The result of the verification at the values read. -/
  test : PK → Msg → Sig → List (Fin n) → Bool
  /-- The verifier is the test of the values of the table at the points read. -/
  verify_eq : ∀ (H : Fin m → Fin n) (vk : PK) (μ : Msg) (σ : Sig),
    S.verify (hashOf eX eY H) vk μ σ = test vk μ σ (readChain H (key vk μ σ) V [])

/-- The reads of the verifier of a Fiat–Shamir protocol. -/
def protoReads (G : Protocol) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) :
    VerifyReads (protoSig G) eX eY where
  V := G.V
  key x μ σ l := eX (G.vkey x μ σ (l.map eY.symm))
  test x μ σ l := G.verify x μ σ (l.map eY.symm)
  verify_eq H x μ σ := protoSig_verify_hashOf G eX eY H x μ σ

/-- **Completeness at every table.** Every signature of a key pair of the key distribution
verifies, at every hash and every draw of the coins. -/
def Complete (S : QROMSigV Msg PK SK Sig X Y) : Prop :=
  ∀ (H : X → Y) (ks : PK × SK), ks ∈ S.keygen.support → ∀ (μ : Msg) (r : S.Coins) (σ : Sig),
    S.sign H ks.2 μ r = some σ → S.verify H ks.1 μ σ = true

end Reads

/-! ## Flags that an invariant excludes -/

section Invariant

variable {m n w : ℕ} [NeZero n] {τ E O : Type}

/-- A mass is at most `c` when every input of trace `1` gives mass at most `c`. -/
theorem flagMass_le_of_trace_one {d : ℕ} (p : CPComp d Bool) {c : ℝ≥0∞}
    (h : ∀ (r : ℕ) (ρ : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ), ρ.PosSemidef →
      ρ.trace = 1 → ENNReal.ofReal (((p.frame (Fin r)).branch true ρ).trace.re) ≤ c) :
    flagMass p ≤ c := by
  unfold flagMass
  refine iSup_le fun r => iSup_le fun ρ => iSup_le fun hρ => iSup_le fun htr => ?_
  have ht0 : 0 ≤ ρ.trace.re := (Complex.nonneg_iff.mp hρ.trace_nonneg).1
  have him : ρ.trace.im = 0 := (Complex.nonneg_iff.mp hρ.trace_nonneg).2.symm
  rcases ht0.eq_or_lt with h0 | hpos
  · have hzero : ρ = 0 :=
      hρ.trace_eq_zero_iff.1 (Complex.ext (by simpa using h0.symm) (by simpa using him))
    simp [hzero]
  · have hpsd : (((ρ.trace.re⁻¹ : ℝ) : ℂ) • ρ).PosSemidef :=
      hρ.smul (Complex.zero_le_real.2 (inv_nonneg.2 hpos.le))
    have htr1 : (((ρ.trace.re⁻¹ : ℝ) : ℂ) • ρ).trace = 1 := by
      simp [Matrix.trace_smul, Complex.ext_iff, him, hpos.ne']
    have hbr : ρ = ((ρ.trace.re : ℝ) : ℂ) • (((ρ.trace.re⁻¹ : ℝ) : ℂ) • ρ) := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
    have hmass : ENNReal.ofReal (((p.frame (Fin r)).branch true ρ).trace.re) =
        ENNReal.ofReal ρ.trace.re * ENNReal.ofReal
          (((p.frame (Fin r)).branch true (((ρ.trace.re⁻¹ : ℝ) : ℂ) • ρ)).trace.re) := by
      conv_lhs => rw [hbr]
      rw [map_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
        ENNReal.ofReal_mul hpos.le]
    calc _ = _ := hmass
      _ ≤ 1 * c := mul_le_mul' (ENNReal.ofReal_le_one.2 htr) (h r _ hpsd htr1)
      _ = c := one_mul c

/-- The stopped joint run accepts nothing at the flag when an invariant of the steps excludes
the flag. -/
theorem accept_gstop_badT_eq_zero {Y ζ E O : Type} [Fintype Y]
    (nx : ζ → SubInstrument Y Y (ζ × E)) (st : τ → E → SubInstrument Y Y (τ × O))
    (ob : ζ → O → SubInstrument Y Y ζ) (bad : τ → Bool) (P : τ → Prop)
    (hstep : ∀ t e p, P t → (st t e).branch p ≠ 0 → P p.1) (hbad : ∀ t, P t → bad t = false) :
    ∀ (n : ℕ) (c : ζ × τ), P c.2 → ∀ ρ : Matrix Y Y ℂ, ρ.PosSemidef →
      accept (gstop nx st ob bad n c) (badT bad) ρ = 0 := by
  intro n
  induction n with
  | zero => intro c hc ρ hρ; simp [gstop, accept_pure, badT, hbad _ hc, QTest.zero]
  | succ n ih =>
    intro c hc ρ hρ
    rw [accept_gstop_succ nx st ob bad _ n c hρ]
    have hρa : ∀ a, ((nx c.1).branch a ρ).PosSemidef :=
      fun a => (nx c.1).posSemidef_branch_apply a hρ
    have key : ∀ a p, (QTest.comp (if bad p.1 then SubInstrument.pure (a.1, p.1) else
        (ob a.1 p.2).bind fun z => gstop nx st ob bad n (z, p.1)) (badT bad)).toFun
          ((st c.2 a.2).branch p ((nx c.1).branch a ρ)) = 0 := by
      intro a p
      by_cases h0 : (st c.2 a.2).branch p = 0
      · simp [h0, QTest.comp, QTest.map_zero]
      · have hP := hstep _ _ _ hc h0
        have hX := (st c.2 a.2).posSemidef_branch_apply p (hρa a)
        simp only [hbad _ hP, Bool.false_eq_true, ↓reduceIte]
        change accept _ _ _ = 0
        rw [accept_bind_eq_tsum _ _ _ hX]
        exact (tsum_congr fun z => ih _ hP _ ((ob a.1 p.2).posSemidef_branch_apply z hX)).trans
          (by simp)
    simp [accept, key]

/-- Two step functions that agree on an invariant of the first give stopped joint runs with the
same acceptance from a state of the invariant. -/
theorem accept_gstop_congr_of_inv {Y ζ E O : Type} [Fintype Y]
    (nx : ζ → SubInstrument Y Y (ζ × E)) (st st' : τ → E → SubInstrument Y Y (τ × O))
    (ob : ζ → O → SubInstrument Y Y ζ) (bad : τ → Bool) (ψ : ζ × τ → QTest Y) (P : τ → Prop)
    (hstep : ∀ t e p, P t → (st t e).branch p ≠ 0 → P p.1)
    (heq : ∀ t e, P t → st t e = st' t e) :
    ∀ (n : ℕ) (c : ζ × τ), P c.2 → ∀ ρ : Matrix Y Y ℂ, ρ.PosSemidef →
      accept (gstop nx st ob bad n c) ψ ρ = accept (gstop nx st' ob bad n c) ψ ρ := by
  intro n
  induction n with
  | zero => intro c _ ρ _; rfl
  | succ n ih =>
    intro c hc ρ hρ
    rw [accept_gstop_succ nx st ob bad _ n c hρ, accept_gstop_succ nx st' ob bad _ n c hρ]
    refine tsum_congr fun a => ?_
    rw [← heq _ _ hc]
    refine tsum_congr fun p => ?_
    by_cases h0 : (st c.2 a.2).branch p = 0
    · simp [h0, QTest.map_zero]
    · have hP := hstep _ _ _ hc h0
      have hX := (st c.2 a.2).posSemidef_branch_apply p ((nx c.1).posSemidef_branch_apply a hρ)
      by_cases hb : bad p.1
      · simp only [hb, ↓reduceIte]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        change accept _ _ _ = accept _ _ _
        rw [accept_bind_eq_tsum _ _ _ hX, accept_bind_eq_tsum _ _ _ hX]
        exact tsum_congr fun z => ih _ hP _ ((ob a.1 p.2).posSemidef_branch_apply z hX)

/-- The acceptance after a framed classical draw followed by a continuation is the average of
the acceptances of the continuations. -/
theorem accept_liftP_frame_bind {D : ℕ} {α β : Type} (W₀ W₁ W₂ : Type) [Fintype W₀]
    [Fintype W₁] [Fintype W₂] (μ : PMF α)
    (k : α → SubInstrument (((Fin D × W₀) × W₁) × W₂) (((Fin D × W₀) × W₁) × W₂) β)
    (ψ : β → QTest (((Fin D × W₀) × W₁) × W₂))
    {X : Matrix (((Fin D × W₀) × W₁) × W₂) (((Fin D × W₀) × W₁) × W₂) ℂ} (hX : X.PosSemidef) :
    accept (((((liftP μ : CPComp D α).frame W₀).frame W₁).frame W₂).bind k) ψ X =
      ∑' a, μ a * accept (k a) ψ X := by
  have hm : ∀ a, (μ.map some) (some a) = μ a := fun a => by
    rw [PMF.map_apply]
    exact (tsum_eq_single a (fun b hb => by simp [hb.symm])).trans (by simp)
  have hb : ∀ a (Y' : Matrix (((Fin D × W₀) × W₁) × W₂) (((Fin D × W₀) × W₁) × W₂) ℂ),
      ((((liftP μ : CPComp D α).frame W₀).frame W₁).frame W₂).branch a Y' =
        (((μ a).toReal : ℝ) : ℂ) • Y' := by
    intro a Y'
    ext x y
    simp [DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply, liftP, sample_branch_apply,
      hm]
  rw [accept_bind_eq_tsum _ _ _ hX]
  refine tsum_congr fun a => ?_
  rw [hb]
  have h := (QTest.comp (k a) ψ).map_smul (μ a).toNNReal X hX
  rw [ENNReal.coe_toNNReal (PMF.apply_ne_top μ a)] at h
  exact h

/-- A flag that is `false` on an invariant of the steps of a system has mass `0` in the run of
every environment. -/
theorem flagMass_qFlagQ_eq_zero {H K ζ : Type} [Fintype H] [DecidableEq H] [Fintype K]
    [DecidableEq K] {d : ℕ} (S : QSys H τ E O d) (bad : τ → Bool) (P : τ → Prop)
    (h0 : P S.init) (hstep : ∀ t e p, P t → (S.step t e).branch p ≠ 0 → P p.1)
    (hbad : ∀ t, P t → bad t = false) (Z : QStratQ K ζ E O d) :
    flagMass (qFlagQ S bad Z) = 0 := by
  refine nonpos_iff_eq_zero.1 (flagMass_le_of_trace_one _ fun r ρ hρ htr => ?_)
  have hρ₁ := ((appendBasis Z.initReg).frame (Fin r)).posSemidef_branch_apply ()
    (((appendBasis S.initReg).frame (Fin r)).posSemidef_branch_apply () hρ)
  rw [ofReal_flag_eq S bad Z (Fin r) hρ]
  simp only [qstopQ, gstop_frame]
  refine le_of_eq (accept_gstop_badT_eq_zero _ _ _ bad P ?_ hbad _ _ h0 _ hρ₁)
  intro t e p ht hne
  exact hstep t e p ht (branch_ne_of_frame K _ p (branch_ne_of_frame (Fin r) _ p hne))

/-- A property of states that `setTab` keeps at the table it stores, and that the supports of
`cl` keep at the table of the state, is kept by every nonzero branch of `roStep`. -/
theorem roStep_branch_ne_tab (P : τ → Prop) (tab : τ → Option (Fin m → Fin n))
    (setTab : τ → (Fin m → Fin n) → τ) (cl : τ → E → (Fin m → Fin n) → PMF (τ × O))
    (htab : ∀ t H, tab t = none → tab (setTab t H) = some H)
    (hset : ∀ t H, tab t = none → P t → P (setTab t H))
    (hcl : ∀ t e H x, tab t = some H → P t → x ∈ (cl t e H).support → P x.1)
    (t : τ) (e : E ⊕ Unit) (p : τ × (O ⊕ Unit)) (ht : P t)
    (hp : (roStep (w := w) tab setTab cl t e).branch p ≠ 0) : P p.1 := by
  have hact : ∀ (t : τ) (H : Fin m → Fin n), tab t = some H → P t →
      (roAct (w := w) cl t H e).branch p ≠ 0 → P p.1 := by
    intro t H htab' ht hp
    cases e with
    | inl e =>
      obtain ⟨x, hx, hk⟩ := exists_of_bind_branch_ne hp
      have hx' := mem_support_of_liftP_branch hx
      rw [← eq_of_pure_branch_ne hk]
      exact hcl t e H x htab' ht hx'
    | inr u =>
      cases u
      obtain ⟨_, _, hk⟩ := exists_of_bind_branch_ne hp
      rw [← eq_of_pure_branch_ne hk]
      exact ht
  unfold roStep at hp
  split at hp
  · rename_i H hH
    exact hact _ _ hH ht hp
  · rename_i hH
    obtain ⟨H, _, hk⟩ := exists_of_bind_branch_ne hp
    exact hact _ _ (htab t H hH) (hset t H hH ht) hk

end Invariant

/-! ## Unitary channels on a framed register -/

section UnitaryFrame

/-- The unitary channel of `U`, framed by the register `R` and relabelled along `e`, is the
unitary channel of `U ⊗ 1` relabelled along `e`. -/
theorem relabel_frame_unitary {d d' : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (U : Matrix.unitaryGroup (Fin d) ℂ) (e : Fin d × R ≃ Fin d')
    (V : Matrix.unitaryGroup (Fin d') ℂ)
    (hV : (V : Matrix (Fin d') (Fin d') ℂ) =
      (Matrix.kroneckerMap (· * ·) (U : Matrix (Fin d) (Fin d) ℂ) (1 : Matrix R R ℂ)).submatrix
        e.symm e.symm) :
    relabel e ((CPComp.unitary U).frame R) = CPComp.unitary V := by
  refine DSubInstrument.ext (funext fun u => LinearMap.ext fun ρ => ?_)
  have hb : ∀ {k : ℕ} (W : Matrix.unitaryGroup (Fin k) ℂ),
      (CatCrypt.Quantum.UnitaryChannel.unitaryChannel W).branch u =
        MatrixMap.conj (W : Matrix (Fin k) (Fin k) ℂ) :=
    fun W => LinearMap.ext fun σ => by grind [unitaryChannel_branch_apply, MatrixMap.conj_apply]
  change ((MatrixMap.amplify ((CatCrypt.Quantum.UnitaryChannel.unitaryChannel U).branch u) R)
    (ρ.submatrix e e)).submatrix e.symm e.symm =
      (CatCrypt.Quantum.UnitaryChannel.unitaryChannel V).branch u ρ
  rw [hb, hb, MatrixMap.amplify_conj]
  simp only [MatrixMap.conj_apply]
  rw [← Matrix.submatrix_mul_equiv _ _ _ e.symm, ← Matrix.submatrix_mul_equiv _ _ _ e.symm]
  simp [hV]

end UnitaryFrame

/-! ## The forger of an environment -/

section Forger

variable {m n w c a T : ℕ} [NeZero n] {Msg PK SK Sig X Y ζ K : Type} [Fintype K]

/-- The work width of the forger: the work register of the environment, a scratch query
register, the memory of the environment and a reference register of dimension `r`. -/
abbrev forgerW (m n w κ r : ℕ) : ℕ := w * (m * n) * (κ * r)

/-- The pending part of an activation of the forger. -/
inductive FMode where
  /-- The start of a block: the next activation runs the environment. -/
  | idle
  /-- The query of the environment; its observation follows. -/
  | zq
  /-- A padding query; the environment then observes the public key. -/
  | key
  /-- A padding query; the environment then observes `err`. -/
  | err
  /-- A round; the environment then observes its decoded answer. -/
  | sign
  /-- A read of the verifier. -/
  | read
  /-- A padding query in the rest of a block. -/
  | pad
  deriving DecidableEq

/-- The pending parts of an activation of the forger form a finite type. -/
instance : Fintype FMode :=
  ⟨{.idle, .zq, .key, .err, .sign, .read, .pad}, fun x => by cases x <;> simp⟩

/-- The control state of the forger: the state of the environment, whether a key was generated,
the set of submitted messages, the number of signing requests, the recorded forgery, the
position in the block of the current activation of the environment, the verification being
read, the values read and the pending part of the activation. -/
abbrev ForgerSt (ζ Msg PK Sig : Type) (n T V : ℕ) : Type :=
  ζ × Bool × (Msg → Bool) × Fin (T + 1) × Option (Msg × Sig) × Fin (max V 1) ×
    Option (Msg × Sig × PK) × (Fin V → Option (Fin n)) × FMode

/-- The control state of the forger is finite when its components are. -/
example [Fintype ζ] [Fintype Msg] [DecidableEq Msg] [Fintype PK] [Fintype Sig] (V : ℕ) :
    Fintype (ForgerSt ζ Msg PK Sig n T V) :=
  inferInstance

/-- The register of the forger as the register of the environment beside its memory, and the
scratch query register beside the reference register. -/
def forgerEq (m n w r : ℕ) (K : Type) [Fintype K] :
    Fin (m * n * forgerW m n w (Fintype.card K) r) ≃
      (Fin (m * n * w) × K) × (Fin (m * n) × Fin r) :=
  (ancE m n (w * (m * n)) (Fintype.card K * r)).symm.trans <|
    finProdFinEquiv.symm.trans <|
      (((ancE m n w (m * n)).symm.trans finProdFinEquiv.symm).prodCongr
        (finProdFinEquiv.symm.trans ((Fintype.equivFin K).symm.prodCongr (Equiv.refl _)))).trans
        (Equiv.prodProdProdComm _ _ _ _)

/-- The register of the forger as the scratch query register beside the rest. -/
def scratchEq (m n w r : ℕ) (K : Type) [Fintype K] :
    Fin (m * n * forgerW m n w (Fintype.card K) r) ≃
      Fin (m * n) × ((Fin (m * n * w) × K) × Fin r) :=
  (forgerEq m n w r K).trans <| ((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans <|
    (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodComm _ _)

/-- The exchange of the query part of the register of the environment with the scratch query
register, on basis states. -/
def scratchSwapF (m n w r : ℕ) [NeZero n] (K : Type)
    (p : (Fin (m * n * w) × K) × (Fin (m * n) × Fin r)) :
    (Fin (m * n * w) × K) × (Fin (m * n) × Fin r) :=
  ((oracleIndex m n w (finProdFinEquiv.symm p.2.1, ((oracleIndex m n w).symm p.1.1).2), p.1.2),
    (finProdFinEquiv ((oracleIndex m n w).symm p.1.1).1, p.2.2))

/-- The exchange of the query register and the scratch register is an involution. -/
theorem scratchSwapF_involutive (m n w r : ℕ) [NeZero n] (K : Type) :
    Function.Involutive (scratchSwapF m n w r K) := by
  intro p
  simp only [scratchSwapF, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Prod.mk.eta]

/-- The exchange of the query register and the scratch register as a unitary channel on the
register of the forger. -/
def swapOp (m n w r : ℕ) [NeZero n] (K : Type) [Fintype K] :
    CPComp (m * n * forgerW m n w (Fintype.card K) r) Unit :=
  CPComp.unitary (permUnitary ((forgerEq m n w r K).trans
    (((scratchSwapF_involutive m n w r K).toPerm _).trans (forgerEq m n w r K).symm)))

/-- An operation of the environment with memory `K`, placed on the register of the forger. -/
def zPlace {m n w r : ℕ} {K : Type} [Fintype K] [DecidableEq K] {α : Type}
    (q : SubInstrument (Fin (m * n * w) × K) (Fin (m * n * w) × K) α) :
    CPComp (m * n * forgerW m n w (Fintype.card K) r) α :=
  relabel (forgerEq m n w r K).symm (q.frame (Fin (m * n) × Fin r))

/-- The preparation of the scratch query register at the point `x` with the value `0`. -/
def scratchPrep (m n w r : ℕ) (K : Type) [Fintype K] [DecidableEq K] [NeZero n] (x : Fin m) :
    CPComp (m * n * forgerW m n w (Fintype.card K) r) Unit :=
  relabel (scratchEq m n w r K).symm
    ((CPComp.prep (ketDM (finProdFinEquiv (x, (0 : Fin n))))).frame
      ((Fin (m * n * w) × K) × Fin r))

/-- The measurement of the computational basis of the scratch query register, with the value
register of the outcome as result. -/
def scratchRead (m n w r : ℕ) (K : Type) [Fintype K] [DecidableEq K] :
    CPComp (m * n * forgerW m n w (Fintype.card K) r) (Fin n) :=
  relabel (scratchEq m n w r K).symm
    (((basisMeas (m * n)).frame ((Fin (m * n * w) × K) × Fin r)).bind fun b =>
      SubInstrument.pure (finProdFinEquiv.symm b).2)

variable [DecidableEq Msg] [DecidableEq PK] [DecidableEq K]
variable {S : QROMSigV Msg PK SK Sig X Y} {eX : X ≃ Fin m} {eY : Y ≃ Fin n}

/-- The oracle on the register of the forger is the oracle on the register of the environment
beside the identity on the memory, the scratch query register and the reference register. -/
theorem oracleU_forgerW_val (H : Fin m → Fin n) (r : ℕ) :
    (oracleU m n (forgerW m n w (Fintype.card K) r) H : Matrix _ _ ℂ) =
      (Matrix.kroneckerMap (· * ·) (oracleU m n w H : Matrix (Fin (m * n * w)) _ ℂ)
        (1 : Matrix (K × (Fin (m * n) × Fin r)) (K × (Fin (m * n) × Fin r)) ℂ)).submatrix
        ((forgerEq m n w r K).trans (Equiv.prodAssoc _ _ _))
        ((forgerEq m n w r K).trans (Equiv.prodAssoc _ _ _)) := by
  ext i j
  obtain ⟨⟨⟨z, k⟩, s, t⟩, rfl⟩ := (forgerEq m n w r K).symm.surjective i
  obtain ⟨⟨⟨z', k'⟩, s', t'⟩, rfl⟩ := (forgerEq m n w r K).symm.surjective j
  have hf : ∀ (a b : ℕ) (p : Fin a × Fin b),
      (CatCrypt.Quantum.TensorProduct.finProdEquiv a b).symm (finProdFinEquiv p) = p :=
    fun _ _ p => finProdFinEquiv.symm_apply_apply p
  rw [oracleU_lift, oracleU_lift]
  simp only [Matrix.submatrix_apply, Equiv.trans_apply,
    Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, kr, forgerEq, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply, CatCrypt.Quantum.TensorProduct.kronecker_apply,
    CatCrypt.Quantum.TensorProduct.finProdEquiv,
    Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply, Equiv.refl_symm, Equiv.refl_apply]
  simp [Matrix.one_apply]
  simp_all
  split_ifs <;> simp_all

/-- The oracle on the register of the forger is the oracle on the register of the environment,
placed by `zPlace`. -/
theorem unitary_oracleU_forgerW (H : Fin m → Fin n) (r : ℕ) :
    CPComp.unitary (oracleU m n (forgerW m n w (Fintype.card K) r) H) =
      zPlace (r := r) ((CPComp.unitary (oracleU m n w H)).frame K) := by
  unfold zPlace
  rw [frame_frame, relabel_relabel]
  exact (relabel_frame_unitary _ _ _ (oracleU_forgerW_val H r)).symm

/-- The query permutation `(x, y) ↦ (x, y + H x)` on the scratch query register. -/
def scratchOraclePerm (m n : ℕ) [NeZero n] (H : Fin m → Fin n) : Equiv.Perm (Fin (m * n)) :=
  finProdFinEquiv.permCongr (stdOraclePerm H)

/-- Two unitary channels in sequence are the unitary channel of the product. -/
theorem unitary_qbind_unitary {d : ℕ} (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    CPComp.qbind (CPComp.unitary U) (fun _ => CPComp.unitary V) = CPComp.unitary (V * U) := by
  apply CPComp.ext
  simp [unitaryChannel_compose]

omit [DecidableEq K] in
/-- The oracle permutation of the register of the forger acts as the oracle permutation of the
register of the environment. -/
theorem oraclePerm_forgerEq (H : Fin m → Fin n) (r : ℕ) (z : Fin (m * n * w)) (k : K)
    (s : Fin (m * n)) (t : Fin r) :
    oraclePerm m n (forgerW m n w (Fintype.card K) r) H
        ((forgerEq m n w r K).symm ((z, k), (s, t))) =
      (forgerEq m n w r K).symm ((oraclePerm m n w H z, k), (s, t)) := by
  classical
  have h := congrFun (congrFun (oracleU_forgerW_val (w := w) (K := K) H r)
    ((forgerEq m n w r K).symm ((oraclePerm m n w H z, k), (s, t))))
    ((forgerEq m n w r K).symm ((z, k), (s, t)))
  rw [oracleU_eq_permUnitary, oracleU_eq_permUnitary] at h
  simp [permUnitary_apply] at h
  grind

omit [DecidableEq K] in
/-- The exchange, the oracle and the exchange act on the register of the forger as the query
permutation on the scratch query register. -/
theorem swap_oracle_swap_apply (H : Fin m → Fin n) (r : ℕ) (c : Fin (m * n))
    (ω : (Fin (m * n * w) × K) × Fin r) :
    let sw : Equiv.Perm (Fin (m * n * forgerW m n w (Fintype.card K) r)) :=
      (forgerEq m n w r K).trans (((scratchSwapF_involutive m n w r K).toPerm _).trans
        (forgerEq m n w r K).symm)
    sw (oraclePerm m n (forgerW m n w (Fintype.card K) r) H (sw ((scratchEq m n w r K).symm
      (c, ω)))) = (scratchEq m n w r K).symm (scratchOraclePerm m n H c, ω) := by
  intro sw
  obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective c
  obtain ⟨⟨z, k⟩, t⟩ := ω
  obtain ⟨⟨⟨xq, yq⟩, zw⟩, rfl⟩ := (oracleIndex m n w).surjective z
  simp [sw, scratchEq, scratchSwapF, scratchOraclePerm, oraclePerm_forgerEq,
    Equiv.permCongr_apply]

omit [DecidableEq K] in
/-- The exchange, a query and the exchange are the query on the scratch query register. -/
theorem swap_oracle_swap (H : Fin m → Fin n) (r : ℕ) :
    CPComp.qbind (swapOp m n w r K) (fun _ =>
      CPComp.qbind (CPComp.unitary (oracleU m n (forgerW m n w (Fintype.card K) r) H))
        fun _ => swapOp m n w r K) =
      relabel (scratchEq m n w r K).symm
        ((CPComp.unitary (permUnitary (scratchOraclePerm m n H))).frame
          ((Fin (m * n * w) × K) × Fin r)) := by
  classical
  unfold swapOp
  have hO : oracleU m n (forgerW m n w (Fintype.card K) r) H =
      permUnitary (oraclePerm m n (forgerW m n w (Fintype.card K) r) H) :=
    Subtype.ext (oracleU_eq_permUnitary _ _ _ H)
  rw [unitary_qbind_unitary, unitary_qbind_unitary, hO, permUnitary_mul, permUnitary_mul]
  refine (relabel_frame_unitary _ _ _ ?_).symm
  ext i j
  obtain ⟨⟨c, ω⟩, rfl⟩ := (scratchEq m n w r K).symm.surjective i
  obtain ⟨⟨c', ω'⟩, rfl⟩ := (scratchEq m n w r K).symm.surjective j
  have hP := swap_oracle_swap_apply (w := w) (K := K) H r c' ω'
  simp only [Equiv.trans_apply, Function.Involutive.coe_toPerm] at hP
  rw [permUnitary_apply]
  simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, Function.Involutive.coe_toPerm, hP,
    Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  rw [permUnitary_apply]
  grind

/-- On the scratch query register: the preparation at `(x, 0)`, the query and the measurement of
the computational basis give the value `H x` and leave the basis state `(x, H x)`. -/
theorem prep_query_read (H : Fin m → Fin n) (x : Fin m) :
    CPComp.qbind (CPComp.prep (ketDM (finProdFinEquiv (x, (0 : Fin n))))) (fun _ =>
      CPComp.qbind (CPComp.unitary (permUnitary (scratchOraclePerm m n H))) fun _ =>
        CPComp.qbind (basisMeas (m * n)) fun b => CPComp.qpure (finProdFinEquiv.symm b).2) =
      CPComp.qbind (CPComp.prep (ketDM (finProdFinEquiv (x, H x)))) fun _ =>
        CPComp.qpure (H x) := by
  refine DSubInstrument.ext (funext fun v => LinearMap.ext fun ρ => ?_)
  classical
  have hp : ∀ (a : Fin (m * n)) (M : Matrix (Fin (m * n)) (Fin (m * n)) ℂ),
      (CPComp.prep (ketDM a)).branch default M = M.trace • diagB fun j => decide (j = a) := by
    intro a M
    rfl
  have hpure : ∀ (a : Fin n) (M : Matrix (Fin (m * n)) (Fin (m * n)) ℂ),
      (CPComp.qpure (d := m * n) a).branch v M = if v = a then M else 0 := by
    intro a M
    by_cases h : v = a
    · subst h
      simp [CPComp.qpure, SubInstrument.pure]
    · simp [CPComp.qpure, SubInstrument.pure, h]
  have hu : ∀ M : Matrix (Fin (m * n)) (Fin (m * n)) ℂ,
      (CPComp.unitary (permUnitary (scratchOraclePerm m n H))).branch default M =
        (permUnitary (scratchOraclePerm m n H) : Matrix _ _ ℂ) * M *
          (permUnitary (scratchOraclePerm m n H) : Matrix _ _ ℂ)ᴴ := by
    intro M
    exact unitaryChannel_branch_apply _ _
  have hb : ∀ (b : Fin (m * n)) (M : Matrix (Fin (m * n)) (Fin (m * n)) ℂ),
      (basisMeas (m * n)).branch b M =
        (diagB fun i => decide (i = b)) * M * (diagB fun i => decide (i = b))ᴴ := by
    intro b M
    rfl
  simp only [CPComp.qbind, DSubInstrument.branch_bind_apply_univ,
    Fintype.sum_unique, LinearMap.comp_apply, LinearMap.sum_apply]
  simp only [hp, hu, hb, hpure, Matrix.mul_smul, Matrix.smul_mul]
  have hσ : scratchOraclePerm m n H (finProdFinEquiv (x, (0 : Fin n))) =
      finProdFinEquiv (x, H x) := by
    simp [scratchOraclePerm, Equiv.permCongr_apply]
  have hD : ∀ a : Fin (m * n),
      (permUnitary (scratchOraclePerm m n H) : Matrix _ _ ℂ) *
          (diagB fun j => decide (j = a)) *
          (permUnitary (scratchOraclePerm m n H) : Matrix _ _ ℂ)ᴴ =
        diagB fun j => decide (j = scratchOraclePerm m n H a) := by
    intro a
    unfold diagB
    rw [permUnitary_conj_diagonal]
    congr 1
    funext k
    simp [Equiv.symm_apply_eq]
  have hdd : ∀ i t : Fin (m * n),
      (diagB fun j => decide (j = i)) * (diagB fun j => decide (j = t)) *
        (diagB fun j => decide (j = i))ᴴ = if i = t then diagB fun j => decide (j = t) else 0 := by
    intro i t
    unfold diagB
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    split_ifs with h
    · subst h
      congr 1
      funext k
      split_ifs <;> simp_all
    · rw [← Matrix.diagonal_zero]
      congr 1
      funext k
      split_ifs <;> simp_all
  simp only [hD, hσ, hdd]
  rw [Finset.sum_eq_single (finProdFinEquiv (x, H x))]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **A read on the scratch register.** The preparation of the scratch register at the point
`x`, the exchange, a query, the exchange and the measurement of the scratch register give the
value `H x` with certainty, and leave the scratch register at the basis state `(x, H x)`. -/
theorem scratch_query_read (H : Fin m → Fin n) (r : ℕ) (x : Fin m) :
    CPComp.qbind (scratchPrep m n w r K x) (fun _ => CPComp.qbind (swapOp m n w r K) fun _ =>
      CPComp.qbind (CPComp.unitary (oracleU m n (forgerW m n w (Fintype.card K) r) H)) fun _ =>
        CPComp.qbind (swapOp m n w r K) fun _ => scratchRead m n w r K) =
      CPComp.qbind (relabel (scratchEq m n w r K).symm
        ((CPComp.prep (ketDM (finProdFinEquiv (x, H x)))).frame ((Fin (m * n * w) × K) × Fin r)))
        fun _ => CPComp.qpure (H x) := by
  have hS := swap_oracle_swap (w := w) (K := K) H r
  have hQ := prep_query_read H x
  calc _ = CPComp.qbind (scratchPrep m n w r K x) (fun _ =>
        CPComp.qbind (CPComp.qbind (swapOp m n w r K) (fun _ =>
          CPComp.qbind (CPComp.unitary (oracleU m n (forgerW m n w (Fintype.card K) r) H))
            fun _ => swapOp m n w r K)) fun _ => scratchRead m n w r K) := by
        simp only [CPComp.qbind_assoc]
    _ = relabel (scratchEq m n w r K).symm ((CPComp.qbind
        (CPComp.prep (ketDM (finProdFinEquiv (x, (0 : Fin n))))) (fun _ =>
          CPComp.qbind (CPComp.unitary (permUnitary (scratchOraclePerm m n H))) fun _ =>
            CPComp.qbind (basisMeas (m * n)) fun b =>
              CPComp.qpure (finProdFinEquiv.symm b).2)).frame ((Fin (m * n * w) × K) × Fin r)) := by
        rw [hS]
        simp only [scratchPrep, scratchRead, CPComp.qbind, CPComp.qpure, SubInstrument.frame_bind,
          relabel_bind, SubInstrument.frame_pure, relabel_pure]
    _ = _ := by
        rw [hQ]
        simp only [CPComp.qbind, CPComp.qpure, SubInstrument.frame_bind, relabel_bind,
          SubInstrument.frame_pure, relabel_pure]

/-- The values read so far in a block. -/
def readAcc {V : ℕ} (vals : Fin V → Option (Fin n)) : List (Fin n) :=
  (List.ofFn vals).filterMap id

/-- The position and pending part after an activation that completes a part of a block: the
next position with a padding query, or the start of the next block. -/
def blockAdv {V : ℕ} (pos : Fin (max V 1)) : Fin (max V 1) × FMode :=
  if h : pos.val + 1 < max V 1 then (⟨pos.val + 1, h⟩, .pad) else (⟨0, by omega⟩, .idle)

/-- The next event of the forger: a padding query after a recorded forgery; at the start of a
block an activation of the environment and its translation; a read of the verifier at the
position of a read; a padding query elsewhere. -/
def forgerNext (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w)) (r : ℕ)
    (s : ForgerSt ζ Msg PK Sig n T R.V) :
    CPComp (m * n * forgerW m n w (Fintype.card K) r)
      (ForgerSt ζ Msg PK Sig n T R.V × QROMEvent c) :=
  let pad (s' : ForgerSt ζ Msg PK Sig n T R.V) :=
    CPComp.qbind (swapOp m n w r K) fun _ => CPComp.qpure (s', QROMEvent.query)
  match s with
  | (z, key, sub, cnt, rec, pos, ver, vals, md) =>
    if rec.isSome then pad s else
    match md with
    | .idle => CPComp.qbind (zPlace (r := r) (Z.next z)) fun p =>
      match p.2 with
      | .inr () => CPComp.qpure ((p.1, key, sub, cnt, rec, pos, ver, vals, .zq), .query)
      | .inl .keyGen => pad (p.1, true, sub, cnt, rec, pos, ver, vals, .key)
      | .inl (.sign μ) =>
        if key then
          if h : cnt.val < T then
            CPComp.qpure ((p.1, key, Function.update sub μ true, ⟨cnt.val + 1, by omega⟩, rec,
              pos, ver, vals, .sign), .round (eQ (μ, ⟨cnt.val, h⟩)))
          else pad (p.1, key, sub, cnt, rec, pos, ver, vals, .err)
        else pad (p.1, key, sub, cnt, rec, pos, ver, vals, .err)
      | .inl (.verify μ σ vk) =>
        if key then
          let s' : ForgerSt ζ Msg PK Sig n T R.V :=
            (p.1, key, sub, cnt, rec, ⟨0, by omega⟩, some (μ, σ, vk), fun _ => none, .read)
          if 0 < R.V then
            CPComp.qbind (scratchPrep m n w r K (R.key vk μ σ [])) fun _ => pad s'
          else pad s'
        else pad (p.1, key, sub, cnt, rec, pos, ver, vals, .err)
    | .read =>
      match ver with
      | some (μ, σ, vk) =>
        if pos.val < R.V then
          CPComp.qbind (scratchPrep m n w r K (R.key vk μ σ (readAcc vals))) fun _ => pad s
        else pad s
      | none => pad s
    | _ => pad s

/-- The observation of an output by the forger: the exchange back after a padding query or a
read; the observation of the environment at the answer of the real signer; at the end of the
reads of a verification, the record of a forgery or the observation of the result. -/
def forgerObs (R : VerifyReads S eX eY) (eA : Option Sig ≃ Fin a)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w)) (r : ℕ)
    (pk : PK) (s : ForgerSt ζ Msg PK Sig n T R.V) (o : QROMOut a) :
    CPComp (m * n * forgerW m n w (Fintype.card K) r) (ForgerSt ζ Msg PK Sig n T R.V) :=
  let back (k : CPComp (m * n * forgerW m n w (Fintype.card K) r)
      (ForgerSt ζ Msg PK Sig n T R.V)) := CPComp.qbind (swapOp m n w r K) fun _ => k
  match s with
  | (z, key, sub, cnt, rec, pos, ver, vals, md) =>
    let obsZ (out : SigOut PK Sig ⊕ Unit) :=
      CPComp.qbind (zPlace (r := r) (Z.obs z out)) fun z' =>
        CPComp.qpure (z', key, sub, cnt, rec, (blockAdv pos).1, ver, vals, (blockAdv pos).2)
    if rec.isSome then back (CPComp.qpure s) else
    match md with
    | .zq => obsZ (.inr ())
    | .key => back (obsZ (.inl (.vk pk)))
    | .err => back (obsZ (.inl .err))
    | .sign =>
      match o with
      | .answer x => obsZ (.inl (sigOut (eA.symm x)))
      | .done => obsZ (.inl .err)
    | .pad => back (CPComp.qpure
        (z, key, sub, cnt, rec, (blockAdv pos).1, ver, vals, (blockAdv pos).2))
    | .read =>
      match ver with
      | some (μ, σ, vk) =>
        let fin (vals' : Fin R.V → Option (Fin n)) :
            CPComp (m * n * forgerW m n w (Fintype.card K) r) (ForgerSt ζ Msg PK Sig n T R.V) :=
          if h : pos.val + 1 < max R.V 1 then
            CPComp.qpure (z, key, sub, cnt, rec, ⟨pos.val + 1, h⟩, ver, vals', .read)
          else
            let b := R.test vk μ σ (readAcc vals')
            if vk = pk ∧ sub μ = false ∧ b = true then
              CPComp.qpure (z, key, sub, cnt, some (μ, σ), ⟨0, by omega⟩, none, vals', .idle)
            else
              CPComp.qbind (zPlace (r := r) (Z.obs z (.inl (.result b)))) fun z' =>
                CPComp.qpure (z', key, sub, cnt, rec, ⟨0, by omega⟩, none, fun _ => none, .idle)
        back <| if hp : pos.val < R.V then
            CPComp.qbind (scratchRead m n w r K) fun v =>
              fin (Function.update vals ⟨pos.val, hp⟩ (some v))
          else fin vals
      | none => back (CPComp.qpure s)
    | .idle => back (CPComp.qpure s)

/-- **The forger of the environment `Z`** at the reference dimension `r` and the public key
`pk`. An activation of `Z` is a block of `max R.V 1` activations: key generation is answered by
`pk`, the `j`-th signing request by a round at the tag `j`, a query by a query on the register
of `Z`, and a verification by the `R.V` reads of the verifier on the scratch query register.
The first pair accepted under `pk` on a message never submitted is recorded; after the record
and at the other positions of a block the forger queries the scratch register. -/
def forger (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w)) (r : ℕ)
    (pk : PK) :
    QStrat (ForgerSt ζ Msg PK Sig n T R.V) (QROMEvent c) (QROMOut a)
      (m * n * forgerW m n w (Fintype.card K) r) where
  rounds := Z.rounds * max R.V 1
  init := (Z.init, false, fun _ => false, 0, none, ⟨0, by omega⟩, none, fun _ => none, .idle)
  next := forgerNext R eQ Z r
  obs := forgerObs R eA Z r pk

/-- The acceptance probability of a bind is monotone in the accepting traces of its continuations
at the outcomes whose branch is nonzero at a positive semidefinite input. -/
theorem prTrue_qbind_mono_of_branch_ne {d : ℕ} {α : Type} (C : CPComp d α)
    (F G : α → CPComp d Bool) (P : α → Prop)
    (hP : ∀ x (M : Matrix (Fin d) (Fin d) ℂ), M.PosSemidef → C.toQComp.branch x M ≠ 0 → P x)
    (h : ∀ x, P x → ∀ (M : Matrix (Fin d) (Fin d) ℂ), M.PosSemidef →
      ((F x).toQComp.branch true M).trace.re ≤ ((G x).toQComp.branch true M).trace.re)
    (ρ : DensityMatrix d) : (CPComp.qbind C F).prTrue ρ ≤ (CPComp.qbind C G).prTrue ρ := by
  rw [← CPComp.bind_eq_qbind, ← CPComp.bind_eq_qbind, CPComp.prTrue_bind, CPComp.prTrue_bind]
  refine tsum_le_tsum fun x => ?_
  by_cases h0 : C.toQComp.branch x ρ.val = 0
  · simp_all
  · exact ENNReal.ofReal_le_ofReal
      (h x (hP x _ ρ.psd h0) _ (C.toQComp.branch_psd x ρ.val ρ.psd))

/-- The run of the logged forger of `Z` at the key pair `ks` against the challenger with fresh
coins at the table `H`, from the initial states, for all activations of the forger. -/
def forgerRun (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w)) (r : ℕ)
    (ks : PK × SK) (H : Fin m → Fin n) :
    CPComp (m * n * forgerW m n w (Fintype.card K) r)
      ((ForgerSt ζ Msg PK Sig n T R.V × List (Fin c)) × SignerState c a) :=
  cloop (coinStep (w := forgerW m n w (Fintype.card K) r) H eQ eA (S.sign (hashOf eX eY H) ks.2))
    (loggedStrat (forger R eQ eA Z r ks.1)) (Z.rounds * max R.V 1)
    (((forger R eQ eA Z r ks.1).init, []), ((fun _ => none), Z.rounds))

/-- The start of a block is not a read. -/
theorem FMode.idle_ne_read : FMode.idle ≠ FMode.read := by decide

/-- The pending part after the completion of a part of a block is not a read. -/
theorem blockAdv_snd_ne_read {V : ℕ} (pos : Fin (max V 1)) : (blockAdv pos).2 ≠ .read := by
  unfold blockAdv
  split <;> simp

/-- Every outcome at a nonzero branch of `C` satisfies `P`. -/
def BranchSupp {d : ℕ} {α : Type} (C : CPComp d α) (P : α → Prop) : Prop :=
  ∀ x, C.branch x ≠ 0 → P x

/-- The outcome of `qpure a` is `a`. -/
theorem branchSupp_qpure {d : ℕ} {α : Type} {x : α} {P : α → Prop} (h : P x) :
    BranchSupp (CPComp.qpure (d := d) x) P := fun _ hy => eq_of_pure_branch_ne hy ▸ h

/-- The outcomes of a bind are outcomes of its continuations. -/
theorem branchSupp_qbind {d : ℕ} {α β : Type} {C : CPComp d α} {f : α → CPComp d β}
    {P : β → Prop} (h : ∀ x, BranchSupp (f x) P) : BranchSupp (CPComp.qbind C f) P := by
  intro y hy
  obtain ⟨x, -, hx⟩ := exists_of_bind_branch_ne hy
  exact h x y hx

/-- The outcomes of a bind are outcomes of its continuations at outcomes of its first part. -/
theorem branchSupp_qbind_of {d : ℕ} {α β : Type} {C : CPComp d α} {f : α → CPComp d β}
    {Q : α → Prop} {P : β → Prop} (hC : BranchSupp C Q) (h : ∀ x, Q x → BranchSupp (f x) P) :
    BranchSupp (CPComp.qbind C f) P := by
  intro y hy
  obtain ⟨x, hx₁, hx₂⟩ := exists_of_bind_branch_ne hy
  exact h x (hC x hx₁) y hx₂

/-- One activation of the joint run `cloop`. -/
def cstep {τ' E O : Type} {d : ℕ} (st : τ' → E → CPComp d (τ' × O)) (Z : QStrat ζ E O d)
    (q : ζ × τ') : CPComp d (ζ × τ') :=
  CPComp.qbind (Z.next q.1) fun x => CPComp.qbind (st q.2 x.2) fun p =>
    CPComp.qbind (Z.obs x.1 p.2) fun z => CPComp.qpure (z, p.1)

/-- The run of `n + 1` activations is one activation followed by the run of `n`. -/
theorem cloop_succ_eq {τ' E O : Type} {d : ℕ} (st : τ' → E → CPComp d (τ' × O))
    (Z : QStrat ζ E O d) (k : ℕ) (q : ζ × τ') :
    cloop st Z (k + 1) q = CPComp.qbind (cstep st Z q) (cloop st Z k) := by
  simp only [cloop, cstep, CPComp.qbind_assoc, CPComp.qpure_qbind]

/-- A property that every activation keeps holds at every outcome of the joint run. -/
theorem branchSupp_cloop {τ' E O : Type} {d : ℕ} (st : τ' → E → CPComp d (τ' × O))
    (Z : QStrat ζ E O d) (P : ζ × τ' → Prop) (hstep : ∀ q, P q → BranchSupp (cstep st Z q) P) :
    ∀ k q, P q → BranchSupp (cloop st Z k q) P := by
  intro k
  induction k with
  | zero => intro q hq; exact branchSupp_qpure hq
  | succ k ih =>
    intro q hq
    rw [cloop_succ_eq]
    exact branchSupp_qbind_of (hstep q hq) fun q' hq' => ih q' hq'

omit [NeZero n] in
/-- Setting the first unset value appends it to the values read. -/
theorem readAcc_update {V : ℕ} (vals : Fin V → Option (Fin n)) (i : Fin V)
    (hv : ∀ j : Fin V, i.val ≤ j.val → vals j = none) (v : Fin n) :
    readAcc (Function.update vals i (some v)) = readAcc vals ++ [v] := by
  induction V with
  | zero => exact i.elim0
  | succ V ih =>
    cases i using Fin.cases with
    | zero =>
      have h0 : ∀ j : Fin (V + 1), vals j = none := fun j => hv j (Nat.zero_le _)
      have h1 : ∀ j : Fin V, vals j.succ = none := fun j => h0 j.succ
      simp [readAcc, List.ofFn_succ, h0, Fin.succ_ne_zero]
    | succ i' =>
      have h := ih (fun j => vals j.succ) i' (fun j hj => hv j.succ (by simp; omega))
      have he : (fun j : Fin V => Function.update vals i'.succ (some v) j.succ) =
          Function.update (fun j => vals j.succ) i' (some v) := by
        funext j
        simp [Function.update_apply, Fin.succ_inj]
      simp only [readAcc] at h ⊢
      rw [List.ofFn_succ, List.ofFn_succ, he, Function.update_of_ne (Fin.succ_ne_zero i').symm]
      rw [List.filterMap_cons, List.filterMap_cons, h]
      cases vals 0 <;> rfl

/-- `scratch_query_read` followed by a continuation. -/
theorem scratch_query_read_bind {β : Type} (H : Fin m → Fin n) (r : ℕ) (x : Fin m)
    (k : Fin n → CPComp (m * n * forgerW m n w (Fintype.card K) r) β) :
    CPComp.qbind (scratchPrep m n w r K x) (fun _ => CPComp.qbind (swapOp m n w r K) fun _ =>
      CPComp.qbind (CPComp.unitary (oracleU m n (forgerW m n w (Fintype.card K) r) H)) fun _ =>
        CPComp.qbind (swapOp m n w r K) fun _ => CPComp.qbind (scratchRead m n w r K) k) =
      CPComp.qbind (relabel (scratchEq m n w r K).symm
        ((CPComp.prep (ketDM (finProdFinEquiv (x, H x)))).frame ((Fin (m * n * w) × K) × Fin r)))
        fun _ => k (H x) := by
  have h := congrArg (fun X => CPComp.qbind X k) (scratch_query_read (w := w) (K := K) H r x)
  simpa only [CPComp.qbind_assoc, CPComp.qpure_qbind] using h

/-- The invariant of the logged forger at the public key `pk` and the table `H`: every logged
round is at a submitted message; a recorded pair is at a message never submitted and verifies;
during the reads of a verification the values read are the values of the chain of reads so far,
and the later values are unset. -/
def FInv (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c) (pk : PK) (H : Fin m → Fin n) :
    ForgerSt ζ Msg PK Sig n T R.V × List (Fin c) → Prop
  | ((_, _, sub, _, rec, pos, ver, vals, md), l) =>
    (∀ y ∈ l, sub (eQ.symm y).1 = true) ∧
    (∀ μ σ, rec = some (μ, σ) → sub μ = false ∧ S.verify (hashOf eX eY H) pk μ σ = true) ∧
    (md = .read → ∃ μ σ vk, ver = some (μ, σ, vk) ∧
      (∀ i : Fin R.V, pos.val ≤ i.val → vals i = none) ∧
      readAcc vals = readChain H (R.key vk μ σ) pos.val [])

omit [NeZero n] [DecidableEq Msg] [DecidableEq PK] in
/-- The invariant holds outside the reads when no pair is recorded. -/
theorem finv_of_ne_read (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c) (pk : PK)
    (H : Fin m → Fin n) {z : ζ} {key : Bool} {sub : Msg → Bool} {cnt : Fin (T + 1)}
    {pos : Fin (max R.V 1)} {ver : Option (Msg × Sig × PK)} {vals : Fin R.V → Option (Fin n)}
    {md : FMode} {l : List (Fin c)} (hlog : ∀ y ∈ l, sub (eQ.symm y).1 = true)
    (hmd : md ≠ .read) :
    FInv R eQ pk H ((z, key, sub, cnt, none, pos, ver, vals, md), l) := by
  simp only [FInv]
  exact ⟨hlog, by simp, fun h => absurd h hmd⟩

/-- A round at a submitted message keeps the log at submitted messages. -/
theorem log_cons_update (eQ : Msg × Fin T ≃ Fin c) {sub : Msg → Bool} {l : List (Fin c)}
    (hlog : ∀ y ∈ l, sub (eQ.symm y).1 = true) (μ : Msg) (j : Fin T) :
    ∀ y ∈ eQ (μ, j) :: l, Function.update sub μ true (eQ.symm y).1 = true := by
  grind [Function.update_apply]

omit [NeZero n] in
/-- No value is read before the first read. -/
theorem readAcc_none {V : ℕ} : readAcc (fun _ : Fin V => (none : Option (Fin n))) = [] := by
  simp [readAcc]

/-- A position that is not a read is the last position of a block. -/
theorem not_succ_lt_max {V p : ℕ} (hp : ¬ p < V) : ¬ p + 1 < max V 1 := by
  grind

omit [NeZero n] [DecidableEq Msg] [DecidableEq PK] in
/-- A read at the point of the chain so far extends the chain. -/
theorem readAcc_step (R : VerifyReads S eX eY) (H : Fin m → Fin n) {μ : Msg} {σ : Sig} {vk : PK}
    {vals : Fin R.V → Option (Fin n)} (pos : ℕ) (hp : pos < R.V)
    (hnone : ∀ i : Fin R.V, pos ≤ i.val → vals i = none)
    (hacc : readAcc vals = readChain H (R.key vk μ σ) pos []) (x : Fin m)
    (hx : x = R.key vk μ σ (readAcc vals)) :
    readAcc (Function.update vals ⟨pos, hp⟩ (some (H x))) =
      readChain H (R.key vk μ σ) (pos + 1) [] := by
  rw [readAcc_update vals ⟨pos, hp⟩ hnone, readChain_succ, hx, hacc]

omit [NeZero n] [DecidableEq Msg] [DecidableEq PK] in
/-- The invariant after a read that is not the last of a verification. -/
theorem finv_read_next (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c) (pk : PK)
    (H : Fin m → Fin n) {z : ζ} {key : Bool} {sub : Msg → Bool} {cnt : Fin (T + 1)}
    {μ : Msg} {σ : Sig} {vk : PK} {vals : Fin R.V → Option (Fin n)} {l : List (Fin c)}
    (pos : ℕ) (hp : pos < R.V) (hp' : pos + 1 < max R.V 1)
    (hlog : ∀ y ∈ l, sub (eQ.symm y).1 = true)
    (hnone : ∀ i : Fin R.V, pos ≤ i.val → vals i = none)
    (hacc : readAcc vals = readChain H (R.key vk μ σ) pos []) (x : Fin m)
    (hx : x = R.key vk μ σ (readAcc vals)) :
    FInv R eQ pk H ((z, key, sub, cnt, none, ⟨pos + 1, hp'⟩, some (μ, σ, vk),
      Function.update vals ⟨pos, hp⟩ (some (H x)), .read), l) := by
  simp only [FInv]
  refine ⟨hlog, by simp, fun _ => ⟨μ, σ, vk, rfl, ?_, ?_⟩⟩
  · grind
  · exact readAcc_step R H pos hp hnone hacc x hx

omit [NeZero n] [DecidableEq Msg] [DecidableEq PK] in
/-- The invariant after the record of a pair that the last read accepts. -/
theorem finv_record (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c) (pk : PK)
    (H : Fin m → Fin n) {z : ζ} {key : Bool} {sub : Msg → Bool} {cnt : Fin (T + 1)}
    {μ : Msg} {σ : Sig} {vk : PK} {vals : Fin R.V → Option (Fin n)} {l : List (Fin c)}
    {pos : Fin (max R.V 1)} {ver : Option (Msg × Sig × PK)}
    (hlog : ∀ y ∈ l, sub (eQ.symm y).1 = true)
    (hacc : readAcc vals = readChain H (R.key vk μ σ) R.V [])
    (hw : vk = pk ∧ sub μ = false ∧ R.test vk μ σ (readAcc vals) = true) :
    FInv R eQ pk H ((z, key, sub, cnt, some (μ, σ), pos, ver, vals, .idle), l) := by
  simp only [FInv]
  refine ⟨hlog, ?_, by simp⟩
  grind only [VerifyReads.verify_eq]

omit [NeZero n] [DecidableEq Msg] [DecidableEq PK] in
/-- The invariant after the record of a pair that the last read accepts. -/
theorem finv_record_step (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c) (pk : PK)
    (H : Fin m → Fin n) {z : ζ} {key : Bool} {sub : Msg → Bool} {cnt : Fin (T + 1)}
    {μ : Msg} {σ : Sig} {vk : PK} {vals : Fin R.V → Option (Fin n)} {l : List (Fin c)}
    {p₀ : Fin (max R.V 1)} {ver : Option (Msg × Sig × PK)}
    (pos : ℕ) (hp : pos < R.V) (hp' : ¬ pos + 1 < max R.V 1)
    (hlog : ∀ y ∈ l, sub (eQ.symm y).1 = true)
    (hnone : ∀ i : Fin R.V, pos ≤ i.val → vals i = none)
    (hacc : readAcc vals = readChain H (R.key vk μ σ) pos []) (x : Fin m)
    (hx : x = R.key vk μ σ (readAcc vals))
    (hw : vk = pk ∧ sub μ = false ∧
      R.test vk μ σ (readAcc (Function.update vals ⟨pos, hp⟩ (some (H x)))) = true) :
    FInv R eQ pk H ((z, key, sub, cnt, some (μ, σ), p₀, ver,
      Function.update vals ⟨pos, hp⟩ (some (H x)), .idle), l) := by
  refine finv_record R eQ pk H hlog ?_ hw
  rw [readAcc_step R H pos hp hnone hacc x hx]
  congr 1
  grind

omit [NeZero n] [DecidableEq Msg] [DecidableEq PK] in
/-- The invariant after the record of a pair accepted with no read left. -/
theorem finv_record_end (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c) (pk : PK)
    (H : Fin m → Fin n) {z : ζ} {key : Bool} {sub : Msg → Bool} {cnt : Fin (T + 1)}
    {μ : Msg} {σ : Sig} {vk : PK} {vals : Fin R.V → Option (Fin n)} {l : List (Fin c)}
    {p₀ : Fin (max R.V 1)} {ver : Option (Msg × Sig × PK)} {pos : ℕ}
    (hp : ¬ pos < R.V) (hpos : pos < max R.V 1) (hlog : ∀ y ∈ l, sub (eQ.symm y).1 = true)
    (hacc : readAcc vals = readChain H (R.key vk μ σ) pos [])
    (hw : vk = pk ∧ sub μ = false ∧ R.test vk μ σ (readAcc vals) = true) :
    FInv R eQ pk H ((z, key, sub, cnt, some (μ, σ), p₀, ver, vals, .idle), l) := by
  refine finv_record R eQ pk H hlog ?_ hw
  rw [hacc]
  congr 1
  grind

/-- **The invariant of the forger is kept by an activation.** -/
theorem cstep_forger_inv (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w)) (r : ℕ)
    (ks : PK × SK) (H : Fin m → Fin n)
    (q : (ForgerSt ζ Msg PK Sig n T R.V × List (Fin c)) × SignerState c a)
    (hq : FInv R eQ ks.1 H q.1) :
    BranchSupp (cstep (coinStep (w := forgerW m n w (Fintype.card K) r) H eQ eA
      (S.sign (hashOf eX eY H) ks.2)) (loggedStrat (forger R eQ eA Z r ks.1)) q)
      (fun q' => FInv R eQ ks.1 H q'.1) := by
  obtain ⟨⟨⟨z, key, sub, cnt, rec, pos, ver, vals, md⟩, l⟩, ss⟩ := q
  obtain ⟨hlog, hrec, hread⟩ := hq
  simp only [cstep, loggedStrat, forger, CPComp.qbind_assoc, CPComp.qpure_qbind]
  by_cases hr : rec.isSome
  · simp only [forgerNext, forgerObs, hr, ↓reduceIte, coinStep, CPComp.qbind_assoc,
      CPComp.qpure_qbind]
    repeat' (first
      | (simp only [logEvent])
      | refine branchSupp_qbind fun _ => ?_
      | refine branchSupp_qpure ?_)
    exact ⟨hlog, hrec, hread⟩
  · have hr0 : rec = none := Option.not_isSome_iff_eq_none.1 hr
    subst hr0
    cases md
    case read =>
      obtain ⟨μ, σ, vk, rfl, hnone, hacc⟩ := hread rfl
      by_cases hp : pos.val < R.V
      · simp only [forgerNext, forgerObs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          ↓reduceDIte, coinStep, CPComp.qbind_assoc, CPComp.qpure_qbind, hp]
        rw [scratch_query_read_bind]
        refine branchSupp_qbind fun _ => ?_
        repeat' (first
          | (simp only [CPComp.qbind_assoc, CPComp.qpure_qbind, logEvent])
          | split
          | refine branchSupp_qbind fun _ => ?_
          | refine branchSupp_qpure ?_)
        all_goals try exact finv_of_ne_read R eQ ks.1 H hlog FMode.idle_ne_read
        all_goals first
          | exact finv_read_next R eQ ks.1 H _ hp ‹_› hlog hnone hacc _ rfl
          | exact finv_record_step R eQ ks.1 H _ hp ‹_› hlog hnone hacc _ rfl ‹_›
      · have hp1 := not_succ_lt_max hp
        simp only [forgerNext, forgerObs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          ↓reduceDIte, coinStep, CPComp.qbind_assoc, CPComp.qpure_qbind, hp, hp1]
        repeat' (first
          | (simp only [CPComp.qbind_assoc, CPComp.qpure_qbind, logEvent])
          | split
          | refine branchSupp_qbind fun _ => ?_
          | refine branchSupp_qpure ?_)
        on_goal 2 => exact finv_of_ne_read R eQ ks.1 H hlog FMode.idle_ne_read
        exact finv_record_end R eQ ks.1 H hp pos.isLt hlog hacc ‹_›
    case idle =>
      simp only [forgerNext, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, CPComp.qbind_assoc]
      refine branchSupp_qbind fun p => ?_
      obtain ⟨z', e⟩ := p
      rcases e with e | ⟨⟩
      · cases e
        case verify μ σ vk =>
          cases key
          · simp only [↓reduceIte, Bool.false_eq_true, coinStep, forgerObs, Option.isSome_none,
              CPComp.qbind_assoc, CPComp.qpure_qbind]
            repeat' (first
              | (simp only [logEvent])
              | refine branchSupp_qbind fun _ => ?_
              | refine branchSupp_qpure ?_)
            exact finv_of_ne_read R eQ ks.1 H hlog (blockAdv_snd_ne_read _)
          · by_cases hV : 0 < R.V
            · simp only [forgerObs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                ↓reduceDIte, coinStep, CPComp.qbind_assoc, CPComp.qpure_qbind, hV]
              rw [scratch_query_read_bind]
              refine branchSupp_qbind fun _ => ?_
              repeat' (first
                | (simp only [CPComp.qbind_assoc, CPComp.qpure_qbind, logEvent])
                | split
                | refine branchSupp_qbind fun _ => ?_
                | refine branchSupp_qpure ?_)
              all_goals try exact finv_of_ne_read R eQ ks.1 H hlog FMode.idle_ne_read
              all_goals first
                | exact finv_read_next R eQ ks.1 H 0 hV ‹_› hlog (fun _ _ => rfl) readAcc_none _
                    (congrArg _ readAcc_none.symm)
                | exact finv_record_step R eQ ks.1 H 0 hV ‹_› hlog (fun _ _ => rfl) readAcc_none _
                    (congrArg _ readAcc_none.symm) ‹_›
            · have h1 := not_succ_lt_max (p := 0) hV
              simp only [forgerObs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                ↓reduceDIte, coinStep, CPComp.qbind_assoc, CPComp.qpure_qbind, hV, h1]
              repeat' (first
                | (simp only [CPComp.qbind_assoc, CPComp.qpure_qbind, logEvent])
                | split
                | refine branchSupp_qbind fun _ => ?_
                | refine branchSupp_qpure ?_)
              on_goal 2 => exact finv_of_ne_read R eQ ks.1 H hlog FMode.idle_ne_read
              exact finv_record_end R eQ ks.1 H hV (lt_max_of_lt_right Nat.zero_lt_one) hlog
                readAcc_none ‹_›
        all_goals
          repeat' (first
            | (simp only [CPComp.qbind_assoc, CPComp.qpure_qbind, logEvent, coinStep, signerRound,
                forgerObs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte])
            | split
            | refine branchSupp_qbind fun _ => ?_
            | refine branchSupp_qpure ?_)
        all_goals first
          | exact finv_of_ne_read R eQ ks.1 H hlog (blockAdv_snd_ne_read _)
          | exact finv_of_ne_read R eQ ks.1 H (log_cons_update eQ hlog _ _)
              (blockAdv_snd_ne_read _)
      · repeat' (first
          | (simp only [CPComp.qbind_assoc, CPComp.qpure_qbind, logEvent, coinStep, signerRound,
              forgerObs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte])
          | refine branchSupp_qbind fun _ => ?_
          | refine branchSupp_qpure ?_)
        exact finv_of_ne_read R eQ ks.1 H hlog (blockAdv_snd_ne_read _)
    all_goals
      simp only [forgerNext, forgerObs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        coinStep, CPComp.qbind_assoc, CPComp.qpure_qbind]
      repeat' (first
        | (simp only [logEvent])
        | refine branchSupp_qbind fun _ => ?_
        | refine branchSupp_qpure ?_)
    all_goals exact finv_of_ne_read R eQ ks.1 H hlog (blockAdv_snd_ne_read _)

/-- The scheme `S` with the key generation fixed at the key pair `ks`. -/
def fixSig (S : QROMSigV Msg PK SK Sig X Y) (ks : PK × SK) : QROMSigV Msg PK SK Sig X Y :=
  { S with keygen := PMF.pure ks }

/-- The real signer of `S` at the key pair `ks` and the table `H`: the table is stored from
the start and key generation returns `ks`. -/
def fixReal [DecidableEq Sig] (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m) (eY : Y ≃ Fin n)
    (ks : PK × SK) (H : Fin m → Fin n) (w : ℕ) :
    QSys (Unit × Unit) (QRealSt m n Msg PK SK Sig) (SigEv Msg PK Sig ⊕ Unit)
      (SigOut PK Sig ⊕ Unit) (m * n * w) :=
  roSys (Unit × Unit) ((), ()) ⟨some H, none, [], false, false⟩ (·.orc)
    (fun t H => { t with orc := some H }) (realCl (tabSig (fixSig S ks) eX eY))

/-- The initial state of the forger at an input `ρ` of the environment register and the
reference register: `ρ` beside the initial basis state of the memory of the environment and a
basis state of the scratch query register. -/
def forgerInit (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w))
    (r : ℕ) (ρ : Matrix (Fin (m * n * w) × Fin r) (Fin (m * n * w) × Fin r) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    DensityMatrix (m * n * forgerW m n w (Fintype.card K) r) :=
  have hne : Nonempty (Fin (m * n * w) × Fin r) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Matrix.trace] at htr
  let s₀ : Fin (m * n) := finProdFinEquiv ((oracleIndex m n w).symm
    (Classical.arbitrary (Fin (m * n * w) × Fin r)).1).1
  let e : Fin (m * n * forgerW m n w (Fintype.card K) r) ≃
      (Fin (m * n * w) × Fin r) × (K × Fin (m * n)) :=
    (forgerEq m n w r K).trans (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
      (Equiv.prodProdProdComm _ _ _ _))
  let kK : Matrix K K ℂ := Matrix.diagonal fun k => if k = Z.initReg then 1 else 0
  have hK : kK.PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.2 fun k => ?_
    split_ifs <;> simp
  have htr1 : ((Matrix.kronecker ρ (Matrix.kronecker kK (ketDM s₀).val)).submatrix e e).trace =
      1 := by
    have hsub : ((Matrix.kronecker ρ (Matrix.kronecker kK (ketDM s₀).val)).submatrix e e).trace =
        (Matrix.kronecker ρ (Matrix.kronecker kK (ketDM s₀).val)).trace :=
      Equiv.sum_comp e fun i => (Matrix.kronecker ρ (Matrix.kronecker kK (ketDM s₀).val)) i i
    have hK1 : kK.trace = 1 := by
      simp [kK, Matrix.trace_diagonal]
    rw [hsub]
    simp only [Matrix.kronecker, Matrix.trace_kronecker, htr, hK1, (ketDM s₀).tr_one, one_mul]
  { val := (Matrix.kronecker ρ (Matrix.kronecker kK (ketDM s₀).val)).submatrix e e
    psd := (hρ.kronecker (hK.kronecker (ketDM s₀).psd)).submatrix e
    tr_one := htr1 }

/-- The forgery of the forger: the recorded pair. -/
def forgerForge [Inhabited Msg] [Inhabited Sig] {V r : ℕ} (s : ForgerSt ζ Msg PK Sig n T V) :
    CPComp (m * n * forgerW m n w (Fintype.card K) r) (Msg × Sig) :=
  CPComp.qpure (s.2.2.2.2.1.getD default)

variable [DecidableEq Sig] [Inhabited Msg] [Inhabited Sig]

/-- **The advantage of the forger of `Z`**: the supremum, over reference dimensions and initial
states, of the EUF-CMA advantage of `forger` with one signing call per activation of `Z`. -/
def forgerAdv (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m) (eY : Y ≃ Fin n)
    (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w)) : ℝ≥0∞ :=
  ⨆ (r : ℕ) (ρ : DensityMatrix (m * n * forgerW m n w (Fintype.card K) r)),
    qEUFCMAStrat S eX eY eQ eA (forger R eQ eA Z r) (fun _ => ρ)
      (fun _ => forgerForge (K := K) (w := w) (r := r)) Z.rounds

omit [NeZero n] [Inhabited Msg] [Inhabited Sig] in
/-- At a state with a key pair, the classical step of the real signer does not read the key
distribution. -/
theorem realCl_tabSig_fixSig (ks : PK × SK) {t : QRealSt m n Msg PK SK Sig}
    (ht : t.keys.isSome) :
    realCl (tabSig (fixSig S ks) eX eY) t = realCl (tabSig S eX eY) t := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 ht
  funext e H
  cases e <;> simp [realCl, hk, tabSig, fixSig]

omit [Inhabited Msg] [Inhabited Sig] in
/-- From a state with a key pair, the stopped runs against the real signer of `S` and of
`fixSig S ks` have the same acceptance. -/
theorem accept_gstop_fixSig_of_keys (W₁ W₂ : Type) [Fintype W₁] [Fintype W₂] {ζ' : Type}
    (nx : ζ' → SubInstrument (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂)
      (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂)
      (ζ' × (SigEv Msg PK Sig ⊕ Unit)))
    (ob : ζ' → SigOut PK Sig ⊕ Unit → SubInstrument (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂)
      (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂) ζ')
    (bad : QRealSt m n Msg PK SK Sig → Bool)
    (ψ : ζ' × QRealSt m n Msg PK SK Sig →
      QTest (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂)) (ks : PK × SK) (k : ℕ)
    (c : ζ' × QRealSt m n Msg PK SK Sig) (hc : c.2.keys.isSome)
    (ρ : Matrix (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂)
      (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂) ℂ) (hρ : ρ.PosSemidef) :
    accept (gstop nx
        (fun t e => (((qRealSig (tabSig S eX eY) w).step t e).frame W₁).frame W₂)
        ob bad k c) ψ ρ =
      accept (gstop nx
        (fun t e => (((qRealSig (tabSig (fixSig S ks) eX eY) w).step t e).frame W₁).frame W₂)
        ob bad k c) ψ ρ := by
  refine accept_gstop_congr_of_inv nx _ _ ob bad ψ (fun t => t.keys.isSome = true) ?_ ?_ k c hc
    ρ hρ
  · intro t e p ht hp
    have h1 : (((qRealSig (tabSig S eX eY) w).step t e).frame W₁).branch p ≠ 0 :=
      branch_ne_of_frame W₂ _ p hp
    have h2 : ((qRealSig (tabSig S eX eY) w).step t e).branch p ≠ 0 :=
      branch_ne_of_frame W₁ _ p h1
    have h3 : (roStep (w := w) (·.orc) (fun t H => { t with orc := some H })
        (realCl (tabSig S eX eY)) t e).branch p ≠ 0 :=
      branch_ne_of_frame (Unit × Unit) _ p h2
    refine roStep_branch_ne (w := w) (fun t => t.keys.isSome = true) (·.orc)
      (fun t H => { t with orc := some H }) (realCl (tabSig S eX eY)) (fun _ _ h => h) ?_ t e p
      ht h3
    intro t' e' H x ht' hx
    obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 ht'
    cases e' <;> simp_all [realCl]
    grind
  · intro t e ht
    simp only [qRealSig, roSys, roStep, roAct]
    split <;> cases e <;> simp [realCl_tabSig_fixSig ks, ht]

omit [Inhabited Msg] [Inhabited Sig] in
/-- **Deferred key generation.** From a state with the table `H` and no key pair, the
acceptance of the stopped run against the real signer of `S` is the average, over the key
distribution, of the acceptance against the real signer of `fixSig S ks`. -/
theorem accept_gstop_keys_none (W₁ W₂ : Type) [Fintype W₁] [Fintype W₂] {ζ' : Type}
    (nx : ζ' → SubInstrument (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂)
      (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂)
      (ζ' × (SigEv Msg PK Sig ⊕ Unit)))
    (ob : ζ' → SigOut PK Sig ⊕ Unit → SubInstrument (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂)
      (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂) ζ')
    (bad : QRealSt m n Msg PK SK Sig → Bool)
    (ψ : ζ' × QRealSt m n Msg PK SK Sig →
      QTest (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂)) (H : Fin m → Fin n) :
    ∀ (k : ℕ) (c : ζ' × QRealSt m n Msg PK SK Sig), c.2.orc = some H → c.2.keys = none →
      ∀ ρ : Matrix (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂)
        (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂) ℂ, ρ.PosSemidef →
      accept (gstop nx
        (fun t e => (((qRealSig (tabSig S eX eY) w).step t e).frame W₁).frame W₂)
        ob bad k c) ψ ρ =
        ∑' ks, S.keygen ks * accept (gstop nx
        (fun t e => (((qRealSig (tabSig (fixSig S ks) eX eY) w).step t e).frame W₁).frame W₂)
        ob bad k c) ψ ρ := by
  intro k
  induction k with
  | zero =>
    intro c _ _ ρ _
    simp only [gstop, accept_pure]
    simp [ENNReal.tsum_mul_right]
  | succ k ih =>
    intro c hH hk ρ hρ
    simp only [accept_gstop_succ _ _ _ _ _ _ _ hρ, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun a => ?_
    have hX := (nx c.1).posSemidef_branch_apply a hρ
    have hK : ∀ (p : QRealSt m n Msg PK SK Sig × (SigOut PK Sig ⊕ Unit)),
        p.1.orc = some H → p.1.keys = none → ∀ X' : Matrix _ _ ℂ, X'.PosSemidef →
        (QTest.comp (if bad p.1 = true then SubInstrument.pure (a.1, p.1) else
          (ob a.1 p.2).bind fun z => gstop nx
            (fun t e => (((qRealSig (tabSig S eX eY) w).step t e).frame W₁).frame W₂)
            ob bad k (z, p.1)) ψ).toFun X' =
        ∑' ks, S.keygen ks * (QTest.comp (if bad p.1 = true then SubInstrument.pure (a.1, p.1) else
          (ob a.1 p.2).bind fun z => gstop nx
            (fun t e => (((qRealSig (tabSig (fixSig S ks) eX eY) w).step t e).frame W₁).frame W₂)
            ob bad k (z, p.1)) ψ).toFun X' := by
      intro p hpH hpk X' hX'
      by_cases hb : bad p.1 = true
      · simp only [hb, ↓reduceIte]
        change accept _ _ _ = ∑' ks, S.keygen ks * accept _ _ _
        simp only [accept_pure, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        change accept _ _ _ = ∑' ks, S.keygen ks * accept _ _ _
        simp only [accept_bind_eq_tsum _ _ _ hX']
        rw [tsum_congr fun z => ih (z, p.1) hpH hpk _
          ((ob a.1 p.2).posSemidef_branch_apply z hX')]
        simp only [← ENNReal.tsum_mul_left]
        exact tsum_comm
    have hKeys : ∀ (ks : PK × SK) (p : QRealSt m n Msg PK SK Sig × (SigOut PK Sig ⊕ Unit)),
        p.1.keys.isSome = true → ∀ X' : Matrix _ _ ℂ, X'.PosSemidef →
        (QTest.comp (if bad p.1 = true then SubInstrument.pure (a.1, p.1) else
          (ob a.1 p.2).bind fun z => gstop nx
            (fun t e => (((qRealSig (tabSig S eX eY) w).step t e).frame W₁).frame W₂)
            ob bad k (z, p.1)) ψ).toFun X' =
        (QTest.comp (if bad p.1 = true then SubInstrument.pure (a.1, p.1) else
          (ob a.1 p.2).bind fun z => gstop nx
            (fun t e => (((qRealSig (tabSig (fixSig S ks) eX eY) w).step t e).frame W₁).frame W₂)
            ob bad k (z, p.1)) ψ).toFun X' := by
      intro ks p hp X' hX'
      by_cases hb : bad p.1 = true
      · simp only [hb, ↓reduceIte]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        change accept _ _ _ = accept _ _ _
        simp only [accept_bind_eq_tsum _ _ _ hX']
        exact tsum_congr fun z => accept_gstop_fixSig_of_keys W₁ W₂ nx ob bad ψ ks k (z, p.1) hp _
          ((ob a.1 p.2).posSemidef_branch_apply z hX')
    have hq : ∀ S' : QROMSigV Msg PK SK Sig X Y,
        (((qRealSig (tabSig S' eX eY) w).step c.2 (Sum.inr ())).frame W₁).frame W₂ =
        (((((CPComp.unitary (oracleU m n w H) : CPComp (m * n * w) Unit).frame (Unit × Unit)).frame
          W₁).frame W₂).bind fun _ => SubInstrument.pure (c.2, Sum.inr ())) := by
      intro S'
      simp only [qRealSig, roSys, roStep, hH, roAct, SubInstrument.frame_bind,
        SubInstrument.frame_pure]
    rcases a with ⟨z, (_ | μ | ⟨μ, σ, vk⟩) | ⟨⟩⟩
    · have hst : ∀ S' : QROMSigV Msg PK SK Sig X Y, S'.keygen = S.keygen →
          (((qRealSig (tabSig S' eX eY) w).step c.2 (Sum.inl SigEv.keyGen)).frame W₁).frame W₂ =
          ((((liftP S.keygen : CPComp (m * n * w) _).frame (Unit × Unit)).frame W₁).frame
            W₂).bind fun ks => SubInstrument.pure
              ({ c.2 with keys := some ks }, Sum.inl (SigOut.vk ks.1)) := by
        intro S' hS'
        simp only [qRealSig, roSys, roStep, hH, roAct, realCl, hk, tabSig, hS', liftP_map,
          SubInstrument.bind_assoc, SubInstrument.pure_bind, SubInstrument.frame_bind,
          SubInstrument.frame_pure]
      have hfix : ∀ ks : PK × SK,
          (((qRealSig (tabSig (fixSig S ks) eX eY) w).step c.2 (Sum.inl SigEv.keyGen)).frame
            W₁).frame W₂ = SubInstrument.pure
              ({ c.2 with keys := some ks }, Sum.inl (SigOut.vk ks.1)) := by
        intro ks
        simp only [qRealSig, roSys, roStep, hH, roAct, realCl, hk, tabSig, fixSig,
          PMF.pure_map, liftP_pure, SubInstrument.pure_bind, SubInstrument.frame_pure]
      dsimp only
      rw [hst S rfl, accept_liftP_frame_bind _ _ _ _ _ _ hX]
      simp only [hfix, accept_pure]
      refine tsum_congr fun ks => congrArg _ ?_
      exact hKeys ks ({ c.2 with keys := some ks }, Sum.inl (SigOut.vk ks.1)) rfl _ hX
    · have hst : ∀ S' : QROMSigV Msg PK SK Sig X Y,
          (((qRealSig (tabSig S' eX eY) w).step c.2 (Sum.inl (SigEv.sign μ))).frame W₁).frame
            W₂ = SubInstrument.pure (c.2, Sum.inl SigOut.err) := by
        intro S'
        simp only [qRealSig, roSys, roStep, hH, roAct, realCl, hk, liftP_pure,
          SubInstrument.pure_bind, SubInstrument.frame_pure]
      dsimp only
      simp only [hst, accept_pure]
      exact hK (c.2, Sum.inl SigOut.err) hH hk _ hX
    · have hst : ∀ S' : QROMSigV Msg PK SK Sig X Y,
          (((qRealSig (tabSig S' eX eY) w).step c.2
            (Sum.inl (SigEv.verify μ σ vk))).frame W₁).frame
            W₂ = SubInstrument.pure (c.2, Sum.inl SigOut.err) := by
        intro S'
        simp only [qRealSig, roSys, roStep, hH, roAct, realCl, hk, liftP_pure,
          SubInstrument.pure_bind, SubInstrument.frame_pure]
      dsimp only
      simp only [hst, accept_pure]
      exact hK (c.2, Sum.inl SigOut.err) hH hk _ hX
    · dsimp only
      simp only [hq, accept_bind_eq_tsum _ _ _ hX, accept_pure]
      rw [tsum_congr fun u => hK (c.2, Sum.inr ()) hH hk _
        ((((((CPComp.unitary (oracleU m n w H) : CPComp (m * n * w) Unit).frame
          (Unit × Unit)).frame W₁).frame W₂).posSemidef_branch_apply u hX))]
      simp only [← ENNReal.tsum_mul_left]
      exact tsum_comm

omit [Inhabited Msg] [Inhabited Sig] in
/-- **Deferred table draw.** From a state with no table, the acceptance of the stopped run
against the real signer is the average, over a uniform table `H`, of the acceptance from the
state with the table `H`. -/
theorem accept_gstop_orc_none (W₁ W₂ : Type) [Fintype W₁] [Fintype W₂] {ζ' : Type}
    (nx : ζ' → SubInstrument (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂)
      (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂)
      (ζ' × (SigEv Msg PK Sig ⊕ Unit)))
    (ob : ζ' → SigOut PK Sig ⊕ Unit → SubInstrument (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂)
      (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂) ζ')
    (bad : QRealSt m n Msg PK SK Sig → Bool)
    (ψ : ζ' × QRealSt m n Msg PK SK Sig →
      QTest (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂)) (k : ℕ)
    (c : ζ' × QRealSt m n Msg PK SK Sig) (hc : c.2.orc = none)
    (ρ : Matrix (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂)
      (((Fin (m * n * w) × (Unit × Unit)) × W₁) × W₂) ℂ) (hρ : ρ.PosSemidef) :
    accept (gstop nx
        (fun t e => (((qRealSig (tabSig S eX eY) w).step t e).frame W₁).frame W₂)
        ob bad (k + 1) c) ψ ρ =
      ∑' H : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
        accept (gstop nx
        (fun t e => (((qRealSig (tabSig S eX eY) w).step t e).frame W₁).frame W₂)
        ob bad (k + 1) (c.1, { c.2 with orc := some H })) ψ ρ := by
  simp only [accept_gstop_succ _ _ _ _ _ _ _ hρ, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  have hX := (nx c.1).posSemidef_branch_apply a hρ
  have hst : (((qRealSig (tabSig S eX eY) w).step c.2 a.2).frame W₁).frame W₂ =
      ((((liftP (unifP (Fin m → Fin n)) : CPComp (m * n * w) _).frame (Unit × Unit)).frame
        W₁).frame W₂).bind fun H =>
          (((qRealSig (tabSig S eX eY) w).step { c.2 with orc := some H } a.2).frame W₁).frame
            W₂ := by
    simp only [qRealSig, roSys, roStep, hc, SubInstrument.frame_bind]
  rw [hst, accept_liftP_frame_bind _ _ _ _ _ _ hX]
  simp only [unifP, PMF.ofFintype_apply]

omit [Inhabited Msg] [Inhabited Sig] in
/-- **Deferred sampling of the key pair and the table.** The acceptance of the stopped run of
`Z` against the real signer at the forgery flag is the average, over the key pair and a uniform
table, of the acceptance of the stopped run against the real signer at that key pair and table. -/
theorem accept_qstop_realSig_eq_avg
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w)) (r : ℕ)
    (ρ : Matrix (Fin (m * n * w) × Fin r) (Fin (m * n * w) × Fin r) ℂ) (hρ : ρ.PosSemidef) :
    accept ((qstopQ (qRealSig (tabSig S eX eY) w) (fun t => t.forged) Z Z.rounds
        (Z.init, (qRealSig (tabSig S eX eY) w).init)).frame (Fin r)) (badT fun t => t.forged)
        (((appendBasis Z.initReg).frame (Fin r)).branch ()
          (((appendBasis (qRealSig (tabSig S eX eY) w).initReg).frame (Fin r)).branch () ρ)) =
      ∑' ks, S.keygen ks * ∑ H : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
        accept ((qstopQ (fixReal S eX eY ks H w) (fun t => t.forged) Z Z.rounds
          (Z.init, (fixReal S eX eY ks H w).init)).frame (Fin r)) (badT fun t => t.forged)
          (((appendBasis Z.initReg).frame (Fin r)).branch ()
            (((appendBasis (qRealSig (tabSig S eX eY) w).initReg).frame (Fin r)).branch () ρ)) := by
  have hρ₁ := ((appendBasis Z.initReg).frame (Fin r)).posSemidef_branch_apply ()
    (((appendBasis (qRealSig (tabSig S eX eY) w).initReg).frame (Fin r)).posSemidef_branch_apply
      () hρ)
  have hfix : ∀ ks H, (fixReal S eX eY ks H w).step =
      (qRealSig (tabSig (fixSig S ks) eX eY) w).step := fun _ _ => rfl
  simp only [qstopQ, gstop_frame, hfix]
  cases hN : Z.rounds with
  | zero => simp [gstop, accept_pure, badT, qRealSig, fixReal, roSys, QTest.zero]
  | succ k =>
    rw [accept_gstop_orc_none K (Fin r) _ _ _ _ k _ rfl _ hρ₁]
    refine (tsum_congr fun H => congrArg (fun x => (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ * x)
      (accept_gstop_keys_none K (Fin r) _ _ _ _ H (k + 1) _ (by rfl) (by rfl) _ hρ₁)).trans ?_
    simp only [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun ks => ?_
    rw [tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [mul_left_comm]
    rfl

omit [NeZero n] [DecidableEq Msg] [DecidableEq PK] [DecidableEq K] [DecidableEq Sig]
  [Inhabited Msg] [Inhabited Sig] in
/-- The register of the stopped real run beside a reference register `Fin r`. -/
abbrev RealReg (m n w r : ℕ) (K : Type) : Type :=
  ((Fin (m * n * w) × (Unit × Unit)) × K) × Fin r

/-- The register of the forger as the register of the stopped real run beside the scratch
query register. -/
def embEq (m n w r : ℕ) (K : Type) [Fintype K] :
    Fin (m * n * forgerW m n w (Fintype.card K) r) ≃ RealReg m n w r K × Fin (m * n) :=
  (forgerEq m n w r K).trans
    { toFun := fun p => ((((p.1.1, ((), ())), p.1.2), p.2.2), p.2.1)
      invFun := fun q => ((q.1.1.1.1, q.1.1.2), (q.2, q.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A matrix on the register of the stopped real run beside the basis state `s` of the scratch
query register, as a matrix on the register of the forger. -/
def embS (r : ℕ) (s : Fin (m * n)) (X : Matrix (RealReg m n w r K) (RealReg m n w r K) ℂ) :
    Matrix (Fin (m * n * forgerW m n w (Fintype.card K) r))
      (Fin (m * n * forgerW m n w (Fintype.card K) r)) ℂ :=
  (Matrix.kronecker X (ketDM s).val).submatrix (embEq m n w r K) (embEq m n w r K)

/-- The trace test at the outcomes of the logged forger with a recorded forgery, and the
rejecting test elsewhere. -/
def recT (d : ℕ) {V : ℕ} {β : Type} (p : (ForgerSt ζ Msg PK Sig n T V × List (Fin c)) × β) :
    QTest (Fin d) :=
  if p.1.1.2.2.2.2.1.isSome then QTest.trace (Fin d) else QTest.zero (Fin d)

/-- The control state of the forger at the start of a block. -/
def idleSt {V : ℕ} (z : ζ) (key : Bool) (sub : Msg → Bool) (cnt : Fin (T + 1)) :
    ForgerSt ζ Msg PK Sig n T V :=
  (z, key, sub, cnt, none, ⟨0, by omega⟩, none, fun _ => none, .idle)

/-- The relation of the block simulation between a state `t` of the real signer at the key pair
`ks` and the table `H`, with `k` activations left, and the control state of the logged forger
and the state of the challenger: the table is `H`, no forgery is flagged, the key pair is
generated when the forger has answered key generation, every message submitted to the forger is
submitted to the signer, the tags and signing calls left suffice for `k` rounds, and no round
from the current tag on is recorded. -/
def SimRel (eQ : Msg × Fin T ≃ Fin c) (ks : PK × SK) (H : Fin m → Fin n) (k : ℕ)
    (t : QRealSt m n Msg PK SK Sig) (key : Bool) (sub : Msg → Bool) (cnt : Fin (T + 1))
    (ss : SignerState c a) : Prop :=
  t.orc = some H ∧ t.forged = false ∧ t.keys = (if key then some ks else none) ∧
    (∀ μ, sub μ = true → t.signed.any (fun p => decide (p.1 = μ)) = true) ∧
    cnt.val + k ≤ T ∧ k ≤ ss.2 ∧ ∀ (μ : Msg) (i : Fin T), cnt.val ≤ i.val → ss.1 (eQ (μ, i)) = none

omit [NeZero n] in
/-- An operation of the environment placed on the register of the forger acts on the embedded
register of the stopped real run as the operation placed on that register. -/
theorem zPlace_branch_embS {α : Type} (r : ℕ)
    (q : SubInstrument (Fin (m * n * w) × K) (Fin (m * n * w) × K) α) (b : α) (s : Fin (m * n))
    (X : Matrix (RealReg m n w r K) (RealReg m n w r K) ℂ) :
    (zPlace (r := r) q).branch b (embS r s X) =
      embS r s (((envPlace (Unit × Unit) q).frame (Fin r)).branch b X) := by
  ext i j
  obtain ⟨⟨⟨⟨⟨x, u⟩, k⟩, y⟩, c⟩, rfl⟩ := (embEq m n w r K).symm.surjective i
  obtain ⟨⟨⟨⟨⟨x', u'⟩, k'⟩, y'⟩, c'⟩, rfl⟩ := (embEq m n w r K).symm.surjective j
  simp only [zPlace, envPlace, relabel_branch, reindexMap_apply, embS, Matrix.submatrix_apply,
    DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply, Equiv.apply_symm_apply]
  simp only [Matrix.kronecker, embEq, Equiv.coe_trans, Equiv.coe_fn_mk,
    Matrix.submatrix_submatrix, Equiv.symm_symm, Equiv.symm_trans, Equiv.symm_mk,
    Equiv.trans_apply, Equiv.apply_symm_apply, midSwap, Matrix.kroneckerMap_apply,
    MatrixMap.amplify_apply, reindexMap_apply, Matrix.submatrix_apply]
  have key : ∀ (M N : Matrix (Fin (m * n * w) × K) (Fin (m * n * w) × K) ℂ) (a : ℂ), M = a • N →
      (q.branch b) M (x, k) (x', k') = (q.branch b) N (x, k) (x', k') * a := by
    intro M N a h
    subst h
    simp [mul_comm]
  refine key _ _ _ ?_
  ext ⟨x0, k0⟩ ⟨x0', k0'⟩
  simp [mul_comm, Subsingleton.elim u ((), ()), Subsingleton.elim u' ((), ())]

omit [NeZero n] [DecidableEq K] in
/-- The embedding of a positive semidefinite matrix is positive semidefinite. -/
theorem embS_posSemidef (r : ℕ) (s : Fin (m * n))
    {X : Matrix (RealReg m n w r K) (RealReg m n w r K) ℂ} (hX : X.PosSemidef) :
    (embS r s X).PosSemidef :=
  (hX.kronecker (ketDM s).psd).submatrix _

omit [NeZero n] [DecidableEq K] in
/-- The embedding keeps the trace. -/
theorem embS_trace (r : ℕ) (s : Fin (m * n))
    (X : Matrix (RealReg m n w r K) (RealReg m n w r K) ℂ) : (embS r s X).trace = X.trace := by
  have hsub : (embS r s X).trace = (Matrix.kronecker X (ketDM s).val).trace :=
    Equiv.sum_comp (embEq m n w r K) fun i => (Matrix.kronecker X (ketDM s).val) i i
  rw [hsub]
  simp only [Matrix.kronecker, Matrix.trace_kronecker, (ketDM s).tr_one, mul_one]

omit [NeZero n] [DecidableEq K] in
/-- A permutation of the scratch query register moves the basis state of the embedding. -/
theorem scratchPerm_branch_embS (r : ℕ) (π : Equiv.Perm (Fin (m * n))) (s : Fin (m * n))
    (X : Matrix (RealReg m n w r K) (RealReg m n w r K) ℂ) :
    (relabel (scratchEq m n w r K).symm ((CPComp.unitary (permUnitary π)).frame
      ((Fin (m * n * w) × K) × Fin r))).branch () (embS r s X) = embS r (π s) X := by
  have hu : ∀ M : Matrix (Fin (m * n)) (Fin (m * n)) ℂ,
      (CPComp.unitary (permUnitary π)).branch () M = M.submatrix π.symm π.symm := by
    intro M
    rw [← permUnitary_conj]
    exact unitaryChannel_branch_apply _ _
  ext i j
  obtain ⟨⟨⟨⟨⟨x, u⟩, k⟩, y⟩, c⟩, rfl⟩ := (embEq m n w r K).symm.surjective i
  obtain ⟨⟨⟨⟨⟨x', u'⟩, k'⟩, y'⟩, c'⟩, rfl⟩ := (embEq m n w r K).symm.surjective j
  simp only [relabel_branch, reindexMap_apply, DSubInstrument.branch_frame_apply,
    MatrixMap.amplify_apply, hu, embS, Matrix.submatrix_apply]
  simp only [Matrix.kronecker, embEq, scratchEq, Equiv.symm_trans, Equiv.prodComm_symm,
    Equiv.symm_symm, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.symm_mk, Equiv.trans_apply,
    Equiv.coe_fn_mk, Equiv.apply_symm_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Equiv.coe_prodComm, Prod.map_apply, id_eq, Prod.swap_prod_mk, Equiv.prodAssoc_symm_apply,
    Equiv.prodComm_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, mul_eq_mul_left_iff]
  left
  simp [ketDM, diagB, Matrix.diagonal_apply, Equiv.symm_apply_eq]

omit [NeZero n] [DecidableEq K] in
/-- The preparation of the scratch query register replaces the basis state of the embedding. -/
theorem scratchPrep_branch_embS (r : ℕ) (a s : Fin (m * n))
    (X : Matrix (RealReg m n w r K) (RealReg m n w r K) ℂ) :
    (relabel (scratchEq m n w r K).symm ((CPComp.prep (ketDM a)).frame
      ((Fin (m * n * w) × K) × Fin r))).branch () (embS r s X) = embS r a X := by
  have hp : ∀ M : Matrix (Fin (m * n)) (Fin (m * n)) ℂ,
      (CPComp.prep (ketDM a)).branch () M = M.trace • (ketDM a).val := fun _ => rfl
  ext i j
  obtain ⟨⟨⟨⟨⟨x, u⟩, k⟩, y⟩, c⟩, rfl⟩ := (embEq m n w r K).symm.surjective i
  obtain ⟨⟨⟨⟨⟨x', u'⟩, k'⟩, y'⟩, c'⟩, rfl⟩ := (embEq m n w r K).symm.surjective j
  simp only [relabel_branch, reindexMap_apply, DSubInstrument.branch_frame_apply,
    MatrixMap.amplify_apply, hp, embS, Matrix.submatrix_apply]
  simp only [Matrix.kronecker, embEq, Equiv.coe_trans, Equiv.coe_fn_mk, scratchEq,
    Equiv.symm_trans, Equiv.prodComm_symm, Equiv.symm_symm, Equiv.prodCongr_symm, Equiv.refl_symm,
    Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.coe_prodComm, Matrix.submatrix_submatrix,
    Equiv.symm_mk, Equiv.trans_apply, Equiv.apply_symm_apply, Prod.map_apply, id_eq,
    Prod.swap_prod_mk, Equiv.prodAssoc_symm_apply, Equiv.prodComm_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.kroneckerMap_apply, mul_eq_mul_right_iff]
  left
  simp [Matrix.trace, Function.comp_def, ketDM, diagB]

omit [DecidableEq Sig] [Inhabited Msg] [Inhabited Sig] in
/-- **After a recorded forgery the run accepts with the trace.** From an outcome with a recorded
forgery, every activation of the logged forger and the challenger is lossless and keeps the
record. -/
theorem accept_cloop_rec (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w)) (r : ℕ)
    (ks : PK × SK) (H : Fin m → Fin n) :
    ∀ (k : ℕ) (q : (ForgerSt ζ Msg PK Sig n T R.V × List (Fin c)) × SignerState c a),
      q.1.1.2.2.2.2.1.isSome = true →
      ∀ M : Matrix (Fin (m * n * forgerW m n w (Fintype.card K) r))
        (Fin (m * n * forgerW m n w (Fintype.card K) r)) ℂ, M.PosSemidef →
      accept (cloop (coinStep (w := forgerW m n w (Fintype.card K) r) H eQ eA
          (S.sign (hashOf eX eY H) ks.2)) (loggedStrat (forger R eQ eA Z r ks.1)) k q)
          (recT _) M = (QTest.trace _).toFun M := by
  have hU : ∀ U : Matrix.unitaryGroup (Fin (m * n * forgerW m n w (Fintype.card K) r)) ℂ,
      (CPComp.unitary U).Lossless := fun U => by
    rw [unitary_eq_ofKraus]
    exact DSubInstrument.lossless_ofKraus _ _
  have hA : (CPComp.qbind (swapOp m n w r K) fun _ =>
      CPComp.qbind (CPComp.unitary (oracleU m n (forgerW m n w (Fintype.card K) r) H)) fun _ =>
        swapOp m n w r K).Lossless :=
    (hU _).bind fun _ => (hU _).bind fun _ => hU _
  intro k
  induction k with
  | zero =>
    intro q hq M hM
    change accept (SubInstrument.pure q) _ _ = _
    simp [accept_pure, recT, hq]
  | succ k ih =>
    intro q hq M hM
    have hc : cstep (coinStep (w := forgerW m n w (Fintype.card K) r) H eQ eA
        (S.sign (hashOf eX eY H) ks.2)) (loggedStrat (forger R eQ eA Z r ks.1)) q =
        CPComp.qbind (CPComp.qbind (swapOp m n w r K) fun _ =>
          CPComp.qbind (CPComp.unitary (oracleU m n (forgerW m n w (Fintype.card K) r) H))
            fun _ => swapOp m n w r K) fun _ => CPComp.qpure q := by
      obtain ⟨⟨⟨z, key, sub, cnt, rec, pos, ver, vals, md⟩, l⟩, ss⟩ := q
      simp only at hq
      simp only [cstep, loggedStrat, forger, CPComp.qbind_assoc, CPComp.qpure_qbind]
      simp only [forgerNext, forgerObs, hq, ↓reduceIte, coinStep, logEvent, CPComp.qbind_assoc,
        CPComp.qpure_qbind]
    rw [cloop_succ_eq, hc, CPComp.qbind_assoc]
    simp only [CPComp.qpure_qbind]
    calc _ = ∑' u, accept (cloop (coinStep (w := forgerW m n w (Fintype.card K) r) H eQ eA
            (S.sign (hashOf eX eY H) ks.2)) (loggedStrat (forger R eQ eA Z r ks.1)) k q) (recT _)
          ((CPComp.qbind (swapOp m n w r K) fun _ =>
            CPComp.qbind (CPComp.unitary (oracleU m n (forgerW m n w (Fintype.card K) r) H))
              fun _ => swapOp m n w r K).branch u M) := accept_bind_eq_tsum _ _ _ hM
      _ = ∑' u, (QTest.trace _).toFun ((CPComp.qbind (swapOp m n w r K) fun _ =>
            CPComp.qbind (CPComp.unitary (oracleU m n (forgerW m n w (Fintype.card K) r) H))
              fun _ => swapOp m n w r K).branch u M) :=
          tsum_congr fun u => ih q hq _ (DSubInstrument.posSemidef_branch_apply _ u hM)
      _ = _ := accept_trace_of_lossless_gen hA hM

omit [NeZero n] [DecidableEq Msg] [DecidableEq PK] [DecidableEq Sig] [Inhabited Msg]
  [Inhabited Sig] [DecidableEq K] in
/-- A channel framed by the memory of the environment and placed beside the private register
`H` is the channel framed by `H` and then by the memory. -/
theorem envPlace_frame_eq {d : ℕ} (H : Type) [Fintype H] {β : Type} (u : CPComp d β) :
    envPlace H (u.frame K) = (u.frame H).frame K := by
  refine DSubInstrument.ext <| funext fun b => LinearMap.ext fun ρ => ?_
  ext x y
  simp [envPlace, relabel_branch, reindexMap_apply, DSubInstrument.branch_frame_apply,
    MatrixMap.amplify_apply, midSwap]
  rfl

omit [DecidableEq Msg] [DecidableEq PK] [DecidableEq Sig] [Inhabited Msg] [Inhabited Sig]
  [DecidableEq K] in
/-- The exchange, a query and the exchange act on the embedded input as the query permutation
on the basis state of the scratch query register. -/
theorem accept_swapOracle_embS {β : Type} (H : Fin m → Fin n) (r : ℕ)
    (k : CPComp (m * n * forgerW m n w (Fintype.card K) r) β)
    (ψ : β → QTest (Fin (m * n * forgerW m n w (Fintype.card K) r))) (s : Fin (m * n))
    {M : Matrix (RealReg m n w r K) (RealReg m n w r K) ℂ} (hM : M.PosSemidef) :
    accept (CPComp.qbind (swapOp m n w r K) fun _ =>
      CPComp.qbind (CPComp.unitary (oracleU m n (forgerW m n w (Fintype.card K) r) H)) fun _ =>
        CPComp.qbind (swapOp m n w r K) fun _ => k) ψ (embS r s M) =
      accept k ψ (embS r (scratchOraclePerm m n H s) M) := by
  have h := swap_oracle_swap (w := w) (K := K) H r
  calc _ = accept (CPComp.qbind (CPComp.qbind (swapOp m n w r K) fun _ =>
        CPComp.qbind (CPComp.unitary (oracleU m n (forgerW m n w (Fintype.card K) r) H))
          fun _ => swapOp m n w r K) fun _ => k) ψ (embS r s M) := by
        simp only [CPComp.qbind_assoc]
    _ = _ := by
        rw [h]
        refine (accept_bind_unit _ _ _ (embS_posSemidef r s hM)).trans ?_
        rw [scratchPerm_branch_embS]

omit [DecidableEq Msg] [DecidableEq PK] [DecidableEq Sig] [Inhabited Msg] [Inhabited Sig]
  [NeZero n] in
/-- An operation of the environment placed on the register of the forger, followed by a
continuation, at the embedded input. -/
theorem accept_zPlace_bind {α β : Type} (r : ℕ)
    (q : SubInstrument (Fin (m * n * w) × K) (Fin (m * n * w) × K) α)
    (f : α → CPComp (m * n * forgerW m n w (Fintype.card K) r) β)
    (ψ : β → QTest (Fin (m * n * forgerW m n w (Fintype.card K) r))) (s : Fin (m * n))
    {M : Matrix (RealReg m n w r K) (RealReg m n w r K) ℂ} (hM : M.PosSemidef) :
    accept (CPComp.qbind (zPlace (r := r) q) f) ψ (embS r s M) =
      ∑' x, accept (f x) ψ (embS r s (((envPlace (Unit × Unit) q).frame (Fin r)).branch x M)) := by
  refine (accept_bind_eq_tsum _ _ _ (embS_posSemidef r s hM)).trans (tsum_congr fun x => ?_)
  rw [zPlace_branch_embS]

omit [DecidableEq Msg] [DecidableEq PK] [DecidableEq Sig] [Inhabited Msg] [Inhabited Sig]
  [NeZero n] [DecidableEq K] in
/-- The preparation of the scratch query register, followed by a continuation, at the embedded
input. -/
theorem accept_scratchPrep_bind {β : Type} (r : ℕ) (b s : Fin (m * n))
    (k : CPComp (m * n * forgerW m n w (Fintype.card K) r) β)
    (ψ : β → QTest (Fin (m * n * forgerW m n w (Fintype.card K) r)))
    {M : Matrix (RealReg m n w r K) (RealReg m n w r K) ℂ} (hM : M.PosSemidef) :
    accept (CPComp.qbind (relabel (scratchEq m n w r K).symm ((CPComp.prep (ketDM b)).frame
      ((Fin (m * n * w) × K) × Fin r))) fun _ => k) ψ (embS r s M) = accept k ψ (embS r b M) := by
  refine (accept_bind_unit _ _ _ (embS_posSemidef r s hM)).trans ?_
  rw [scratchPrep_branch_embS]

omit [DecidableEq Msg] [DecidableEq PK] [DecidableEq Sig] [Inhabited Msg] [Inhabited Sig]
  [DecidableEq K] in
/-- A query on the register of the forger, followed by a continuation, at the embedded input:
the query of the stopped real run. -/
theorem accept_oracle_bind {β : Type} (H : Fin m → Fin n) (r : ℕ)
    (k : CPComp (m * n * forgerW m n w (Fintype.card K) r) β)
    (ψ : β → QTest (Fin (m * n * forgerW m n w (Fintype.card K) r))) (s : Fin (m * n))
    {M : Matrix (RealReg m n w r K) (RealReg m n w r K) ℂ} (hM : M.PosSemidef) :
    accept (CPComp.qbind (CPComp.unitary (oracleU m n (forgerW m n w (Fintype.card K) r) H))
      fun _ => k) ψ (embS r s M) =
      accept k ψ (embS r s (((((CPComp.unitary (oracleU m n w H) : CPComp (m * n * w) Unit).frame
        (Unit × Unit)).frame K).frame (Fin r)).branch () M)) := by
  classical
  rw [unitary_oracleU_forgerW]
  refine (accept_bind_unit _ _ _ (embS_posSemidef r s hM)).trans ?_
  rw [zPlace_branch_embS, envPlace_frame_eq]

omit [DecidableEq Sig] [Inhabited Msg] [Inhabited Sig] in
/-- **The padding queries to the end of a block.** From the state after a completed part of a
block with no record, the rest of the block, followed by `F`, accepts at the embedded input
what `F` accepts from the start of the next block at a basis state of the scratch register. -/
theorem accept_pad_tail (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w)) (r : ℕ)
    (ks : PK × SK) (H : Fin m → Fin n) {β : Type}
    (F : (ForgerSt ζ Msg PK Sig n T R.V × List (Fin c)) × SignerState c a →
      CPComp (m * n * forgerW m n w (Fintype.card K) r) β)
    (ψ : β → QTest (Fin (m * n * forgerW m n w (Fintype.card K) r))) :
    ∀ (j : ℕ) (z : ζ) (key : Bool) (sub : Msg → Bool) (cnt : Fin (T + 1)) (l : List (Fin c))
      (ss : SignerState c a) (pos : Fin (max R.V 1)), pos.val + 1 + j = max R.V 1 →
      ∀ (s : Fin (m * n)) (M : Matrix (RealReg m n w r K) (RealReg m n w r K) ℂ),
      M.PosSemidef → ∃ s' : Fin (m * n),
      accept (CPComp.qbind (cloop (coinStep (w := forgerW m n w (Fintype.card K) r) H eQ eA
            (S.sign (hashOf eX eY H) ks.2))
        (loggedStrat (forger R eQ eA Z r ks.1)) j
          ((((z, key, sub, cnt, none, (blockAdv pos).1, none, fun _ => none, (blockAdv pos).2) :
            ForgerSt ζ Msg PK Sig n T R.V), l), ss)) F) ψ (embS r s M) =
        accept (F ((idleSt z key sub cnt, l), ss)) ψ (embS r s' M) := by
  intro j
  induction j with
  | zero =>
    intro z key sub cnt l ss pos hpos s M hM
    have hb : blockAdv pos = (⟨0, by omega⟩, FMode.idle) := by
      simp [blockAdv]
      omega
    refine ⟨s, ?_⟩
    simp only [hb, cloop, CPComp.qpure_qbind]
    rfl
  | succ j ih =>
    intro z key sub cnt l ss pos hpos s M hM
    have hlt : pos.val + 1 < max R.V 1 := by omega
    have hb : blockAdv pos = (⟨pos.val + 1, hlt⟩, FMode.pad) := by
      simp [blockAdv, hlt]
    rw [cloop_succ_eq, hb]
    simp only [cstep, loggedStrat, forger, CPComp.qbind_assoc, CPComp.qpure_qbind]
    simp only [forgerNext, forgerObs, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      coinStep, logEvent, CPComp.qbind_assoc, CPComp.qpure_qbind]
    rw [accept_swapOracle_embS H r _ _ s hM]
    exact ih z key sub cnt l ss ⟨pos.val + 1, hlt⟩ (by simp only; omega) _ M hM

omit [Inhabited Msg] [Inhabited Sig] [DecidableEq Sig] in
/-- **The reads of a verification to the end of a block.** From a read state with the values
of the chain of reads so far, the rest of the block, followed by `F`, accepts at the embedded
input the trace when the forger records the pair, and otherwise what `F` accepts from the start
of the next block after the environment observes the result of the verification. -/
theorem accept_read_tail (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w)) (r : ℕ)
    (ks : PK × SK) (H : Fin m → Fin n)
    (F : (ForgerSt ζ Msg PK Sig n T R.V × List (Fin c)) × SignerState c a →
      CPComp (m * n * forgerW m n w (Fintype.card K) r)
        ((ForgerSt ζ Msg PK Sig n T R.V × List (Fin c)) × SignerState c a))
    (hF : ∀ q : (ForgerSt ζ Msg PK Sig n T R.V × List (Fin c)) × SignerState c a,
      q.1.1.2.2.2.2.1.isSome = true →
      ∀ M : Matrix (Fin (m * n * forgerW m n w (Fintype.card K) r))
        (Fin (m * n * forgerW m n w (Fintype.card K) r)) ℂ, M.PosSemidef →
      accept (F q) (recT _) M = (QTest.trace _).toFun M) :
    ∀ (j : ℕ) (z : ζ) (key : Bool) (sub : Msg → Bool) (cnt : Fin (T + 1)) (l : List (Fin c))
      (ss : SignerState c a) (μ : Msg) (σ : Sig) (vk : PK) (pos : Fin (max R.V 1))
      (vals : Fin R.V → Option (Fin n)), pos.val + 1 + j = max R.V 1 →
      (∀ i : Fin R.V, pos.val ≤ i.val → vals i = none) →
      readAcc vals = readChain H (R.key vk μ σ) pos.val [] →
      ∀ (s : Fin (m * n)) (M : Matrix (RealReg m n w r K) (RealReg m n w r K) ℂ),
      M.PosSemidef → ∃ s' : Fin (m * n),
      accept (CPComp.qbind (cloop (coinStep (w := forgerW m n w (Fintype.card K) r) H eQ eA
            (S.sign (hashOf eX eY H) ks.2))
        (loggedStrat (forger R eQ eA Z r ks.1)) (j + 1)
          ((((z, key, sub, cnt, none, pos, some (μ, σ, vk), vals, FMode.read) :
            ForgerSt ζ Msg PK Sig n T R.V), l), ss)) F) (recT _) (embS r s M) =
        if vk = ks.1 ∧ sub μ = false ∧ S.verify (hashOf eX eY H) vk μ σ = true then
          (QTest.trace _).toFun M
        else ∑' z', accept (F ((idleSt z' key sub cnt, l), ss)) (recT _)
          (embS r s' (((envPlace (Unit × Unit)
            (Z.obs z (.inl (.result (S.verify (hashOf eX eY H) vk μ σ))))).frame (Fin r)).branch
              z' M)) := by
  intro j
  induction j with
  | zero =>
    intro z key sub cnt l ss μ σ vk pos vals hpos hv hacc s M hM
    rw [cloop_succ_eq]
    generalize hCL : cloop (coinStep (w := forgerW m n w (Fintype.card K) r) H eQ eA
            (S.sign (hashOf eX eY H) ks.2))
      (loggedStrat (forger R eQ eA Z r ks.1)) 0 = CL
    simp only [cstep, loggedStrat, forger, CPComp.qbind_assoc, CPComp.qpure_qbind]
    by_cases hp : pos.val < R.V
    · simp only [forgerNext, forgerObs, hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        ↓reduceDIte, coinStep, logEvent, CPComp.qbind_assoc, CPComp.qpure_qbind]
      refine ⟨finProdFinEquiv (R.key vk μ σ (readAcc vals), H (R.key vk μ σ (readAcc vals))), ?_⟩
      rw [scratch_query_read_bind H r _ _, accept_scratchPrep_bind r _ s _ _ hM]
      have hlast : ¬ pos.val + 1 < max R.V 1 := by omega
      have hacc' : readAcc (Function.update vals ⟨pos.val, hp⟩
          (some (H (R.key vk μ σ (readAcc vals))))) = readChain H (R.key vk μ σ) R.V [] := by
        rw [readAcc_update vals _ hv, hacc, ← readChain_succ]
        congr 1
        omega
      have htest : R.test vk μ σ (readAcc (Function.update vals ⟨pos.val, hp⟩
          (some (H (R.key vk μ σ (readAcc vals)))))) = S.verify (hashOf eX eY H) vk μ σ := by
        rw [hacc', R.verify_eq]
      simp only [hlast, ↓reduceDIte, htest]
      split_ifs with hc
      · simp only [CPComp.qpure_qbind, ← hCL, cloop]
        rw [hF _ rfl _ (embS_posSemidef r _ hM)]
        simp [QTest.trace, embS_trace]
      · simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]
        rw [accept_zPlace_bind r _ _ _ _ hM]
        refine tsum_congr fun z' => ?_
        simp only [← hCL, cloop, CPComp.qpure_qbind]
        rfl
    · simp only [forgerNext, forgerObs, hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        ↓reduceDIte, coinStep, logEvent, CPComp.qbind_assoc, CPComp.qpure_qbind]
      refine ⟨scratchOraclePerm m n H s, ?_⟩
      rw [accept_swapOracle_embS H r _ _ s hM]
      have hlast : ¬ pos.val + 1 < max R.V 1 := by omega
      have hacc' : readAcc vals = readChain H (R.key vk μ σ) R.V [] := by
        rw [hacc]
        congr 1
        omega
      have htest : R.test vk μ σ (readAcc vals) = S.verify (hashOf eX eY H) vk μ σ := by
        rw [hacc', R.verify_eq]
      simp only [hlast, ↓reduceDIte, htest]
      split_ifs with hc
      · simp only [CPComp.qpure_qbind, ← hCL, cloop]
        rw [hF _ rfl _ (embS_posSemidef r _ hM)]
        simp [QTest.trace, embS_trace]
      · simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]
        rw [accept_zPlace_bind r _ _ _ _ hM]
        refine tsum_congr fun z' => ?_
        simp only [← hCL, cloop, CPComp.qpure_qbind]
        rfl
  | succ j ih =>
    intro z key sub cnt l ss μ σ vk pos vals hpos hv hacc s M hM
    rw [cloop_succ_eq]
    generalize hCL : cloop (coinStep (w := forgerW m n w (Fintype.card K) r) H eQ eA
            (S.sign (hashOf eX eY H) ks.2))
      (loggedStrat (forger R eQ eA Z r ks.1)) (j + 1) = CL
    simp only [cstep, loggedStrat, forger, CPComp.qbind_assoc, CPComp.qpure_qbind]
    by_cases hp : pos.val < R.V
    · simp only [forgerNext, forgerObs, hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        ↓reduceDIte, coinStep, logEvent, CPComp.qbind_assoc, CPComp.qpure_qbind]
      have hlt : pos.val + 1 < max R.V 1 := by omega
      have hv' : ∀ i : Fin R.V, pos.val + 1 ≤ i.val → Function.update vals ⟨pos.val, hp⟩
          (some (H (R.key vk μ σ (readAcc vals)))) i = none := by
        intro i hi
        have hne : i ≠ ⟨pos.val, hp⟩ := fun h => by subst h; simp at hi
        rw [Function.update_of_ne hne]
        exact hv i (by omega)
      have hacc' : readAcc (Function.update vals ⟨pos.val, hp⟩
          (some (H (R.key vk μ σ (readAcc vals))))) =
          readChain H (R.key vk μ σ) (pos.val + 1) [] := by
        rw [readAcc_update vals _ hv, hacc, ← readChain_succ]
      obtain ⟨s', hs'⟩ := ih z key sub cnt l ss μ σ vk ⟨pos.val + 1, hlt⟩ _
        (by simp only; omega) hv' hacc' _ M hM
      refine ⟨s', ?_⟩
      rw [scratch_query_read_bind H r _ _, accept_scratchPrep_bind r _ s _ _ hM]
      simp only [hlt, ↓reduceDIte, CPComp.qpure_qbind, ← hCL]
      exact hs'
    · have := pos.isLt
      omega

omit [Inhabited Msg] [Inhabited Sig] in
/-- **One block.** One activation of the stopped real run, continued by `G`, accepts at most
what the block of `max R.V 1` activations of the logged forger, continued by `F`, accepts at the
embedded input, when the continuations are related at related states and `F` accepts with the
trace after a recorded forgery. -/
theorem accept_block_le (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w)) (r : ℕ)
    (ks : PK × SK) (H : Fin m → Fin n) (k : ℕ)
    (G : ζ × QRealSt m n Msg PK SK Sig →
      SubInstrument (RealReg m n w r K) (RealReg m n w r K) (ζ × QRealSt m n Msg PK SK Sig))
    (F : (ForgerSt ζ Msg PK Sig n T R.V × List (Fin c)) × SignerState c a →
      CPComp (m * n * forgerW m n w (Fintype.card K) r)
        ((ForgerSt ζ Msg PK Sig n T R.V × List (Fin c)) × SignerState c a))
    (hG : ∀ (z : ζ) (t : QRealSt m n Msg PK SK Sig) (key : Bool) (sub : Msg → Bool)
      (cnt : Fin (T + 1)) (l : List (Fin c)) (ss : SignerState c a) (s : Fin (m * n))
      (X : Matrix (RealReg m n w r K) (RealReg m n w r K) ℂ), X.PosSemidef →
      SimRel eQ ks H k t key sub cnt ss →
      accept (G (z, t)) (badT fun t => t.forged) X ≤
        accept (F ((idleSt z key sub cnt, l), ss)) (recT _) (embS r s X))
    (hF : ∀ q : (ForgerSt ζ Msg PK Sig n T R.V × List (Fin c)) × SignerState c a,
      q.1.1.2.2.2.2.1.isSome = true →
      ∀ M : Matrix (Fin (m * n * forgerW m n w (Fintype.card K) r))
        (Fin (m * n * forgerW m n w (Fintype.card K) r)) ℂ, M.PosSemidef →
      accept (F q) (recT _) M = (QTest.trace _).toFun M)
    (z : ζ) (t : QRealSt m n Msg PK SK Sig) (key : Bool) (sub : Msg → Bool)
    (cnt : Fin (T + 1)) (l : List (Fin c)) (ss : SignerState c a) (s : Fin (m * n))
    (X : Matrix (RealReg m n w r K) (RealReg m n w r K) ℂ) (hX : X.PosSemidef)
    (hrel : SimRel eQ ks H (k + 1) t key sub cnt ss) :
    accept (((envPlace (Unit × Unit) (Z.next z)).frame (Fin r)).bind fun x =>
        ((((fixReal S eX eY ks H w).step t x.2).frame K).frame (Fin r)).bind fun p =>
          if p.1.forged then SubInstrument.pure (x.1, p.1) else
            ((envPlace (Unit × Unit) (Z.obs x.1 p.2)).frame (Fin r)).bind fun z' => G (z', p.1))
        (badT fun t => t.forged) X ≤
      accept (CPComp.qbind (cloop (coinStep (w := forgerW m n w (Fintype.card K) r) H eQ eA
          (S.sign (hashOf eX eY H) ks.2)) (loggedStrat (forger R eQ eA Z r ks.1)) (max R.V 1)
          ((idleSt z key sub cnt, l), ss)) F) (recT _) (embS r s X) := by
  obtain ⟨b, hb⟩ : ∃ b, max R.V 1 = b + 1 := ⟨max R.V 1 - 1, by omega⟩
  have hrelk : SimRel eQ ks H k t key sub cnt ss := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrel
    exact ⟨h1, h2, h3, h4, by omega, by omega, h7⟩
  have hcl : ∀ q, cloop (coinStep (w := forgerW m n w (Fintype.card K) r) H eQ eA
            (S.sign (hashOf eX eY H) ks.2))
      (loggedStrat (forger R eQ eA Z r ks.1)) (max R.V 1) q =
        cloop (coinStep (w := forgerW m n w (Fintype.card K) r) H eQ eA
            (S.sign (hashOf eX eY H) ks.2))
      (loggedStrat (forger R eQ eA Z r ks.1)) (b + 1) q := fun q => by rw [hb]
  rw [hcl, cloop_succ_eq]
  generalize hCL : cloop (coinStep (w := forgerW m n w (Fintype.card K) r) H eQ eA
            (S.sign (hashOf eX eY H) ks.2))
    (loggedStrat (forger R eQ eA Z r ks.1)) b = CL
  simp only [cstep, loggedStrat, forger, idleSt, CPComp.qbind_assoc, CPComp.qpure_qbind]
  simp only [forgerNext, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    CPComp.qbind_assoc]
  rw [accept_zPlace_bind r _ _ _ s hX]
  refine (accept_bind_eq_tsum _ _ _ hX).trans_le (tsum_le_tsum fun x => ?_)
  obtain ⟨z', e⟩ := x
  have hM := ((envPlace (Unit × Unit) (Z.next z)).frame (Fin r)).posSemidef_branch_apply (z', e) hX
  generalize ((envPlace (Unit × Unit) (Z.next z)).frame (Fin r)).branch (z', e) X = M at hM ⊢
  rcases e with ((_ | μ | ⟨μ, σ, vk⟩) | ⟨⟩)
  · simp only [forgerObs, coinStep, logEvent, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, CPComp.qbind_assoc, CPComp.qpure_qbind]
    obtain ⟨t', hst, hrel'⟩ : ∃ t', (fixReal S eX eY ks H w).step t (Sum.inl SigEv.keyGen) =
        SubInstrument.pure (t', Sum.inl (SigOut.vk ks.1)) ∧
          SimRel eQ ks H k t' true sub cnt ss := by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrelk
      cases key
      · refine ⟨{ t with keys := some ks }, ?_, h1, h2, by simp, h4, h5, h6, h7⟩
        simp [fixReal, roSys, roStep, h1, roAct, realCl, h3, tabSig, fixSig, liftP_pure,
          PMF.pure_map]
      · refine ⟨t, ?_, h1, h2, h3, h4, h5, h6, h7⟩
        simp [fixReal, roSys, roStep, h1, roAct, realCl, h3, tabSig, fixSig, liftP_pure,
          PMF.pure_map]
    rw [hst]
    simp only [SubInstrument.frame_pure, SubInstrument.pure_bind, hrel'.2.1, Bool.false_eq_true,
      ↓reduceIte]
    rw [accept_swapOracle_embS H r _ _ s hM, accept_zPlace_bind r _ _ _ _ hM]
    refine (accept_bind_eq_tsum _ _ _ hM).trans_le (tsum_le_tsum fun x => ?_)
    have hMx := ((envPlace (Unit × Unit) (Z.obs z' (Sum.inl (SigOut.vk ks.1)))).frame
      (Fin r)).posSemidef_branch_apply x hM
    obtain ⟨s', hs'⟩ := accept_pad_tail R eQ eA Z r ks H F (recT _) b x true sub cnt l ss
      ⟨0, by omega⟩ (by simp only; omega) _ _ hMx
    rw [← hCL, hs']
    exact hG x t' true sub cnt l ss s' _ hMx hrel'
  · cases key
    · simp only [forgerObs, coinStep, logEvent, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, CPComp.qbind_assoc, CPComp.qpure_qbind]
      have hst : (fixReal S eX eY ks H w).step t (Sum.inl (SigEv.sign μ)) =
          SubInstrument.pure (t, Sum.inl SigOut.err) := by
        simp [fixReal, roSys, roStep, hrelk.1, roAct, realCl, hrelk.2.2.1, liftP_pure]
      rw [hst]
      simp only [SubInstrument.frame_pure, SubInstrument.pure_bind, hrelk.2.1, Bool.false_eq_true,
        ↓reduceIte]
      rw [accept_swapOracle_embS H r _ _ s hM, accept_zPlace_bind r _ _ _ _ hM]
      refine (accept_bind_eq_tsum _ _ _ hM).trans_le (tsum_le_tsum fun x => ?_)
      have hMx := ((envPlace (Unit × Unit) (Z.obs z' (Sum.inl SigOut.err))).frame
        (Fin r)).posSemidef_branch_apply x hM
      obtain ⟨s', hs'⟩ := accept_pad_tail R eQ eA Z r ks H F (recT _) b x false sub cnt l ss
        ⟨0, by omega⟩ (by simp only; omega) _ _ hMx
      rw [← hCL, hs']
      exact hG x t false sub cnt l ss s' _ hMx hrelk
    · have hc : cnt.val < T := by
        have := hrel.2.2.2.2.1
        omega
      simp only [forgerObs, coinStep, logEvent, hc, ↓reduceDIte, ↓reduceIte,
        CPComp.qpure_qbind]
      have hnone : ss.1 (eQ (μ, ⟨cnt.val, hc⟩)) = none :=
        hrel.2.2.2.2.2.2 μ ⟨cnt.val, hc⟩ le_rfl
      have hne : ¬ ss.2 = 0 := by
        have := hrel.2.2.2.2.2.1
        omega
      simp only [signerRound, hnone, hne, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
      have hkeys : t.keys = some ks := by simpa using hrelk.2.2.1
      simp only [fixReal, roSys, roStep, hrelk.1, roAct, realCl, hkeys, tabSig, fixSig,
        liftP_map, SubInstrument.frame_bind, SubInstrument.frame_pure, SubInstrument.bind_assoc,
        SubInstrument.pure_bind]
      have hqb : ∀ {α β γ : Type}
          (A : CPComp (m * n * forgerW m n w (Fintype.card K) r) α)
          (f : α → CPComp (m * n * forgerW m n w (Fintype.card K) r) β)
          (g : β → CPComp (m * n * forgerW m n w (Fintype.card K) r) γ),
          CPComp.qbind (A.bind f) g = A.bind fun x => CPComp.qbind (f x) g :=
        fun A f g => SubInstrument.bind_assoc A f g
      have hsl : ∀ {α : Type} (g : S.Coins → CPComp (m * n * forgerW m n w (Fintype.card K) r) α)
          (ψ : α → QTest (Fin (m * n * forgerW m n w (Fintype.card K) r)))
          (σ : Matrix (Fin (m * n * forgerW m n w (Fintype.card K) r))
            (Fin (m * n * forgerW m n w (Fintype.card K) r)) ℂ) (hσ : σ.PosSemidef),
          accept ((sampleLaw (cardLaw S.Coins) (cardLaw_sum S.Coins)).bind g) ψ σ =
            ∑ ω, (cardLaw S.Coins ω : ℝ≥0∞) * accept (g ω) ψ σ := fun g ψ σ hσ => by
        rw [accept_bind _ _ _ hσ, accept_sampleLaw _ _ _ hσ]
        rfl
      simp only [Equiv.symm_apply_apply, hrelk.2.1, Bool.false_eq_true, ↓reduceIte, hqb,
        CPComp.qpure_qbind]
      rw [accept_liftP_frame_bind (Unit × Unit) K (Fin r) _ _ _ hM,
        hsl _ _ _ (embS_posSemidef r s hM), tsum_fintype]
      refine Finset.sum_le_sum fun ω _ => ?_
      have hcard : (unifP S.Coins ω : ℝ≥0∞) = (cardLaw S.Coins ω : ℝ≥0∞) := by
        simp [unifP, cardLaw,
          ENNReal.coe_inv (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := S.Coins)))]
      rw [hcard]
      gcongr
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrel
      have hrel' : SimRel eQ ks H k
          { orc := some H, keys := some ks,
            signed := (μ, S.sign (hashOf eX eY H) ks.2 μ ω) :: t.signed, forged := false,
            incons := t.incons } true (Function.update sub μ true) ⟨cnt.val + 1, by omega⟩
          (Function.update ss.1 (eQ (μ, ⟨cnt.val, hc⟩))
            (some (eA (S.sign (hashOf eX eY H) ks.2 μ ω))), ss.2 - 1) := by
        refine ⟨rfl, rfl, by simp, ?_, by simp only; omega, by simp only; omega, ?_⟩
        · intro μ' hμ'
          by_cases e : μ' = μ
          · subst e
            simp
          · rw [Function.update_of_ne e] at hμ'
            simp [h4 μ' hμ']
        · intro μ' i hi
          have hne : eQ (μ', i) ≠ eQ (μ, ⟨cnt.val, hc⟩) := fun h => by
            have := (eQ.injective h)
            simp only [Prod.mk.injEq] at this
            simp only at hi
            grind
          simp only
          rw [Function.update_of_ne hne]
          exact h7 μ' i (by simp only at hi; omega)
      simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]
      rw [accept_zPlace_bind r _ _ _ _ hM]
      refine (accept_bind_eq_tsum _ _ _ hM).trans_le (tsum_le_tsum fun x => ?_)
      have hMx := ((envPlace (Unit × Unit)
        (Z.obs z' (Sum.inl (sigOut (S.sign (hashOf eX eY H) ks.2 μ ω))))).frame
        (Fin r)).posSemidef_branch_apply x hM
      obtain ⟨s', hs'⟩ := accept_pad_tail R eQ eA Z r ks H F (recT _) b x true
        (Function.update sub μ true) ⟨cnt.val + 1, by omega⟩ (eQ (μ, ⟨cnt.val, hc⟩) :: l)
        (Function.update ss.1 (eQ (μ, ⟨cnt.val, hc⟩))
          (some (eA (S.sign (hashOf eX eY H) ks.2 μ ω))), ss.2 - 1)
        ⟨0, by omega⟩ (by simp only; omega) _ _ hMx
      rw [← hCL, hs']
      exact hG x _ true _ _ _ _ s' _ hMx hrel'
  · cases key
    · simp only [forgerObs, coinStep, logEvent, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, CPComp.qbind_assoc, CPComp.qpure_qbind]
      have hst : (fixReal S eX eY ks H w).step t (Sum.inl (SigEv.verify μ σ vk)) =
          SubInstrument.pure (t, Sum.inl SigOut.err) := by
        simp [fixReal, roSys, roStep, hrelk.1, roAct, realCl, hrelk.2.2.1, liftP_pure]
      rw [hst]
      simp only [SubInstrument.frame_pure, SubInstrument.pure_bind, hrelk.2.1, Bool.false_eq_true,
        ↓reduceIte]
      rw [accept_swapOracle_embS H r _ _ s hM, accept_zPlace_bind r _ _ _ _ hM]
      refine (accept_bind_eq_tsum _ _ _ hM).trans_le (tsum_le_tsum fun x => ?_)
      have hMx := ((envPlace (Unit × Unit) (Z.obs z' (Sum.inl SigOut.err))).frame
        (Fin r)).posSemidef_branch_apply x hM
      obtain ⟨s', hs'⟩ := accept_pad_tail R eQ eA Z r ks H F (recT _) b x false sub cnt l ss
        ⟨0, by omega⟩ (by simp only; omega) _ _ hMx
      rw [← hCL, hs']
      exact hG x t false sub cnt l ss s' _ hMx hrelk
    · have hkeys : t.keys = some ks := by simpa using hrelk.2.2.1
      have hst : (fixReal S eX eY ks H w).step t (Sum.inl (SigEv.verify μ σ vk)) =
          SubInstrument.pure
            ({ t with
                forged := t.forged ||
                  isForgeryO ks.1 t.signed μ vk (S.verify (hashOf eX eY H) vk μ σ)
                incons := t.incons ||
                  isInconsO ks.1 t.signed μ σ vk (S.verify (hashOf eX eY H) vk μ σ) },
              Sum.inl (SigOut.result (S.verify (hashOf eX eY H) vk μ σ))) := by
        simp [fixReal, roSys, roStep, hrelk.1, roAct, realCl, hkeys, tabSig, fixSig, liftP_pure]
      refine le_of_le_of_eq (b := accept (CPComp.qbind (cloop
          (coinStep (w := forgerW m n w (Fintype.card K) r) H eQ eA (S.sign (hashOf eX eY H) ks.2))
          (loggedStrat (forger R eQ eA Z r ks.1)) (b + 1)
            ((((z', true, sub, cnt, none, ⟨0, by omega⟩, some (μ, σ, vk), fun _ => none,
              FMode.read) : ForgerSt ζ Msg PK Sig n T R.V), l), ss)) F) (recT _) (embS r s M))
        ?_ ?hfold
      case hfold =>
        rw [cloop_succ_eq, hCL]
        simp only [cstep, loggedStrat, forger, CPComp.qbind_assoc, CPComp.qpure_qbind]
        simp only [forgerNext, forgerObs, readAcc_none, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte, coinStep, logEvent]
      obtain ⟨s', hs'⟩ := accept_read_tail R eQ eA Z r ks H F hF b z' true sub cnt l ss μ σ vk
        ⟨0, by omega⟩ (fun _ => none) (by simp only; omega) (fun _ _ => rfl) readAcc_none s M hM
      rw [hs', hst]
      simp only [SubInstrument.frame_pure, SubInstrument.pure_bind, hrelk.2.1, Bool.false_or]
      by_cases hrec : vk = ks.1 ∧ sub μ = false ∧ S.verify (hashOf eX eY H) vk μ σ = true
      · rw [ite_eq_left hrec]
        exact accept_le_trace _ _ hM
      · rw [ite_eq_right hrec]
        have hf : isForgeryO ks.1 t.signed μ vk (S.verify (hashOf eX eY H) vk μ σ) = false := by
          have h4 := hrelk.2.2.2.1 μ
          simp only [isForgeryO]
          grind
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        refine (accept_bind_eq_tsum _ _ _ hM).trans_le (tsum_le_tsum fun x => ?_)
        have hMx := ((envPlace (Unit × Unit)
          (Z.obs z' (Sum.inl (SigOut.result (S.verify (hashOf eX eY H) vk μ σ))))).frame
          (Fin r)).posSemidef_branch_apply x hM
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrelk
        exact hG x _ true sub cnt l ss s' _ hMx ⟨h1, by simp, h3, h4, h5, h6, h7⟩
  · simp only [forgerObs, coinStep, logEvent, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, CPComp.qbind_assoc, CPComp.qpure_qbind]
    simp only [fixReal, roSys, roStep, hrel.1, roAct, SubInstrument.frame_bind,
      SubInstrument.frame_pure, SubInstrument.bind_assoc, SubInstrument.pure_bind]
    simp only [hrel.2.1, Bool.false_eq_true, ↓reduceIte]
    refine (accept_bind_unit _ _ _ hM).trans_le ?_
    have hM2 := ((((CPComp.unitary (oracleU m n w H) : CPComp (m * n * w) Unit).frame
      (Unit × Unit)).frame K).frame (Fin r)).posSemidef_branch_apply () hM
    rw [accept_oracle_bind H r _ _ s hM, accept_zPlace_bind r _ _ _ s hM2]
    refine (accept_bind_eq_tsum _ _ _ hM2).trans_le (tsum_le_tsum fun x => ?_)
    have hMx := ((envPlace (Unit × Unit) (Z.obs z' (Sum.inr ()))).frame
      (Fin r)).posSemidef_branch_apply x hM2
    obtain ⟨s', hs'⟩ := accept_pad_tail R eQ eA Z r ks H F (recT _) b x key sub cnt l ss
      ⟨0, by omega⟩ (by simp only; omega) _ _ hMx
    rw [← hCL, hs']
    exact hG x t key sub cnt l ss s' _ hMx hrelk

omit [Inhabited Msg] [Inhabited Sig] in
/-- **The block simulation, from related states.** The stopped real run of `k` activations
accepts at the forgery flag at most what the `k` blocks of the logged forger accept at a recorded
forgery, at the embedded input. -/
theorem accept_gstop_le_forgerRun (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w)) (r : ℕ)
    (ks : PK × SK) (H : Fin m → Fin n) :
    ∀ (k : ℕ) (z : ζ) (t : QRealSt m n Msg PK SK Sig) (key : Bool) (sub : Msg → Bool)
      (cnt : Fin (T + 1)) (l : List (Fin c)) (ss : SignerState c a) (s : Fin (m * n))
      (X : Matrix (RealReg m n w r K) (RealReg m n w r K) ℂ), X.PosSemidef →
      SimRel eQ ks H k t key sub cnt ss →
      accept (gstop (fun z => (envPlace (Unit × Unit) (Z.next z)).frame (Fin r))
          (fun t e => (((fixReal S eX eY ks H w).step t e).frame K).frame (Fin r))
          (fun z o => (envPlace (Unit × Unit) (Z.obs z o)).frame (Fin r))
          (fun t => t.forged) k (z, t)) (badT fun t => t.forged) X ≤
        accept (cloop (coinStep (w := forgerW m n w (Fintype.card K) r) H eQ eA
          (S.sign (hashOf eX eY H) ks.2)) (loggedStrat (forger R eQ eA Z r ks.1))
          (k * max R.V 1) ((idleSt z key sub cnt, l), ss)) (recT _) (embS r s X) := by
  intro k
  induction k with
  | zero =>
    intro z t key sub cnt l ss s X hX hrel
    simp [gstop, accept_pure, badT, hrel.2.1, QTest.zero]
  | succ k ih =>
    intro z t key sub cnt l ss s X hX hrel
    have hM : (k + 1) * max R.V 1 = max R.V 1 + k * max R.V 1 := by ring
    rw [hM, cloop_add]
    exact accept_block_le R eQ eA Z r ks H k _ _ ih
      (fun q hq M hM => accept_cloop_rec R eQ eA Z r ks H _ q hq M hM) z t key sub cnt l ss s X
      hX hrel

omit [Inhabited Msg] [Inhabited Sig] in
/-- **The block simulation.** At a key pair and a table, the acceptance of the stopped run of `Z`
against the real signer at the forgery flag is at most the probability that the forger of `Z`,
started from `forgerInit`, records a forgery. -/
theorem accept_fixReal_le_rec (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w))
    (hT : Z.rounds ≤ T) (r : ℕ)
    (ρ : Matrix (Fin (m * n * w) × Fin r) (Fin (m * n * w) × Fin r) ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (ks : PK × SK) (H : Fin m → Fin n) :
    accept ((qstopQ (fixReal S eX eY ks H w) (fun t => t.forged) Z Z.rounds
        (Z.init, (fixReal S eX eY ks H w).init)).frame (Fin r)) (badT fun t => t.forged)
        (((appendBasis Z.initReg).frame (Fin r)).branch ()
          (((appendBasis (qRealSig (tabSig S eX eY) w).initReg).frame (Fin r)).branch () ρ)) ≤
      CPComp.prTrue (CPComp.qbind (forgerRun R eQ eA Z r ks H) fun p =>
        CPComp.qpure p.1.1.2.2.2.2.1.isSome) (forgerInit Z r ρ hρ htr) := by
  have hρ₁ := ((appendBasis Z.initReg).frame (Fin r)).posSemidef_branch_apply ()
    (((appendBasis (qRealSig (tabSig S eX eY) w).initReg).frame (Fin r)).posSemidef_branch_apply
      () hρ)
  have hbr : CPComp.prTrue (CPComp.qbind (forgerRun R eQ eA Z r ks H) fun p =>
      CPComp.qpure p.1.1.2.2.2.2.1.isSome) (forgerInit Z r ρ hρ htr) =
      accept (forgerRun R eQ eA Z r ks H) (recT _) (forgerInit Z r ρ hρ htr).val := by
    rw [← CPComp.bind_eq_qbind, CPComp.prTrue_bind]
    refine tsum_congr fun p => ?_
    cases h : p.1.1.2.2.2.2.1.isSome <;>
      simp [recT, h, QTest.trace, QTest.zero, CPComp.toQComp_qpure, Quantum.QComp.qpure]
  have hinit : ∃ s, (forgerInit Z r ρ hρ htr).val = embS r s
      (((appendBasis Z.initReg).frame (Fin r)).branch ()
        (((appendBasis (qRealSig (tabSig S eX eY) w).initReg).frame (Fin r)).branch () ρ)) := by
    have hne : Nonempty (Fin (m * n * w) × Fin r) := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp [Matrix.trace] at htr
    refine ⟨finProdFinEquiv ((oracleIndex m n w).symm
      (Classical.arbitrary (Fin (m * n * w) × Fin r)).1).1, ?_⟩
    ext i j
    obtain ⟨⟨⟨⟨⟨x, u⟩, k⟩, y⟩, q⟩, rfl⟩ := (embEq m n w r K).symm.surjective i
    obtain ⟨⟨⟨⟨⟨x', u'⟩, k'⟩, y'⟩, q'⟩, rfl⟩ := (embEq m n w r K).symm.surjective j
    simp only [forgerInit, embS, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    simp only [embEq, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.apply_symm_apply,
      Equiv.coe_fn_symm_mk, Equiv.prodCongr_apply, Equiv.prodProdProdComm_apply,
      Equiv.prodComm_apply, Equiv.refl_apply, Prod.map, Prod.swap, Matrix.kronecker,
      Matrix.kroneckerMap_apply, Matrix.diagonal_apply, DSubInstrument.branch_frame_apply,
      MatrixMap.amplify_apply, appendBasis_branch_apply, Matrix.submatrix_apply]
    rw [ite_eq_left (⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩ :
      u = (qRealSig (tabSig S eX eY) w).initReg ∧ u' = (qRealSig (tabSig S eX eY) w).initReg)]
    split_ifs <;> simp_all
  obtain ⟨s₀, hs₀⟩ := hinit
  rw [hbr, hs₀]
  simp only [qstopQ, gstop_frame]
  exact accept_gstop_le_forgerRun R eQ eA Z r ks H Z.rounds Z.init _ false (fun _ => false) 0 []
    ((fun _ => none), Z.rounds) s₀ _ hρ₁ (by simp [SimRel, fixReal, roSys, hT])

omit [DecidableEq Sig] in
/-- **A recorded forgery wins on every outcome of the run.** At an outcome of the run of the
logged forger whose branch is nonzero, a recorded pair verifies under the public key at the hash
of `H`, and its message is the message of no logged round. -/
theorem forgerRun_rec_wins (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w)) (r : ℕ)
    (ks : PK × SK) (H : Fin m → Fin n)
    (p : (ForgerSt ζ Msg PK Sig n T R.V × List (Fin c)) × SignerState c a)
    (M : Matrix (Fin (m * n * forgerW m n w (Fintype.card K) r))
      (Fin (m * n * forgerW m n w (Fintype.card K) r)) ℂ) (_hM : M.PosSemidef)
    (hp : (forgerRun R eQ eA Z r ks H).toQComp.branch p M ≠ 0)
    (hrec : p.1.1.2.2.2.2.1.isSome = true) :
    forgeWins S eX eY eQ ks.1 H (p.1.1.2.2.2.2.1.getD default) p.1.2 = true := by
  have hb : (forgerRun R eQ eA Z r ks H).branch p ≠ 0 := by
    intro h0
    apply hp
    simp [h0]
  have hI := branchSupp_cloop _ _ (fun q => FInv R eQ ks.1 H q.1)
    (cstep_forger_inv R eQ eA Z r ks H) _ _ (by simp [FInv, forger]) p hb
  obtain ⟨⟨⟨z, key, sub, cnt, rec, pos, ver, vals, md⟩, l⟩, ss⟩ := p
  obtain ⟨hlog, hrec', -⟩ := hI
  obtain ⟨⟨μ, σ⟩, rfl⟩ := Option.isSome_iff_exists.1 hrec
  obtain ⟨hsub, hver⟩ := hrec' μ σ rfl
  simp only [forgeWins, Option.getD_some, hver, Bool.true_and, decide_eq_true_eq]
  grind

omit [DecidableEq Sig] in
/-- **A recorded forgery wins.** The probability that the forger records a forgery is at most its
winning probability at the key pair `ks` and the table `H`. -/
theorem prTrue_rec_le_prForgeStrat (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w)) (r : ℕ)
    (ρF : DensityMatrix (m * n * forgerW m n w (Fintype.card K) r)) (ks : PK × SK)
    (H : Fin m → Fin n) :
    CPComp.prTrue (CPComp.qbind (forgerRun R eQ eA Z r ks H) fun p =>
        CPComp.qpure p.1.1.2.2.2.2.1.isSome) ρF ≤
      prForgeStrat S eX eY eQ eA (forger R eQ eA Z r) (fun _ => ρF)
        (fun _ => forgerForge (K := K) (w := w) (r := r)) Z.rounds ks H := by
  unfold prForgeStrat viewAcc forgeAcc freshSys
  rw [qview_eq_cloop _ _ (fun _ _ => rfl)]
  simp only [CPComp.qbind_assoc, CPComp.qpure_qbind, forgerForge]
  refine prTrue_qbind_mono_of_branch_ne (forgerRun R eQ eA Z r ks H) _ _
    (fun p => p.1.1.2.2.2.2.1.isSome = true →
      forgeWins S eX eY eQ ks.1 H (p.1.1.2.2.2.2.1.getD default) p.1.2 = true)
    (fun p M hM hp => forgerRun_rec_wins R eQ eA Z r ks H p M hM hp) ?_ ρF
  intro p hp M hM
  exact trace_re_qpure_mono _ _ hp M hM

/-- **The forgery flag at an input is a win of the forger.** At an input of trace `1` on the
environment register and a reference register, the mass of the forgery flag in the run of `Z`
against the real signer is at most the EUF-CMA advantage of the forger of `Z` from
`forgerInit`. -/
theorem flag_forged_le_qEUFCMAStrat (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w))
    (hT : Z.rounds ≤ T) (r : ℕ)
    (ρ : Matrix (Fin (m * n * w) × Fin r) (Fin (m * n * w) × Fin r) ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) :
    ENNReal.ofReal ((((qFlagQ (qRealSig (tabSig S eX eY) w) (fun t => t.forged) Z).frame
        (Fin r)).branch true ρ).trace.re) ≤
      qEUFCMAStrat S eX eY eQ eA (forger R eQ eA Z r) (fun _ => forgerInit Z r ρ hρ htr)
        (fun _ => forgerForge (K := K) (w := w) (r := r)) Z.rounds := by
  rw [ofReal_flag_eq _ _ Z (Fin r) hρ, accept_qstop_realSig_eq_avg Z r ρ hρ]
  unfold qEUFCMAStrat
  gcongr with ks H
  exact (accept_fixReal_le_rec R eQ eA Z hT r ρ hρ htr ks H).trans
    (prTrue_rec_le_prForgeStrat R eQ eA Z r _ ks H)

/-- **Layer B, the forgery flag.** The mass of the forgery flag in the run of `Z` against the
real signer is at most the advantage of the forger of `Z`. -/
theorem flagMass_forged_le (R : VerifyReads S eX eY) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w))
    (hT : Z.rounds ≤ T) :
    flagMass (qFlagQ (qRealSig (tabSig S eX eY) w) (fun t => t.forged) Z) ≤
      forgerAdv S eX eY R eQ eA Z :=
  flagMass_le_of_trace_one _ fun r ρ hρ htr =>
    (flag_forged_le_qEUFCMAStrat R eQ eA Z hT r ρ hρ htr).trans
      (le_iSup_of_le r (le_iSup_of_le (forgerInit Z r ρ hρ htr) le_rfl))

/-- The invariant of the runs of the real signer of a complete scheme: no inconsistency, the key
pair is in the support of the key generation, and every recorded signature verifies at the
table of the state under the key pair of the state. -/
def RealInv (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m) (eY : Y ≃ Fin n)
    (t : QRealSt m n Msg PK SK Sig) : Prop :=
  t.incons = false ∧ (∀ ks, t.keys = some ks → ks ∈ S.keygen.support) ∧
    ∀ μ σ, (μ, some σ) ∈ t.signed →
      ∃ ks H, t.keys = some ks ∧ t.orc = some H ∧ S.verify (hashOf eX eY H) ks.1 μ σ = true

omit [Inhabited Msg] [Inhabited Sig] in
/-- **Layer B, the inconsistency flag.** For a complete scheme the inconsistency flag has
mass `0` in the run of every environment against the real signer. -/
theorem flagMass_incons_eq_zero (hS : Complete S)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w)) :
    flagMass (qFlagQ (qRealSig (tabSig S eX eY) w) (fun t => t.incons) Z) = 0 := by
  refine flagMass_qFlagQ_eq_zero _ _ (RealInv S eX eY) ?_ ?_ ?_ Z
  · simp [qRealSig, roSys, RealInv]
  · intro t e p ht hne
    have hne' : (roStep (w := w) (fun t : QRealSt m n Msg PK SK Sig => t.orc)
        (fun t H => { t with orc := some H }) (realCl (tabSig S eX eY)) t e).branch p ≠ 0 :=
      branch_ne_of_frame _ _ p hne
    refine roStep_branch_ne_tab _ _ _ _ ?_ ?_ ?_ t e p ht hne'
    · intro t H _
      rfl
    · intro t H h0 ht
      grind [RealInv]
    · intro t e H x htab ht hx
      cases e with
      | keyGen =>
        unfold RealInv at ht ⊢
        cases hkeys : t.keys <;> simp [realCl, hkeys] at hx <;>
          grind [tabSig, PMF.mem_support_iff]
      | sign μ =>
        unfold RealInv at ht ⊢
        cases hkeys : t.keys with
        | none =>
          simp [realCl, hkeys] at hx
          grind
        | some val =>
          have hc := hS (hashOf eX eY H) val (ht.2.1 val hkeys) μ
          simp only [realCl, hkeys, PMF.support_map, Set.mem_image, PMF.mem_support_iff,
            ne_eq] at hx
          obtain ⟨r, -, rfl⟩ := hx
          have hrfl : (tabSig S eX eY).sign H val.2 μ r =
              S.sign (hashOf eX eY H) val.2 μ r := rfl
          simp only [hrfl]
          grind
      | verify μ σ vk =>
        unfold RealInv at ht ⊢
        cases hkeys : t.keys <;> simp [realCl, hkeys] at hx <;> grind [isInconsO, tabSig]
  · grind [RealInv]

end Forger

/-! ## The realization up to the advantage of the forger -/

section Realize

variable {m n w a : ℕ} [NeZero n] {Msg PK SK Sig X Y : Type} [DecidableEq Msg] [DecidableEq PK]
  [DecidableEq Sig] [Inhabited Msg] [Inhabited Sig] {c : ℕ → ℕ}

/-- **The real signer realizes `F_SIG` up to the advantage of the forger (genuine UC).** Behind
the simulator `qFSigSim`, the views of an environment `Z` with quantum memory against the real
signer and against `F_SIG` are within the advantage of the forger of `Z`, with one tag and one
signing call per activation of `Z`, plus the mass of the inconsistency flag. -/
theorem qRealSig_realizesSimQB_qFSig_eufcma (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (R : VerifyReads S eX eY) (eQ : (T : ℕ) → Msg × Fin T ≃ Fin (c T))
    (eA : Option Sig ≃ Fin a) :
    QRealizesSimQB (qRealSig (tabSig S eX eY) w) (qFSig S.Coins w) (qFSigSim (tabSig S eX eY) w)
      fun _ _ _ _ Z => forgerAdv S eX eY R (eQ Z.rounds) eA Z +
        flagMass (qFlagQ (qRealSig (tabSig S eX eY) w) (fun t => t.incons) Z) :=
  fun K _ _ ζ Z => (qRealSig_realizesSimQB_qFSig (tabSig S eX eY) K ζ Z).trans
    (add_le_add (flagMass_forged_le R (eQ Z.rounds) eA Z le_rfl) le_rfl)

/-- **A complete scheme realizes `F_SIG` up to the advantage of the forger (genuine UC).** -/
theorem qRealSig_realizesSimQB_qFSig_of_complete (S : QROMSigV Msg PK SK Sig X Y)
    (eX : X ≃ Fin m) (eY : Y ≃ Fin n) (R : VerifyReads S eX eY) (hS : Complete S)
    (eQ : (T : ℕ) → Msg × Fin T ≃ Fin (c T)) (eA : Option Sig ≃ Fin a) :
    QRealizesSimQB (qRealSig (tabSig S eX eY) w) (qFSig S.Coins w) (qFSigSim (tabSig S eX eY) w)
      fun _ _ _ _ Z => forgerAdv S eX eY R (eQ Z.rounds) eA Z := by
  intro K _ _ ζ Z
  have h := qRealSig_realizesSimQB_qFSig_eufcma (w := w) S eX eY R eQ eA K ζ Z
  simpa only [flagMass_incons_eq_zero (eX := eX) (eY := eY) hS Z, add_zero] using h

/-- **A complete scheme at one environment.** If `b` bounds the EUF-CMA advantage of the
forger of `Z` at every reference dimension and initial state, then the views of `Z` against the
real signer and against `F_SIG` behind `qFSigSim` are within `b`. -/
theorem cpDist_qRealSig_qFSig_le_of_forger (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (R : VerifyReads S eX eY) (hS : Complete S)
    (eQ : (T : ℕ) → Msg × Fin T ≃ Fin (c T)) (eA : Option Sig ≃ Fin a) (K : Type) [Fintype K]
    [DecidableEq K] (ζ : Type)
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w)) {b : ℝ≥0∞}
    (hb : ∀ (r : ℕ) (ρ : DensityMatrix (m * n * forgerW m n w (Fintype.card K) r)),
      qEUFCMAStrat S eX eY (eQ Z.rounds) eA (forger R (eQ Z.rounds) eA Z r) (fun _ => ρ)
        (fun _ => forgerForge (K := K) (w := w) (r := r)) Z.rounds ≤ b) :
    cpDist (qviewQ (qRealSig (tabSig S eX eY) w) Z)
      (simViewQ (qFSig S.Coins w) (qFSigSim (tabSig S eX eY) w) Z) ≤ b :=
  (qRealSig_realizesSimQB_qFSig_of_complete (w := w) S eX eY R hS eQ eA K ζ Z).trans
    (iSup_le fun r => iSup_le fun ρ => hb r ρ)

end Realize

end CatCrypt.Crypto.Signatures.FSigQROM

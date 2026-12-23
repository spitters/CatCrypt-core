/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QRealizesUpToBad
public import CatCryptCore.Crypto.Signatures.FSigO
public import CatCryptCore.Quantum.QROM.SigGameV
public import CatCryptCore.Quantum.QROM.CompressedSys
public import CatCryptCore.Quantum.QSimTimed
public import CatCryptCore.Quantum.QPullbackCascade

/-!
# The signature functionality over a global quantum random oracle

Two quantum reactive systems over the interface of a quantum random oracle `Fin m → Fin n`:
the real signer of a scheme `S : QROMSigV` and the signature functionality `F_SIG` whose
registered algorithm reads the oracle table at classical points. Both are instances of one
combinator `roSys`: the oracle table is sampled uniformly at the first activation, a quantum
query applies the standard oracle of the table, and every other event runs a classical
randomised step with read access to the table.

The simulator `qFSigSim` samples the key pair at the first key generation, registers the
algorithm of the scheme at that key pair with `F_SIG`, answers that key generation with the
verification key, and forwards every other event and every query. The real system and the
functionality behind the simulator agree until the real verification accepts a forgery or
rejects a recorded signature (the flags of `isForgeryO` and `isInconsO`), so the views of every
environment with quantum memory are within the mass of the two flags in the run of the real
system (`qRealSig_realizesSimQB_qFSig`).

## Main definitions

* `roSys`: classical randomised steps with table reads beside a query port.
* `qRealSig`, `qFSig`, `qFSigSim`: the real signer, the functionality and the simulator.

## Main results

* `qRealSig_realizesSimQB_qFSig`: the real signer realizes `F_SIG` behind `qFSigSim` up to the
  mass of the forgery flag and the mass of the inconsistency flag.

## References

* [Canetti — Universally Composable Signature, Certification, and Authentication, CSFW 2004]
* [Zhandry — How to Record Quantum Queries, CRYPTO 2019]
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Crypto.Signatures.FSigQROM

open _root_.Quantum CatCrypt.Prob CatCrypt.Quantum CatCrypt.Quantum.ReactiveUC
open CatCrypt.Quantum.QROM CatCrypt.Quantum.UnitaryChannel
open CatCrypt.Crypto.Signatures.FSigSys CatCrypt.Crypto.Signatures.FSigRO
open scoped ENNReal

/-! ## Classical draws and the support of a run -/

section Lift

variable {d : ℕ} {α β : Type}

/-- The uniform distribution on a finite nonempty type. -/
def unifP (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => ((Fintype.card α : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

/-- The classical draw from the distribution `μ` on the register `Fin d`. -/
def liftP (μ : PMF α) : CPComp d α := CPComp.sample (μ.map some)

/-- The draw from a point mass is `pure`. -/
theorem liftP_pure (a : α) : (liftP (PMF.pure a) : CPComp d α) = SubInstrument.pure a := by
  rw [liftP, PMF.pure_map]
  exact CPComp.sample_pure a

/-- The draw from a bind is the sequence of the draws. -/
theorem liftP_bind (μ : PMF α) (f : α → PMF β) :
    (liftP (μ.bind f) : CPComp d β) = (liftP μ).bind fun a => liftP (f a) := by
  have e : (μ.bind f).map some = SDistr.bind (μ.map some) fun a => (f a).map some := by
    simp only [SDistr.bind, PMF.bind_map, PMF.map_bind]
    rfl
  rw [liftP, e, CPComp.sample_bind]
  rfl

/-- The draw from an image is the draw followed by the map. -/
theorem liftP_map (μ : PMF α) (g : α → β) :
    (liftP (μ.map g) : CPComp d β) = (liftP μ).bind fun a => SubInstrument.pure (g a) := by
  rw [← PMF.bind_pure_comp, liftP_bind]
  simp only [Function.comp_apply, liftP_pure]

/-- Two classical draws commute. -/
theorem liftP_swap {γ : Type} (μ : PMF α) (ν : PMF β) (g : α → β → γ) :
    ((liftP μ : CPComp d α).bind fun a => (liftP ν).bind fun b => SubInstrument.pure (g a b)) =
      (liftP ν).bind fun b => (liftP μ).bind fun a => SubInstrument.pure (g a b) := by
  have h := congrArg (liftP (d := d)) (PMF.bind_comm μ ν fun a b => PMF.pure (g a b))
  simpa only [liftP_bind, liftP_pure] using h

/-- The draw from a distribution is lossless. -/
theorem liftP_lossless (μ : PMF α) : (liftP μ : CPComp d α).Lossless := by
  intro ρ
  rw [(liftP μ).isCPTNIFamily.familyTrace_apply]
  have h : ∀ i, (PMF.map some μ) (some i) = μ i := fun i => by
    rw [PMF.map_apply]
    exact (tsum_eq_single i (fun b hb => by simp [hb.symm])).trans (by simp)
  simp only [liftP, sample_branch_apply, Matrix.trace_smul, smul_eq_mul, h]
  rw [tsum_mul_right, ← Complex.ofReal_tsum,
    ← ENNReal.tsum_toReal_eq (fun i => PMF.apply_ne_top μ i), PMF.tsum_coe]
  simp

/-- A nonzero branch of the draw is at a point of the support. -/
theorem mem_support_of_liftP_branch {μ : PMF α} {a : α}
    (h : (liftP μ : CPComp d α).branch a ≠ 0) : a ∈ μ.support := by
  have h0 : (PMF.map some μ) (some a) = μ a := by
    rw [PMF.map_apply]
    exact (tsum_eq_single a (fun b hb => by simp [hb.symm])).trans (by simp)
  by_contra hn
  have hz : μ a = 0 := by simpa [PMF.mem_support_iff] using hn
  refine h (LinearMap.ext fun ρ => ?_)
  rw [liftP, sample_branch_apply, h0, hz]
  simp

end Lift

section Support

variable {Y : Type} [Fintype Y] {α β : Type}

/-- A nonzero branch of a sequence comes from a nonzero branch of a continuation at a nonzero
branch of the first part. -/
theorem exists_of_bind_branch_ne {P : SubInstrument Y Y α} {k : α → SubInstrument Y Y β} {b : β}
    (h : (P.bind k).branch b ≠ 0) : ∃ a, P.branch a ≠ 0 ∧ (k a).branch b ≠ 0 := by
  by_contra hn
  push Not at hn
  refine h (LinearMap.ext fun ρ => ?_)
  rw [SubInstrument.bind, DSubInstrument.branch_bind_apply]
  refine (tsum_congr fun a => ?_).trans tsum_zero
  by_cases ha : P.branch a = 0
  · simp [ha]
  · simp [hn a ha]

/-- A nonzero branch of `pure a` is at `a`. -/
theorem eq_of_pure_branch_ne {a b : α}
    (h : (SubInstrument.pure a : SubInstrument Y Y α).branch b ≠ 0) : a = b := by
  by_contra hne
  exact h (SubInstrument.branch_pure_of_ne (Ne.symm hne))

end Support

/-! ## Classical steps with table reads beside a query port -/

section RoSys

variable {m n w : ℕ} [NeZero n] {τ E O : Type}

/-- One activation at the table `H` from the state `t`: a classical event `inl e` draws the
new state and the output from `cl t e H`; a query `inr ()` applies the standard oracle of
`H`. -/
def roAct (cl : τ → E → (Fin m → Fin n) → PMF (τ × O)) (t : τ) (H : Fin m → Fin n) :
    E ⊕ Unit → CPComp (m * n * w) (τ × (O ⊕ Unit))
  | .inl e => (liftP (cl t e H)).bind fun p => SubInstrument.pure (p.1, .inl p.2)
  | .inr () => (CPComp.unitary (oracleU m n w H)).bind fun _ => SubInstrument.pure (t, .inr ())

/-- One activation from the state `t`: the activation at the table of `t`, after a uniform
draw of the table when `t` has none. -/
def roStep (tab : τ → Option (Fin m → Fin n)) (setTab : τ → (Fin m → Fin n) → τ)
    (cl : τ → E → (Fin m → Fin n) → PMF (τ × O)) (t : τ) (e : E ⊕ Unit) :
    CPComp (m * n * w) (τ × (O ⊕ Unit)) :=
  match tab t with
  | some H => roAct cl t H e
  | none => (liftP (unifP (Fin m → Fin n))).bind fun H =>
      roAct cl (setTab t H) H e

/-- **Classical randomised steps with table reads beside a query port.** The system with
private register `H` in the basis state `h₀` whose activations are `roStep`: the table is drawn
uniformly at the first activation and stored by `setTab`, a query applies the standard oracle
of the table, and a classical event runs the randomised step `cl` at the table. -/
def roSys (H : Type) [Fintype H] (h₀ : H) (init : τ) (tab : τ → Option (Fin m → Fin n))
    (setTab : τ → (Fin m → Fin n) → τ) (cl : τ → E → (Fin m → Fin n) → PMF (τ × O)) :
    QSys H τ (E ⊕ Unit) (O ⊕ Unit) (m * n * w) where
  init := init
  initReg := h₀
  step t e := (roStep tab setTab cl t e).frame H

/-- The activations of `roStep` are lossless. -/
theorem roStep_lossless (tab : τ → Option (Fin m → Fin n)) (setTab : τ → (Fin m → Fin n) → τ)
    (cl : τ → E → (Fin m → Fin n) → PMF (τ × O)) (t : τ) (e : E ⊕ Unit) :
    (roStep (w := w) tab setTab cl t e).Lossless := by
  have hact : ∀ (t : τ) (H : Fin m → Fin n) (e : E ⊕ Unit),
      (roAct (w := w) cl t H e).Lossless := by
    intro t H e
    cases e with
    | inl e => exact (liftP_lossless _).bind fun _ => DSubInstrument.lossless_ret _ _
    | inr u =>
      cases u
      refine Quantum.SubInstrument.Lossless.bind ?_ fun _ => DSubInstrument.lossless_ret _ _
      rw [unitary_eq_ofKraus]
      exact DSubInstrument.lossless_ofKraus _ _
  unfold roStep
  split
  · exact hact _ _ _
  · exact (liftP_lossless _).bind fun _ => hact _ _ _

/-- A property of states that `setTab` and the supports of `cl` keep is kept by every nonzero
branch of `roStep`. -/
theorem roStep_branch_ne (P : τ → Prop) (tab : τ → Option (Fin m → Fin n))
    (setTab : τ → (Fin m → Fin n) → τ) (cl : τ → E → (Fin m → Fin n) → PMF (τ × O))
    (hset : ∀ t H, P t → P (setTab t H))
    (hcl : ∀ t e H x, P t → x ∈ (cl t e H).support → P x.1)
    (t : τ) (e : E ⊕ Unit) (p : τ × (O ⊕ Unit)) (ht : P t)
    (hp : (roStep (w := w) tab setTab cl t e).branch p ≠ 0) : P p.1 := by
  have hact : ∀ (t : τ) (H : Fin m → Fin n), P t →
      (roAct (w := w) cl t H e).branch p ≠ 0 → P p.1 := by
    intro t H ht hp
    cases e with
    | inl e =>
      obtain ⟨x, hx, hk⟩ := exists_of_bind_branch_ne hp
      have hx' := mem_support_of_liftP_branch hx
      rw [← eq_of_pure_branch_ne hk]
      exact hcl t e H x ht hx'
    | inr u =>
      cases u
      obtain ⟨_, _, hk⟩ := exists_of_bind_branch_ne hp
      rw [← eq_of_pure_branch_ne hk]
      exact ht
  unfold roStep at hp
  split at hp
  · exact hact _ _ ht hp
  · obtain ⟨H, _, hk⟩ := exists_of_bind_branch_ne hp
    exact hact _ _ (hset t H ht) hk

end RoSys

/-! ## The two worlds -/

section Worlds

variable {m n w : ℕ} [NeZero n] {Msg PK SK Sig Coins : Type}

/-- An algorithm registered with `F_SIG`: a verification key, a signing function and a
verification function, both reading the oracle table. -/
structure QSigAlg (m n : ℕ) (Msg PK Sig Coins : Type) where
  /-- The verification key. -/
  vk : PK
  /-- Signing at the table, with the message and the coins; `none` is a signing failure. -/
  sign : (Fin m → Fin n) → Msg → Coins → Option Sig
  /-- Verification at the table. -/
  verify : (Fin m → Fin n) → PK → Msg → Sig → Bool

/-- The state of the real signer: the oracle table once drawn, the key pair once generated,
the submitted messages with their signatures, and the flags of a forgery and of an
inconsistency. -/
structure QRealSt (m n : ℕ) (Msg PK SK Sig : Type) where
  /-- The oracle table. -/
  orc : Option (Fin m → Fin n)
  /-- The key pair. -/
  keys : Option (PK × SK)
  /-- The submitted messages with the results of their attempts. -/
  signed : List (Msg × Option Sig)
  /-- A verification accepted a forgery. -/
  forged : Bool
  /-- A verification rejected a recorded signature. -/
  incons : Bool

/-- The state of `F_SIG`: the oracle table once drawn, the registered algorithm, the submitted
messages with their signatures. -/
structure QFSigSt (m n : ℕ) (Msg PK Sig Coins : Type) where
  /-- The oracle table. -/
  orc : Option (Fin m → Fin n)
  /-- The registered algorithm. -/
  alg : Option (QSigAlg m n Msg PK Sig Coins)
  /-- The submitted messages with the results of their attempts. -/
  signed : List (Msg × Option Sig)

variable [DecidableEq Msg] [DecidableEq PK] [DecidableEq Sig]

/-- The classical step of the real signer at the table `H`: key generation draws the key pair
once; signing draws coins and records the message with the result; verification runs the
verifier and raises the flags of `isForgeryO` and `isInconsO`. Before key generation, signing
and verification answer `err`. -/
def realCl (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n)) (t : QRealSt m n Msg PK SK Sig) :
    SigEv Msg PK Sig → (Fin m → Fin n) → PMF (QRealSt m n Msg PK SK Sig × SigOut PK Sig)
  | .keyGen, _ =>
    match t.keys with
    | some ks => PMF.pure (t, .vk ks.1)
    | none => S.keygen.map fun ks => ({ t with keys := some ks }, .vk ks.1)
  | .sign μ, H =>
    match t.keys with
    | none => PMF.pure (t, .err)
    | some ks => (unifP S.Coins).map fun r =>
        ({ t with signed := (μ, S.sign H ks.2 μ r) :: t.signed }, sigOut (S.sign H ks.2 μ r))
  | .verify μ σ vk, H =>
    match t.keys with
    | none => PMF.pure (t, .err)
    | some ks => PMF.pure
        ({ t with
            forged := t.forged || isForgeryO ks.1 t.signed μ vk (S.verify H vk μ σ)
            incons := t.incons || isInconsO ks.1 t.signed μ σ vk (S.verify H vk μ σ) },
          .result (S.verify H vk μ σ))

/-- **The real signer** of `S` over the quantum random oracle, with the private register
`Unit × Unit` of the functionality and the simulator. -/
def qRealSig (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n)) (w : ℕ) :
    QSys (Unit × Unit) (QRealSt m n Msg PK SK Sig) (SigEv Msg PK Sig ⊕ Unit)
      (SigOut PK Sig ⊕ Unit) (m * n * w) :=
  roSys (Unit × Unit) ((), ()) ⟨none, none, [], false, false⟩ (·.orc)
    (fun t H => { t with orc := some H }) (realCl S)

/-- The classical step of `F_SIG` at the table `H`: the first registration installs the
algorithm; `keyGen` returns the registered key; `sign μ` draws coins, runs the registered
signing function and records the result; `verify μ σ vk` runs the registered verification and
applies `verifyRuleO`. Before a registration every honest event is answered by `err`. -/
def fsigCl (Coins : Type) [Fintype Coins] [Nonempty Coins] (t : QFSigSt m n Msg PK Sig Coins) :
    SigEv Msg PK Sig ⊕ QSigAlg m n Msg PK Sig Coins → (Fin m → Fin n) →
      PMF (QFSigSt m n Msg PK Sig Coins × (SigOut PK Sig ⊕ Unit))
  | .inr a, _ => PMF.pure ({ t with alg := some (t.alg.getD a) }, .inr ())
  | .inl e, H =>
    match t.alg, e with
    | none, _ => PMF.pure (t, .inl .err)
    | some a, .keyGen => PMF.pure (t, .inl (.vk a.vk))
    | some a, .sign μ => (unifP Coins).map fun r =>
        ({ t with signed := (μ, a.sign H μ r) :: t.signed }, .inl (sigOut (a.sign H μ r)))
    | some a, .verify μ σ vk =>
        PMF.pure (t, .inl (.result (verifyRuleO a.vk t.signed μ σ vk (a.verify H vk μ σ))))

/-- **The signature functionality `F_SIG` over the quantum random oracle**: classical events of
the honest port and of registrations, and quantum queries to the global oracle. -/
def qFSig (Coins : Type) [Fintype Coins] [Nonempty Coins] (w : ℕ) :
    QSys Unit (QFSigSt m n Msg PK Sig Coins)
      ((SigEv Msg PK Sig ⊕ QSigAlg m n Msg PK Sig Coins) ⊕ Unit)
      ((SigOut PK Sig ⊕ Unit) ⊕ Unit) (m * n * w) :=
  roSys Unit () ⟨none, none, []⟩ (·.orc) (fun t H => { t with orc := some H }) (fsigCl Coins)

/-- The algorithm of the scheme `S` at the key pair `ks`. -/
def algOf (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n)) (ks : PK × SK) :
    QSigAlg m n Msg PK Sig S.Coins :=
  ⟨ks.1, fun H => S.sign H ks.2, S.verify⟩

/-- The simulator's translation of a real event, from the state of the verification key and
the pending acknowledgement: the first `keyGen` draws the key pair and registers the algorithm
of the scheme; every other event is forwarded. -/
def simPre (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n)) (s : Option PK × Bool) :
    SigEv Msg PK Sig ⊕ Unit →
      PMF ((Option PK × Bool) × ((SigEv Msg PK Sig ⊕ QSigAlg m n Msg PK Sig S.Coins) ⊕ Unit))
  | .inr () => PMF.pure (s, .inr ())
  | .inl e =>
    match s.1, e with
    | none, .keyGen => S.keygen.map fun ks => ((some ks.1, true), .inl (.inr (algOf S ks)))
    | _, e => PMF.pure (s, .inl (.inl e))

/-- The simulator's translation of an ideal output: the acknowledgement of the registration is
answered by the verification key; every other output is forwarded. -/
def simPost (s : Option PK × Bool) :
    (SigOut PK Sig ⊕ Unit) ⊕ Unit → PMF ((Option PK × Bool) × (SigOut PK Sig ⊕ Unit))
  | .inr () => PMF.pure (s, .inr ())
  | .inl (.inl o) => PMF.pure (s, .inl o)
  | .inl (.inr ()) =>
    match s with
    | (some pk, true) => PMF.pure ((some pk, false), .inl (.vk pk))
    | _ => PMF.pure (s, .inl .err)

/-- **The simulator of `F_SIG`**: it draws the key pair at the first key generation, registers
the algorithm of `S` at that key pair and answers with the verification key; it forwards every
other honest event, every output and every query. It neither programs nor observes the
oracle. -/
def qFSigSim (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n)) (w : ℕ) :
    QSimQ Unit (Option PK × Bool) (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit)
      ((SigEv Msg PK Sig ⊕ QSigAlg m n Msg PK Sig S.Coins) ⊕ Unit)
      ((SigOut PK Sig ⊕ Unit) ⊕ Unit) (m * n * w) where
  init := (none, false)
  initReg := ()
  pre s e := (liftP (simPre S s e)).frame Unit
  post s o := (liftP (simPost s o)).frame Unit

/-! ## Layer A: identical until the flags -/

/-- The state of the functionality and of the simulator that corresponds to a real state. -/
def stMap (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n)) (t : QRealSt m n Msg PK SK Sig) :
    QFSigSt m n Msg PK Sig S.Coins × (Option PK × Bool) :=
  (⟨t.orc, t.keys.map (algOf S), t.signed⟩, (t.keys.map Prod.fst, false))

/-- One activation of the functionality behind the simulator, on the environment register. -/
def idealCP (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n))
    (c : QFSigSt m n Msg PK Sig S.Coins × (Option PK × Bool)) (e : SigEv Msg PK Sig ⊕ Unit) :
    CPComp (m * n * w) ((QFSigSt m n Msg PK Sig S.Coins × (Option PK × Bool)) ×
      (SigOut PK Sig ⊕ Unit)) :=
  (liftP (simPre S c.2 e)).bind fun a =>
    (roStep (w := w) (·.orc) (fun t H => { t with orc := some H }) (fsigCl S.Coins) c.1 a.2).bind
      fun p => (liftP (simPost a.1 p.2)).bind fun b => SubInstrument.pure ((p.1, b.1), b.2)

/-- The functionality behind the simulator is the framed activation `idealCP`. -/
theorem attachQ_qFSig_step (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n))
    (c : QFSigSt m n Msg PK Sig S.Coins × (Option PK × Bool)) (e : SigEv Msg PK Sig ⊕ Unit) :
    ((qFSigSim S w).attachQ (qFSig S.Coins w)).step c e =
      (idealCP S c e).frame (Unit × Unit) := by
  simp only [QSimQ.attachQ_step, idealCP, SubInstrument.frame_bind, SubInstrument.frame_pure]
  rfl

/-- At a fixed table and a classical event other than the first key generation, the real
activation followed by `stMap` is below the framed activation of the functionality. -/
theorem realAct_le_idealAct (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n))
    (t : QRealSt m n Msg PK SK Sig) (H : Fin m → Fin n) (ev : SigEv Msg PK Sig)
    (hf : (t.forged || t.incons) = false) (hne : ¬ (t.keys = none ∧ ev = .keyGen)) :
    (roAct (w := w) (realCl S) t H (.inl ev)).bind
        (offBad (stMap S) fun t => t.forged || t.incons) ≤
      (roAct (w := w) (fsigCl S.Coins) (stMap S t).1 H (.inl (.inl ev))).bind fun p =>
        (liftP (simPost (stMap S t).2 p.2)).bind fun b =>
          SubInstrument.pure ((p.1, b.1), b.2) := by
  cases ev with
  | keyGen =>
    obtain ⟨ks, hks⟩ : ∃ ks, t.keys = some ks := by
      cases hk : t.keys <;> simp_all
    simp only [roAct, realCl, hks, fsigCl, stMap, liftP_pure, SubInstrument.pure_bind,
      offBad, simPost, Option.map_some]
    simp [hf, algOf]
  | sign μ =>
    cases hk : t.keys with
    | none =>
      simp only [roAct, realCl, hk, fsigCl, stMap, Option.map_none, liftP_pure,
        SubInstrument.pure_bind, offBad, simPost]
      simp [hf]
    | some ks =>
      simp only [roAct, realCl, hk, fsigCl, stMap, Option.map_some, liftP_map, liftP_pure,
        SubInstrument.pure_bind, SubInstrument.bind_assoc, offBad, simPost]
      simp [hf, algOf]
  | verify μ σ vk =>
    cases hk : t.keys with
    | none =>
      simp only [roAct, realCl, hk, fsigCl, stMap, Option.map_none, liftP_pure,
        SubInstrument.pure_bind, offBad, simPost]
      simp [hf]
    | some ks =>
      simp only [roAct, realCl, hk, fsigCl, stMap, Option.map_some, liftP_pure,
        SubInstrument.pure_bind, offBad, simPost]
      have hF : t.forged = false := by grind
      have hI : t.incons = false := by grind
      split
      · exact fail_le _
      · rename_i hc
        rw [algOf, verifyRuleO_eq _ _ _ _ _ _ (by grind) (by grind)]

/-- Off the flags, the real activation followed by `stMap` is below the activation of the
functionality behind the simulator. -/
theorem real_le_ideal (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n))
    (t : QRealSt m n Msg PK SK Sig) (e : SigEv Msg PK Sig ⊕ Unit)
    (ht : (t.forged || t.incons) = false) :
    (roStep (w := w) (·.orc) (fun t H => { t with orc := some H }) (realCl S) t e).bind
        (offBad (stMap S) fun t => t.forged || t.incons) ≤ idealCP S (stMap S t) e := by
  have hF : t.forged = false := by grind
  have hI : t.incons = false := by grind
  rcases e with ev | u
  · by_cases hk : t.keys = none ∧ ev = .keyGen
    · obtain ⟨hk1, rfl⟩ := hk
      have hpre : simPre S (stMap S t).2 (.inl .keyGen) =
          S.keygen.map fun ks => ((some ks.1, true), .inl (.inr (algOf S ks))) := by
        simp [simPre, stMap, hk1]
      unfold idealCP
      rw [hpre, liftP_map]
      simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind]
      unfold roStep
      cases ho : t.orc with
      | some H =>
        dsimp only []
        rw [show (stMap S t).1.orc = some H by simp [stMap, ho]]
        simp only [ho, roAct, realCl, hk1, liftP_map, liftP_pure, SubInstrument.bind_assoc,
          SubInstrument.pure_bind, fsigCl, offBad, simPost, stMap]
        simp only [ht, Bool.false_eq_true, ite_false, Option.map_some, Option.map_none,
          Option.getD_none]
        exact le_refl _
      | none =>
        dsimp only []
        rw [show (stMap S t).1.orc = none by simp [stMap, ho]]
        simp only [ho, roAct, realCl, hk1, liftP_map, liftP_pure, SubInstrument.bind_assoc,
          SubInstrument.pure_bind, fsigCl, offBad, simPost, stMap]
        simp only [ht, Bool.false_eq_true, ite_false, Option.map_some, Option.map_none,
          Option.getD_none]
        exact le_of_eq (liftP_swap _ _ _)
    · have hpre : simPre S (stMap S t).2 (.inl ev) =
          PMF.pure ((stMap S t).2, .inl (.inl ev)) := by
        cases ev with
        | keyGen =>
          obtain ⟨ks, hks⟩ : ∃ ks, t.keys = some ks := by
            cases hk' : t.keys <;> simp_all
          simp [simPre, stMap, hks]
        | sign μ => simp [simPre]
        | verify μ σ vk => simp [simPre]
      unfold idealCP
      rw [hpre, liftP_pure, SubInstrument.pure_bind]
      unfold roStep
      cases ho : t.orc with
      | some H =>
        dsimp only []
        rw [show (stMap S t).1.orc = some H by simp [stMap, ho]]
        simp only [ho]
        exact realAct_le_idealAct S t H ev ht hk
      | none =>
        dsimp only []
        rw [show (stMap S t).1.orc = none by simp [stMap, ho]]
        simp only [ho, SubInstrument.bind_assoc]
        refine SubInstrument.bind_mono_right _ fun H => ?_
        exact realAct_le_idealAct S { t with orc := some H } H ev (by simpa using ht)
          (by simpa using hk)
  · cases u
    have hpre : simPre S (stMap S t).2 (.inr ()) = PMF.pure ((stMap S t).2, .inr ()) := rfl
    have hact : ∀ (t' : QRealSt m n Msg PK SK Sig) (H : Fin m → Fin n),
        (t'.forged || t'.incons) = false →
        (roAct (w := w) (realCl S) t' H (.inr ())).bind
            (offBad (stMap S) fun t => t.forged || t.incons) ≤
          (roAct (w := w) (fsigCl S.Coins) (stMap S t').1 H (.inr ())).bind fun p =>
            (liftP (simPost (stMap S t').2 p.2)).bind fun b =>
              SubInstrument.pure ((p.1, b.1), b.2) := by
      intro t' H h'
      simp only [roAct, SubInstrument.bind_assoc, SubInstrument.pure_bind, offBad, simPost,
        liftP_pure, h', stMap, Bool.false_eq_true, ite_false]
      exact le_refl _
    unfold idealCP
    rw [hpre, liftP_pure, SubInstrument.pure_bind]
    unfold roStep
    cases ho : t.orc with
    | some H =>
      dsimp only []
      rw [show (stMap S t).1.orc = some H by simp [stMap, ho]]
      simp only [ho]
      exact hact t H ht
    | none =>
      dsimp only []
      rw [show (stMap S t).1.orc = none by simp [stMap, ho]]
      simp only [ho, SubInstrument.bind_assoc]
      refine SubInstrument.bind_mono_right _ fun H => ?_
      exact hact { t with orc := some H } H (by simpa using ht)

/-- **The real signer realizes `F_SIG` over the quantum random oracle (genuine UC).** Behind
the simulator `qFSigSim`, which draws the key pair and registers the scheme's algorithm, the
views of every environment with quantum memory against the real signer and against `F_SIG`
are within the mass of the forgery flag plus the mass of the inconsistency flag in the run of
the real signer. -/
theorem qRealSig_realizesSimQB_qFSig (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n)) :
    QRealizesSimQB (qRealSig S w) (qFSig S.Coins w) (qFSigSim S w)
      fun _ _ _ _ Z =>
        flagMass (qFlagQ (qRealSig S w) (fun t => t.forged) Z) +
        flagMass (qFlagQ (qRealSig S w) (fun t => t.incons) Z) := by
  have hmono : ∀ t ev p, (t.forged || t.incons) = true →
      ((qRealSig S w).step t ev).branch p ≠ 0 → (p.1.forged || p.1.incons) = true := by
    intro t ev p ht hp
    have hp' := branch_ne_of_frame _ _ _ hp
    refine roStep_branch_ne (fun t => (t.forged || t.incons) = true) _ _ (realCl S)
      (fun t H h => by simpa using h) ?_ t ev p ht hp'
    intro t e H x ht hx
    cases e <;> simp only [realCl] at hx <;> split at hx <;>
      first
      | (simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; grind)
      | (obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx; exact ht)
  have hagree : AgreesOffBad (qRealSig S w) ((qFSigSim S w).attachQ (qFSig S.Coins w))
      (stMap S) fun t => t.forged || t.incons := by
    intro t e ht
    refine ⟨(roStep_lossless _ _ _ t e).frame _, ?_⟩
    change ((roStep _ _ _ t e).frame _).bind _ ≤ _
    rw [attachQ_qFSig_step, frame_bind_offBad]
    exact frame_mono (real_le_ideal S t e ht) _
  have h := QRealizesSimQB.of_upToBad (qRealSig S w) (qFSig S.Coins w) (qFSigSim S w)
    (stMap S) (fun t => t.forged || t.incons) rfl rfl rfl hmono hagree
  intro K _ _ ζ Z
  exact (h K ζ Z).trans (flagMass_or_le _ _ _ Z)

end Worlds

/-! ## The simulator as a party program, and its time certificate -/

section Timed

open CatCrypt.Crypto.Party

variable {m n w : ℕ} [NeZero n] {Msg PK SK Sig : Type} [Countable PK] [Countable SK]

/-- The simulator `qFSigSim` as a loop body on the environment's register and the private
register: the first key generation draws the key pair and registers the algorithm; every other
event and output is translated by `simPre` and `simPost`. -/
def simBody (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n)) (s : Option PK × Bool) :
    QPartyProg (Fin (m * n * w) × Unit)
      ((SigEv Msg PK Sig ⊕ Unit) ⊕ ((SigOut PK Sig ⊕ Unit) ⊕ Unit))
      (((SigEv Msg PK Sig ⊕ QSigAlg m n Msg PK Sig S.Coins) ⊕ Unit) ⊕ (SigOut PK Sig ⊕ Unit))
      (Option PK × Bool) := do
  match ← ProgE.recvE with
  | .inl (.inl ev) =>
    match s.1, ev with
    | none, .keyGen =>
      let ks ← QPartyProg.opE ((liftP S.keygen : CPComp (m * n * w) (PK × SK)).frame Unit)
      ProgE.sendE (.inl (.inl (.inr (algOf S ks))))
      pure (some ks.1, true)
    | _, ev =>
      ProgE.sendE (.inl (.inl (.inl ev)))
      pure s
  | .inl (.inr ()) =>
    ProgE.sendE (.inl (.inr ()))
    pure s
  | .inr (.inr ()) =>
    ProgE.sendE (.inr (.inr ()))
    pure s
  | .inr (.inl (.inl o)) =>
    ProgE.sendE (.inr (.inl o))
    pure s
  | .inr (.inl (.inr ())) =>
    match s with
    | (some pk, true) =>
      ProgE.sendE (.inr (.inl (.vk pk)))
      pure (some pk, false)
    | _ =>
      ProgE.sendE (.inr (.inl .err))
      pure s

omit [NeZero n] in
/-- An activation of the simulator program on a real event is the translation of `qFSigSim`. -/
theorem act_simBody_inl (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n)) (s : Option PK × Bool)
    (e : SigEv Msg PK Sig ⊕ Unit) :
    QPartyProg.act (simBody (w := w) S s) (.inl e) =
      ((qFSigSim S w).pre s e).bind fun b => SubInstrument.pure (ProgE.ret b.1, .inl b.2) := by
  rcases s with ⟨_ | pk, b⟩ <;> rcases e with (_ | _ | _) | _ <;>
    simp [simBody, qFSigSim, simPre, QPartyProg.act_def, QPartyProg.stepWith_def, ProgE.recvE,
      ProgE.sendE, QPartyProg.opE, ProgE.bind, QPartyProg.emitK_bind, QPartyProg.emitK_op,
      liftP_map, liftP_pure, SubInstrument.frame_bind,
      SubInstrument.bind_assoc]

omit [NeZero n] in
/-- An activation of the simulator program on an ideal output is the translation of
`qFSigSim`. -/
theorem act_simBody_inr (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n)) (s : Option PK × Bool)
    (o : (SigOut PK Sig ⊕ Unit) ⊕ Unit) :
    QPartyProg.act (simBody (w := w) S s) (.inr o) =
      ((qFSigSim S w).post s o).bind fun b => SubInstrument.pure (ProgE.ret b.1, .inr b.2) := by
  rcases s with ⟨_ | pk, b⟩ <;> rcases o with (_ | _) | _ <;> cases b
  all_goals
    simp [simBody, qFSigSim, simPost, QPartyProg.act_def, QPartyProg.stepWith_def, ProgE.recvE,
      ProgE.sendE, QPartyProg.opE, ProgE.bind, liftP_pure]

/-- The simulator `qFSigSim` as a loop program on the environment's register and the private
register. -/
abbrev simP (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n)) (w : ℕ) :=
  QPartyProg.loopQSimQ (simBody (w := w) S) (qFSigSim S w).init (qFSigSim S w).initReg

omit [NeZero n] in
/-- The simulated views of the loop program and of `qFSigSim` agree. -/
theorem simViewQ_qFSigSim_simP (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n)) {K : Type}
    [Fintype K] [DecidableEq K] {H υ ζ : Type} [Fintype H] [DecidableEq H]
    (I : QSys H υ ((SigEv Msg PK Sig ⊕ QSigAlg m n Msg PK Sig S.Coins) ⊕ Unit)
      ((SigOut PK Sig ⊕ Unit) ⊕ Unit) (m * n * w))
    (Z : QStratQ K ζ (SigEv Msg PK Sig ⊕ Unit) (SigOut PK Sig ⊕ Unit) (m * n * w)) :
    simViewQ I (qFSigSim S w) Z = simViewQ I (simP S w) Z :=
  QPartyProg.simViewQ_loopQSimQ (qFSigSim S w) (simBody S) (act_simBody_inl S)
    (act_simBody_inr S) I Z

omit [NeZero n] in
/-- An iteration of the simulator body costs at most `3` units at the unit weight. -/
theorem simBody_bound (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n)) (s : Option PK × Bool) :
    ProgE.Bound (fun _ => 1) (simBody (w := w) S s) 3 fun _ => True := by
  refine ⟨by omega, fun e => ?_⟩
  rcases s with ⟨_ | pk, b⟩ <;> rcases e with ((_ | _ | _) | _) | ((_ | _) | _) <;> cases b <;>
  simp only [ProgE.bind, QPartyProg.opE, ProgE.sendE, ProgE.Bound, ProgE.pure_eq,
    ProgE.bind_eq, Nat.add_one_sub_one]
  all_goals first
    | exact ⟨by omega, trivial⟩
    | (simp only [QPartyProg.op]
       refine ⟨by simp, fun k => ?_⟩
       beta_reduce
       split <;> simp [ProgE.bind, ProgE.Bound])

/-- **The costed simulator program of `F_SIG`**: the loop simulator of the simulator body priced
at `cost` per iteration. -/
noncomputable def simP.timed (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n)) (w cost : ℕ) :=
  QPartyProg.loopQSimQ.timed (ProgE.priced (fun _ => cost) (simBody (w := w) S))
    (qFSigSim S w).init (qFSigSim S w).initReg

omit [NeZero n] in
/-- **Erasure of the costed simulator program**: it erases to `simP S w`. -/
theorem simP.erase_timed (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n)) (w cost : ℕ) :
    (simP.timed S w cost).Erases ProgE.erase (simP S w) := by
  have h := QPartyProg.loopQSimQ.erase_timed (ProgE.priced (fun _ => cost) (simBody (w := w) S))
    (qFSigSim S w).init (qFSigSim S w).initReg
  simp only [ProgE.erase_priced] at h
  exact h

omit [NeZero n] in
/-- **Running time of the costed simulator program**: each step costs at most
`2 * (cost + 3)`. -/
theorem simP.timeBound_timed (S : QROMSigV Msg PK SK Sig (Fin m) (Fin n)) (w cost : ℕ) :
    (simP.timed S w cost).TimeBound
      (fun p => ProgE.Bound Costed.weight p (cost + 3) fun _ => True)
      (2 * (cost + 3)) (2 * (cost + 3)) :=
  QPartyProg.loopQSimQ.timeBound_timed trivial fun s _ => by
    simp only [ProgE.priced, ProgE.tick, ProgE.Bound, Costed.weight]
    refine ⟨by omega, fun _ => ?_⟩
    rw [ProgE.bound_costed, show cost + 3 - cost = 3 by omega]
    exact simBody_bound S s

end Timed

end CatCrypt.Crypto.Signatures.FSigQROM

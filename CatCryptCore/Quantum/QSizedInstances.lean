/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QSizedPullback
public import CatCryptCore.Quantum.QOTPTimedIn
public import CatCryptCore.Crypto.UCMonad.CPCompUC

/-!
# Instances of the sized quantum environments

Instances of the class of quantum environments with classical control (`QEnvSized`).

The class separates: the environment `opFlagEnv q₀` applies an operation `q₀` of the basis, then
sends `true` and keeps the answer. It has time `(w + 4, w + 4, 1)` and size `20`, where `w`
is the weight of `q₀`, and when `q₀` is trace preserving it tells apart the two quantum flag
systems, which answer `true` and `false`, at diamond distance at least `1`. So realization
against the class at bound `0` fails for them.

The simulator of the reactive quantum one-time pad, with the one-point register, has admissible
steps over a basis that holds the coded twirl: its `pre` steps are the identity on the codes of
the events, its `post` steps apply the twirl on `aborted` and are classical otherwise. Absorbing
it into an environment of the class gives an environment of the class at an additive constant.

## Main definitions

* `QSizedInstances.boolCode`: the code of the booleans.
* `QSizedInstances.flagQSys`: the quantum system that answers every event with a fixed bit.
* `QSizedInstances.opFlagEnv`: the environment that applies an operation of the basis, sends
  `true` and keeps the answer.
* `QSizedInstances.eventCode`, `iEventCode`, `outCode`, `iOutCode`: codes of the interfaces of
  the quantum one-time pad.

## Main results

* `QSizedInstances.opFlagEnv_sized`: the environment is in the class.
* `QSizedInstances.qviewQ_flagQSys_opFlagEnv`: its view of a flag system is the flag.
* `QSizedInstances.flag_not_qRealizesQBSized`: the class separates the two flag systems.
* `QSizedInstances.qotpSim_pre_sized`, `qotpSim_post_sized`: the steps of the simulator of the
  quantum one-time pad are admissible.
* `QSizedInstances.qotpSim_absorb_envSized`: absorbing that simulator keeps the class.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CatCrypt.Crypto.Party CatCrypt.Quantum Matrix _root_.Quantum
open CatCrypt.Complexity.D CatCrypt.Core CatCrypt.Crypto

namespace CatCrypt.Quantum.ReactiveUC.QSizedInstances

open scoped ENNReal

variable {d : ℕ}

/-! ## A separating instance -/

/-- The code of the booleans. -/
def boolCode : DCode Bool := ⟨.base .bool, trivial, Equiv.refl _⟩

/-- The quantum system with no private register that answers every event with the bit `v`. -/
def flagQSys (v : Bool) : QSys Unit Unit Bool Bool d where
  init := ()
  initReg := ()
  step _ _ := SubInstrument.pure ((), v)

/-- The `next` family of `opFlagEnv`: apply the operation `q₀`, forget its outcome, and send
`true` beside the state. -/
def opFlagNext (q₀ : SubInstrument (Fin d × Unit) (Fin d × Unit) ℕ) :
    Val (.base .bool) → QTree (Fin d × Unit) (Val (.prod (.base .bool) (.base .bool))) :=
  fun x => (ProgE.opN q₀ fun k => ProgE.ret ((x, k) : Val (.base .bool) × ℕ)).bind
    fun p => ProgE.ret ((p.1, true) : Bool × Bool)

/-- The `obs` family of `opFlagEnv`: keep the output. -/
def opFlagObs :
    Val (.prod (.base .bool) (.base .bool)) → QTree (Fin d × Unit) (Val (.base .bool)) :=
  fun p => ProgE.ret p.2

/-- The one-activation environment that applies the operation `q₀`, sends `true` and keeps the
answer as its state. -/
def opFlagEnv (q₀ : SubInstrument (Fin d × Unit) (Fin d × Unit) ℕ) :
    QStratQ Unit Bool Bool Bool d where
  rounds := 1
  init := false
  initReg := ()
  next z := (QTree.den (opFlagNext q₀ (boolCode.enc z))).map (boolCode.prod boolCode).enc.symm
  obs z g := (QTree.den (opFlagObs ((boolCode.prod boolCode).enc (z, g)))).map boolCode.enc.symm

/-- **The environment is in the class.** Over a basis that holds `q₀` at weight `w`, the
environment `opFlagEnv q₀` has time `(w + 4, w + 4, 1)` and size `20` with classical
control. -/
theorem opFlagEnv_sized (Orc : CTree.Oracle) (B : InstrBasis (Fin d × Unit))
    (q₀ : SubInstrument (Fin d × Unit) (Fin d × Unit) ℕ) (hq : B.mem q₀) :
    QEnvSized Orc B boolCode boolCode boolCode (opFlagEnv q₀) (B.weight q₀ + 4)
      (B.weight q₀ + 4) 1 20 where
  next := by
    have hc := sizedTimeAdm_ofBody (O := Orc) (a := .prod (.base .bool) .nat)
      (b := .prod (.base .bool) (.base .bool)) ⟨trivial, trivial⟩ ⟨trivial, trivial⟩
      (.pair (.fst (.var .here)) (.lit .bool true)) 0 (fun _ => le_of_eq rfl)
      (fun p => SPComp.pure ((p.1, true) : Bool × Bool)) (fun _ => rfl)
    have h := QSizedTimeAdm.bind (.op (a := .base .bool) trivial q₀ hq) (.cl hc)
    exact ⟨opFlagNext q₀, h.mono le_rfl (by simp [Tm.size, FTy.bits]), fun _ => rfl⟩
  obs := by
    have hc := sizedTimeAdm_ofBody (O := Orc) (a := .prod (.base .bool) (.base .bool))
      (b := .base .bool) ⟨trivial, trivial⟩ trivial (.snd (.var .here)) 0
      (fun _ => le_of_eq rfl) (fun p => SPComp.pure p.2) (fun _ => rfl)
    exact ⟨opFlagObs, (QSizedTimeAdm.cl hc).mono (by omega) (by simp [Tm.size]),
      fun _ _ => rfl⟩
  rounds_le := le_rfl
  init := ⟨.lit .bool false, 0, rfl, Nat.zero_le _, by simp [Tm.size, FTy.bits]⟩

/-- With a trace-preserving operation `q₀`, the `next` step of `opFlagEnv q₀` sends `true`
and keeps the state. -/
theorem opFlagEnv_next (q₀ : SubInstrument (Fin d × Unit) (Fin d × Unit) ℕ)
    (hq : q₀.bind (fun _ => SubInstrument.pure ()) = SubInstrument.pure ()) (z : Bool) :
    (opFlagEnv q₀).next z = SubInstrument.pure (z, true) := by
  change SubInstrument.map _ (QTree.den (opFlagNext q₀ z)) = _
  have e : ∀ x : Bool × Bool, q₀.bind (fun _ => SubInstrument.pure x) = SubInstrument.pure x := by
    intro x
    have h2 : (q₀.bind fun _ => SubInstrument.pure ()).bind (fun _ => SubInstrument.pure x) =
        SubInstrument.pure x := by
      rw [hq, SubInstrument.pure_bind]
    refine Eq.trans ?_ h2
    rw [SubInstrument.bind_assoc]
    simp only [SubInstrument.pure_bind]
  simp only [opFlagNext, QTree.den_bind, QTree.den_opN, QTree.den_ret,
    SubInstrument.bind_assoc, SubInstrument.pure_bind]
  change SubInstrument.map _ (q₀.bind fun _ => SubInstrument.pure (z, true)) = _
  rw [e]
  exact SubInstrument.pure_bind _ _

/-- The `obs` step of `opFlagEnv q₀` keeps the output. -/
theorem opFlagEnv_obs (q₀ : SubInstrument (Fin d × Unit) (Fin d × Unit) ℕ) (z g : Bool) :
    (opFlagEnv q₀).obs z g = SubInstrument.pure g := by
  exact SubInstrument.pure_bind _ _

/-- Preparing the one-point register and discarding it is the identity. -/
theorem appendBasis_unit_bind_discardRight {A C β : Type} [Fintype A] [DecidableEq A] [Fintype C]
    (g : SubInstrument A C β) :
    (appendBasis (A := A) ()).bind (fun _ => discardRight.bind fun _ => g) = g := by
  have h := appendBasis_unit_discard (A := A) (SubInstrument.pure ()) (fun _ => g)
  simpa only [relabel_pure, SubInstrument.pure_bind] using h

/-- **The view of a flag system is the flag.** With a trace-preserving operation `q₀`, the
view of `opFlagEnv q₀` against `flagQSys v` returns `v`. -/
theorem qviewQ_flagQSys_opFlagEnv (q₀ : SubInstrument (Fin d × Unit) (Fin d × Unit) ℕ)
    (hq : q₀.bind (fun _ => SubInstrument.pure ()) = SubInstrument.pure ()) (v : Bool) :
    qviewQ (flagQSys (d := d) v) (opFlagEnv q₀) = SubInstrument.pure v := by
  change (appendBasis ()).bind (fun _ => (appendBasis ()).bind fun _ =>
    (qloopQ (flagQSys v) (opFlagEnv q₀) 1 (false, ())).bind fun c =>
      discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure c.1) = _
  simp only [qloopQ, opFlagEnv_next q₀ hq, opFlagEnv_obs, flagQSys, envPlace_pure,
    SubInstrument.frame_pure, SubInstrument.pure_bind, appendBasis_unit_bind_discardRight]

/-- Two constant instruments with different outcomes are at diamond distance at least `1`, on a
register that carries a density matrix. -/
theorem one_le_cpDist_pure (ρ : DensityMatrix d) :
    1 ≤ cpDist (SubInstrument.pure true : CPComp d Bool) (SubInstrument.pure false) := by
  refine le_trans ?_ (CatCrypt.Crypto.UCMonad.CPCompUC.cpSdist_le_qdistDiamond
    (fun _ : Unit => (SubInstrument.pure true : CPComp d Bool)) fun _ => SubInstrument.pure false)
  refine le_iSup_of_le (fun b => (SubInstrument.pure b : CPComp d Bool))
    (le_iSup_of_le () (le_iSup_of_le ρ ?_))
  simp [CPComp.prTrue_bind, absDiff, ρ.tr_one]

/-- **The class separates the flag systems.** Over bases `B` whose basis of the one-point memory
holds a trace-preserving operation `q₀`, on a register that carries a density matrix, the two
flag systems are not within `0` against the environments of time `(w + 4, w + 4, 1)` and size
`20` with classical control. -/
theorem flag_not_qRealizesQBSized (Orc : CTree.Oracle)
    (B : (K : Type) → [Fintype K] → InstrBasis (Fin d × K))
    (q₀ : SubInstrument (Fin d × Unit) (Fin d × Unit) ℕ) (hB : (B Unit).mem q₀)
    (hq : q₀.bind (fun _ => SubInstrument.pure ()) = SubInstrument.pure ())
    (ρ : DensityMatrix d) :
    ¬ QRealizesQBSized Orc B boolCode boolCode (flagQSys (d := d) true) (flagQSys false)
      ((B Unit).weight q₀ + 4) ((B Unit).weight q₀ + 4) 1 20 fun _ _ _ _ _ => 0 := by
  intro h
  have h0 := h Unit Bool boolCode (opFlagEnv q₀) (opFlagEnv_sized Orc (B Unit) q₀ hB)
  rw [qviewQ_flagQSys_opFlagEnv q₀ hq, qviewQ_flagQSys_opFlagEnv q₀ hq] at h0
  have h1 := one_le_cpDist_pure ρ
  simp_all

/-! ## The simulator of the quantum one-time pad -/

section QOTP

open CatCrypt.Quantum.QOTPReactive (Event Out IEvent IOut qotpSim twirlCode)

/-- The real events of the quantum one-time pad as the residues modulo `3`. -/
def eventEquiv : Event ≃ Fin 3 where
  toFun
    | .send => 0
    | .deliver => 1
    | .steal => 2
  invFun i := if i = 0 then .send else if i = 1 then .deliver else .steal
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The ideal events of the quantum one-time pad as the residues modulo `3`, in the order of the
simulator's translation of the real events. -/
def iEventEquiv : IEvent ≃ Fin 3 where
  toFun
    | .send => 0
    | .deliver => 1
    | .drop => 2
  invFun i := if i = 0 then .send else if i = 1 then .deliver else .drop
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The real outputs of the quantum one-time pad, with `aborted` on the left. -/
def outEquiv : Out ≃ Unit ⊕ (Unit ⊕ Fin 2) where
  toFun
    | .aborted => .inl ()
    | .sent => .inr (.inl ())
    | .received => .inr (.inr 0)
    | .ignored => .inr (.inr 1)
  invFun
    | .inl _ => .aborted
    | .inr (.inl _) => .sent
    | .inr (.inr i) => if i = 0 then .received else .ignored
  left_inv o := by cases o <;> rfl
  right_inv x := by
    rcases x with _ | _ | i
    · rfl
    · rfl
    · fin_cases i <;> rfl

/-- The ideal outputs of the quantum one-time pad, with `aborted` on the left and the leaked
length beside the other outputs. -/
def iOutEquiv : IOut ≃ Unit ⊕ (ℕ ⊕ Fin 2) where
  toFun
    | .aborted => .inl ()
    | .leak len => .inr (.inl len)
    | .received => .inr (.inr 0)
    | .ignored => .inr (.inr 1)
  invFun
    | .inl _ => .aborted
    | .inr (.inl len) => .leak len
    | .inr (.inr i) => if i = 0 then .received else .ignored
  left_inv o := by cases o <;> rfl
  right_inv x := by
    rcases x with _ | _ | i
    · rfl
    · rfl
    · fin_cases i <;> rfl

/-- The code of the real events. -/
noncomputable def eventCode : DCode Event := ⟨.base (.fin 2), trivial, eventEquiv⟩

/-- The code of the ideal events. -/
noncomputable def iEventCode : DCode IEvent := ⟨.base (.fin 2), trivial, iEventEquiv⟩

/-- The code of the real outputs. -/
noncomputable def outCode : DCode Out :=
  ⟨.sum (.base .unit) (.sum (.base .unit) (.base (.fin 1))), ⟨trivial, trivial, trivial⟩, outEquiv⟩

/-- The code of the ideal outputs. -/
noncomputable def iOutCode : DCode IOut :=
  ⟨.sum (.base .unit) (.sum .nat (.base (.fin 1))), ⟨trivial, trivial, trivial⟩, iOutEquiv⟩

variable (n : ℕ)

/-- **The `pre` steps of the simulator are admissible.** The translation of the real events is
the identity on the codes, admissible at time `1` and size `2` over every basis. -/
theorem qotpSim_pre_sized (Orc : CTree.Oracle) (BM : InstrBasis (Fin (2 ^ n) × Unit)) :
    ∃ F : Val (QSizedRuns.unitCode.prod eventCode).ty →
        QTree (Fin (2 ^ n) × Unit) (Val (QSizedRuns.unitCode.prod iEventCode).ty),
      QSizedTimeAdm Orc BM 1 2 F ∧ ∀ u e, (qotpSim n).toQ.pre u e =
        (QTree.den (F ((QSizedRuns.unitCode.prod eventCode).enc (u, e)))).map
          (QSizedRuns.unitCode.prod iEventCode).enc.symm := by
  refine ⟨fun x => ProgE.ret x, qSizedTimeAdm_pure Orc BM ⟨trivial, trivial⟩, fun u e => ?_⟩
  cases e <;>
  · simp only [QSim.toQ, CatCrypt.Quantum.QOTPReactive.qotpSim, SubInstrument.map_eq_bind_pure,
      SubInstrument.frame_pure]
    erw [SubInstrument.pure_bind]
    rfl

/-- **The `post` steps of the simulator are admissible.** Over a basis that holds the coded
twirl placed beside the one-point register at weight `w`, the translation of the ideal outputs,
which twirls the interface register on `aborted`, is admissible at time `w + 14` and size
`100`. -/
theorem qotpSim_post_sized (Orc : CTree.Oracle) (BM : InstrBasis (Fin (2 ^ n) × Unit))
    (hB : BM.mem ((twirlCode n).frame Unit)) :
    ∃ F : Val (QSizedRuns.unitCode.prod iOutCode).ty →
        QTree (Fin (2 ^ n) × Unit) (Val (QSizedRuns.unitCode.prod outCode).ty),
      QSizedTimeAdm Orc BM (BM.weight ((twirlCode n).frame Unit) + 14) 100 F ∧
        ∀ u g, (qotpSim n).toQ.post u g =
          (QTree.den (F ((QSizedRuns.unitCode.prod iOutCode).enc (u, g)))).map
            (QSizedRuns.unitCode.prod outCode).enc.symm := by
  have hsnd := sizedTimeAdm_ofBody (O := Orc) (a := .prod (.base .unit) iOutCode.ty)
    (b := iOutCode.ty) ⟨trivial, iOutCode.fo⟩ iOutCode.fo (.snd (.var .here)) 0
    (fun _ => le_of_eq rfl) (fun p => SPComp.pure p.2) (fun _ => rfl)
  have hfst := sizedTimeAdm_ofBody (O := Orc) (a := .prod (.base .unit) .nat) (b := .base .unit)
    ⟨trivial, trivial⟩ trivial (.fst (.var .here)) 0 (fun _ => le_of_eq rfl)
    (fun p => SPComp.pure p.1) (fun _ => rfl)
  have hab := QSizedTimeAdm.bind
    (.op (a := .base .unit) trivial ((twirlCode n).frame Unit) hB) (.cl hfst)
  have hconst := sizedTimeAdm_ofBody (O := Orc) (a := .nat) (b := .base .unit) trivial trivial
    (.lit .unit ()) 0 (fun _ => le_of_eq rfl) (fun _ => SPComp.pure ()) (fun _ => rfl)
  have hot := QSizedTimeAdm.mapSum (QSizedTimeAdm.cl (B := BM) hconst)
    (qSizedTimeAdm_pure Orc BM (a := .base (.fin 1)) trivial)
  have hpair := sizedTimeAdm_ofBody (O := Orc) (a := outCode.ty)
    (b := .prod (.base .unit) outCode.ty) outCode.fo ⟨trivial, outCode.fo⟩
    (.pair (.lit .unit ()) (.var .here)) 0 (fun _ => le_of_eq rfl)
    (fun r => SPComp.pure (((), r) : Unit × Val outCode.ty)) (fun _ => rfl)
  have h := ((QSizedTimeAdm.cl hsnd).bind (hab.mapSum hot)).bind (.cl hpair)
  refine ⟨_, h.mono (by omega) (by simp [Tm.size, FTy.bits]), fun u g => ?_⟩
  cases g
  case aborted =>
    change _ = (((twirlCode n).frame Unit).bind fun _ =>
      SubInstrument.pure (((), Sum.inl ()) : Unit × (Unit ⊕ (Unit ⊕ Fin 2)))).bind fun a =>
        SubInstrument.pure ((QSizedRuns.unitCode.prod outCode).enc.symm a)
    simp only [QSim.toQ, CatCrypt.Quantum.QOTPReactive.qotpSim,
      CatCrypt.Quantum.QOTPReactive.simPost, twirlCode, SubInstrument.map_eq_bind_pure,
      SubInstrument.frame_bind, SubInstrument.frame_pure, SubInstrument.bind_assoc,
      SubInstrument.pure_bind]
    rfl
  all_goals
    simp only [QSim.toQ, CatCrypt.Quantum.QOTPReactive.qotpSim,
      CatCrypt.Quantum.QOTPReactive.simPost, SubInstrument.map_eq_bind_pure,
      SubInstrument.frame_pure]
    erw [SubInstrument.pure_bind]
    rfl

/-- **Absorbing the simulator keeps the class.** An environment of the real interface with time
`(m, o, q)` and size `s` with classical control, with the simulator of the quantum one-time pad
absorbed, has time `(m + 14, w + o + 27, q)` and size `s + 166`, over a basis that holds the
placed operations of the basis of the environment and the placed coded twirl at no larger
weight `w`. -/
theorem qotpSim_absorb_envSized {K : Type} [Fintype K] {ζ : Type} (Orc : CTree.Oracle)
    (Z : QStratQ K ζ Event Out (2 ^ n)) {BK : InstrBasis (Fin (2 ^ n) × K)}
    {BM : InstrBasis (Fin (2 ^ n) × Unit)} {BKM : InstrBasis (Fin (2 ^ n) × (K × Unit))}
    (hK : ∀ q, BK.mem q → BKM.mem (placeLeft K Unit q) ∧
      BKM.weight (placeLeft K Unit q) ≤ BK.weight q)
    (hM : ∀ q, BM.mem q → BKM.mem (placeRight K Unit q) ∧
      BKM.weight (placeRight K Unit q) ≤ BM.weight q)
    (hB : BM.mem ((twirlCode n).frame Unit)) {cζ : DCode ζ} {m o q s : ℕ}
    (hZ : QEnvSized Orc BK cζ eventCode outCode Z m o q s) :
    QEnvSized Orc BKM (cζ.prod QSizedRuns.unitCode) iEventCode iOutCode
      ((qotpSim n).toQ.absorb Z) (m + 1 + 13)
      (BM.weight ((twirlCode n).frame Unit) + 14 + o + 13) q (s + 100 + 66) := by
  obtain ⟨Fp, hFp, hp⟩ := qotpSim_pre_sized n Orc BM
  exact QSimQ.absorb_envSized _ Z hK hM hZ
    ⟨.lit .unit (), 0, rfl, Nat.zero_le _, by simp [Tm.size, FTy.bits]⟩
    ⟨Fp, hFp.mono le_rfl (by omega), hp⟩ (qotpSim_post_sized n Orc BM hB)

end QOTP

end CatCrypt.Quantum.ReactiveUC.QSizedInstances

end

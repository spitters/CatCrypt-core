/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SigGameStratLink
public import CatCryptCore.Quantum.QROM.SigAdvNormalForm
public import CatCryptCore.Quantum.QROM.SubInstrComplete

/-!
# A strategy without signing calls as a general forger

A strategy `Z` of the QROM interface with control states encoded by `eζ : ζ ≃ Fin N` and at most
`q` activations is simulated by a general forger without signing rounds, `stratGen`, whose
register is the register of `Z` beside four further registers: the control state, a flag that
marks a pending dummy query, the measured forgery, and a parked query register. Activation `i`
of `Z` is cut at its oracle call: segment operation `i` reads the control state, finishes
activation `i - 1` and starts activation `i`. An activation whose event is a round is answered
`eA none` and asks its query on the parked register (the dummy query of `RoundsViaOracle`);
activations beyond the rounds of `Z` are dummy queries too. The last operation measures the
forgery of `Z` into the register.

Against the game without signing calls the forger wins at least as often as the strategy: the
game of the strategy also tests that the message of the forgery is not the message of a refused
round, and the trace that a step of `Z` loses is a branch of the forger on which it may win.

## Main definitions

* `stratW` — the work register of the forger
* `stratLayout` — the index equivalence that places the classical slot beside the work register
* `stratForge` — the forgery read from a basis state of the forger's register
* `stratGen` — the general forger of a strategy
* `slotStage` — a controlled stage on a classical slot, completed at a junk slot value
* `stratG`, `stratMid`, `stratPre`, `stratPost`, `stratSeg` — the operations of the forger
* `stratOrc`, `stratRun` — the run of the forger on the register of the strategy

## Main results

* `kr_stratLayout` — the two placements of the classical slot agree
* `slotStage_branch` — a stage on a state with a classical slot
* `stratMid_branch`, `stratPre_branch_of_ne`, `stratPost_branch_of_ne` — the stages of an
  operation on a state with the parked register at `0`
* `stratPost_oracle_stratPre` — the dummy query leaves the state unchanged
* `viewAcc_forgeAcc_le` — the game of a strategy without the log test
* `stratRun_eq_cloop` — the run of the forger on the register of the strategy is the run of the
  strategy against the fixed challenger
* `stratChain_branch` — the state of the forger after its operations, up to a positive
  semidefinite defect
* `viewAcc_verify_le_stratGen` — the simulation of a strategy by its general forger
* `qEUFCMAStrat_zero_le_gen` — a strategy without signing calls is a general forger
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## Controlled stages on a classical slot -/

section SlotStage

variable {d s u t D : ℕ}

/-- The controlled Kraus family of a stage: from slot value `r`, outcome `o` with Kraus index
`i` applies `J r o i` and moves the slot to `g r o`; the index `(o, i)` is flattened to
`Fin (u * t)`. -/
def slotStageK (J : Fin s → Fin u → Fin t → Matrix (Fin d) (Fin d) ℂ) (g : Fin s → Fin u → Fin s)
    (r r' : Fin s) (k : Fin (u * t)) : Matrix (Fin d) (Fin d) ℂ :=
  if g r (finProdFinEquiv.symm k).1 = r' then
    J r (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 else 0

/-- The Kraus sum of a stage family from slot value `r` is the Kraus sum of `J r`. -/
theorem slotStageK_sum (J : Fin s → Fin u → Fin t → Matrix (Fin d) (Fin d) ℂ)
    (g : Fin s → Fin u → Fin s) (r : Fin s) :
    ∑ r', ∑ k, (slotStageK J g r r' k)ᴴ * slotStageK J g r r' k =
      ∑ o, ∑ i, (J r o i)ᴴ * J r o i := by
  have h1 : ∀ k : Fin (u * t), ∑ r', (slotStageK J g r r' k)ᴴ * slotStageK J g r r' k =
      (J r (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)ᴴ *
        J r (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
    intro k
    simp [slotStageK, apply_ite conjTranspose]
  rw [Finset.sum_comm]
  simp only [h1]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp

/-- The stage channel: the controlled channel of `slotStageK J g` on the slot of `e`, completed at
the slot value `junk`. -/
def slotStage (e : Fin (d * s) ≃ Fin D) (junk : Fin s)
    (J : Fin s → Fin u → Fin t → Matrix (Fin d) (Fin d) ℂ) (g : Fin s → Fin u → Fin s)
    (hJ : ∀ r, (1 - ∑ o, ∑ i, (J r o i)ᴴ * J r o i).PosSemidef) : CPComp D Unit :=
  ctrlCh e junk (slotStageK J g) fun r => by rw [slotStageK_sum]; exact hJ r

/-- A stage channel is trace preserving. -/
theorem isTP_slotStage (e : Fin (d * s) ≃ Fin D) (junk : Fin s)
    (J : Fin s → Fin u → Fin t → Matrix (Fin d) (Fin d) ℂ) (g : Fin s → Fin u → Fin s)
    (hJ : ∀ r, (1 - ∑ o, ∑ i, (J r o i)ᴴ * J r o i).PosSemidef) :
    IsTP ((slotStage e junk J g hJ).toQComp.branch ()) :=
  isTP_ctrlCh _ _ _ _

/-- The stage channel on a state `ρ ⊗ |r⟩⟨r|`: the Kraus sums of `J r o` with the slot at
`g r o`, and the defect with the slot at `junk`. -/
theorem slotStage_branch (e : Fin (d * s) ≃ Fin D) (junk : Fin s)
    (J : Fin s → Fin u → Fin t → Matrix (Fin d) (Fin d) ℂ) (g : Fin s → Fin u → Fin s)
    (hJ : ∀ r, (1 - ∑ o, ∑ i, (J r o i)ᴴ * J r o i).PosSemidef)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (r : Fin s) :
    (slotStage e junk J g hJ).toQComp.branch () (kr e ρ (single r r 1)) =
      ∑ o, kr e (∑ i, J r o i * ρ * (J r o i)ᴴ) (single (g r o) (g r o) 1) +
        kr e (ctrlDefect (slotStageK J g) r * ρ * (ctrlDefect (slotStageK J g) r)ᴴ)
          (single junk junk 1) := by
  rw [slotStage, ctrlCh_branch]
  congr 1
  have h1 : ∀ (r' : Fin s) (k : Fin (u * t)),
      kr e (slotStageK J g r r' k * ρ * (slotStageK J g r r' k)ᴴ) (single r' r' 1) =
        if g r (finProdFinEquiv.symm k).1 = r' then
          kr e (J r (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 * ρ *
            (J r (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)ᴴ)
            (single (g r (finProdFinEquiv.symm k).1) (g r (finProdFinEquiv.symm k).1) 1)
        else 0 := by
    intro r' k
    unfold slotStageK
    split_ifs with hk
    · subst hk; rfl
    · simp [kr_zero_left]
  simp only [kr_sum_left, h1]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp

open scoped MatrixOrder in
/-- The defect of a stage family vanishes at a slot value where `J r` is complete. -/
theorem ctrlDefect_slotStageK (J : Fin s → Fin u → Fin t → Matrix (Fin d) (Fin d) ℂ)
    (g : Fin s → Fin u → Fin s) (r : Fin s) (h : ∑ o, ∑ i, (J r o i)ᴴ * J r o i = 1) :
    ctrlDefect (slotStageK J g) r = 0 := by
  have h0 : (1 - ∑ p : Fin s × Fin (u * t), (slotStageK J g r p.1 p.2)ᴴ *
      slotStageK J g r p.1 p.2) = 0 := by
    rw [Fintype.sum_prod_type, slotStageK_sum, h, sub_self]
  rw [ctrlDefect, defectOp, h0, CFC.sqrt_zero]

/-- The family that applies `X` at the slot values satisfying `P` and the identity elsewhere,
the identity sitting at the Kraus index `j₀`. -/
def flagJ (P : Fin s → Prop) [DecidablePred P] (X : Fin t → Matrix (Fin d) (Fin d) ℂ)
    (j₀ : Fin t) : Fin s → Fin 1 → Fin t → Matrix (Fin d) (Fin d) ℂ :=
  fun r _ j => if P r then X j else if j = j₀ then 1 else 0

/-- `flagJ P X j₀` is complete when `X` is. -/
theorem flagJ_complete (P : Fin s → Prop) [DecidablePred P] (X : Fin t → Matrix (Fin d) (Fin d) ℂ)
    (j₀ : Fin t) (hX : ∑ j, (X j)ᴴ * X j = 1) (r : Fin s) :
    ∑ o, ∑ j, (flagJ P X j₀ r o j)ᴴ * flagJ P X j₀ r o j = 1 := by
  by_cases h : P r <;> simp [flagJ, h, hX, apply_ite conjTranspose]

/-- `flagJ P X j₀` satisfies the side condition of `slotStage` when `X` is complete. -/
theorem flagJ_posSemidef (P : Fin s → Prop) [DecidablePred P]
    (X : Fin t → Matrix (Fin d) (Fin d) ℂ) (j₀ : Fin t) (hX : ∑ j, (X j)ᴴ * X j = 1) (r : Fin s) :
    (1 - ∑ o, ∑ j, (flagJ P X j₀ r o j)ᴴ * flagJ P X j₀ r o j).PosSemidef := by
  rw [flagJ_complete P X j₀ hX r, sub_self]
  exact PosSemidef.zero

end SlotStage

/-! ## Lifted sub-instruments -/

section LiftSub

variable {s : ℕ}

/-- The Kraus operators of the branches of `G r` on the strategy register, tensored with `1` on
the parked register. -/
def liftSubJ (m n w : ℕ) (G : Fin s → CPComp (m * n * w) (Fin s)) :
    Fin s → Fin s → Fin (m * n * w * (m * n * w)) →
      Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ :=
  fun r o i => kr (ancE m n w (m * n)) (subKraus (G r) o i) 1

/-- The lifted Kraus operators satisfy the side condition of `slotStage`. -/
theorem liftSubJ_posSemidef (m n w : ℕ) (G : Fin s → CPComp (m * n * w) (Fin s)) (r : Fin s) :
    (1 - ∑ o, ∑ i, (liftSubJ m n w G r o i)ᴴ * liftSubJ m n w G r o i).PosSemidef := by
  simp only [liftSubJ, kr_conjTranspose, kr_mul, conjTranspose_one, mul_one, ← kr_sum_left]
  rw [kr_one_sub]
  exact kr_posSemidef _ (one_sub_subKraus_posSemidef (G r)) PosSemidef.one

/-- The lifted Kraus operators of outcome `o` act on `A ⊗ P` by branch `o` of `G r` on `A`. -/
theorem liftSubJ_branch (m n w : ℕ) (G : Fin s → CPComp (m * n * w) (Fin s)) (r o : Fin s)
    (A : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) (P : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) :
    ∑ i, liftSubJ m n w G r o i * kr (ancE m n w (m * n)) A P * (liftSubJ m n w G r o i)ᴴ =
      kr (ancE m n w (m * n)) ((G r).toQComp.branch o A) P := by
  simp only [liftSubJ, kr_conjTranspose, kr_mul, conjTranspose_one, mul_one, one_mul]
  rw [← kr_sum_left, ← subKraus_spec]

end LiftSub

/-! ## A strategy without signing calls as a general forger -/

section StratGen

variable {m n w c a T : ℕ} [NeZero m] [NeZero n] [NeZero c] {Msg PK SK Sig X Y ζ : Type}

/-- The register of the general forger of a strategy with `N` control states: the register of
the strategy, the control state, the flag of a pending dummy query and the measured forgery, and
a parked query register. -/
abbrev stratW (m n w c a N : ℕ) : ℕ := w * (N * 2 * (c * a)) * (m * n)

/-- The classical slot of a basis state of the forger's register: control state, flag, and the
forgery register. -/
def stratSlot {N : ℕ} (b : Fin (m * n * stratW m n w c a N)) : Fin N × Fin 2 × Fin c × Fin a :=
  let p := finProdFinEquiv.symm ((ancE m n (w * (N * 2 * (c * a))) (m * n)).symm b)
  let r := (finProdFinEquiv.symm ((ancE m n w (N * 2 * (c * a))).symm p.1)).2
  let s := finProdFinEquiv.symm r
  let t := finProdFinEquiv.symm s.1
  let u := finProdFinEquiv.symm s.2
  (t.1, t.2, u.1, u.2)

/-- The forgery read from a basis state of the forger's register: the message of the query index
and the signature of the answer index in the forgery register, a default signature at `none`. -/
def stratForge [Inhabited Sig] {N : ℕ} (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (b : Fin (m * n * stratW m n w c a N)) : Msg × Sig :=
  ((eQ.symm (stratSlot b).2.2.1).1, (eA.symm (stratSlot b).2.2.2).getD default)

/-- The index equivalence of the forger's register for a classical slot `Fin s`: the register
`(m n w) (m n)` of a strategy with its parked query register, beside the slot, is the register
`(m n (w s)) (m n)`, where the slot sits right of the work register of the strategy. -/
def stratLayout (m n w s : ℕ) : Fin (m * n * (w * (m * n)) * s) ≃ Fin (m * n * (w * s * (m * n))) :=
  finProdFinEquiv.symm.trans <|
    (((ancE m n w (m * n)).symm.trans finProdFinEquiv.symm).prodCongr (Equiv.refl _)).trans <|
      (Equiv.prodAssoc _ _ _).trans <| ((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans <|
        (Equiv.prodAssoc _ _ _).symm.trans <|
          ((finProdFinEquiv.trans (ancE m n w s)).prodCongr (Equiv.refl _)).trans <|
            finProdFinEquiv.trans (ancE m n (w * s) (m * n))

omit [NeZero m] [NeZero n] in
/-- **The layout bridge.** Placing the parked register `B` and then the slot `C` beside `A` is
placing `C` right of `A` and then `B`, along `stratLayout`. -/
theorem kr_stratLayout {s : ℕ} (A : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ)
    (B : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) (C : Matrix (Fin s) (Fin s) ℂ) :
    kr (stratLayout m n w s) (kr (ancE m n w (m * n)) A B) C =
      kr (ancE m n (w * s) (m * n)) (kr (ancE m n w s) A C) B := by
  ext i j
  simp [kr, stratLayout, TensorProduct.kronecker_apply, TensorProduct.finProdEquiv]
  ring

/-- The slot encoding of the forger: control state, flag, and the forgery register. -/
def stratSlotE (N c a : ℕ) : Fin N × Fin 2 × Fin c × Fin a ≃ Fin (N * 2 * (c * a)) :=
  (Equiv.prodAssoc _ _ _).symm.trans ((finProdFinEquiv.prodCongr finProdFinEquiv).trans
    finProdFinEquiv)

/-- The finishing part of operation `i` from slot value `r`: observe `done` unless `i = 0` or the
flag is set. -/
def stratFin {N : ℕ} (eζ : ζ ≃ Fin N) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (i : ℕ) (r : Fin (N * 2 * (c * a))) : CPComp (m * n * w) ζ :=
  if i = 0 ∨ ((stratSlotE N c a).symm r).2.1 = 1 then
    CPComp.qpure (eζ.symm ((stratSlotE N c a).symm r).1)
  else Z.obs (eζ.symm ((stratSlotE N c a).symm r).1) .done

/-- An activation of `Z` from control state `z`, with forgery register `u`: a query clears the
flag, a round is observed with the answer `eA none` and sets the flag. -/
def stratAct {N : ℕ} (eζ : ζ ≃ Fin N) (eA : Option Sig ≃ Fin a)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (u : Fin c × Fin a) (z : ζ) :
    CPComp (m * n * w) (Fin (N * 2 * (c * a))) :=
  CPComp.qbind (Z.next z) fun pe => match pe.2 with
    | .query => CPComp.qpure (stratSlotE N c a (eζ pe.1, 0, u))
    | .round _ => CPComp.qbind (Z.obs pe.1 (.answer (eA none))) fun z' =>
        CPComp.qpure (stratSlotE N c a (eζ z', 1, u))

/-- The starting part of operation `i` from control state `z`, with forgery register `u`: write
the forgery (`i = q`), run an activation (`i < Z.rounds`), or set the flag for a dummy query. -/
def stratStart {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q i : ℕ) (u : Fin c × Fin a) (z : ζ) :
    CPComp (m * n * w) (Fin (N * 2 * (c * a))) :=
  if i = q then
    CPComp.qbind (forge z) fun x =>
      CPComp.qpure (stratSlotE N c a (eζ z, 0, eQ (x.1, (eQ.symm 0).2), eA (some x.2)))
  else if i < Z.rounds then stratAct eζ eA Z u z
  else CPComp.qpure (stratSlotE N c a (eζ z, 1, u))

/-- The work of operation `i` on the register of the strategy, from slot value `r`, with the
next slot value as outcome: `stratFin`, then `stratStart`. -/
def stratG {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q i : ℕ) (r : Fin (N * 2 * (c * a))) :
    CPComp (m * n * w) (Fin (N * 2 * (c * a))) :=
  CPComp.qbind (stratFin eζ Z i r) (stratStart eζ eQ eA Z forge q i ((stratSlotE N c a).symm r).2.2)

/-- The middle stage of operation `i`: `stratG` on the strategy register, the slot moving to its
outcome; the trace it loses goes to the initial slot value. -/
def stratMid {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q i : ℕ) :
    CPComp (m * n * stratW m n w c a N) Unit :=
  slotStage (stratLayout m n w (N * 2 * (c * a))) (stratSlotE N c a (eζ Z.init, 0, 0, eA none))
    (liftSubJ m n w (stratG eζ eQ eA Z forge q i)) (fun _ o => o)
    (liftSubJ_posSemidef m n w _)

/-- The first operation of the dummy query at the slot values with the flag set. -/
def stratPre (N : ℕ) (junk : Fin (N * 2 * (c * a))) :
    CPComp (m * n * stratW m n w c a N) Unit :=
  slotStage (stratLayout m n w (N * 2 * (c * a))) junk
    (flagJ (fun r => ((stratSlotE N c a).symm r).2.1 = 1)
      (preOp (trivR (m * n * w)) fun _ => 0) 0) (fun r _ => r)
    (flagJ_posSemidef _ _ _ (preOp_complete _ _))

/-- The second operation of the dummy query at the slot values with the flag set. -/
def stratPost (N : ℕ) (junk : Fin (N * 2 * (c * a))) :
    CPComp (m * n * stratW m n w c a N) Unit :=
  slotStage (stratLayout m n w (N * 2 * (c * a))) junk
    (flagJ (fun r => ((stratSlotE N c a).symm r).2.1 = 1)
      (postOp (trivR (m * n * w)) fun _ _ => 0) 0) (fun r _ => r)
    (flagJ_posSemidef _ _ _ (postOp_complete _ _))

/-- The trace-preserving local operations of the forger of a strategy: operation `i` finishes
activation `i - 1` and starts activation `i` (a dummy query past the rounds of `Z`); the last
operation measures the forgery into the register. -/
def stratSeg {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q : ℕ) :
    {U : Fin (q + 1) → CPComp (m * n * stratW m n w c a N) Unit //
      ∀ i, IsTP ((U i).toQComp.branch ())} :=
  ⟨fun i => compCh (stratPost N (stratSlotE N c a (eζ Z.init, 0, 0, eA none)))
      (compCh (stratMid eζ eQ eA Z forge q i)
        (stratPre N (stratSlotE N c a (eζ Z.init, 0, 0, eA none)))),
    fun _ => isTP_compCh (isTP_slotStage _ _ _ _ _)
      (isTP_compCh (isTP_slotStage _ _ _ _ _) (isTP_slotStage _ _ _ _ _))⟩

/-- The middle stage of operation `i` on `A ⊗ |0⟩⟨0| ⊗ |r⟩⟨r|`: the branches of `stratG` on `A`,
the slot at the outcome, and the defect at the initial slot value. -/
theorem stratMid_branch {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q i : ℕ)
    (A : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) (r : Fin (N * 2 * (c * a))) :
    (stratMid eζ eQ eA Z forge q i).toQComp.branch ()
        (kr (stratLayout m n w (N * 2 * (c * a))) (kr (ancE m n w (m * n)) A (ancProj 0))
          (single r r 1)) =
      ∑ r', kr (stratLayout m n w (N * 2 * (c * a)))
          (kr (ancE m n w (m * n)) ((stratG eζ eQ eA Z forge q i r).toQComp.branch r' A)
            (ancProj 0)) (single r' r' 1) +
        kr (stratLayout m n w (N * 2 * (c * a)))
          (ctrlDefect (slotStageK (liftSubJ m n w (stratG eζ eQ eA Z forge q i)) fun _ o => o) r *
            kr (ancE m n w (m * n)) A (ancProj 0) *
            (ctrlDefect (slotStageK (liftSubJ m n w (stratG eζ eQ eA Z forge q i))
              fun _ o => o) r)ᴴ)
          (single (stratSlotE N c a (eζ Z.init, 0, 0, eA none))
            (stratSlotE N c a (eζ Z.init, 0, 0, eA none)) 1) := by
  simp only [stratMid, slotStage_branch, liftSubJ_branch]

omit [NeZero c] in
/-- The first dummy-query operation leaves a state at a slot value with the flag clear. -/
theorem stratPre_branch_of_ne {N : ℕ} (junk : Fin (N * 2 * (c * a)))
    (ρ : Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ)
    (r : Fin (N * 2 * (c * a))) (h : ((stratSlotE N c a).symm r).2.1 ≠ 1) :
    (stratPre (m := m) (n := n) (w := w) N junk).toQComp.branch ()
        (kr (stratLayout m n w (N * 2 * (c * a))) ρ (single r r 1)) =
      kr (stratLayout m n w (N * 2 * (c * a))) ρ (single r r 1) := by
  rw [stratPre, slotStage_branch,
    ctrlDefect_slotStageK _ _ _ (flagJ_complete _ _ _ (preOp_complete _ _) r)]
  simp [flagJ, h, kr_zero_left]

omit [NeZero c] in
/-- The first dummy-query operation at a slot value with the flag set is `gadPre`. -/
theorem stratPre_branch_of_eq {N : ℕ} (junk : Fin (N * 2 * (c * a)))
    (ρ : Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ)
    (r : Fin (N * 2 * (c * a))) (h : ((stratSlotE N c a).symm r).2.1 = 1) :
    (stratPre (m := m) (n := n) (w := w) N junk).toQComp.branch ()
        (kr (stratLayout m n w (N * 2 * (c * a))) ρ (single r r 1)) =
      kr (stratLayout m n w (N * 2 * (c * a)))
        ((gadPre (trivR (m * n * w)) fun _ => 0).toQComp.branch () ρ) (single r r 1) := by
  rw [stratPre, slotStage_branch,
    ctrlDefect_slotStageK _ _ _ (flagJ_complete _ _ _ (preOp_complete _ _) r),
    gadPre, krausCh_branch]
  simp [flagJ, h, kr_zero_left]

omit [NeZero c] in
/-- The second dummy-query operation leaves a state at a slot value with the flag clear. -/
theorem stratPost_branch_of_ne {N : ℕ} (junk : Fin (N * 2 * (c * a)))
    (ρ : Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ)
    (r : Fin (N * 2 * (c * a))) (h : ((stratSlotE N c a).symm r).2.1 ≠ 1) :
    (stratPost (m := m) (n := n) (w := w) N junk).toQComp.branch ()
        (kr (stratLayout m n w (N * 2 * (c * a))) ρ (single r r 1)) =
      kr (stratLayout m n w (N * 2 * (c * a))) ρ (single r r 1) := by
  rw [stratPost, slotStage_branch,
    ctrlDefect_slotStageK _ _ _ (flagJ_complete _ _ _ (postOp_complete _ _) r)]
  simp [flagJ, h, kr_zero_left]

omit [NeZero c] in
/-- The second dummy-query operation at a slot value with the flag set is `gadPost`. -/
theorem stratPost_branch_of_eq {N : ℕ} (junk : Fin (N * 2 * (c * a)))
    (ρ : Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ)
    (r : Fin (N * 2 * (c * a))) (h : ((stratSlotE N c a).symm r).2.1 = 1) :
    (stratPost (m := m) (n := n) (w := w) N junk).toQComp.branch ()
        (kr (stratLayout m n w (N * 2 * (c * a))) ρ (single r r 1)) =
      kr (stratLayout m n w (N * 2 * (c * a)))
        ((gadPost (trivR (m * n * w)) fun _ _ => 0).toQComp.branch () ρ) (single r r 1) := by
  rw [stratPost, slotStage_branch,
    ctrlDefect_slotStageK _ _ _ (flagJ_complete _ _ _ (postOp_complete _ _) r),
    gadPost, krausCh_branch]
  simp [flagJ, h, kr_zero_left]

omit [NeZero m] [NeZero c] in
/-- The oracle on the forger's register acts on the register of the strategy with its parked
register and leaves the slot. -/
theorem oracleU_stratW {N : ℕ} (H : Fin m → Fin n) :
    (oracleU m n (stratW m n w c a N) H : Matrix _ _ ℂ) =
      kr (stratLayout m n w (N * 2 * (c * a))) (oracleU m n (w * (m * n)) H) 1 := by
  rw [oracleU_lift (w := w * (N * 2 * (c * a))) (c := m * n),
    oracleU_lift (w := w) (c := N * 2 * (c * a)),
    oracleU_lift (w := w) (c := m * n), kr_stratLayout]

omit [NeZero c] in
/-- **The dummy query.** At a slot value with the flag set, the first dummy-query operation, the
oracle and the second dummy-query operation leave `A ⊗ |0⟩⟨0| ⊗ |r⟩⟨r|` unchanged. -/
theorem stratPost_oracle_stratPre {N : ℕ} (junk : Fin (N * 2 * (c * a))) (H : Fin m → Fin n)
    (A : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) (r : Fin (N * 2 * (c * a)))
    (h : ((stratSlotE N c a).symm r).2.1 = 1) :
    (stratPost (m := m) (n := n) (w := w) N junk).toQComp.branch ()
        ((oracleQ m n (stratW m n w c a N) H).branch ()
          ((stratPre (m := m) (n := n) (w := w) N junk).toQComp.branch ()
            (kr (stratLayout m n w (N * 2 * (c * a))) (kr (ancE m n w (m * n)) A (ancProj 0))
              (single r r 1)))) =
      kr (stratLayout m n w (N * 2 * (c * a))) (kr (ancE m n w (m * n)) A (ancProj 0))
        (single r r 1) := by
  have hO : ∀ ρ, (oracleQ m n (stratW m n w c a N) H).branch ()
      (kr (stratLayout m n w (N * 2 * (c * a))) ρ (single r r 1)) =
      kr (stratLayout m n w (N * 2 * (c * a))) ((oracleQ m n (w * (m * n)) H).branch () ρ)
        (single r r 1) := by
    intro ρ
    rw [oracleQ, oracleQ, unitaryChannel_branch_apply, unitaryChannel_branch_apply, oracleU_stratW]
    simp only [kr_conjTranspose, kr_mul, conjTranspose_one, one_mul, mul_one]
  have hG := gadget_branch (trivR (m * n * w)) (fun _ => 0) (fun _ _ => 0) H A
  rw [qbind_unit_branch, qbind_unit_branch, roundU_trivR, qpure_branch_apply] at hG
  simp only [↓reduceIte] at hG
  rw [stratPre_branch_of_eq junk _ r h, hO, stratPost_branch_of_eq junk _ r h, hG]

omit [NeZero m] [NeZero n] [NeZero c] in
/-- The finishing part skips the observation at operation `0` and when the flag is set. -/
theorem stratFin_of_skip {N : ℕ} (eζ : ζ ≃ Fin N)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (i : ℕ) (r : Fin (N * 2 * (c * a))) (h : i = 0 ∨ ((stratSlotE N c a).symm r).2.1 = 1) :
    stratFin eζ Z i r = CPComp.qpure (eζ.symm ((stratSlotE N c a).symm r).1) := by
  simp [stratFin, h]

omit [NeZero m] [NeZero n] [NeZero c] in
/-- The finishing part observes `done` after a query activation. -/
theorem stratFin_of_obs {N : ℕ} (eζ : ζ ≃ Fin N)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (i : ℕ) (r : Fin (N * 2 * (c * a))) (hi : i ≠ 0) (h : ((stratSlotE N c a).symm r).2.1 ≠ 1) :
    stratFin eζ Z i r = Z.obs (eζ.symm ((stratSlotE N c a).symm r).1) .done := by
  simp [stratFin, hi, h]

omit [NeZero m] [NeZero n] in
/-- The starting part of the last operation writes the forgery. -/
theorem stratStart_of_eq {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q : ℕ) (u : Fin c × Fin a) (z : ζ) :
    stratStart eζ eQ eA Z forge q q u z = CPComp.qbind (forge z) fun x =>
      CPComp.qpure (stratSlotE N c a (eζ z, 0, eQ (x.1, (eQ.symm 0).2), eA (some x.2))) := by
  simp [stratStart]

omit [NeZero m] [NeZero n] in
/-- The starting part of operation `i < Z.rounds` is an activation of `Z`. -/
theorem stratStart_of_lt {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q i : ℕ) (u : Fin c × Fin a) (z : ζ)
    (hq : i ≠ q) (hr : i < Z.rounds) :
    stratStart eζ eQ eA Z forge q i u z = stratAct (N := N) eζ eA Z u z := by
  simp [stratStart, hq, hr]

omit [NeZero m] [NeZero n] in
/-- The starting part of operation `i` past the rounds of `Z` sets the flag for a dummy query. -/
theorem stratStart_of_ge {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q i : ℕ) (u : Fin c × Fin a) (z : ζ)
    (hq : i ≠ q) (hr : ¬ i < Z.rounds) :
    stratStart eζ eQ eA Z forge q i u z = CPComp.qpure (stratSlotE N c a (eζ z, 1, u)) := by
  simp [stratStart, hq, hr]

omit [NeZero m] [NeZero c] in
/-- The oracle on the forger's register on a state with a classical slot. -/
theorem oracleQ_stratW {N : ℕ} (H : Fin m → Fin n)
    (ρ : Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ)
    (r : Fin (N * 2 * (c * a))) :
    (oracleQ m n (stratW m n w c a N) H).branch ()
        (kr (stratLayout m n w (N * 2 * (c * a))) ρ (single r r 1)) =
      kr (stratLayout m n w (N * 2 * (c * a))) ((oracleQ m n (w * (m * n)) H).branch () ρ)
        (single r r 1) := by
  simp only [oracleQ, unitaryChannel_branch_apply, oracleU_stratW, kr_conjTranspose, kr_mul,
    conjTranspose_one, one_mul, mul_one]

/-- The oracle on the register of the strategy with its parked register at `0`. -/
theorem oracleQ_ancE (H : Fin m → Fin n) (A : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    (oracleQ m n (w * (m * n)) H).branch () (kr (ancE m n w (m * n)) A (ancProj 0)) =
      kr (ancE m n w (m * n)) ((oracleQ m n w H).branch () A) (ancProj 0) := by
  simp only [oracleQ, unitaryChannel_branch_apply, oracleU_lift, kr_conjTranspose, kr_mul,
    conjTranspose_one, one_mul, mul_one]

omit [NeZero c] in
/-- **The real query.** At a slot value with the flag clear, the first dummy-query operation, the
oracle and the second dummy-query operation are the oracle on the register of the strategy. -/
theorem stratPost_oracle_stratPre_of_ne {N : ℕ} (junk : Fin (N * 2 * (c * a)))
    (H : Fin m → Fin n) (A : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ)
    (r : Fin (N * 2 * (c * a))) (h : ((stratSlotE N c a).symm r).2.1 ≠ 1) :
    (stratPost (m := m) (n := n) (w := w) N junk).toQComp.branch ()
        ((oracleQ m n (stratW m n w c a N) H).branch ()
          ((stratPre (m := m) (n := n) (w := w) N junk).toQComp.branch ()
            (kr (stratLayout m n w (N * 2 * (c * a)))
              (kr (ancE m n w (m * n)) A (ancProj 0)) (single r r 1)))) =
      kr (stratLayout m n w (N * 2 * (c * a)))
        (kr (ancE m n w (m * n)) ((oracleQ m n w H).branch () A) (ancProj 0)) (single r r 1) := by
  rw [stratPre_branch_of_ne junk _ r h, oracleQ_stratW, oracleQ_ancE,
    stratPost_branch_of_ne junk _ r h]

/-- Operation `i` of the forger: `stratPost`, then `stratMid`, then `stratPre`. -/
theorem stratSeg_branch {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q : ℕ) (i : Fin (q + 1))
    (ρ : Matrix (Fin (m * n * stratW m n w c a N)) (Fin (m * n * stratW m n w c a N)) ℂ) :
    ((stratSeg eζ eQ eA Z forge q).1 i).toQComp.branch () ρ =
      (stratPre N (stratSlotE N c a (eζ Z.init, 0, 0, eA none))).toQComp.branch ()
        ((stratMid eζ eQ eA Z forge q i).toQComp.branch ()
          ((stratPost N (stratSlotE N c a (eζ Z.init, 0, 0, eA none))).toQComp.branch () ρ)) := by
  simp only [stratSeg, compCh_branch]

/-- The initial state of the forger of a strategy: the initial state `ρ` of the strategy, the
initial control state, no pending dummy query, the forgery register at `0` and the parked
register at `0`. -/
def stratInit {N : ℕ} (eζ : ζ ≃ Fin N) (eA : Option Sig ≃ Fin a)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (ρ : DensityMatrix (m * n * w)) : DensityMatrix (m * n * stratW m n w c a N) where
  val := kr (stratLayout m n w (N * 2 * (c * a))) (liftInit (c := m * n) ρ).val
    (ancProj (finProdFinEquiv (finProdFinEquiv (eζ Z.init, 0), finProdFinEquiv (0, eA none))))
  psd := kr_posSemidef _ (liftInit (c := m * n) ρ).psd (ancProj_posSemidef _)
  tr_one := by rw [trace_kr, (liftInit (c := m * n) ρ).tr_one, trace_ancProj, one_mul]

/-- The general forger of a strategy with control states encoded by `eζ`, for `q` queries: the
control state is kept in the register, an activation whose event is a round asks its query on a
parked register, and the forgery is measured into the register. -/
def stratGen [Inhabited Sig] {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a) (Z : PK → QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (ρ : PK → DensityMatrix (m * n * w)) (forge : PK → ζ → CPComp (m * n * w) (Msg × Sig))
    (q : ℕ) : QSigAdvGen m n (stratW m n w c a N) q 0 c a Msg PK Sig where
  run pk :=
    { seg := fun _ => (stratSeg eζ eQ eA (Z pk) (forge pk) q).1
      seg_tp := fun _ => (stratSeg eζ eQ eA (Z pk) (forge pk) q).2
      rounds := fun j => j.elim0
      init := stratInit eζ eA (Z pk) (ρ pk)
      final := 0
      final_conjTranspose := conjTranspose_zero
      final_mul_self := Matrix.mul_zero 0 }
  forge := stratForge eQ eA

omit [NeZero c] in
/-- Forgetting the log of the logged environment gives the run of the environment. -/
theorem cloop_loggedStrat_fst {τ : Type} {d : ℕ}
    (st : τ → QROMEvent c → CPComp d (τ × QROMOut a)) (Z : QStrat ζ (QROMEvent c) (QROMOut a) d) :
    ∀ (k : ℕ) (z : ζ) (lg : List (Fin c)) (t : τ),
      CPComp.qbind (cloop st (loggedStrat Z) k ((z, lg), t))
          (fun p => CPComp.qpure (p.1.1, p.2)) = cloop st Z k (z, t) := by
  have hN : ∀ s, (loggedStrat Z).next s = CPComp.qbind (Z.next s.1) fun p =>
      CPComp.qpure ((p.1, logEvent s.2 p.2), p.2) := fun _ => rfl
  have hO : ∀ s o, (loggedStrat Z).obs s o =
      CPComp.qbind (Z.obs s.1 o) fun z => CPComp.qpure (z, s.2) := fun _ _ => rfl
  intro k
  induction k with
  | zero => intro z lg t; simp only [cloop, CPComp.qpure_qbind]
  | succ k ih =>
    intro z lg t
    simp only [cloop, hN, hO, ih, CPComp.qbind_assoc, CPComp.qpure_qbind]

/-- The accepting trace of a bind is monotone in the accepting traces of its continuations on
positive semidefinite inputs. -/
theorem trace_re_qbind_true_mono {d : ℕ} {α : Type} (C : CPComp d α) (F G : α → CPComp d Bool)
    (h : ∀ x (M : Matrix (Fin d) (Fin d) ℂ), M.PosSemidef →
      ((F x).toQComp.branch true M).trace.re ≤ ((G x).toQComp.branch true M).trace.re)
    (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) :
    ((CPComp.qbind C F).toQComp.branch true M).trace.re ≤
      ((CPComp.qbind C G).toQComp.branch true M).trace.re := by
  have hF := QComp.bind_summable C.toQComp (fun a => (F a).toQComp) true M
  have hG := QComp.bind_summable C.toQComp (fun a => (G a).toQComp) true M
  simp only [CPComp.toQComp_qbind, qbind_branch_apply]
  rw [trace_tsum hF, trace_tsum hG, Complex.re_tsum (trace_summable hF),
    Complex.re_tsum (trace_summable hG)]
  exact Summable.tsum_le_tsum (fun x => h x _ (C.toQComp.branch_psd x M hM))
    (trace_re_summable hF) (trace_re_summable hG)

/-- The acceptance probability of a bind is monotone in the accepting traces of its
continuations on positive semidefinite inputs. -/
theorem prTrue_qbind_mono {d : ℕ} {α : Type} (C : CPComp d α) (F G : α → CPComp d Bool)
    (h : ∀ x (M : Matrix (Fin d) (Fin d) ℂ), M.PosSemidef →
      ((F x).toQComp.branch true M).trace.re ≤ ((G x).toQComp.branch true M).trace.re)
    (ρ : DensityMatrix d) : (CPComp.qbind C F).prTrue ρ ≤ (CPComp.qbind C G).prTrue ρ := by
  rw [← CPComp.bind_eq_qbind, ← CPComp.bind_eq_qbind, CPComp.prTrue_bind, CPComp.prTrue_bind]
  exact tsum_le_tsum fun x =>
    ENNReal.ofReal_le_ofReal (h x _ (C.toQComp.branch_psd x ρ.val ρ.psd))

/-- A test that accepts less often has the smaller accepting trace. -/
theorem trace_re_qpure_mono {d : ℕ} (b₁ b₂ : Bool) (hb : b₁ = true → b₂ = true)
    (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) :
    ((CPComp.qpure b₁ : CPComp d Bool).toQComp.branch true M).trace.re ≤
      ((CPComp.qpure b₂ : CPComp d Bool).toQComp.branch true M).trace.re := by
  cases b₁ <;> cases b₂ <;> simp_all [qpure_branch_apply, trace_re_nonneg_of_psd hM]

omit [NeZero m] [NeZero c] in
/-- The game of a strategy without signing calls is at most the acceptance probability of the
strategy for the test of the verifier alone: the log test of `forgeWins` is dropped. -/
theorem viewAcc_forgeAcc_le (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m) (eY : Y ≃ Fin n)
    [DecidableEq Msg] (eQ : Msg × Fin T ≃ Fin c)
    (Zs : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (ρs : DensityMatrix (m * n * w))
    (fg : ζ → CPComp (m * n * w) (Msg × Sig)) (pk : PK) (H : Fin m → Fin n)
    (f : Fin c → Fin a) :
    viewAcc (fixedSys (w := w) H f) (forgeAcc S eX eY eQ Zs ρs fg pk H) ≤
      viewAcc (fixedSys (w := w) H f) (QStratAcc.mk Zs ρs fun z =>
        CPComp.qbind (fg z) fun x => CPComp.qpure (S.verify (hashOf eX eY H) pk x.1 x.2)) := by
  unfold viewAcc
  rw [qview_eq_cloop _ _ (fun _ _ => rfl), qview_eq_cloop _ _ (fun _ _ => rfl)]
  simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]
  refine le_trans (prTrue_qbind_mono _ _ (fun p => CPComp.qbind (fg p.1.1) fun x =>
    CPComp.qpure (S.verify (hashOf eX eY H) pk x.1 x.2)) ?_ _) (le_of_eq ?_)
  · intro p M hM
    exact trace_re_qbind_true_mono _ _ _ (fun x M' hM' => trace_re_qpure_mono _ _
      (fun hw => by simp_all [forgeWins]) M' hM') M hM
  · rw [← cloop_loggedStrat_fst _ Zs Zs.rounds Zs.init [] (fixedSys H f).init]
    simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]
    rfl

/-! ### The run of the forger on the register of the strategy -/

/-- The oracle step of the forger on the register of the strategy at slot value `r`: the oracle
of `H` when the flag is clear and nothing when it is set; the slot value is kept. -/
def stratOrc {N : ℕ} (H : Fin m → Fin n) (r : Fin (N * 2 * (c * a))) :
    CPComp (m * n * w) (Fin (N * 2 * (c * a))) :=
  if ((stratSlotE N c a).symm r).2.1 = 1 then CPComp.qpure r
  else CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ => CPComp.qpure r

/-- The run of the forger on the register of the strategy through operation `k` from slot value
`r`, with the slot value as outcome: `stratG` of each operation, `stratOrc` between two. -/
def stratRun {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q : ℕ) (H : Fin m → Fin n) :
    ℕ → Fin (N * 2 * (c * a)) → CPComp (m * n * w) (Fin (N * 2 * (c * a)))
  | 0, r => stratG eζ eQ eA Z forge q 0 r
  | k + 1, r => CPComp.qbind (stratRun eζ eQ eA Z forge q H k r) fun r' =>
      CPComp.qbind (stratOrc H r') (stratG eζ eQ eA Z forge q (k + 1))

omit [NeZero m] in
/-- An activation of `Z`, the oracle step and the next operation of the forger are one
activation of `Z` against the fixed challenger, then the starting part of the next operation. -/
theorem stratAct_stratOrc_stratG {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q : ℕ) (H : Fin m → Fin n) (k : ℕ)
    (u : Fin c × Fin a) (z : ζ) :
    CPComp.qbind (stratAct (N := N) eζ eA Z u z)
        (fun r => CPComp.qbind (stratOrc H r) (stratG eζ eQ eA Z forge q (k + 1))) =
      CPComp.qbind (cloop (chalStep (w := w) (fun _ : Unit => H) (fun _ _ => eA none) (fun _ _ =>
          ())) Z 1 (z, ())) fun p =>
        stratStart eζ eQ eA Z forge q (k + 1) u p.1 := by
  simp only [stratAct, cloop, CPComp.qbind_assoc]
  congr 1
  funext pe
  rcases pe with ⟨z', _ | y⟩
  · simp [chalStep, stratOrc, stratG, stratFin, CPComp.qbind_assoc, CPComp.qpure_qbind]
  · simp [chalStep, stratOrc, stratG, stratFin, CPComp.qbind_assoc, CPComp.qpure_qbind]

omit [NeZero m] in
/-- A pending dummy query, the oracle step and the next operation of the forger are the starting
part of the next operation. -/
theorem flag_stratOrc_stratG {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q : ℕ) (H : Fin m → Fin n) (k : ℕ)
    (u : Fin c × Fin a) (z : ζ) :
    CPComp.qbind (CPComp.qpure (stratSlotE N c a (eζ z, 1, u)))
        (fun r => CPComp.qbind (stratOrc H r) (stratG eζ eQ eA Z forge q (k + 1))) =
      stratStart eζ eQ eA Z forge q (k + 1) u z := by
  simp [stratOrc, stratG, stratFin, CPComp.qpure_qbind]

omit [NeZero m] in
/-- **The run of the forger is the run of the strategy.** Through operation `k ≤ q` the forger
on the register of the strategy runs `min k Z.rounds` activations of `Z` against the fixed
challenger with the answer `eA none`, then the starting part of operation `k`. -/
theorem stratRun_eq_cloop {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q : ℕ) (H : Fin m → Fin n) (hq : Z.rounds ≤ q) :
    ∀ k, k ≤ q → stratRun eζ eQ eA Z forge q H k (stratSlotE N c a (eζ Z.init, 0, 0, eA none)) =
      CPComp.qbind (cloop (chalStep (w := w) (fun _ : Unit => H) (fun _ _ => eA none) (fun _ _ =>
          ())) Z (min k Z.rounds) (Z.init, ())) fun p =>
        stratStart eζ eQ eA Z forge q k (0, eA none) p.1
  | 0, _ => by simp [stratRun, stratG, stratFin, cloop, CPComp.qpure_qbind]
  | k + 1, hk => by
    rw [stratRun, stratRun_eq_cloop eζ eQ eA Z forge q H hq k (by omega), CPComp.qbind_assoc]
    by_cases hr : k < Z.rounds
    · rw [show min (k + 1) Z.rounds = min k Z.rounds + 1 by omega, cloop_add,
        CPComp.qbind_assoc]
      congr 1
      funext p
      rw [stratStart_of_lt eζ eQ eA Z forge q k _ _ (by omega) hr, stratAct_stratOrc_stratG]
    · rw [show min (k + 1) Z.rounds = min k Z.rounds by omega]
      congr 1
      funext p
      rw [stratStart_of_ge eζ eQ eA Z forge q k _ _ (by omega) hr, flag_stratOrc_stratG]

omit [NeZero m] in
/-- At the last operation the slot values with a nonzero branch have the flag clear. -/
theorem stratRun_last_branch_flag {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q : ℕ) (H : Fin m → Fin n) (hq : Z.rounds ≤ q) (r
        : Fin (N * 2 * (c * a)))
    (h : ((stratSlotE N c a).symm r).2.1 = 1) (M : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    (stratRun eζ eQ eA Z forge q H q (stratSlotE N c a (eζ Z.init, 0, 0, eA none))).toQComp.branch
        r M = 0 := by
  have hne : ∀ z u, r ≠ stratSlotE N c a (z, 0, u) := by
    rintro z u rfl
    simp at h
  rw [stratRun_eq_cloop eζ eQ eA Z forge q H hq q le_rfl]
  simp [stratStart_of_eq, qbind_branch_apply, qpure_branch_apply, hne]

omit [NeZero m] [NeZero c] in
/-- The oracle step keeps the slot value. -/
theorem stratOrc_branch_ne {N : ℕ} (H : Fin m → Fin n) (r r' : Fin (N * 2 * (c * a)))
    (h : r' ≠ r) (A : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    (stratOrc (w := w) H r).toQComp.branch r' A = 0 := by
  unfold stratOrc
  split_ifs <;> simp [qbind_unit_branch, qpure_branch_apply, h]

omit [NeZero m] in
/-- The run through operation `k + 1`: the run through operation `k`, the oracle step at its
slot value, and operation `k + 1`. -/
theorem stratRun_succ_branch {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q : ℕ) (H : Fin m → Fin n) (k : ℕ)
    (r₀ r' : Fin (N * 2 * (c * a))) (M : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    (stratRun eζ eQ eA Z forge q H (k + 1) r₀).toQComp.branch r' M =
      ∑ r, (stratG eζ eQ eA Z forge q (k + 1) r).toQComp.branch r'
        ((stratOrc (w := w) H r).toQComp.branch r
          ((stratRun eζ eQ eA Z forge q H k r₀).toQComp.branch r M)) := by
  rw [stratRun, CPComp.toQComp_qbind, qbind_branch_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [CPComp.toQComp_qbind, qbind_branch_apply, tsum_fintype, Finset.sum_eq_single r]
  · intro r₂ _ h
    rw [stratOrc_branch_ne H r r₂ h, map_zero]
  · simp

omit [NeZero c] in
/-- **The query unit.** The first dummy-query operation, the oracle and the second dummy-query
operation act on `A ⊗ |0⟩⟨0| ⊗ |r⟩⟨r|` as the oracle step at `r` on `A`. -/
theorem stratPost_oracle_stratPre_orc {N : ℕ} (junk : Fin (N * 2 * (c * a)))
    (H : Fin m → Fin n) (A : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ)
    (r : Fin (N * 2 * (c * a))) :
    (stratPost (m := m) (n := n) (w := w) N junk).toQComp.branch ()
        ((oracleQ m n (stratW m n w c a N) H).branch ()
          ((stratPre (m := m) (n := n) (w := w) N junk).toQComp.branch ()
            (kr (stratLayout m n w (N * 2 * (c * a)))
              (kr (ancE m n w (m * n)) A (ancProj 0)) (single r r 1)))) =
      kr (stratLayout m n w (N * 2 * (c * a)))
        (kr (ancE m n w (m * n)) ((stratOrc (w := w) H r).toQComp.branch r A) (ancProj 0))
        (single r r 1) := by
  by_cases h : ((stratSlotE N c a).symm r).2.1 = 1
  · rw [stratPost_oracle_stratPre junk H A r h]
    simp [stratOrc, h, qpure_branch_apply]
  · rw [stratPost_oracle_stratPre_of_ne junk H A r h]
    simp [stratOrc, h, qbind_unit_branch, qpure_branch_apply]
    rfl

/-- The initial state of the forger is the initial state of the strategy beside the parked
register at `0` and the initial slot value. -/
theorem stratInit_val {N : ℕ} (eζ : ζ ≃ Fin N) (eA : Option Sig ≃ Fin a)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (ρ : DensityMatrix (m * n * w)) :
    (stratInit eζ eA Z ρ).val = kr (stratLayout m n w (N * 2 * (c * a)))
      (kr (ancE m n w (m * n)) ρ.val (ancProj 0)) (single (stratSlotE N c a (eζ Z.init, 0, 0, eA
          none)) (stratSlotE N c a (eζ Z.init, 0, 0, eA none)) 1) := by
  simp only [stratInit, liftInit]
  congr 1
  ext i j
  simp [stratSlotE, ancProj, Matrix.diagonal_apply, Matrix.single_apply, Pi.single_apply]
  grind

/-- Operation `i` of the forger as a function of `i : ℕ`: `stratPost`, then `stratMid`, then
`stratPre`. -/
def stratSegN {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q : ℕ) (i : ℕ) : CPComp (m * n * stratW m n w c a
        N) Unit :=
  compCh (stratPost N (stratSlotE N c a (eζ Z.init, 0, 0, eA none))) (compCh (stratMid eζ eQ eA Z
      forge q i) (stratPre N (stratSlotE N c a (eζ Z.init, 0, 0, eA none))))

omit [NeZero m] [NeZero n] [NeZero c] in
/-- A function of `i : ℕ` on `Fin (k + 2)` is its restriction to `Fin (k + 1)` with its value
at `k + 1` appended. -/
theorem fin_snoc_nat {β : Type} (k : ℕ) (f : ℕ → β) :
    (fun i : Fin (k + 1 + 1) => f i) = Fin.snoc (α := fun _ => β) (fun i : Fin (k + 1) => f i)
      (f (k + 1)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

omit [NeZero m] [NeZero n] [NeZero c] in
/-- The matrix unit `|y⟩⟨y|` is positive semidefinite. -/
theorem single_self_posSemidef {s : ℕ} (y : Fin s) : (single y y (1 : ℂ)).PosSemidef := by
  have h : single y y (1 : ℂ) = ancProj y := by
    ext i j
    simp [ancProj, Matrix.diagonal_apply, Matrix.single_apply, Pi.single_apply]
    grind
  exact h ▸ ancProj_posSemidef y

/-- The middle stage of an operation on a sum over the slot values of positive semidefinite
states beside the parked register at `0`: the branches of `stratG` summed at each outcome, plus a
positive semidefinite defect. -/
theorem stratMid_sum {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q : ℕ) (i : ℕ)
    (B : Fin (N * 2 * (c * a)) → Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ)
    (hB : ∀ r, (B r).PosSemidef) :
    ∃ E : Matrix (Fin (m * n * stratW m n w c a N)) (Fin (m * n * stratW m n w c a N)) ℂ,
      E.PosSemidef ∧
      (stratMid eζ eQ eA Z forge q i).toQComp.branch ()
          (∑ r, kr (stratLayout m n w (N * 2 * (c * a)))
            (kr (ancE m n w (m * n)) (B r) (ancProj 0)) (single r r 1)) =
        ∑ r', kr (stratLayout m n w (N * 2 * (c * a)))
          (kr (ancE m n w (m * n)) (∑ r, (stratG eζ eQ eA Z forge q i r).toQComp.branch r' (B r))
            (ancProj 0)) (single r' r' 1) + E := by
  refine ⟨?E, ?psd, ?eq⟩
  case eq =>
    rw [map_sum]
    simp only [stratMid_branch]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp only [kr_sum_left]
    rfl
  case psd =>
    exact Matrix.posSemidef_sum _ fun r _ => kr_posSemidef _
      (PosSemidef.mul_mul_conjTranspose_same (kr_posSemidef _ (hB r) (ancProj_posSemidef 0)) _)
      (single_self_posSemidef _)

/-- The state of the forger after the operations `0, …, k`, before the last first dummy-query
operation: the sum over the slot values of the run on the register of the strategy, beside the
parked register at `0`, plus a positive semidefinite defect. -/
theorem stratChain_branch {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q : ℕ) (H : Fin m → Fin n) (ρ : DensityMatrix (m
        * n * w)) :
    ∀ k, ∃ D : Matrix (Fin (m * n * stratW m n w c a N)) (Fin (m * n * stratW m n w c a N)) ℂ,
      D.PosSemidef ∧
      (chainG (oracleQ m n (stratW m n w c a N) H) k fun i : Fin (k + 1) =>
          (stratSegN eζ eQ eA Z forge q i).toQComp).branch () (stratInit eζ eA Z ρ).val =
        (stratPre N (stratSlotE N c a (eζ Z.init, 0, 0, eA none))).toQComp.branch ()
          ((∑ r, kr (stratLayout m n w (N * 2 * (c * a)))
            (kr (ancE m n w (m * n))
              ((stratRun eζ eQ eA Z forge q H k (stratSlotE N c a (eζ Z.init, 0, 0, eA
                  none))).toQComp.branch r ρ.val)
              (ancProj 0)) (single r r 1)) + D)
  | 0 => by
    have hf : ((stratSlotE N c a).symm (stratSlotE N c a (eζ Z.init, 0, 0, eA none))).2.1 ≠ 1 := by
        simp
    refine ⟨?D, ?psd, ?eq⟩
    case eq =>
      rw [chainG, stratSegN, compCh_branch, compCh_branch, stratInit_val,
        stratPost_branch_of_ne _ _ _ hf, stratMid_branch]
      rfl
    case psd =>
      exact kr_posSemidef _ (PosSemidef.mul_mul_conjTranspose_same
        (kr_posSemidef _ ρ.psd (ancProj_posSemidef 0)) _) (single_self_posSemidef _)
  | k + 1 => by
    obtain ⟨D, hD, h⟩ := stratChain_branch eζ eQ eA Z forge q H ρ k
    obtain ⟨E, hE, hM⟩ := stratMid_sum eζ eQ eA Z forge q (k + 1)
      (fun r => (stratOrc (w := w) H r).toQComp.branch r
        ((stratRun eζ eQ eA Z forge q H k (stratSlotE N c a (eζ Z.init, 0, 0, eA
            none))).toQComp.branch r ρ.val))
      (fun r => QComp.branch_psd _ _ _ (QComp.branch_psd _ _ _ ρ.psd))
    refine ⟨E + (stratMid eζ eQ eA Z forge q (k + 1)).toQComp.branch () ((stratPost N (stratSlotE N
        c a (eζ Z.init, 0, 0, eA none))).toQComp.branch () ((oracleQ m n (stratW m n w c a N)
        H).branch () ((stratPre N (stratSlotE N c a (eζ Z.init, 0, 0, eA none))).toQComp.branch ()
        D))), ?_, ?_⟩
    · exact hE.add (QComp.branch_psd _ _ _ (QComp.branch_psd _ _ _
        (QComp.branch_psd _ _ _ (QComp.branch_psd _ _ _ hD))))
    · have hX : (stratMid eζ eQ eA Z forge q (k + 1)).toQComp.branch () ((stratPost N (stratSlotE N
        c a (eζ Z.init, 0, 0, eA none))).toQComp.branch () ((oracleQ m n (stratW m n w c a N)
        H).branch () ((stratPre N (stratSlotE N c a (eζ Z.init, 0, 0, eA none))).toQComp.branch ()
          ((∑ r, kr (stratLayout m n w (N * 2 * (c * a)))
            (kr (ancE m n w (m * n))
              ((stratRun eζ eQ eA Z forge q H k (stratSlotE N c a (eζ Z.init, 0, 0, eA
                  none))).toQComp.branch r ρ.val)
              (ancProj 0)) (single r r 1)) + D)))) =
          (∑ r, kr (stratLayout m n w (N * 2 * (c * a)))
            (kr (ancE m n w (m * n))
              ((stratRun eζ eQ eA Z forge q H (k + 1) (stratSlotE N c a (eζ Z.init, 0, 0, eA
                  none))).toQComp.branch r ρ.val)
              (ancProj 0)) (single r r 1)) + (E + (stratMid eζ eQ eA Z forge q (k +
                  1)).toQComp.branch () ((stratPost N (stratSlotE N c a (eζ Z.init, 0, 0, eA
                  none))).toQComp.branch () ((oracleQ m n (stratW m n w c a N) H).branch ()
                  ((stratPre N (stratSlotE N c a (eζ Z.init, 0, 0, eA none))).toQComp.branch ()
                  D)))) := by
        rw [map_add, map_add, map_add, map_sum, map_sum, map_sum]
        simp only [stratPost_oracle_stratPre_orc]
        rw [map_add, hM, add_assoc]
        simp only [stratRun_succ_branch]
      rw [fin_snoc_nat k fun i => (stratSegN eζ eQ eA Z forge q i).toQComp, chainG_snoc,
        qbind_unit_branch, qbind_unit_branch, h, stratSegN, compCh_branch, compCh_branch, hX]

/-- The first dummy-query operation leaves the state after the last operation: every slot value
with a nonzero branch has the flag clear. -/
theorem stratPre_sum_last {N : ℕ} (eζ : ζ ≃ Fin N) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option Sig ≃ Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (q : ℕ) (H : Fin m → Fin n) (hq : Z.rounds ≤ q)
        (junk : Fin (N * 2 * (c * a)))
    (M : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    (stratPre N junk).toQComp.branch ()
        (∑ r, kr (stratLayout m n w (N * 2 * (c * a)))
          (kr (ancE m n w (m * n))
            ((stratRun eζ eQ eA Z forge q H q (stratSlotE N c a (eζ Z.init, 0, 0, eA
                none))).toQComp.branch r M)
            (ancProj 0)) (single r r 1)) =
      ∑ r, kr (stratLayout m n w (N * 2 * (c * a)))
          (kr (ancE m n w (m * n))
            ((stratRun eζ eQ eA Z forge q H q (stratSlotE N c a (eζ Z.init, 0, 0, eA
                none))).toQComp.branch r M)
            (ancProj 0)) (single r r 1) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : ((stratSlotE N c a).symm r).2.1 = 1
  · rw [stratRun_last_branch_flag eζ eQ eA Z forge q H hq r h, kr_zero_left, kr_zero_left,
      map_zero]
  · exact stratPre_branch_of_ne _ _ r h

omit [NeZero m] [NeZero n] [NeZero c] in
/-- The slot of a basis state placed by `stratLayout` is the slot value. -/
theorem stratSlot_stratLayout {N : ℕ} (b : Fin (m * n * (w * (m * n))))
    (r : Fin (N * 2 * (c * a))) :
    stratSlot (w := w) (stratLayout m n w (N * 2 * (c * a)) (finProdFinEquiv (b, r))) =
      (stratSlotE N c a).symm r := by
  simp [stratSlot, stratLayout, stratSlotE]

omit [NeZero m] [NeZero n] [NeZero c] in
/-- The diagonal test of the slot on `X ⊗ |r⟩⟨r|` placed by `stratLayout` accepts with the
trace of `X` when the test holds at `r`. -/
theorem sum_diag_stratLayout {N : ℕ} (G : Fin N × Fin 2 × Fin c × Fin a → Bool)
    (X : Matrix (Fin (m * n * (w * (m * n)))) (Fin (m * n * (w * (m * n)))) ℂ)
    (r : Fin (N * 2 * (c * a))) :
    ∑ b, (if G (stratSlot (w := w) b) then
        kr (stratLayout m n w (N * 2 * (c * a))) X (single r r 1) b b else 0) =
      if G ((stratSlotE N c a).symm r) then X.trace else 0 := by
  rw [← Equiv.sum_comp (finProdFinEquiv.trans (stratLayout m n w (N * 2 * (c * a)))),
    Fintype.sum_prod_type]
  have h : ∀ (x : Fin (m * n * (w * (m * n)))) (x₁ : Fin (N * 2 * (c * a))),
      (if G ((stratSlotE N c a).symm x₁) = true then if r = x₁ then X x x else 0 else 0) =
        if r = x₁ then (if G ((stratSlotE N c a).symm r) = true then X x x else 0) else 0 := by
    grind
  simp [stratSlot_stratLayout, kr, TensorProduct.kronecker_apply, TensorProduct.finProdEquiv,
    Matrix.single_apply, Matrix.trace, h]

omit [NeZero c] in
/-- A run on the register of the strategy with the slot value as outcome, followed by a test of
the slot value, accepts with at most the probability with which the diagonal test of the slot
accepts the run beside the parked register at `0`, plus a positive semidefinite defect. -/
theorem prTrue_slotTest_le {N : ℕ} (F : CPComp (m * n * w) (Fin (N * 2 * (c * a))))
    (G : Fin N × Fin 2 × Fin c × Fin a → Bool) (ρ : DensityMatrix (m * n * w))
    (D : Matrix (Fin (m * n * stratW m n w c a N)) (Fin (m * n * stratW m n w c a N)) ℂ)
    (hD : D.PosSemidef) :
    CPComp.prTrue (CPComp.qbind F fun r => CPComp.qpure (G ((stratSlotE N c a).symm r))) ρ ≤
      ENNReal.ofReal (∑ b, if G (stratSlot (w := w) b) then
        (((∑ r, kr (stratLayout m n w (N * 2 * (c * a)))
          (kr (ancE m n w (m * n)) (F.toQComp.branch r ρ.val) (ancProj 0)) (single r r 1)) + D)
            b b).re else 0) := by
  have hA : ∀ r, 0 ≤ (F.toQComp.branch r ρ.val).trace.re := fun r =>
    trace_re_nonneg_of_psd (QComp.branch_psd _ _ _ ρ.psd)
  have hite : ∀ (p : Prop) [Decidable p] (f : Fin (N * 2 * (c * a)) → ℂ),
      (if p then ∑ r, f r else 0) = ∑ r, if p then f r else 0 := by
    intro p _ f
    split_ifs <;> simp
  have hS : (∑ b, if G (stratSlot (w := w) b) then
      (∑ r, kr (stratLayout m n w (N * 2 * (c * a)))
        (kr (ancE m n w (m * n)) (F.toQComp.branch r ρ.val) (ancProj 0)) (single r r 1)) b b
      else 0) = ∑ r, if G ((stratSlotE N c a).symm r) then (F.toQComp.branch r ρ.val).trace
      else 0 := by
    simp only [Matrix.sum_apply, hite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sum_diag_stratLayout, trace_kr, trace_ancProj, mul_one]
  rw [← CPComp.bind_eq_qbind, CPComp.prTrue_bind, tsum_fintype]
  calc ∑ r, ENNReal.ofReal (((CPComp.qpure (G ((stratSlotE N c a).symm r)) :
          CPComp (m * n * w) Bool).toQComp.branch true (F.toQComp.branch r ρ.val)).trace.re)
      = ENNReal.ofReal (∑ r, if G ((stratSlotE N c a).symm r) then
          (F.toQComp.branch r ρ.val).trace.re else 0) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => by split_ifs; exacts [hA r, le_rfl])]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hG : G ((stratSlotE N c a).symm r) <;> simp [hG, qpure_branch_apply]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hre := congrArg Complex.re hS
        simp only [Complex.re_sum, apply_ite Complex.re, Complex.zero_re] at hre
        rw [← hre]
        refine Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · simp only [Matrix.add_apply, Complex.add_re, le_add_iff_nonneg_right]
          exact re_diag_nonneg hD b
        · exact le_rfl

/-- **The simulation.** A strategy with at most `q` activations accepts for the test of the
verifier with at most the probability of its general forger for the diagonal final test. -/
theorem viewAcc_verify_le_stratGen [Inhabited Sig] {N : ℕ} (S : QROMSigV Msg PK SK Sig X Y)
    (eX : X ≃ Fin m) (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (eζ : ζ ≃ Fin N) (Z : PK → QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (ρ : PK → DensityMatrix (m * n * w)) (forge : PK → ζ → CPComp (m * n * w) (Msg × Sig))
    (q : ℕ) (hq : ∀ pk, (Z pk).rounds ≤ q) (pk : PK) (H : Fin m → Fin n) :
    viewAcc (fixedSys (w := w) H fun _ => eA none) (QStratAcc.mk (Z pk) (ρ pk) fun z =>
        CPComp.qbind (forge pk z) fun x =>
          CPComp.qpure (S.verify (hashOf eX eY H) pk x.1 x.2)) ≤
      prOutMRGen (((stratGen eζ eQ eA Z ρ forge q).run pk).withFinalB fun b =>
        S.verify (hashOf eX eY H) pk ((stratGen eζ eQ eA Z ρ forge q).forge b).1
          ((stratGen eζ eQ eA Z ρ forge q).forge b).2) H fun _ => eA none := by
  obtain ⟨D, hD, hC⟩ := stratChain_branch eζ eQ eA (Z pk) (forge pk) q H (ρ pk) q
  rw [prOutMRGen_withFinalB_zero]
  have hC' : (chainG (oracleQ m n (stratW m n w c a N) H) q fun i =>
      (((stratGen eζ eQ eA Z ρ forge q).run pk).seg 0 i).toQComp).branch ()
      ((stratGen eζ eQ eA Z ρ forge q).run pk).init.val = _ := hC
  rw [hC', map_add, stratPre_sum_last eζ eQ eA (Z pk) (forge pk) q H (hq pk)]
  refine Eq.trans_le ?_ (prTrue_slotTest_le _ (fun t => S.verify (hashOf eX eY H) pk
    (eQ.symm t.2.2.1).1 ((eA.symm t.2.2.2).getD default)) (ρ pk) _
    (QComp.branch_psd _ _ _ hD))
  unfold viewAcc
  rw [qview_eq_cloop _ _ (fun _ _ => rfl),
    stratRun_eq_cloop eζ eQ eA (Z pk) (forge pk) q H (hq pk) q le_rfl, min_eq_right (hq pk)]
  simp only [CPComp.qbind_assoc, CPComp.qpure_qbind, stratStart_of_eq]
  simp [stratSlotE]

variable [DecidableEq Msg] [Fintype Msg]

/-- **A strategy without signing calls is a general forger.** A strategy with a finite control
state and at most `q` activations wins the game without signing calls with at most the advantage
of `stratGen`. -/
theorem qEUFCMAStrat_zero_le_gen [Inhabited Sig] {N : ℕ} (S : QROMSigV Msg PK SK Sig X Y)
    (eX : X ≃ Fin m) (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (eζ : ζ ≃ Fin N) (Z : PK → QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (ρ : PK → DensityMatrix (m * n * w)) (forge : PK → ζ → CPComp (m * n * w) (Msg × Sig))
    (q : ℕ) (hq : ∀ pk, (Z pk).rounds ≤ q) :
    qEUFCMAStrat S eX eY eQ eA Z ρ forge 0 ≤
      qEUFCMAAdvantageGen S eX eY eQ eA (stratGen eζ eQ eA Z ρ forge q) := by
  rw [← qEUFCMAStrat_zero_eq_gen]
  unfold qEUFCMAStrat
  gcongr with ks H hH
  have h1 := viewAcc_forgeAcc_le S eX eY eQ (Z ks.1) (ρ ks.1) (forge ks.1) ks.1 H
    fun _ => eA none
  have h2 := viewAcc_verify_le_stratGen S eX eY eQ eA eζ Z ρ forge q hq ks.1 H
  rw [prForgeStrat_zero_eq_prOutMRGen, prForgeStrat_zero]
  exact h1.trans h2

end StratGen

end CatCrypt.Quantum.QROM

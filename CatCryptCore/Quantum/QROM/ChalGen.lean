/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.StratGenRounds
public import CatCryptCore.Quantum.QROM.ChalAccTest

/-!
# A tested challenge as a multi-round adversary

A tested challenge runs an environment with memory against the fixed challenger of a function
`H` and a reply map `f` and tests its output. Its acceptance is the trace of the input times the
acceptance probability of a general multi-round adversary of the circuit game, `stratGenR` at
the challenge adversary `chalAcc`.

## Main definitions

* `chalGen` — the general multi-round adversary of a tested challenge

## Main results

* `accept_fixedSys_eq_chalGen` — a tested challenge against the fixed challenger as `chalGen`
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.QROM

open CatCrypt.Core CatCrypt.Quantum CatCrypt.Quantum.ReactiveUC
open _root_.Quantum (SubInstrument)
open scoped NNReal ENNReal ComplexOrder

section Generic

variable {m n w c a : ℕ} {ζ Kz : Type} [Fintype Kz] [DecidableEq Kz] [NeZero c] [NeZero a]
  [NeZero (m * n * w)]

/-- The general multi-round adversary of a tested challenge: `stratGenR` at `chalAcc`. -/
def chalGen {N : ℕ} (eζ : ζ ≃ Fin N)
    (Z : QStratQ Kz ζ (QROMEvent c) (QROMOut a) (m * n * w)) (r : ℕ) [NeZero r]
    (ρ : Matrix (Fin (m * n * w) × Fin r) (Fin (m * n * w) × Fin r) ℂ)
    (ψ : ζ → QTest (Fin (m * n * w) × Fin r)) (T : ℕ) :
    QAdvMRGen m n (2 * stratW m n (w * (Fintype.card Kz * r)) c a N) 1 T c a :=
  stratGenR eζ (chalAcc Z r ρ ψ) T

/-- **A tested challenge as a multi-round adversary.** The acceptance of a tested challenge
against the fixed challenger is the trace of the input times the acceptance probability of
`chalGen`. -/
theorem accept_fixedSys_eq_chalGen [NeZero n] {N : ℕ} (eζ : ζ ≃ Fin N)
    (Z : QStratQ Kz ζ (QROMEvent c) (QROMOut a) (m * n * w)) (r : ℕ) [NeZero r]
    (ρ : Matrix (Fin (m * n * w) × Fin r) (Fin (m * n * w) × Fin r) ℂ)
    (ψ : ζ → QTest (Fin (m * n * w) × Fin r)) (hρ : ρ.PosSemidef)
    (T : ℕ) (hT : Z.rounds ≤ T) (H : Fin m → Fin n) (f : Fin c → Fin a) :
    accept ((qviewQ (fixedSys (w := w) H f) Z).frame (Fin r)) ψ ρ =
      ENNReal.ofReal ρ.trace.re * prOutMRGen (chalGen eζ Z r ρ ψ T) H f := by
  rw [accept_fixedSys_eq_chalAcc Z r ρ ψ hρ H f, chalGen,
    prOutMRGen_stratGenR eζ _ T ((chalAcc_rounds Z r ρ ψ).trans_le hT) H f]

end Generic

end CatCrypt.Quantum.QROM

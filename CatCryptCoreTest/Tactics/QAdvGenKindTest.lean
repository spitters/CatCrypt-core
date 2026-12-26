/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.QAdvGenTreeKind
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Tactics.StdCosts

/-!
# Test of the tree kind of general multi-round QROM adversaries

Toy reductions over a structure binder with a field of the shape of `KEMQAdvGen.run`: each
applies one combinator of `qAdvMRGenKind` to the field. `derive_reduction` certifies each of
them: the costed reduction, its erasure theorem and its time theorem.

## Main definitions

* `GenS` — a structure with a field of general multi-round adversaries
* `castRed`, `reRoundRed`, `mapRed`, `queryRed`, `prefixRed` — the toy reductions

## Main results

* the certificates of the toy reductions, derived by `derive_reduction`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Tactics.QAdvGenKindTest

open CatCrypt.Quantum.QROM

/-- A structure with a field of general multi-round adversaries, the shape of `KEMQAdvGen`. -/
structure GenS (m n w q k c a : ℕ) (PK C K : Type) where
  /-- The adversary at a public key, a ciphertext and a key. -/
  run : PK → C → K → QAdvMRGen m n w q k c a

/-- Transport of the field to an equal work dimension and query count. -/
noncomputable def castRed {m n w q k c a : ℕ} (B : GenS m n w q k c a ℕ ℕ ℕ)
    (h : w + 0 = w) : ℕ → QAdvMRGen m n (w + 0) q k c a :=
  fun pk => castGen h.symm rfl (B.run pk (pk + 1) 0)

derive_reduction castRed

/-- The field without rounds read at another round alphabet. -/
noncomputable def reRoundRed {m n w q c a : ℕ} (B : GenS m n w q 0 c a ℕ ℕ ℕ) :
    ℕ → QAdvMRGen m n w q 0 1 1 :=
  fun pk => reRound (B.run pk pk pk)

derive_reduction reRoundRed

/-- The field with relabelled rounds. -/
noncomputable def mapRed {m n w q k c a c' a' : ℕ} [NeZero a'] (B : GenS m n w q k c a ℕ ℕ ℕ)
    (g : Fin c → Fin c') (h : Fin c → Fin a' → Fin a) : ℕ → QAdvMRGen m n (w * a') q k c' a' :=
  fun pk => mapRounds g h (B.run pk 0 0)

derive_reduction mapRed

/-- One classical query in front of the field at the answer. -/
noncomputable def queryRed {m n w q c a : ℕ} [NeZero n] (B : GenS m n w q 0 c a ℕ (Fin n) ℕ)
    (x : Fin m) : ℕ → QAdvMRGen m n (w * n) (q + 1) 0 c a :=
  fun pk => queryOne x fun y => B.run pk y 0

derive_reduction queryRed

/-- A classical prefix of `L` queries in front of the field at the first answer. -/
noncomputable def prefixRed {m n w q c a : ℕ} [NeZero n] (B : GenS m n w q 0 c a ℕ ℕ ℕ)
    (L : ℕ) (x : Fin L → Fin m) : ℕ → QAdvMRGen m n (prefixW w n L) (q + L) 0 c a :=
  fun pk => classicalPrefix L x fun t => B.run pk (pk + L) 0

derive_reduction prefixRed

end CatCrypt.Tactics.QAdvGenKindTest

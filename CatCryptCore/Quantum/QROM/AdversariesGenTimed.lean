/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.QAdvGenTreeKind
public import CatCryptCore.Quantum.QROM.KEMAdvGeneral

/-!
# Costed mirror of the general QROM KEM adversary

The costed mirror, by `derive_timed_structure`, of the general quantum KEM adversary
`KEMQAdvGen`, whose field `run` is a general multi-round adversary `QAdvMRGen` read through
the tree kind of `CatCryptCore.Quantum.QROM.QAdvGenTreeKind`. The mirror is shared by the costed
forms of the reductions in the companion modules `*Timed` of the files that build
`KEMQAdvGen` values.

Search words: costed mirror, general KEM adversary, QROM adversary, time bound.

## Main definitions

* `KEMQAdvGen.Timed` — with its erasure relation `Erases` and its time bound `TimeBound`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.QROM

derive_timed_structure KEMQAdvGen

end CatCrypt.Quantum.QROM

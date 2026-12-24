/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import Aesop.Frontend
import Aesop.Frontend.Basic
import Mathlib.Init
import Mathlib.Tactic.SetLike
import Mathlib.Tactic.Finiteness.Attr

/-!
# `CatCryptCore.Nominal.FinPerm` (shim)

The nominal-sets theory lives upstream in the `nominal-lean` package (namespace
`CatCrypt.Nominal`); this module re-exports `Nominal.FinPerm` and preserves the
`CatCryptCore.Nominal.FinPerm` import path for downstream code.
-/

@[expose] public section

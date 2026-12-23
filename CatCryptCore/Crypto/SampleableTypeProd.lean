/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CryptoWord

/-!
# Products of sampleable types

The product of two sampleable types is sampleable, so a game may sample a tuple of keys in one
step.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

/-- The product of two sampleable types is sampleable. -/
instance instSampleableTypeProd {α β : Type} [SampleableType α] [SampleableType β] :
    SampleableType (α × β) where

end CatCrypt.Crypto

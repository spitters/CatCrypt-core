/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCOracleGame

/-!
# Symmetric encryption schemes and the multi-query CPA game

A symmetric encryption scheme `SymScheme K M C Rc` has a key distribution, encryption
with explicit coins and decryption. `SymScheme.Correct` states that decryption inverts
encryption under every key and coins. The oracle game `cpaGame E m₀ b` answers a query
`m` by an encryption of `m` (`b = true`) or of the dummy message `m₀` (`b = false`)
under one key drawn from `E.keygen`, and `cpaAdvantage E m₀ B` is the advantage of an
oracle adversary `B` between the two.

## Main definitions

* `SymScheme`, `SymScheme.encDist`, `SymScheme.Correct` — symmetric encryption
* `cpaGame`, `cpaAdvantage` — the multi-query real-or-zero CPA game
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Experimental.Viaduct.IPDL.CPA

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCTransparent (KeyedGame)
open scoped ENNReal

/-- A symmetric encryption scheme with keys `K`, messages `M`, ciphertexts `C` and coins `Rc`. -/
structure SymScheme (K M C Rc : Type) where
  /-- Key generation. -/
  keygen : PMF K
  /-- Encryption with explicit coins. -/
  enc : K → M → Rc → C
  /-- Decryption; `none` rejects. -/
  dec : K → C → Option M

variable {K M C Rc : Type} [Fintype Rc] [Nonempty Rc]

/-- The ciphertext distribution of `m` under `k`, with uniform coins. -/
noncomputable def SymScheme.encDist (E : SymScheme K M C Rc) (k : K) (m : M) : PMF C :=
  (PMF.uniformFintype Rc).map (E.enc k m)

/-- Correctness: decryption inverts encryption under every key and coins (IPDL's
`dec_correct`). -/
def SymScheme.Correct (E : SymScheme K M C Rc) : Prop :=
  ∀ k m r, E.dec k (E.enc k m r) = some m

/-- **The multi-query real-or-zero CPA game** (IPDL's `CPA0`, `CPA1`): the key is drawn from
`E.keygen` and each query `m` is answered by an encryption of `m` (`b = true`) or of `m₀`
(`b = false`) with fresh coins. -/
noncomputable def cpaGame (E : SymScheme K M C Rc) (m₀ : M) (b : Bool) : KeyedGame M C where
  Key := K
  State := Unit
  keyDist := E.keygen
  oracle k _ m := (E.encDist k (if b then m else m₀)).map fun c => (c, ())
  init := ()

/-- The CPA advantage of the oracle adversary `B`. -/
noncomputable def cpaAdvantage (E : SymScheme K M C Rc) (m₀ : M) (B : OracleAdv M C Bool) :
    ℝ≥0∞ :=
  KeyedGame.advantage (cpaGame E m₀ true) (cpaGame E m₀ false) B

end CatCrypt.Experimental.Viaduct.IPDL.CPA

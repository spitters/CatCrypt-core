/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SigGame
public import CatCryptCore.Crypto.FiatShamirROM.TotalOracle

/-!
# The signature scheme of a Fiat–Shamir protocol

A `QROMSigV` (`SigGame`) is a signature scheme whose signer and verifier use a hash
`H : X → Y`, with no bound on the number of points at which the verifier reads `H`; its
quantum EUF-CMA game is `qEUFCMAAdvantageV`.

The scheme of a `FiatShamirROM.Protocol` (`protoSig`) signs with `Protocol.signFn` and
verifies with `Protocol.verifyFn`, which reads the hash at the `V` points of the verifier,
each computed from the values read before.

## Main definitions

* `protoSig` — the signature scheme of a Fiat–Shamir protocol

## Main results

* `protoSig_verify` — the final test of `protoSig` is the verifier on the values of the hash
  at its `V` points
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal
open Matrix CatCrypt.Quantum CatCrypt.Crypto.FiatShamirROM

noncomputable section

namespace CatCrypt.Quantum.QROM

/-- The signature scheme of a public-coin protocol with a hash function in place of the
random oracle: key generation keeps the statement as public key and the pair as secret key,
the signer is `Protocol.signFn`, and the verifier `Protocol.verifyFn` reads the hash at the
`V` points of the protocol's verifier. -/
def protoSig (G : Protocol) : QROMSigV G.Msg G.Stmt (G.Stmt × G.Wit) G.Sig G.Key G.Ch where
  Coins := G.Rand
  keygen := G.gen.map fun xw => (xw.1, xw)
  sign := fun H xw μ r => G.signFn H xw.1 xw.2 μ r
  verify := G.verifyFn

/-- The signer of `protoSig` is `Protocol.signFn`. -/
@[simp, grind =]
theorem protoSig_sign (G : Protocol) (H : G.Key → G.Ch) (xw : G.Stmt × G.Wit) (μ : G.Msg)
    (r : G.Rand) : (protoSig G).sign H xw μ r = G.signFn H xw.1 xw.2 μ r := by
  rfl

/-- The final test of `protoSig`: the verifier of the protocol on the values of the hash at its
`V` points, each point computed from the values read before. -/
@[simp, grind =]
theorem protoSig_verify (G : Protocol) (H : G.Key → G.Ch) (x : G.Stmt) (μ : G.Msg)
    (σ : G.Sig) :
    (protoSig G).verify H x μ σ = G.verify x μ σ (G.readVals H (G.vkey x μ σ) G.V []) := by
  rfl

end CatCrypt.Quantum.QROM

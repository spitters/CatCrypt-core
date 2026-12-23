/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Link
public import CatCryptCore.Crypto.KeySchedule.HeadlineWitness

/-!
# Witness of the advantage of a keyed game seen through a protocol

The headline `KeyedGame.advantage_over` at the key schedule of the TLS 1.3 parameters `wPar`, the
protocol `OProt.oracle` that forwards each query, and the adversary `wAdv`, which outputs `true`
and asks no query.

## Main results

* `KeyedGame.advantage_over_witness` — the advantage of `wAdv` between the real key schedule and
  the ideal one, each seen through `OProt.oracle`, is the advantage of the reduction
  `OProt.oracle.simRed wAdv` between them.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Crypto.KeySchedule

/-- **`KeyedGame.advantage_over` at the key schedule of `wPar`, `OProt.oracle` and `wAdv`.** -/
theorem KeyedGame.advantage_over_witness :
    KeyedGame.advantage
        ((gks (tlsInst wPar) (cfgReal (tlsInst wPar))).over OProt.oracle)
        ((gksIdeal (tlsInst wPar)).over OProt.oracle) wAdv =
      KeyedGame.advantage (gks (tlsInst wPar) (cfgReal (tlsInst wPar)))
        (gksIdeal (tlsInst wPar)) (OProt.oracle.simRed wAdv) :=
  KeyedGame.advantage_over _ _ OProt.oracle wAdv

end CatCrypt.Crypto.UCTransparent

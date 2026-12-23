/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Tactic.Attr
public import CatCryptCore.Squirrel.CCA
public import CatCryptCore.Squirrel.DDH
public import CatCryptCore.Squirrel.PRF
public import CatCryptCore.Squirrel.CryptoRule.Games.XOR
public import CatCryptCore.Squirrel.CryptoRule.Games.EncKP
public import CatCryptCore.Squirrel.CryptoRule.Games.KEMCPA

/-!
# The registered game equivalences of the `crypto` rule

The registrations with `@[sq_equiv]` of the game equivalences of SquirrelLogic: for each
equivalence, the deduction lemmas of its simulators defined by recursion on the terms of an
arbitrary protocol, and its advantage lemma. `sq_crypto` reads them where this module is
imported.

| Equivalence | Deduction lemmas | Advantage lemma |
|---|---|---|
| `cca1Equiv` | `SqProto.ccaSim_deduces` | (through `advantage_cca1Game`) |
| `ddhEquiv` | `SqProto.ddhSim_deduces_left`, `SqProto.ddhSim_deduces_right` | `ddhEquiv_adv` |
| `prfEquiv` | `SqProto.prfSimR_deduces` | `prfEquiv_adv` |
| `xorEquiv` | | `xorEquiv_adv` |
| `enckpEquiv` | | `enckpEquiv_adv` |
| `kemCpaEquiv` | | `kemCpaEquiv_adv_le` |
-/

public section

namespace CatCrypt.Crypto.SquirrelLogic

attribute [sq_equiv] SqProto.ccaSim_deduces
attribute [sq_equiv] SqProto.ddhSim_deduces_left SqProto.ddhSim_deduces_right ddhEquiv_adv
attribute [sq_equiv] SqProto.prfSimR_deduces prfEquiv_adv
attribute [sq_equiv] xorEquiv_adv enckpEquiv_adv kemCpaEquiv_adv_le

end CatCrypt.Crypto.SquirrelLogic

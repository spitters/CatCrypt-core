/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_1_9
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_10_16
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_17_22
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_23_29
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_30_37
public import CatCryptCore.GameLang.TypeSound

/-!
# Typed export arguments of the games of the HPKE Base import

For each game of `hpke.base.indcca2.ocv`, the encoded arguments of every call of an oracle have the
types that the declarations of the oracle assign to their argument variables
(`ExportEnc.ArgsTyped`). The proof lists the four declarations of a game (`Ostart`, `Osetup`,
`Oadec`, `Ochall`) and compares the encoded arguments of each oracle with its declared types.
-/

public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase

open CatCrypt.GameLang

/-- Proves `ExportEnc.ArgsTyped` of `hpkeCvEnc` at the game `g` of the HPKE Base import. -/
local syntax "hpke_args_typed " ident : tactic

local macro_rules
  | `(tactic| hpke_args_typed $g) =>
    `(tactic| (
      intro o xs b hd a p hp
      simp only [Pkg.decls, $g:ident, OSet.decls, List.flatMap_cons, List.cons_append,
        List.nil_append, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hd
      rcases hd with h | h | h | h <;> cases h <;> simp [hpkeCvEnc] at hp <;> grind))

/-- The encoded arguments of the calls of game 1 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G1 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₁ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₁

/-- The encoded arguments of the calls of game 2 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G2 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₂ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₂

/-- The encoded arguments of the calls of game 3 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G3 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₃ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₃

/-- The encoded arguments of the calls of game 4 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G4 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₄ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₄

/-- The encoded arguments of the calls of game 5 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G5 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₅ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₅

/-- The encoded arguments of the calls of game 6 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G6 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₆ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₆

/-- The encoded arguments of the calls of game 7 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G7 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₇ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₇

/-- The encoded arguments of the calls of game 8 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G8 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₈ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₈

/-- The encoded arguments of the calls of game 9 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G9 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₉ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₉

/-- The encoded arguments of the calls of game 10 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G10 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₁₀ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₁₀

/-- The encoded arguments of the calls of game 11 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G11 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₁₁ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₁₁

/-- The encoded arguments of the calls of game 12 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G12 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₁₂ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₁₂

/-- The encoded arguments of the calls of game 13 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G13 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₁₃ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₁₃

/-- The encoded arguments of the calls of game 14 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G14 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₁₄ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₁₄

/-- The encoded arguments of the calls of game 15 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G15 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₁₅ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₁₅

/-- The encoded arguments of the calls of game 16 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G16 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₁₆ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₁₆

/-- The encoded arguments of the calls of game 17 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G17 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₁₇ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₁₇

/-- The encoded arguments of the calls of game 18 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G18 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₁₈ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₁₈

/-- The encoded arguments of the calls of game 19 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G19 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₁₉ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₁₉

/-- The encoded arguments of the calls of game 20 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G20 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₂₀ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₂₀

/-- The encoded arguments of the calls of game 21 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G21 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₂₁ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₂₁

/-- The encoded arguments of the calls of game 22 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G22 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₂₂ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₂₂

/-- The encoded arguments of the calls of game 23 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G23 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₂₃ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₂₃

/-- The encoded arguments of the calls of game 24 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G24 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₂₄ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₂₄

/-- The encoded arguments of the calls of game 25 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G25 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₂₅ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₂₅

/-- The encoded arguments of the calls of game 26 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G26 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₂₆ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₂₆

/-- The encoded arguments of the calls of game 27 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G27 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₂₇ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₂₇

/-- The encoded arguments of the calls of game 28 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G28 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₂₈ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₂₈

/-- The encoded arguments of the calls of game 29 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G29 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₂₉ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₂₉

/-- The encoded arguments of the calls of game 30 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G30 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₃₀ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₃₀

/-- The encoded arguments of the calls of game 31 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G31 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₃₁ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₃₁

/-- The encoded arguments of the calls of game 32 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G32 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₃₂ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₃₂

/-- The encoded arguments of the calls of game 33 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G33 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₃₃ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₃₃

/-- The encoded arguments of the calls of game 34 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G34 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₃₄ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₃₄

/-- The encoded arguments of the calls of game 35 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G35 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₃₅ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₃₅

/-- The encoded arguments of the calls of game 36 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G36 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₃₆ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₃₆

/-- The encoded arguments of the calls of game 37 have the declared argument types. -/
theorem hpkeCvEnc_argsTyped_G37 (P : HpkeCvPrims) (N Qd Qc : ℕ) :
    (hpkeCvEnc P N Qd Qc).ArgsTyped (hpkeCvG₃₇ P N Qd Qc) := by
  hpke_args_typed hpkeCvG₃₇

end CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase

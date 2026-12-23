/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHOwLink
public import CatCryptCore.GameLang.FDHEagerOw14

/-!
# FDH: the right plug of `ow(f)` as a body map of the eager form of game 14

The right side of `ow(f)` plugged into its context (`fdhCvG₁₃R`, `GameLang/FDHOwStep.lean`) draws
the key pairs and the table of preimages in its first activation, marks the preimages that the
signing oracle opens in the cell `0` and compares a forgery only at an opened preimage. The eager
form of game 14 (`fdhCvG₁₄E`, `GameLang/FDHEagerOw14.lean`) draws the table in its first
activation and a seed in its initial oracle, records the openings by the array `24` and compares a
forgery only where a `find` over `24[27]` finds the opening. The right plug is the eager form of
game 14 with its bodies mapped (`fdhOwLinkRT`), the draws of `ow` in its first activation and the
cell of the opened set (`fdhCvG₁₃R_eq`), the form `Pkg.indist_mapBody_withInitCells`
(`GameLang/InitMap.lean`) relates.

## Main results

* `fdhOwOgen14E`, `fdhOwOH14E`, `fdhOwOS14E`, `fdhOwOT14E` — the bodies of the eager form of
  game 14.
* `fdhOwOSR`, `fdhOwOTR` — the bodies of the signing and test oracles of the right plug (its
  initial and hash oracles are those of the left plug, `fdhOwOgenD`, `fdhOwOHD`).
* `fdhOwLinkRT` — the body map between them.
* `fdhCvG₁₄E_eq`, `fdhCvG₁₃R_eq` — the two games as packages over these bodies.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.CryptoVerifLogic.Deep CatCrypt.GameLang.Lib CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

section Bodies

variable (qH : ℕ)

/-- The public key `pkgen'(1)` of the seed `1`. -/
abbrev fdhOwPk14E : Exp (fdhOwSig P 0 qH) := .app (fdhOwB .pkgen') [.var 1 []]

/-- The initial oracle of the eager form of game 14. -/
def fdhOwOgen14E : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)) :=
  .sample 1 (.inl .seed) (.ret [fdhOwPk14E P qH] 1)

/-- The hash oracle of the eager form of game 14. -/
def fdhOwOH14E : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)) :=
  .find
    (.cons [(13, 0)] [(22, [.var 13 [.idx 0]]), (2, [.var 13 [.idx 0]])]
      (.app (fdhOwB .eq_bitstring) [.var 2 [.idx 0], .var 2 [.var 13 [.idx 0]]])
      (.ret [.app (fdhOwB .f') [fdhOwPk14E P qH, .var 22 [.var 13 [.idx 0]]]] 2)
      (.cons [(10, 1)] [(21, [.var 10 [.idx 0]]), (3, [.var 10 [.idx 0]])]
        (.app (fdhOwB .eq_bitstring) [.var 2 [.idx 0], .var 3 [.var 10 [.idx 0]]])
        (.ret [.app (fdhOwB .f') [fdhOwPk14E P qH, .var 21 [.var 10 [.idx 0]]]] 2)
        .nil))
    (.assign 22 (fdhOwAt P 0 qH) (.ret [.app (fdhOwB .f') [fdhOwPk14E P qH, .var 22 [.idx 0]]] 2))

/-- The signing oracle of the eager form of game 14: it records an opening in `24`. -/
def fdhOwOS14E : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)) :=
  .find
    (.cons [(16, 0)] [(22, [.var 16 [.idx 1]]), (2, [.var 16 [.idx 1]])]
      (.app (fdhOwB .eq_bitstring) [.var 3 [.idx 1], .var 2 [.var 16 [.idx 1]]])
      (.assign 24 (.app (fdhOwB .cst_bool) []) (.ret [.var 22 [.var 16 [.idx 1]]] 3))
      (.cons [(15, 1)] [(21, [.var 15 [.idx 1]]), (3, [.var 15 [.idx 1]])]
        (.app (fdhOwB .eq_bitstring) [.var 3 [.idx 1], .var 3 [.var 15 [.idx 1]]])
        (.assign 23 (.app (fdhOwB .cst_bool) []) (.ret [.var 21 [.var 15 [.idx 1]]] 3))
        .nil))
    (.sample 21 (.inl .D)
      (.assign 25 (.app (fdhOwB .cst_bool) []) (.ret [.var 21 [.idx 1]] 3)))

/-- The test oracle of the eager form of game 14: it compares a forgery only where a `find` over
`24[27]` finds the opening of the preimage. -/
def fdhOwOT14E : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)) :=
  .find
    (.cons [(20, 0)] [(22, [.var 20 []]), (2, [.var 20 []])]
      (.app (fdhOwB .eq_bitstring) [.var 5 [], .var 2 [.var 20 []]])
      (.assign 26 (.var 6 [])
        (.find
          (.cons [(27, 1)] [(24, [.var 27 []]), (16, [.var 27 []])]
            (.app (fdhOwB .eq_idx) [.var 20 [], .var 16 [.var 27 []]])
            (.ite (.app (fdhOwB .eq_D) [.var 26 [], .var 22 [.var 20 []]]) (fdhOwOTTail P qH)
              .yield)
            .nil)
          (.ite (.app (fdhOwB .cfalse) []) (fdhOwOTTail P qH) .yield)))
      .nil)
    .yield

/-- The signing oracle of the right plug: it marks the opened preimage in the cell `0`. -/
def fdhOwOSR : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)) :=
  .find
    (.cons [(16, 0)] [(22, [.var 16 [.idx 1]]), (2, [.var 16 [.idx 1]])]
      (.app (fdhOwB .eq_bitstring) [.var 3 [.idx 1], .var 2 [.var 16 [.idx 1]]])
      (.setCell 0 (.app (Sum.inr FdhOwFn.opn) [.cell 0, .idx 1, .var 16 [.idx 1]])
        (.assign 24 (.app (Sum.inr FdhOwFn.at) [.var 1 [], .idx 1, .var 16 [.idx 1]])
          (.ret [.var 24 [.idx 1]] 3)))
      (.cons [(15, 1)] [(21, [.var 15 [.idx 1]]), (3, [.var 15 [.idx 1]])]
        (.app (fdhOwB .eq_bitstring) [.var 3 [.idx 1], .var 3 [.var 15 [.idx 1]]])
        (.ret [.var 21 [.var 15 [.idx 1]]] 3)
        .nil))
    (.sample 21 (.inl .D) (.ret [.var 21 [.idx 1]] 3))

/-- The test oracle of the right plug: it compares a forgery only at an opened preimage. -/
def fdhOwOTR : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)) :=
  .find
    (.cons [(20, 0)] [(22, [.var 20 []]), (2, [.var 20 []])]
      (.app (fdhOwB .eq_bitstring) [.var 5 [], .var 2 [.var 20 []]])
      (.assign 26 (.app (Sum.inr FdhOwFn.and)
          [.app (Sum.inr FdhOwFn.opened) [.cell 0, .var 20 [], .var 20 []],
          .app (fdhOwB .eq_D)
            [.var 6 [], .app (Sum.inr FdhOwFn.at) [.var 1 [], .var 20 [], .var 20 []]]])
        (.ite (.var 26 []) (fdhOwOTTail P qH) .yield))
      .nil)
    .yield

/-- The body map from the eager form of game 14 to the right plug of `ow(f)`. -/
noncomputable def fdhOwLinkRT (b : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH))) :
    Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)) :=
  Body.replaceEq (fdhOwOT14E P qH) (fdhOwOTR P qH)
    (Body.replaceEq (fdhOwOS14E P qH) (fdhOwOSR P qH)
      (Body.replaceEq (fdhOwOH14E P qH) (fdhOwOHD P qH)
        (Body.replaceEq (fdhOwOgen14E P qH) (fdhOwOgenD P qH) b)))

end Bodies

/-- **The eager form of game 14** over its bodies. -/
theorem fdhCvG₁₄E_eq (qH qS : ℕ) :
    fdhCvG₁₄E P qH qS = ⟨[(fdhTabVar, (Sum.inr FdhOwTy.tab))], [],
      .decl FdhCvOrc.Ogen [] (fdhOwOgen14E P qH),
      [(1, .par (.par
        (.repl 0 0 (.decl FdhCvOrc.OH [(2, .inl .bitstring)] (fdhOwOH14E P qH)))
        (.repl 1 1 (.decl FdhCvOrc.OS [(3, .inl .bitstring)] (fdhOwOS14E P qH))))
        (.decl FdhCvOrc.OT [(5, .inl .bitstring), (6, .inl .D)]
          (fdhOwOT14E P qH)))]⟩ := by
  rfl

/-- The body map at the initial oracle. -/
theorem fdhOwLinkRT_Ogen (qH : ℕ) : fdhOwLinkRT P qH (fdhOwOgen14E P qH) = fdhOwOgenD P qH := by
  simp [fdhOwLinkRT, Body.replaceEq, fdhOwOgen14E, fdhOwOH14E, fdhOwOS14E, fdhOwOT14E,
    fdhOwOgenD]

/-- The body map at the hash oracle. -/
theorem fdhOwLinkRT_OH (qH : ℕ) : fdhOwLinkRT P qH (fdhOwOH14E P qH) = fdhOwOHD P qH := by
  simp [fdhOwLinkRT, Body.replaceEq, fdhOwOgen14E, fdhOwOH14E, fdhOwOS14E, fdhOwOT14E, fdhOwOHD]

/-- The body map at the signing oracle. -/
theorem fdhOwLinkRT_OS (qH : ℕ) : fdhOwLinkRT P qH (fdhOwOS14E P qH) = fdhOwOSR P qH := by
  simp [fdhOwLinkRT, Body.replaceEq, fdhOwOgen14E, fdhOwOH14E, fdhOwOS14E, fdhOwOT14E, fdhOwOSR]

/-- The body map at the test oracle. -/
theorem fdhOwLinkRT_OT (qH : ℕ) : fdhOwLinkRT P qH (fdhOwOT14E P qH) = fdhOwOTR P qH := by
  simp [fdhOwLinkRT, Body.replaceEq, fdhOwOgen14E, fdhOwOH14E, fdhOwOS14E, fdhOwOT14E]

/-- **The right plug of `ow(f)`** is the eager form of game 14 with its bodies mapped by
`fdhOwLinkRT`, the draws of `ow` in its first activation and the cell of the opened set. -/
theorem fdhCvG₁₃R_eq (qH qS : ℕ) :
    fdhCvG₁₃R P qH qS =
      (((fdhCvG₁₄E P qH qS).mapBody (fdhOwLinkRT P qH)).withInit
        (owInit (fdhOwSyms P 0 qH))).withCells
        [(0, (Sum.inr FdhOwTy.op), .app (Sum.inr FdhOwFn.empty) [])] := by
  rw [fdhCvG₁₄E_eq]
  simp only [Pkg.withCells, Pkg.withInit, Pkg.mapBody, OSet.mapBody, List.map, fdhOwLinkRT_Ogen,
    fdhOwLinkRT_OH, fdhOwLinkRT_OS, fdhOwLinkRT_OT]
  rfl

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CryptoVerifLogic.Import.FDH.Equivs
public import CatCryptCore.GameLang.Lib.ROM
public import CatCryptCore.GameLang.TypedAdvSound
public import CatCryptCore.GameLang.TypedPrims

/-!
# `rom(hash)` at the signature of the FDH import

The signature of the import of `fdh.ocv` (`Import/FDH/Prims.lean`, emitted by
`scripts/cv2lean/emit.py`) reads the key type `hashkey` of CryptoVerif's random oracle `rom(hash)`
as the functions from `bitstring` to `D`, and has the type `tab_hash` of tables and the table
symbols; the emitter writes the symbols of `rom` as `fdhCvRomSyms`, `RomSyms` at the values of the
types (`Import/FDH/Equivs.lean`). This module applies `romEquivTyped` there: the equivalence of the
sides of `rom` against typed adversaries at the signature of the import, its bound at a typed
adversary within a grade with one comparison, and a well-typed context, whose reductions are typed
adversaries (`Pkg.typed_reduction`, the interpretation of a signature of typed primitives being
typed, `PrimSig.toCvSigTot_typed`).

## Main results

* `fdhCvRomEquiv` — `romEquivTyped` at the symbols of `rom(hash)` of the FDH import.
* the test of its bound: `1 / |D|` at a typed adversary with one comparison and no collision test.
* `fdhCvRomTestCtx`, `fdhCvRomTestCtx_wf` — a well-formed context of `fdhCvRomEquiv`, which
  draws a message, asks its hash and returns it; its reductions are typed adversaries.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.GameLang.Lib

variable (P : FdhCvPrims)

/-- **`rom(hash)` at the signature of the FDH import**, against typed adversaries: `romEquivTyped`
at the symbols `fdhCvRomSyms` the emitter reads off the trace. -/
noncomputable def fdhCvRomEquiv : CvEquiv (fdhCvSig P) :=
  romEquivTyped (fdhCvRomSyms P) romTestNq romTestNq_injective []

/-- The bound of `fdhCvRomEquiv` at a typed adversary within a grade with one comparison and no
collision test is `1 / |D|`. -/
example : (fdhCvRomEquiv P).bound romTestGrade (OracleAdv.ret true) = 1 / Fintype.card P.D := by
  simp [fdhCvRomEquiv, romEquivTyped, CvEquiv.ofReuse, typedBound, OracleAdv.Typed,
    OracleAdv.SafeQ, romBound, romTestGrade]

/-- A context of `fdhCvRomEquiv`: one oracle without arguments, replicated, which draws a
message, asks its hash and returns it. -/
noncomputable def fdhCvRomTestCtx (n : ℕ) :
    CryptoCtx (fdhCvSig P) (fdhCvRomEquiv P) (slotIface (fdhCvSig P) Unit fun _ => n) where
  init := []
  cells := []
  oracles := .repl 0 3 (.decl () [] (.sample 1 FdhCvTy.bitstring
    (.call [2] RomOp.O [.var 1 [.idx 0]] (.ret [.var 2 [.idx 0]] 0))))
  sites := [(0, .nil)]

/-- The context is well formed. -/
theorem fdhCvRomTestCtx_wf (n : ℕ) : (fdhCvRomTestCtx P n).WF :=
  Pkg.wfB_sound _ rfl

/-- **The reduction of every environment against the context is a typed adversary**:
`Pkg.typed_reduction` at the signature of the FDH import, whose interpretation is typed
(`PrimSig.toCvSigTot_typed`). -/
example (n : ℕ) (ρ : ParamVal) {ζ : Type}
    (Z : UCConcrete.Env (UCTransparent.Strat ζ (CvCall (slotIface (fdhCvSig P) Unit
      fun _ => n)) (CvOut (slotIface (fdhCvSig P) Unit fun _ => n))) ζ) :
    OracleAdv.Typed (romArgTy (fdhCvRomSyms P)) (romResTy (fdhCvRomSyms P))
      (((fdhCvRomTestCtx P n).den ρ (slotEnc (fdhCvSig P) Unit fun _ => n)).prot.reduction Z) :=
  Pkg.typed_reduction (PrimSig.toCvSigTot_typed (fdhCvPrim P)) (fdhCvRomTestCtx_wf P n)
    (fun c hc => by simp [fdhCvRomTestCtx] at hc)
    (fun o xs b hd a => by simp [fdhCvRomTestCtx, Pkg.decls, OSet.decls] at hd; simp [hd])
    (fun o xs b hd a p hp => by
      simp [fdhCvRomTestCtx, Pkg.decls, OSet.decls] at hd
      simp [hd] at hp) Z

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

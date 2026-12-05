/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.AEADKeys
/-!
# Tests of `int_ctxt` and `ind_cpa` as equivalences of the library

The realization 2-cells of `aeadCtxtEquiv` and `aeadCpaEquiv` at a grade equal to the replication
parameters, the sides of each equivalence as the replications of its one-shot games, and the
answers of the one-time oracle of `int_ctxt`.

## Main results

* `t_aeadCtxtEquiv_realizes`, `t_aeadCpaEquiv_realizes` — the 2-cells of the equivalences.
* `t_aeadCtxtEquiv_lhs`, `t_aeadCpaEquiv_lhs` — the left side is the replication of the left
  one-shot game.
* `t_aeadCtxtEquiv_cells` — both packages of `int_ctxt` keep the log in the cell `cl`.
* `t_ctxtVars_key` — the key table `7` is not an argument variable of `int_ctxt`.
* `t_ctxtAns_dec_unsealed`, `t_ctxtAns_enc_twice` — the answers of the one-time oracle.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.CryptoVerifLogic.Deep
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HPKE.BaseCCA
open scoped ENNReal

section Ctxt

variable {S : CvSig} {Kd AD M CT : Type} [Fintype Kd] [Nonempty Kd] [DecidableEq AD]
  [DecidableEq CT] {E : OTAEAD Kd AD M CT} {n : ℕ} (Y : CtxtSyms S E n) (cl : CellId)
  [Inhabited AD] [Inhabited M] {vk : Var} (hk : ∀ o, vk ∉ ctxtVars o) (nq : CtxtOp → ParamId)
  (hnq : Function.Injective nq) (dflt : List (Val S))

/-- The 2-cell of `int_ctxt` at a grade equal to the replication parameters. -/
theorem t_aeadCtxtEquiv_realizes (q : CtxtOp → ℕ) (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) :
    (gameTheory _ _).Realizes
      (((aeadCtxtEquiv Y cl hk nq hnq dflt).lhs q).repl ρ dflt)
      (((aeadCtxtEquiv Y cl hk nq hnq dflt).rhs q).repl ρ dflt)
      fun B => aeadCtxtBound Y (B.cap q Prod.fst dflt) :=
  (aeadCtxtEquiv Y cl hk nq hnq dflt).realizes q ρ hρ

/-- The left package of `int_ctxt` is the replication of the left one-shot game. -/
theorem t_aeadCtxtEquiv_lhs (q : CtxtOp → ℕ) :
    (aeadCtxtEquiv Y cl hk nq hnq dflt).lhs q = (ctxtOne Y vk cl false).reuse q 0 nq :=
  rfl

/-- Both packages of `int_ctxt` keep the log in the cell `cl`. -/
theorem t_aeadCtxtEquiv_cells (q : CtxtOp → ℕ) :
    ((aeadCtxtEquiv Y cl hk nq hnq dflt).lhs q).cells = [(cl, Y.logTy, .app Y.emptyFn [])] ∧
      ((aeadCtxtEquiv Y cl hk nq hnq dflt).rhs q).cells = [(cl, Y.logTy, .app Y.emptyFn [])] :=
  ⟨rfl, rfl⟩

/-- The key table `7` is not an argument variable of `int_ctxt`. -/
theorem t_ctxtVars_key : ∀ o, (7 : Var) ∉ ctxtVars o := by
  intro o
  cases o <;> decide

end Ctxt

section Shallow

variable {Kd AD M CT : Type} [DecidableEq AD] [DecidableEq CT] (E : OTAEAD Kd AD M CT)

/-- On the right side, a decryption at a slot without a seal is refused. -/
theorem t_ctxtAns_dec_unsealed (kd : Kd) (ad : AD) (ct : CT) :
    ctxtAns E true kd none (.dec ad ct) = none := by
  simp [ctxtAns, ctxtLookup]

/-- A second seal at a slot is refused. -/
theorem t_ctxtAns_enc_twice (kd : Kd) (s : AD × M × CT) (ad : AD) (m : M) :
    ctxtAns E false kd (some s) (.enc ad m) = none := by
  simp [ctxtAns]

end Shallow

section Cpa

open CatCrypt.Experimental.Viaduct.IPDL.CPA

variable {S : CvSig} {Kd AD M CT : Type} [Fintype Kd] [Nonempty Kd] {E : OTAEAD Kd AD M CT}
  {m₀ : AD × M} {n : ℕ} (Y : CpaSyms S E m₀ n) {vk vj va vm : Var} (hkj : vk ≠ vj)
  (hka : vk ≠ va) (hkm : vk ≠ vm) (hja : vj ≠ va) (hjm : vj ≠ vm) (ham : va ≠ vm)
  (p : ParamId) (dflt : List (Val S))

/-- The 2-cell of `ind_cpa` at a grade within the replication parameter. -/
theorem t_aeadCpaEquiv_realizes (q : CpaOp → ℕ) (ρ : ParamVal) (hρ : ρ p = q .enc) :
    (gameTheory _ _).Realizes
      (((aeadCpaEquiv Y hkj hka hkm hja hjm ham p dflt).lhs q).repl ρ dflt)
      (((aeadCpaEquiv Y hkj hka hkm hja hjm ham p dflt).rhs q).repl ρ dflt)
      fun B => aeadCpaBound Y (B.cap q Prod.fst dflt) :=
  (aeadCpaEquiv Y hkj hka hkm hja hjm ham p dflt).realizes q ρ fun o => by cases o; exact hρ

/-- The left package of `ind_cpa` is the package of the left side. -/
theorem t_aeadCpaEquiv_lhs (q : CpaOp → ℕ) :
    (aeadCpaEquiv Y hkj hka hkm hja hjm ham p dflt).lhs q =
      (cpaSide Y vk vj va vm false).toPkg [.enc] (fun _ => [Y.slotTy, Y.adTy, Y.mTy])
        (fun _ => p) q := by
  change ((aeadCpaOne Y vk vj va vm false).reuse q 0 fun _ => p) = _
  rw [aeadCpaOne, Side.reuse_game]
  rfl

end Cpa

end CatCrypt.GameLang.Lib

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.AEADKeysCorrupt
/-!
# Tests of `int_ctxt_corrupt` as an equivalence of side packages

The realization 2-cell of `aeadCtxtCorEquiv` at a grade equal to the replication parameters, and
the answers of the one-time oracle with corruption: on the ideal side a decryption after the
corruption is the real decryption, and before it a decryption at a slot without a seal, or of a
ciphertext other than the sealed one, is refused; the corruption reveals the key on both sides.

## Main results

* `t_aeadCtxtCorEquiv_realizes` — the 2-cell of the equivalence.
* `t_ctxtCorAns_dec_corrupted` — after the corruption the ideal decryption is real.
* `t_ctxtCorAns_dec_unsealed`, `t_ctxtCorAns_dec_forged` — before the corruption an unsealed
  decryption is refused on the ideal side.
* `t_ctxtCorOracle_corrupt` — the corruption reveals the key and sets the flag.
* `t_ctxtCorVars_key` — the key table `8` is not an argument variable.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib.AEADKeysCorruptTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HPKE.BaseCCA
open CatCrypt.Crypto.CryptoVerifLogic.Deep

section Deep

variable {S : CvSig} {Kd AD M CT : Type} [Fintype Kd] [Nonempty Kd] [DecidableEq AD]
  [DecidableEq CT] {E : OTAEAD Kd AD M CT} {n : ℕ} (Y : CtxtCorSyms S E n) {vk : Var}
  (cl cf : CellId) (hk : ∀ o, vk ∉ ctxtCorVars o) (hcl : cl ≠ cf) (nq : CtxtCorOp → ParamId)
  (hnq : Function.Injective nq) (dflt : List (Val S))

/-- The 2-cell of `int_ctxt_corrupt` at a grade equal to the replication parameters. -/
theorem t_aeadCtxtCorEquiv_realizes (q : CtxtCorOp → ℕ) (ρ : ParamVal)
    (hρ : ∀ o, ρ (nq o) = q o) :
    (gameTheory _ _).Realizes
      (((aeadCtxtCorEquiv Y cl cf hk hcl nq hnq dflt).lhs q).repl ρ dflt)
      (((aeadCtxtCorEquiv Y cl cf hk hcl nq hnq dflt).rhs q).repl ρ dflt)
      fun B => aeadCtxtCorBound Y (B.cap q Prod.fst dflt) :=
  (aeadCtxtCorEquiv Y cl cf hk hcl nq hnq dflt).realizes q ρ hρ

end Deep

section Shallow

variable {Kd AD M CT : Type} [DecidableEq AD] [DecidableEq CT] {E : OTAEAD Kd AD M CT}

/-- On the ideal side, a decryption after the corruption is the real decryption. -/
theorem t_ctxtCorAns_dec_corrupted (kd : Kd) (s : Option (AD × M × CT)) (ad : AD) (ct : CT) :
    ctxtCorAns E true kd (s, true) (.dec ad ct) = .inl ((E.dec kd ad ct).map .inr) := by
  simp [ctxtCorAns, ctxtAns]

/-- On the ideal side, before the corruption, a decryption at a slot without a seal is
refused. -/
theorem t_ctxtCorAns_dec_unsealed (kd : Kd) (ad : AD) (ct : CT) :
    ctxtCorAns E true kd (none, false) (.dec ad ct) = .inl none := by
  simp [ctxtCorAns, ctxtAns, ctxtLookup]

/-- On the ideal side, before the corruption, a decryption of a ciphertext other than the sealed
one is refused. -/
theorem t_ctxtCorAns_dec_forged (kd : Kd) (a : AD) (m : M) (c : CT) (ad : AD) (ct : CT)
    (h : c ≠ ct) : ctxtCorAns E true kd (some (a, m, c), false) (.dec ad ct) = .inl none := by
  simp [ctxtCorAns, ctxtAns, ctxtLookup, h]

/-- On both sides, the corruption reveals the key and sets the flag. -/
theorem t_ctxtCorOracle_corrupt (ideal : Bool) (kd : Kd) (s : Option (AD × M × CT) × Bool) :
    ctxtCorOracle E ideal kd s .corrupt = PMF.pure (.inr kd, (s.1, true)) := by
  simp [ctxtCorOracle, ctxtCorAns, ctxtCorNext]

end Shallow

/-- The key table `8` is not an argument variable of `int_ctxt_corrupt`. -/
theorem t_ctxtCorVars_key : ∀ o, (8 : Var) ∉ ctxtCorVars o := by
  intro o
  cases o <;> decide

end CatCrypt.GameLang.Lib.AEADKeysCorruptTest

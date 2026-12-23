/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.PrimSigTot
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.FDH.TabSig

/-!
# Tests of the coercing interpretation: `remove_invf` with no admission

At the coercing signature of the signature of `fdh.ocv` extended by key pairs and tables
(`(fdhTabPrim P n).toCvSigTot`), the symbol `at(t, i)` reads its slot argument at the type of
indices, so the law `TdpSyms.interp_at` holds at every value. The symbols of `remove_invf` are
then a `TdpSyms` with the default admission (every value), and the equivalence `removeInvfEquiv`
of the untyped adversaries applies, where the signature `fdhTabSig P n` needs the admission of
typed slots and `removeInvfEquivTyped`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.CryptoVerifLogic.Deep CatCrypt.GameLang.Lib CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims) (n : ℕ)

/-- **`remove_invf` symbols at the coercing signature**, with every value admitted: the slot of a
value is the slot of the index read off it at the type of indices. -/
noncomputable def fdhTdpSymsTot : TdpSyms (fdhTabPrim P n).toCvSigTot (fdhTdp P) (n + 1) where
  kpTy := .inr .kp
  tabTy := .inr .tab
  pkTy := .inl .pkey
  xTy := .inl .D
  iTy := .inl .idx
  kpVal kp := ⟨.inr .kp, kp⟩
  pkVal pk := ⟨.inl .pkey, pk⟩
  xVal x := ⟨.inl .D, x⟩
  tabVal t := ⟨.inr .tab, t⟩
  slotOf v := fdhTabSlot n (((fdhTabPrim P n).get? (.inl .idx) v).getD (default : ℕ))
  dist_kp := by
    change ((fdhTabDist P n .kp).map _) = _
    simp only [fdhTabDist, fdhTdp]
    rfl
  dist_tab := rfl
  pkFn := .inr .pk
  fFn := .inl .f
  invFn := .inr .invk
  atFn := .inr .at
  interp_pk kp := (fdhTabPrim P n).toCvSigTot_interp (.inr .pk) (kp, ⟨⟩)
  interp_f pk x := (fdhTabPrim P n).toCvSigTot_interp (.inl .f) (pk, x, ⟨⟩)
  interp_inv kp x := (fdhTabPrim P n).toCvSigTot_interp (.inr .invk) (kp, x, ⟨⟩)
  interp_at xs v _ :=
    ((fdhTabPrim P n).toCvSigTot_interp₂ (.inr .at) (.inr .tab) (.inl .idx)
      (fun t i => t (fdhTabSlot n i)) rfl HEq.rfl ⟨.inr .tab, xs⟩ v).trans
      rfl

/-- **`remove_invf(f)` at the coercing signature against every adversary**: the key pair `40`,
the table `41`, the slot arguments `42` of `ant` and `43` of `im`, with no admission. -/
noncomputable def fdhRemoveEquivTot : CvEquiv (fdhTabPrim P n).toCvSigTot :=
  removeInvfEquiv (fdhTdpSymsTot P n) (vk := 40) (vt := 41) (vi := 42) (vj := 43)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The two interpretations agree at the values of a typed tuple of `at`. -/
example (t : Fin (n + 1) → P.D) (i : ℕ) :
    (fdhTabPrim P n).toCvSigTot.interp (.inr .at) [⟨.inr .tab, t⟩, ⟨.inl .idx, i⟩] =
      (fdhTabPrim P n).toCvSig.interp (.inr .at) [⟨.inr .tab, t⟩, ⟨.inl .idx, i⟩] :=
  (fdhTabPrim P n).toCvSigTot_interp_eq_toCvSig_of_types (.inr .at) _ rfl

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

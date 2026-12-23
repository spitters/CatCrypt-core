/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CryptoVerifLogic.Import.FDH.TabSig
public import CatCryptCore.GameLang.Lib.OneWay

/-!
# The signature of `fdh.ocv` extended for `ow`

The `crypto` step `ow(f)` of the trace of `fdh.ocv` (game 13 to game 14) applies the equivalence
`owEquivTyped`, whose sides read a table of key pairs, a table of preimages and a set of opened
preimages. This module extends the signature of the import (`fdhCvSig P`), at `mK + 1` keys and
`mF + 1` preimages, by these three types (carriers `Fin (mK + 1) → pkey × skey`, drawn by key
generation at every key, `Fin (mK + 1) × Fin (mF + 1) → D`, drawn uniformly, and
`Fin (mK + 1) × Fin (mF + 1) → Bool`) and by the symbols `pkAt`, `at`, `and`, `open`, `opened`
and `empty` of `OwSyms`, and the index constant `idx0`; indices are values of the index type read
modulo the sizes.

The extension is the `PrimExt` `fdhOwExt P mK mF` of the signature of typed primitives
`fdhCvPrim P` (`GameLang/PrimExt.lean`), and the extended signature is
`(fdhCvPrim P).ext (fdhOwExt P mK mF)`. The extension is conservative, so a game of the import and
its image realize one another with bound `0` (`fdhOwGame_indist`).

## Main results

* `FdhOwTy`, `FdhOwFn`, `fdhOwExt`, `fdhOwPrim`, `fdhOwSig` — the new types and symbols, the
  extension of `fdhCvPrim P` and the extended signature.
* `fdhOwSyms` — `OwSyms` at the extended signature for the trapdoor permutation `fdhTdp P`,
  against typed adversaries, so that `owEquivTyped` applies to it.
* `fdhOwEnc`, `fdhOwGame`, `fdhOwGame_indist` — the encodings in the extended signature and a
  game of the import and its image realizing one another with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.CryptoVerifLogic.Deep CatCrypt.GameLang.Lib CatCrypt.Crypto.UCTransparent

/-- The new type codes of the extension for `ow`: tables of key pairs, tables of preimages and
opened sets. -/
inductive FdhOwTy
  /-- Tables of key pairs. -/
  | ks
  /-- Tables of preimages. -/
  | tab
  /-- Opened sets. -/
  | op
  deriving DecidableEq

/-- The carriers of the new type codes. -/
@[reducible] def fdhOwCar (P : FdhCvPrims) (mK mF : ℕ) : FdhOwTy → Type
  | .ks => Fin (mK + 1) → P.pkey × P.skey
  | .tab => OwIdx (mK + 1) (mF + 1) → P.D
  | .op => OwIdx (mK + 1) (mF + 1) → Bool

/-- Decidable equality of the new carriers. -/
instance fdhOwCar.instDecidableEq (P : FdhCvPrims) (mK mF : ℕ) (t : FdhOwTy) :
    DecidableEq (fdhOwCar P mK mF t) := by
  cases t <;> unfold fdhOwCar <;> infer_instance

/-- Default elements of the new carriers. -/
instance fdhOwCar.instInhabited (P : FdhCvPrims) (mK mF : ℕ) (t : FdhOwTy) :
    Inhabited (fdhOwCar P mK mF t) := by
  cases t <;> unfold fdhOwCar <;> infer_instance

/-- The distributions of the new types: tables of key pairs by key generation at every key,
uniform tables of preimages, and the empty opened set. -/
noncomputable def fdhOwDist (P : FdhCvPrims) (mK mF : ℕ) :
    (t : FdhOwTy) → PMF (fdhOwCar P mK mF t)
  | .ks => PMF.piFin fun _ => (fdhTdp P).keygen
  | .tab => PMF.uniformFintype (OwIdx (mK + 1) (mF + 1) → P.D)
  | .op => PMF.pure fun _ => false

/-- The new function symbols of the extension for `ow`. -/
inductive FdhOwFn
  /-- The public key at a key index. -/
  | pkAt
  /-- The entry of a table of preimages. -/
  | at
  /-- The conjunction. -/
  | and
  /-- The opened set with an index marked. -/
  | opn
  /-- Whether an index is in an opened set. -/
  | opened
  /-- The empty opened set. -/
  | empty
  /-- The index `0`, naming the key in an oracle without replication indices. -/
  | idx0
  deriving DecidableEq

/-- **The extension of `fdhCvPrim P` for `ow`** at `mK + 1` keys and `mF + 1` preimages, with the
symbols `pkAt`, `at`, `and`, `opn`, `opened`, `empty` and `idx0`. -/
noncomputable def fdhOwExt (P : FdhCvPrims) (mK mF : ℕ) : PrimExt (fdhCvPrim P) where
  Ty := FdhOwTy
  Car := fdhOwCar P mK mF
  dist := fdhOwDist P mK mF
  Fn := FdhOwFn
  dom
    | .pkAt => [.inr .ks, .inl .idx]
    | .at => [.inr .tab, .inl .idx, .inl .idx]
    | .and => [.inl .bool, .inl .bool]
    | .opn => [.inr .op, .inl .idx, .inl .idx]
    | .opened => [.inr .op, .inl .idx, .inl .idx]
    | .empty => []
    | .idx0 => []
  cod
    | .pkAt => .inl .pkey
    | .at => .inl .D
    | .and => .inl .bool
    | .opn => .inr .op
    | .opened => .inl .bool
    | .empty => .inr .op
    | .idx0 => .inl .idx
  fn
    | .pkAt => fun (ks : Fin (mK + 1) → P.pkey × P.skey) (i : ℕ) => (ks (fdhTabSlot mK i)).1
    | .at => fun (t : OwIdx (mK + 1) (mF + 1) → P.D) (i j : ℕ) =>
      t (fdhTabSlot mK i, fdhTabSlot mF j)
    | .and => fun (a b : Bool) => a && b
    | .opn => fun (o : OwIdx (mK + 1) (mF + 1) → Bool) (i j : ℕ) =>
      Function.update o (fdhTabSlot mK i, fdhTabSlot mF j) true
    | .opened => fun (o : OwIdx (mK + 1) (mF + 1) → Bool) (i j : ℕ) =>
      o (fdhTabSlot mK i, fdhTabSlot mF j)
    | .empty => fun _ => false
    | .idx0 => (0 : ℕ)

/-- The extension for `ow` as a signature of typed primitives. -/
noncomputable abbrev fdhOwPrim (P : FdhCvPrims) (mK mF : ℕ) : PrimSig :=
  (fdhCvPrim P).ext (fdhOwExt P mK mF)

/-- The signature of `fdh.ocv` extended for `ow` at `mK + 1` keys and `mF + 1` preimages. -/
noncomputable abbrev fdhOwSig (P : FdhCvPrims) (mK mF : ℕ) : CvSig :=
  (fdhOwPrim P mK mF).toCvSigTot

/-! ## The symbols of `ow` in the extended signature -/

section OwSyms

variable (P : FdhCvPrims) (mK mF : ℕ)

/-- The element of a value at an extended type, the default element at another type. -/
noncomputable def fdhOwGet (t : (fdhOwPrim P mK mF).Ty) (v : Val (fdhOwSig P mK mF)) :
    (fdhOwPrim P mK mF).Car t :=
  ((fdhOwPrim P mK mF).get? t v).getD default

/-- **`ow` symbols in the extended signature**, against typed adversaries: tables of key pairs,
tables of preimages and opened sets at their types, indices read modulo the sizes, `pkAt`,
`f(pk, x)`, `at`, the equality `eq_D` of the import, `and`, `open`, `opened` and `empty`. -/
noncomputable def fdhOwSyms :
    OwSyms (fdhOwSig P mK mF) (fdhTdp P) (mK + 1) (mF + 1) (fun v t => v.1 = t) where
  ksTy := .inr .ks
  tabTy := .inr .tab
  opTy := .inr .op
  pkTy := .inl .pkey
  xTy := .inl .D
  iTy := .inl .idx
  jTy := .inl .idx
  ksOf := fdhOwGet P mK mF (.inr .ks)
  tabOf := fdhOwGet P mK mF (.inr .tab)
  opOf := fdhOwGet P mK mF (.inr .op)
  keyOf v := fdhTabSlot mK ((fdhOwSig P mK mF).valIdx v)
  preOf v := fdhTabSlot mF ((fdhOwSig P mK mF).valIdx v)
  xOf := fdhOwGet P mK mF (.inl .D)
  pkVal pk := ⟨.inl .pkey, pk⟩
  xVal x := ⟨.inl .D, x⟩
  dist_ks := by
    simp only [fdhOwGet]
    exact PMF.map_id _
  dist_tab := by
    simp only [fdhOwGet]
    exact PMF.map_id _
  pkAtFn := .inr .pkAt
  fFn := .inl .f
  atFn := .inr .at
  eqFn := .inl .eq_D
  andFn := .inr .and
  openFn := .inr .opn
  openedFn := .inr .opened
  emptyFn := .inr .empty
  interp_pkAt v i hv hi := by
    obtain ⟨t, k⟩ := v
    obtain ⟨u, j⟩ := i
    simp only at hv hi
    subst hv hi
    exact ((fdhOwPrim P mK mF).toCvSigTot_interp (.inr .pkAt) (k, j, ⟨⟩)).trans (by
      simp [fdhOwGet]
      rfl)
  interp_f pk x := (fdhOwPrim P mK mF).toCvSigTot_interp (.inl .f) (pk, x, ⟨⟩)
  interp_at v i j hv hi hj := by
    obtain ⟨t, k⟩ := v
    obtain ⟨u, a⟩ := i
    obtain ⟨w, b⟩ := j
    simp only at hv hi hj
    subst hv hi hj
    exact ((fdhOwPrim P mK mF).toCvSigTot_interp (.inr .at) (k, a, b, ⟨⟩)).trans (by
      simp [fdhOwGet]
      rfl)
  interp_eq v x hv := by
    obtain ⟨t, y⟩ := v
    simp only at hv
    subst hv
    exact ((fdhOwPrim P mK mF).toCvSigTot_interp (.inl .eq_D) (y, x, ⟨⟩)).trans (by
      simp [fdhOwGet, CvSig.boolVal]
      rfl)
  interp_and a b := (fdhOwPrim P mK mF).toCvSigTot_interp (.inr .and) (a, b, ⟨⟩)
  interp_open v i j hv hi hj := by
    obtain ⟨t, k⟩ := v
    obtain ⟨u, a⟩ := i
    obtain ⟨w, b⟩ := j
    simp only at hv hi hj
    subst hv hi hj
    rw [show (fdhOwSig P mK mF).interp (.inr .opn)
        [⟨.inr .op, k⟩, ⟨.inl .idx, a⟩, ⟨.inl .idx, b⟩] =
      ⟨.inr .op, Function.update k (fdhTabSlot mK a, fdhTabSlot mF b) true⟩ from
        (fdhOwPrim P mK mF).toCvSigTot_interp (.inr .opn) (k, a, b, ⟨⟩)]
    simp [fdhOwGet]
    rfl
  interp_opened v i j hv hi hj := by
    obtain ⟨t, k⟩ := v
    obtain ⟨u, a⟩ := i
    obtain ⟨w, b⟩ := j
    simp only at hv hi hj
    subst hv hi hj
    exact ((fdhOwPrim P mK mF).toCvSigTot_interp (.inr .opened) (k, a, b, ⟨⟩)).trans (by
      simp [fdhOwGet, CvSig.boolVal]
      rfl)
  opOf_empty := by
    rw [show (fdhOwSig P mK mF).interp (.inr .empty) [] = ⟨.inr .op, fun _ => false⟩ from
      (fdhOwPrim P mK mF).toCvSigTot_interp (.inr .empty) ⟨⟩]
    exact congrArg (fun o => Option.getD o _) ((fdhOwPrim P mK mF).get?_mk (.inr .op) _)
  ok_ks _ := rfl
  ok_tab _ := rfl
  ok_pk _ := rfl
  ok_x _ := rfl
  ok_bool _ := rfl
  ok_open _ _ _ _ _ _ := rfl
  ok_empty := rfl

end OwSyms

section OwGames

variable (P : FdhCvPrims) (mK mF : ℕ)

/-- The encodings of the interface of the games into the extended signature: the images of the
arguments, and results and events read back in the import. -/
noncomputable abbrev fdhOwEnc (qH qS : ℕ) :
    ExportEnc (fdhOwSig P mK mF) (fdhCvIface P qH qS) :=
  (fdhCvPrim P).extEnc (fdhOwExt P mK mF) (fdhCvEnc P qH qS)

/-- A game of the import in the extended signature. -/
noncomputable abbrev fdhOwGame {qH qS : ℕ} (G : Game (fdhCvSig P) (fdhCvIface P qH qS)) :
    Game (fdhOwSig P mK mF) (fdhCvIface P qH qS) :=
  G.mapSig ((fdhCvPrim P).extMap (fdhOwExt P mK mF)) (ImpSig.Map.empty _) id

/-- **A game of the import and its image in the extended signature realize one another** with
bound `0`, when its patterns bind or test. -/
theorem fdhOwGame_indist (qH qS : ℕ) (ρ : ParamVal)
    (G : Game (fdhCvSig P) (fdhCvIface P qH qS))
    (hG : G.allDecl (fun _ b _ => b.noAppPat) = true) :
    Indist ((fdhOwGame P mK mF G).game ρ (fdhOwEnc P mK mF qH qS)).sys
        (G.game ρ (fdhCvEnc P qH qS)).sys (fun _ _ => 0) ∧
      Indist (G.game ρ (fdhCvEnc P qH qS)).sys
        ((fdhOwGame P mK mF G).game ρ (fdhOwEnc P mK mF qH qS)).sys (fun _ _ => 0) :=
  (fdhCvPrim P).indist_extEnc (fdhOwExt P mK mF) ρ G (fdhCvEnc P qH qS) hG

end OwGames

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

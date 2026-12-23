/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CryptoVerifLogic.Import.FDH.Games
public import CatCryptCore.GameLang.Lib.TrapdoorPerm
public import CatCryptCore.GameLang.Lib.SideRelabel
public import CatCryptCore.GameLang.SigMapSem
public import CatCryptCore.GameLang.PrimExt

/-!
# The signature of `fdh.ocv` extended by key pairs and tables

The `crypto` steps of the trace of `fdh.ocv` apply equivalences whose sides read a key pair and a
table of preimages (`removeInvfEquivTyped`, `owEquivTyped`). The signature of the import
(`fdhCvSig P`) has neither: its carriers depend on the primitives only. This module extends it,
at a table size `n`, by the type `kp` of key pairs (carrier `pkey × skey`, drawn as
`(pkgen r, skgen r)` from a uniform seed `r`), the type `tab` of tables (carrier
`Fin (n + 1) → D`, drawn uniformly) and the symbols `pk(k)`, `invk(k, x)` and `at(t, i)`, the
entry of `t` at the slot `i mod (n + 1)`, and the slots `even(i) = 2 i` and `odd(i) = 2 i + 1`,
by which two replicated groups read disjoint slots of one table. The table has `n + 1` slots so
that every index value names a slot.

The extension is the `PrimExt` `fdhTabExt P n` of the signature of typed primitives `fdhCvPrim P`
(`GameLang/PrimExt.lean`), and the extended signature is `(fdhCvPrim P).ext (fdhTabExt P n)`. The
extension is conservative: the signature map `PrimSig.extMap` with its value map `PrimSig.extVal`
preserves carriers, distributions and interpretations, so that a game of the import and its image
realize one another with bound `0` (`Pkg.indist_mapSig`, `GameLang/SigMapSem.lean`).

Over this signature the two `crypto` steps of the trace are applied at their defined contexts,
and the links around them are discharged, which gives the unconditional FDH end theorem on the
imported trace, `fdhCv_forge` (`GameLang/FDHEnd.lean`): in game 1, `forge` has probability at most
the bound of `rom(hash)` plus the one-wayness bound of the reduction `fdhOwRed` of the context of
`ow(f)`.

## Main results

* `FdhTabTy`, `FdhTabFn`, `fdhTabExt`, `fdhTabPrim`, `fdhTabSig` — the new types and symbols, the
  extension of `fdhCvPrim P` and the extended signature.
* `fdhTdp` — the trapdoor permutation of the primitives: key pairs `(pkgen r, skgen r)` of a
  uniform seed, the permutation `f` and its inverse `invf`.
* `fdhTdpSyms` — `TdpSyms` at the extended signature, against typed adversaries, so that
  `removeInvfEquivTyped` applies to it.
* `fdhTabEnc`, `fdhTabGame`, `fdhTabGame_indist` — the encodings of the interface in the
  extended signature, and a game of the import and its image realizing one another with bound
  `0`; `fdhCvG₈_noAppPat`, …, `fdhCvG₁₄_noAppPat` — the games of the two `crypto` steps qualify.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.CryptoVerifLogic.Deep CatCrypt.GameLang.Lib CatCrypt.Crypto.UCTransparent

/-- The new type codes of the extended signature: key pairs and tables. -/
inductive FdhTabTy
  /-- Key pairs. -/
  | kp
  /-- Tables of preimages. -/
  | tab
  deriving DecidableEq

/-- The carriers of the new type codes. -/
@[reducible] def fdhTabCar (P : FdhCvPrims) (n : ℕ) : FdhTabTy → Type
  | .kp => P.pkey × P.skey
  | .tab => Fin (n + 1) → P.D

/-- Decidable equality of the new carriers. -/
instance fdhTabCar.instDecidableEq (P : FdhCvPrims) (n : ℕ) (t : FdhTabTy) :
    DecidableEq (fdhTabCar P n t) := by
  cases t <;> unfold fdhTabCar <;> infer_instance

/-- Default elements of the new carriers. -/
instance fdhTabCar.instInhabited (P : FdhCvPrims) (n : ℕ) (t : FdhTabTy) :
    Inhabited (fdhTabCar P n t) := by
  cases t <;> unfold fdhTabCar <;> infer_instance

/-- The distributions of the new types: key pairs from a uniform seed, and uniform tables. -/
noncomputable def fdhTabDist (P : FdhCvPrims) (n : ℕ) : (t : FdhTabTy) → PMF (fdhTabCar P n t)
  | .kp => (PMF.uniformFintype P.seed).map fun r => (P.pkgen r, P.skgen r)
  | .tab => PMF.uniformFintype (Fin (n + 1) → P.D)

/-- The new function symbols of the extended signature. -/
inductive FdhTabFn
  /-- The public key of a key pair. -/
  | pk
  /-- The inverse of the permutation under the secret key of a key pair. -/
  | invk
  /-- The entry of a table at a slot. -/
  | at
  /-- The even slot `2 i` of an index `i`. -/
  | even
  /-- The odd slot `2 i + 1` of an index `i`. -/
  | odd
  deriving DecidableEq

/-- The slot of an index value in a table of `n + 1` entries. -/
def fdhTabSlot (n i : ℕ) : Fin (n + 1) := ⟨i % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- **The extension of `fdhCvPrim P` by key pairs and tables of `n + 1` entries**, with the
symbols `pk`, `invk`, `at`, `even` and `odd`. -/
noncomputable def fdhTabExt (P : FdhCvPrims) (n : ℕ) : PrimExt (fdhCvPrim P) where
  Ty := FdhTabTy
  Car := fdhTabCar P n
  dist := fdhTabDist P n
  Fn := FdhTabFn
  dom
    | .pk => [.inr .kp]
    | .invk => [.inr .kp, .inl .D]
    | .at => [.inr .tab, .inl .idx]
    | .even => [.inl .idx]
    | .odd => [.inl .idx]
  cod
    | .pk => .inl .pkey
    | .invk => .inl .D
    | .at => .inl .D
    | .even => .inl .idx
    | .odd => .inl .idx
  fn
    | .pk => fun (k : P.pkey × P.skey) => k.1
    | .invk => fun (k : P.pkey × P.skey) (x : P.D) => P.invf k.2 x
    | .at => fun (t : Fin (n + 1) → P.D) (i : ℕ) => t (fdhTabSlot n i)
    | .even => fun (i : ℕ) => 2 * i
    | .odd => fun (i : ℕ) => 2 * i + 1

/-- The extended signature of typed primitives. -/
noncomputable abbrev fdhTabPrim (P : FdhCvPrims) (n : ℕ) : PrimSig :=
  (fdhCvPrim P).ext (fdhTabExt P n)

/-- The signature of `fdh.ocv` extended by key pairs and tables of `n + 1` entries. -/
noncomputable abbrev fdhTabSig (P : FdhCvPrims) (n : ℕ) : CvSig :=
  (fdhTabPrim P n).toCvSigTot

/-- The function symbol of the import `g` in the extended signature. -/
abbrev fdhTabB {P : FdhCvPrims} {n : ℕ} (g : FdhCvFn) : (fdhTabPrim P n).Fn := .inl g

/-- Decoding a value at a type it does not have. -/
theorem fdhTab_get?_of_ne (Q : PrimSig) (t : Q.Ty) (v : (t : Q.Ty) × Q.Car t) (h : v.1 ≠ t) :
    Q.get? t v = none := by
  simp [PrimSig.get?, h]

/-- An index read from a value of another type is `0`. -/
theorem fdhTab_valIdx_of_ne (S : CvSig) (v : Val S) (h : v.1 ≠ S.idxTy) : S.valIdx v = 0 := by
  simp [CvSig.valIdx, h]

/-! ## The trapdoor permutation in the extended signature -/

section Tdp

variable (P : FdhCvPrims) (n : ℕ)

/-- **The trapdoor permutation of the primitives**: key pairs `(pkgen r, skgen r)` of a uniform
seed `r`, the permutation `f` and its inverse `invf` (the law `law_1`). -/
noncomputable def fdhTdp : TrapdoorPerm where
  PK := P.pkey
  SK := P.skey
  X := P.D
  keygen := (PMF.uniformFintype P.seed).map fun r => (P.pkgen r, P.skgen r)
  f := P.f
  inv := P.invf
  inv_f k hk x := by
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hk
    exact P.law_1 r x

/-- **`remove_invf` symbols in the extended signature**, against typed adversaries: key pairs,
tables of `n + 1` preimages, public keys, domain elements and slots at their types, `pk(k)`,
`f(pk, x)`, `invk(k, x)` and `at(t, i)`, read at the values of their types. -/
noncomputable def fdhTdpSyms : TdpSyms (fdhTabSig P n) (fdhTdp P) (n + 1) (fun v t => v.1 = t) where
  kpTy := .inr .kp
  tabTy := .inr .tab
  pkTy := .inl .pkey
  xTy := .inl .D
  iTy := .inl .idx
  kpVal kp := ⟨.inr .kp, kp⟩
  pkVal pk := ⟨.inl .pkey, pk⟩
  xVal x := ⟨.inl .D, x⟩
  tabVal t := ⟨.inr .tab, t⟩
  slotOf v := fdhTabSlot n ((fdhTabSig P n).valIdx v)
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
  interp_at xs v hv := by
    obtain ⟨t, i⟩ := v
    simp only at hv
    subst hv
    exact ((fdhTabPrim P n).toCvSigTot_interp (.inr .at) (xs, i, ⟨⟩)).trans
      (congrArg (fun j => (⟨.inl .D, xs (fdhTabSlot n j)⟩ : Val (fdhTabSig P n)))
        ((fdhTabSig P n).valIdx_idxVal i).symm)
  ok_pk _ := rfl
  ok_x _ := rfl

end Tdp

/-! ## The games of the import in the extended signature -/

section Games

variable (P : FdhCvPrims) (n : ℕ)

/-- The encodings of the interface of the games into the extended signature: the images of the
arguments, and results and events read back in the import. -/
noncomputable abbrev fdhTabEnc (qH qS : ℕ) : ExportEnc (fdhTabSig P n) (fdhCvIface P qH qS) :=
  (fdhCvPrim P).extEnc (fdhTabExt P n) (fdhCvEnc P qH qS)

/-- A game of the import in the extended signature. -/
noncomputable abbrev fdhTabGame {qH qS : ℕ} (G : Game (fdhCvSig P) (fdhCvIface P qH qS)) :
    Game (fdhTabSig P n) (fdhCvIface P qH qS) :=
  G.mapSig ((fdhCvPrim P).extMap (fdhTabExt P n)) (ImpSig.Map.empty _) id

/-- **A game of the import and its image in the extended signature realize one another** with
bound `0`, when its patterns bind or test. -/
theorem fdhTabGame_indist (qH qS : ℕ) (ρ : ParamVal)
    (G : Game (fdhCvSig P) (fdhCvIface P qH qS))
    (hG : G.allDecl (fun _ b _ => b.noAppPat) = true) :
    Indist ((fdhTabGame P n G).game ρ (fdhTabEnc P n qH qS)).sys
        (G.game ρ (fdhCvEnc P qH qS)).sys (fun _ _ => 0) ∧
      Indist (G.game ρ (fdhCvEnc P qH qS)).sys
        ((fdhTabGame P n G).game ρ (fdhTabEnc P n qH qS)).sys (fun _ _ => 0) :=
  (fdhCvPrim P).indist_extEnc (fdhTabExt P n) ρ G (fdhCvEnc P qH qS) hG

/-- The patterns of game 8 bind or test. -/
theorem fdhCvG₈_noAppPat (qH qS : ℕ) :
    (fdhCvG₈ P qH qS).allDecl (fun _ b _ => b.noAppPat) = true := rfl

/-- The patterns of game 9 bind or test. -/
theorem fdhCvG₉_noAppPat (qH qS : ℕ) :
    (fdhCvG₉ P qH qS).allDecl (fun _ b _ => b.noAppPat) = true := rfl

/-- The patterns of game 13 bind or test. -/
theorem fdhCvG₁₃_noAppPat (qH qS : ℕ) :
    (fdhCvG₁₃ P qH qS).allDecl (fun _ b _ => b.noAppPat) = true := rfl

/-- The patterns of game 14 bind or test. -/
theorem fdhCvG₁₄_noAppPat (qH qS : ℕ) :
    (fdhCvG₁₄ P qH qS).allDecl (fun _ b _ => b.noAppPat) = true := rfl

end Games

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

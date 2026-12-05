/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.ReplaceTyped
public import CatCryptCore.GameLang.Pass.InsertFind

/-!
# `insertFind` and `insertLet` keep packages well typed

`insertFind s p q` replaces the body `b` at a path by `find` over the branch conditions `q`, every
branch and the else branch continuing with `b`; `insertLet s p pat m` replaces it by
`let pat = m in b else b`. With well-typed branch conditions (`FindQ.WellTyped`: index variables
of the index type, `defined` conditions with indices of the index type, Boolean conditions), or a
pattern and a term of one type, the result is well typed when the package is.

## Main definitions

* `FindQ.WellTyped` — well-typed branch conditions of a `find`.

## Main results

* `Branches.wellTyped_ofQuery` — branches built from well-typed conditions and a well-typed body
  are well typed.
* `FindQ.wellTyped_of_ofQuery` — the conditions of well-typed branches are well typed.
* `insertFind_wellTyped`, `insertLet_wellTyped` — well-typed in, well-typed out.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface} {T : TyEnv S}

/-- **Well-typed branch conditions** of a `find`: index variables of the index type, `defined`
conditions with indices of the index type and a Boolean condition, in each branch. -/
def FindQ.WellTyped (T : TyEnv S) : FindQ S → Prop
  | [] => True
  | (us, defd, c) :: q =>
    (∀ u ∈ us, T.var.lookup u.1 = some S.idxTy) ∧
      (∀ d ∈ defd, Exp.HasTyList T d.2 (List.replicate d.2.length S.idxTy)) ∧
      Exp.HasTy T c S.boolTy ∧ FindQ.WellTyped T q

/-- **Branches built from well-typed conditions and a well-typed body are well typed.** -/
theorem Branches.wellTyped_ofQuery {rt : Option (List S.Ty)} {k : Body S Imp}
    (hk : k.WellTyped T rt) : ∀ q : FindQ S, q.WellTyped T →
      (Branches.ofQuery k q).WellTyped T rt
  | [], _ => by grind [Branches.ofQuery, Branches.WellTyped]
  | (us, defd, c) :: q, hq => by
    obtain ⟨h₁, h₂, h₃, hq⟩ := hq
    exact ⟨h₁, h₂, h₃, hk, Branches.wellTyped_ofQuery hk q hq⟩

/-- **The conditions of well-typed branches are well typed.** -/
theorem FindQ.wellTyped_of_ofQuery {rt : Option (List S.Ty)} {k : Body S Imp} :
    ∀ q : FindQ S, (Branches.ofQuery k q).WellTyped T rt → q.WellTyped T
  | [], _ => trivial
  | (us, defd, c) :: q, h => by
    obtain ⟨h₁, h₂, h₃, -, h⟩ := h
    exact ⟨h₁, h₂, h₃, FindQ.wellTyped_of_ofQuery q h⟩

/-- **`insertBind` keeps packages well typed**, for an insertion that keeps bodies well typed. -/
theorem insertBind_wellTyped {X : List Var} {f : Body S Imp → Body S Imp} {s : Option Site}
    {p : Path} {P P' : Pkg S Imp I} (h : insertBind X f s p P = some P')
    (hw : P.WellTyped T) (hf : ∀ b : Body S Imp, b.WellTyped T → (f b).WellTyped T) :
    P'.WellTyped T := by
  unfold insertBind at h
  split at h
  · cases h
  · rename_i b hb
    split_ifs at h
    cases h
    exact Pkg.wellTyped_replace hw s p (hf b (Pkg.wellTyped_at? hw hb))

/-- **`insertFind` keeps packages well typed**, for well-typed branch conditions. -/
theorem insertFind_wellTyped {s : Option Site} {p : Path} {q : FindQ S} {P P' : Pkg S Imp I}
    (h : insertFind s p q P = some P') (hw : P.WellTyped T) (hq : q.WellTyped T) :
    P'.WellTyped T :=
  insertBind_wellTyped h hw fun _ hb => ⟨Branches.wellTyped_ofQuery hb q hq, hb⟩

/-- **`insertLet` keeps packages well typed**, for a pattern and a term of one type. -/
theorem insertLet_wellTyped {s : Option Site} {p : Path} {pat : Pat S} {m : Exp S}
    {P P' : Pkg S Imp I} (h : insertLet s p pat m P = some P') (hw : P.WellTyped T)
    (hm : ∃ t, Pat.HasTy T pat t ∧ Exp.HasTy T m t) : P'.WellTyped T :=
  insertBind_wellTyped h hw fun _ hb => ⟨hm, hb, hb⟩

end CatCrypt.GameLang

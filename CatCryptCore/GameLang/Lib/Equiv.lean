/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Reuse

/-!
# Equivalences of the library from one-shot games

A game of the library is an equivalence of side packages, `CvEquiv`, so that it enters the
`crypto` step (`crypto_sound`). `CvEquiv.ofReuse` builds one from two one-shot games `PL` and `PR`
over the same oracles: its sides at the grade `q` are their replications `PL.reuse q i nq` and
`PR.reuse q i nq` (`Pkg.reuse`), the same syntax at every grade (`Pkg.reuse_mapOrc`), and its
bound is a bound on the advantage between the reusable readings of `PL` and `PR` (the side games
`Pkg.sideKeyed` of the replications) at the adversaries within the grade. The advantage between
the replications is that between the readings (`Pkg.accept_reuse`), so the obligation of a game
of the library is a statement about its readings, which answer every call of an oracle.

## Main results

* `Pkg.advantage_reuse` — the advantage between the replications of two one-shot games is the
  advantage between their readings at the cut adversary.
* `CvEquiv.ofReuse` — an equivalence of side packages from two one-shot games and a bound on the
  advantage between their replications.
* `CvEquiv.ofReuse_lhs`, `CvEquiv.ofReuse_rhs`, `CvEquiv.ofReuse_bound` — its sides and bound.
* `Side.oneShot`, `Side.game`, `Side.reuse_game` — the one-shot game of a stateless side, whose
  replication is the package of the side (`Side.toPkg`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {J : CvIface}

/-- **The advantage between replications is that between the readings.** Under the side
conditions of both replications, the advantage of `B` between the replications of `PL` and `PR`
is the advantage of the cut of `B` at the grade between their reusable readings. -/
theorem Pkg.advantage_reuse (ρ : ParamVal) (dflt : List (Val S)) (q : J.Orc → ℕ) (i : RepIdx)
    (nq : J.Orc → ParamId) (PL PR : Game S J) (hρ : ∀ o, ρ (nq o) = q o)
    (hLok : (PL.reuse q i nq).sideOk nq = true) (hLB : (PL.reuse q i nq).SideB = true)
    (hLd : ∀ o, ((PL.reuse q i nq).oracles.sideDecl? o).isSome = true)
    (hRok : (PR.reuse q i nq).sideOk nq = true) (hRB : (PR.reuse q i nq).SideB = true)
    (hRd : ∀ o, ((PR.reuse q i nq).oracles.sideDecl? o).isSome = true)
    (B : OracleAdv (J.Orc × List (Val S)) (List (Val S)) Bool) :
    KeyedGame.advantage ((PL.reuse q i nq).repl ρ dflt) ((PR.reuse q i nq).repl ρ dflt) B =
      KeyedGame.advantage ((PL.reuse q i nq).sideKeyed ρ dflt)
        ((PR.reuse q i nq).sideKeyed ρ dflt) (B.cap q Prod.fst dflt) := by
  simp only [KeyedGame.advantage]
  rw [Pkg.accept_reuse ρ dflt q i nq PL hLok hLB hρ hLd,
    Pkg.accept_reuse ρ dflt q i nq PR hRok hRB hρ hRd]

/-- **An equivalence of the library from two one-shot games.** The sides at the grade `q` are the
replications of the one-shot games `PL` and `PR` at the call index `i` with the injective
replication parameters `nq`, side packages at every grade that declare every operation; a bound
`bound`, monotone in the grade, on the advantage between the replications at every adversary
within the grade is the bound of the equivalence. `Pkg.advantage_reuse` reads that advantage as
the advantage between the reusable readings. -/
noncomputable def CvEquiv.ofReuse (argTy resTy : J.Orc → List S.Ty) (PL PR : Game S J)
    (i : RepIdx) (nq : J.Orc → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S))
    (hLB : ∀ q, (PL.reuse q i nq).SideB = true)
    (hLd : ∀ o, ((PL.reuse 0 i nq).oracles.sideDecl? o).isSome = true)
    (hRB : ∀ q, (PR.reuse q i nq).SideB = true)
    (hRd : ∀ o, ((PR.reuse 0 i nq).oracles.sideDecl? o).isSome = true)
    (bound : (J.Orc → ℕ) → OracleAdv (J.Orc × List (Val S)) (List (Val S)) Bool → ℝ≥0∞)
    (bound_mono : ∀ B, Monotone fun q => bound q B)
    (adv_le : ∀ (q : J.Orc → ℕ) (ρ : ParamVal), (∀ o, ρ (nq o) = q o) → ∀ B,
      B.IsSlotBound Prod.fst q →
        KeyedGame.advantage ((PL.reuse q i nq).repl ρ dflt) ((PR.reuse q i nq).repl ρ dflt) B ≤
          bound q B) : CvEquiv S where
  Op := J.Orc
  argTy := argTy
  resTy := resTy
  nq := nq
  nq_inj := hnq
  dflt := dflt
  lhs q := PL.reuse q i nq
  rhs q := PR.reuse q i nq
  lhs_eq q := Pkg.reuse_mapOrc q i nq PL
  rhs_eq q := Pkg.reuse_mapOrc q i nq PR
  lhs_side := hLB
  rhs_side := hRB
  lhs_decl := hLd
  rhs_decl := hRd
  bound := bound
  bound_mono := bound_mono
  adv_le := adv_le

section OfReuse

variable (argTy resTy : J.Orc → List S.Ty) (PL PR : Game S J) (i : RepIdx)
  (nq : J.Orc → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S))
  (hLB : ∀ q, (PL.reuse q i nq).SideB = true)
  (hLd : ∀ o, ((PL.reuse 0 i nq).oracles.sideDecl? o).isSome = true)
  (hRB : ∀ q, (PR.reuse q i nq).SideB = true)
  (hRd : ∀ o, ((PR.reuse 0 i nq).oracles.sideDecl? o).isSome = true)
  (bound : (J.Orc → ℕ) → OracleAdv (J.Orc × List (Val S)) (List (Val S)) Bool → ℝ≥0∞)
  (bound_mono : ∀ B, Monotone fun q => bound q B)
  (adv_le : ∀ (q : J.Orc → ℕ) (ρ : ParamVal), (∀ o, ρ (nq o) = q o) → ∀ B,
    B.IsSlotBound Prod.fst q →
      KeyedGame.advantage ((PL.reuse q i nq).repl ρ dflt) ((PR.reuse q i nq).repl ρ dflt) B ≤
        bound q B)

/-- The left side of `CvEquiv.ofReuse` at a grade is the replication of the left game. -/
@[simp] theorem CvEquiv.ofReuse_lhs (q : J.Orc → ℕ) :
    (CvEquiv.ofReuse argTy resTy PL PR i nq hnq dflt hLB hLd hRB hRd bound bound_mono
      adv_le).lhs q = PL.reuse q i nq := rfl

/-- The right side of `CvEquiv.ofReuse` at a grade is the replication of the right game. -/
@[simp] theorem CvEquiv.ofReuse_rhs (q : J.Orc → ℕ) :
    (CvEquiv.ofReuse argTy resTy PL PR i nq hnq dflt hLB hLd hRB hRd bound bound_mono
      adv_le).rhs q = PR.reuse q i nq := rfl

/-- The bound of `CvEquiv.ofReuse`. -/
@[simp] theorem CvEquiv.ofReuse_bound :
    (CvEquiv.ofReuse argTy resTy PL PR i nq hnq dflt hLB hLd hRB hRd bound bound_mono
      adv_le).bound = bound := rfl

end OfReuse

/-! ## The one-shot game of a stateless side -/

section SideGame

variable {Op : Type} [DecidableEq Op]

/-- The one-shot oracle set of a side over the operations `ops`: for each operation a declaration
returning the returned terms of the side, its arguments read at the call index `0`. -/
def Side.oneShot (s : Side S Op) (argTy : Op → List S.Ty) :
    List Op → OSet S (ImpSig.empty S) (slotIface S Op fun _ => 1)
  | [] => .nil
  | o :: os => .par (.decl o (s.argDecl argTy o) (.ret (s.retTerms o) 0)) (Side.oneShot s argTy os)

/-- **The one-shot game of a side**: the keys of the side as the draws of the first activation
and the one-shot oracle set over the operations `ops`. -/
def Side.game (s : Side S Op) (ops : List Op) (argTy : Op → List S.Ty) :
    Game S (slotIface S Op fun _ => 1) where
  init := s.keys
  cells := []
  oracles := s.oneShot argTy ops
  sites := []

/-- The replication of the one-shot oracle set of a side is the oracle set of its package. -/
theorem Side.reuse_oneShot (s : Side S Op) (argTy : Op → List S.Ty) (q : Op → ℕ)
    (nq : Op → ParamId) : ∀ ops : List Op, (s.oneShot argTy ops).reuse q 0 nq = s.oset argTy nq q ops
  | [] => rfl
  | o :: os => by
    simp only [Side.oneShot, OSet.reuse, Side.oset, Side.reuse_oneShot s argTy q nq os]

/-- **The replication of the one-shot game of a side is the package of the side**
(`Side.toPkg`). -/
theorem Side.reuse_game (s : Side S Op) (ops : List Op) (argTy : Op → List S.Ty) (q : Op → ℕ)
    (nq : Op → ParamId) : (s.game ops argTy).reuse q 0 nq = s.toPkg ops argTy nq q := by
  simp only [Side.game, Pkg.reuse, Side.toPkg, List.map_nil, Side.reuse_oneShot]

/-- **An equivalence of stateless sides as an equivalence of side packages**: `CvEquiv.ofReuse` of
the one-shot games of the sides `l` and `r` over the operations `ops`, which list every
operation, under the side conditions `Side.toPkgOk`, with the injective replication parameters
`nq`; the bound is `bound` at every grade, a bound on the advantage between the keyed games of
the sides. -/
noncomputable def CvEquiv.ofSides (argTy resTy : Op → List S.Ty) (l r : Side S Op)
    (ops : List Op) (hops : ∀ o, o ∈ ops) (nq : Op → ParamId) (hnq : Function.Injective nq)
    (dflt : List (Val S)) (hl : l.toPkgOk ops = true) (hr : r.toPkgOk ops = true)
    (bound : OracleAdv (Op × List (Val S)) (List (Val S)) Bool → ℝ≥0∞)
    (adv_le : ∀ B, KeyedGame.advantage l.keyed r.keyed B ≤ bound B) : CvEquiv S :=
  CvEquiv.ofReuse (J := slotIface S Op fun _ => 1) argTy resTy (l.game ops argTy)
    (r.game ops argTy) 0 nq hnq dflt
    (fun q => by rw [Side.reuse_game]; exact l.sideB_toPkg ops argTy nq q hl)
    (fun o => by rw [Side.reuse_game]; exact l.sideDecl?_oset argTy nq 0 o ops (hops o))
    (fun q => by rw [Side.reuse_game]; exact r.sideB_toPkg ops argTy nq q hr)
    (fun o => by rw [Side.reuse_game]; exact r.sideDecl?_oset argTy nq 0 o ops (hops o))
    (fun _ B => bound B) (fun _ => monotone_const)
    (fun q ρ hρ B hB => by
      have hρ' : ∀ o, q o ≤ ρ (nq o) := fun o => (hρ o).ge
      rw [Side.reuse_game, Side.reuse_game]
      simp only [KeyedGame.advantage]
      rw [l.accept_toPkg ops argTy nq q ρ hρ' hops hl dflt B hB,
        r.accept_toPkg ops argTy nq q ρ hρ' hops hr dflt B hB]
      exact adv_le B)

end SideGame

end CatCrypt.GameLang

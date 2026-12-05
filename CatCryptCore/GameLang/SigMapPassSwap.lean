/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.SigMapPass
public import CatCryptCore.GameLang.Pass.ReorderReqs
public import CatCryptCore.GameLang.Pass.SplitDrawStep
public import CatCryptCore.GameLang.Pass.SimplifyDefMapSig
public import CatCryptCore.GameLang.Pass.SimplifySoundTyped

/-!
# `swap`, `insertAssign` and the required orders along a signature map

The passes `swap` and `insertAssign` commute with a signature map that is injective on games: the
subbody at a path, its replacement and the exchange of two instructions are preserved by the map,
and both passes compare a package with its result, which the injectivity transfers
(`swap_mapSig`, `insertAssign_mapSig`). The orders of the required arrays of the `find`s of a
package are unchanged by the map (`Pkg.reqOrders_mapSig`).

## Main results

* `Body.swapAt_mapSig`, `swap_mapSig`, `Step.mapsTo_swap` — `swap` along a signature map.
* `Pkg.at?_mapSig`, `Pkg.replace_mapSig`, `insertAssign_mapSig`, `Step.mapsTo_insertAssign` —
  `insertAssign` along a signature map.
* `Pkg.reqOrders_mapSig` — the orders of the required arrays along a signature map.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S S' : CvSig} (m : CvSig.Map S S') {Imp : ImpSig S} {Imp' : ImpSig S'}
  (mi : ImpSig.Map m Imp Imp')

/-! ## Continuations of a body along a signature map -/

/-- The number of branches of a `find` along a signature map. -/
theorem Branches.length_mapSig : ∀ bs : Branches S Imp, (bs.mapSig m mi).length = bs.length
  | .nil => rfl
  | .cons _ _ _ _ rest => by
    simp only [Branches.mapSig, Branches.length, Branches.length_mapSig rest]

/-- The `n`-th branch body of a `find` along a signature map. -/
theorem Branches.child?_mapSig :
    ∀ (bs : Branches S Imp) (n : ℕ),
      (bs.mapSig m mi).child? n = (bs.child? n).map (Body.mapSig m mi)
  | .nil, _ => rfl
  | .cons .., 0 => rfl
  | .cons _ _ _ _ rest, n + 1 => by
    simp only [Branches.mapSig, Branches.child?, Branches.child?_mapSig rest n]

/-- Replacing the `n`-th branch body along a signature map. -/
theorem Branches.setChild_mapSig :
    ∀ (bs : Branches S Imp) (n : ℕ) (c : Body S Imp),
      (bs.mapSig m mi).setChild n (c.mapSig m mi) = (bs.setChild n c).mapSig m mi
  | .nil, _, _ => rfl
  | .cons .., 0, _ => rfl
  | .cons _ _ _ _ rest, n + 1, c => by
    simp only [Branches.mapSig, Branches.setChild, Branches.setChild_mapSig rest n c]

/-- The `n`-th continuation of a body along a signature map. -/
theorem Body.child?_mapSig (b : Body S Imp) (n : ℕ) :
    (b.mapSig m mi).child? n = (b.child? n).map (Body.mapSig m mi) := by
  cases b <;> rcases n with _ | _ | n <;>
    simp [Body.mapSig, Body.child?, Branches.length_mapSig, Branches.child?_mapSig]
  all_goals split_ifs <;> rfl

/-- Replacing the `n`-th continuation of a body along a signature map. -/
theorem Body.setChild_mapSig (b : Body S Imp) (n : ℕ) (c : Body S Imp) :
    (b.mapSig m mi).setChild n (c.mapSig m mi) = (b.setChild n c).mapSig m mi := by
  cases b <;> rcases n with _ | _ | n <;>
    simp [Body.mapSig, Body.setChild, Branches.length_mapSig, Branches.setChild_mapSig]
  all_goals split_ifs <;> rfl

/-! ## `swap` -/

/-- The exchange of the first two instructions of a body along a signature map. -/
theorem Body.swapHead_mapSig (b : Body S Imp) :
    (b.mapSig m mi).swapHead = b.swapHead.map (Body.mapSig m mi) := by
  cases b with
  | sample x t k =>
    cases k with
    | sample y u k => by_cases h : x = y <;> simp [Body.swapHead, Body.mapSig, h]
    | _ => simp [Body.swapHead, Body.mapSig, Exp.occurs_mapSig]
  | assign x e k => cases k <;> simp [Body.swapHead, Body.mapSig, Exp.occurs_mapSig]
  | _ => rfl

/-- The exchange at a path along a signature map. -/
theorem Body.swapAt_mapSig (p : Path) :
    ∀ b : Body S Imp, (b.mapSig m mi).swapAt p = (b.swapAt p).mapSig m mi := by
  induction p with
  | nil => intro b; exact tryNode_mapSig m mi (Body.swapHead_mapSig m mi) b
  | cons n p ih =>
    intro b
    simp only [Body.swapAt, Body.child?_mapSig]
    cases hc : b.child? n with
    | none => rfl
    | some c => simp only [Option.map_some, ih c, Body.setChild_mapSig]

variable {I I' : CvIface} (mo : I.Orc → I'.Orc)

section Inj

variable (hinj : Function.Injective (Pkg.mapSig m mi mo : Pkg S Imp I → Pkg S' Imp' I'))
include hinj

/-- **`swap` along a signature map** that is injective on packages. -/
theorem swap_mapSig (p : Path) (P : Pkg S Imp I) :
    GameLang.swap p (P.mapSig m mi mo) = (GameLang.swap p P).map (Pkg.mapSig m mi mo) := by
  have h : (P.mapSig m mi mo).mapBody (Body.swapAt p) =
      (P.mapBody (Body.swapAt p)).mapSig m mi mo :=
    Pkg.mapBody_mapSig m mi mo _ _ (Body.swapAt_mapSig m mi p) P
  unfold GameLang.swap
  simp only [h, hinj.eq_iff]
  split_ifs <;> rfl

end Inj

/-! ## `insertAssign` -/

/-- The subbody at a path along a signature map. -/
theorem Body.at?_mapSig (p : Path) :
    ∀ b : Body S Imp, (b.mapSig m mi).at? p = (b.at? p).map (Body.mapSig m mi) := by
  induction p with
  | nil => intro b; rfl
  | cons n p ih =>
    intro b
    simp only [Body.at?, Body.child?_mapSig]
    cases b.child? n <;> simp [ih]

/-- The replacement of the subbody at a path along a signature map. -/
theorem Body.replace_mapSig (p : Path) :
    ∀ b c : Body S Imp,
      (b.mapSig m mi).replace p (c.mapSig m mi) = (b.replace p c).mapSig m mi := by
  induction p with
  | nil => intro b c; rfl
  | cons n p ih =>
    intro b c
    simp only [Body.replace, Body.child?_mapSig]
    cases hc : b.child? n with
    | none => rfl
    | some d => simp only [Option.map_some, ih d c, Body.setChild_mapSig]

/-- The subbody at a path of an oracle set along a signature map. -/
theorem OSet.at?_mapSig :
    ∀ (Q : OSet S Imp I) (p : Path),
      (Q.mapSig m mi mo).at? p = (Q.at? p).map (Body.mapSig m mi)
  | .nil, _ => rfl
  | .par Q₁ Q₂, p => by
    rcases p with _ | ⟨_ | _ | n, p⟩ <;>
      simp [OSet.mapSig, OSet.at?, OSet.at?_mapSig]
  | .repl _ _ Q, p => by
    rcases p with _ | ⟨_ | n, p⟩ <;> simp [OSet.mapSig, OSet.at?, OSet.at?_mapSig]
  | .decl _ _ b _, p => by simp [OSet.mapSig, OSet.at?, Body.at?_mapSig]

/-- The replacement of the subbody at a path of an oracle set along a signature map. -/
theorem OSet.replace_mapSig :
    ∀ (Q : OSet S Imp I) (p : Path) (c : Body S Imp),
      (Q.mapSig m mi mo).replace p (c.mapSig m mi) = (Q.replace p c).mapSig m mi mo
  | .nil, _, _ => rfl
  | .par Q₁ Q₂, p, c => by
    rcases p with _ | ⟨_ | _ | n, p⟩ <;>
      simp [OSet.mapSig, OSet.replace, OSet.replace_mapSig]
  | .repl _ _ Q, p, c => by
    rcases p with _ | ⟨_ | n, p⟩ <;> simp [OSet.mapSig, OSet.replace, OSet.replace_mapSig]
  | .decl _ _ b _, p, c => by simp [OSet.mapSig, OSet.replace, Body.replace_mapSig]

/-- The oracle set of a site of a package along a signature map. -/
theorem Pkg.oset?_mapSig' (P : Pkg S Imp I) (st : Option Site) :
    (P.mapSig m mi mo).oset? st = (P.oset? st).map (OSet.mapSig m mi mo) := by
  cases st with
  | none => rfl
  | some n =>
    simp only [Pkg.oset?, Pkg.mapSig, List.find?_map, Option.map_map]
    rfl

/-- The subbody at a path of a site of a package along a signature map. -/
theorem Pkg.at?_mapSig (P : Pkg S Imp I) (s : Option Site) (p : Path) :
    (P.mapSig m mi mo).at? s p = (P.at? s p).map (Body.mapSig m mi) := by
  simp only [Pkg.at?, Pkg.oset?_mapSig', Option.bind_map, Function.comp_def, OSet.at?_mapSig]
  cases P.oset? s <;> rfl

/-- The replacement of the subbody at a path of a site of a package along a signature map. -/
theorem Pkg.replace_mapSig (P : Pkg S Imp I) (s : Option Site) (p : Path) (c : Body S Imp) :
    (P.mapSig m mi mo).replace s p (c.mapSig m mi) = (P.replace s p c).mapSig m mi mo := by
  cases s with
  | none => simp [Pkg.replace, Pkg.mapSig, OSet.replace_mapSig]
  | some s =>
    simp only [Pkg.replace, Pkg.mapSig, List.map_map, Function.comp_def]
    congr 2
    funext e
    split_ifs <;> simp [OSet.replace_mapSig]

section InjIns

variable (hinj : Function.Injective (Pkg.mapSig m mi mo : Pkg S Imp I → Pkg S' Imp' I'))
include hinj

/-- **`insertAssign` along a signature map** that is injective on packages. -/
theorem insertAssign_mapSig (s : Option Site) (p : Path) (x : Var) (M : Exp S)
    (P : Pkg S Imp I) :
    insertAssign s p x (M.mapSig m) (P.mapSig m mi mo) =
      (insertAssign s p x M P).map (Pkg.mapSig m mi mo) := by
  unfold insertAssign
  rw [Pkg.at?_mapSig]
  cases hb : P.at? s p with
  | none => rfl
  | some b =>
    simp only [Option.map_some]
    have h1 : (P.mapSig m mi mo).replace s p (.assign x (M.mapSig m) (b.mapSig m mi)) =
        (P.replace s p (.assign x M b)).mapSig m mi mo :=
      Pkg.replace_mapSig m mi mo P s p (.assign x M b)
    rw [h1, dropDead_mapSig m mi mo hinj]
    cases hd : dropDead [x] (P.replace s p (.assign x M b)) with
    | none => simp
    | some Q => simp [hinj.eq_iff]

end InjIns

section Steps

variable {Sd : Exp S → Exp S → PathFacts S → Prop} {Sd' : Exp S' → Exp S' → PathFacts S' → Prop}
  {I I' : CvIface} (mo : I.Orc → I'.Orc)

/-- `swap` as a step along a signature map that is injective on games. -/
theorem Step.mapsTo_swap
    (hinj : Function.Injective
      (Pkg.mapSig m (ImpSig.Map.empty m) mo : Game S I → Game S' I'))
    (p : Path) :
    Step.MapsTo (Sd := Sd) (Sd' := Sd') m mo (.swap p) (.swap p) := by
  intro G G' h
  simp only [Step.pass] at h ⊢
  rw [swap_mapSig m _ mo hinj, h]
  rfl

/-- `insertAssign` as a step along a signature map that is injective on games. -/
theorem Step.mapsTo_insertAssign
    (hinj : Function.Injective
      (Pkg.mapSig m (ImpSig.Map.empty m) mo : Game S I → Game S' I'))
    (s : Option Site) (p : Path) (x : Var) (M : Exp S) :
    Step.MapsTo (Sd := Sd) (Sd' := Sd') m mo (.insertAssign s p x M)
      (.insertAssign s p x (M.mapSig m)) := by
  intro G G' h
  simp only [Step.pass] at h ⊢
  rw [insertAssign_mapSig m _ mo hinj, h]
  rfl

/-- `splitDraw` as a step along a signature map, at splits whose symbols are mapped
(`splitDraw_mapSig`). -/
theorem Step.mapsTo_splitDraw_typed (Y : Lib.SplitSyms S) (Y' : Lib.SplitSyms S')
    (hty : Y'.tupTy = m.ty Y.tupTy) (hts : Y'.ts = Y.ts.map m.ty)
    (hf : Y'.tupleFn = m.fn Y.tupleFn) (x : Var) (xs : List Var) :
    Step.MapsTo (Sd := Rule.SoundTyped) (Sd' := Rule.SoundTyped) m mo (.splitDraw Y x xs)
      (.splitDraw Y' x xs) :=
  Step.mapsTo_cert m mo fun G G' hp => by
    have h' : GameLang.splitDraw Y x xs G = some G' := hp
    change GameLang.splitDraw Y' x xs _ = _
    rw [splitDraw_mapSig m _ mo Y Y' hty hts hf, h']
    rfl

end Steps

/-! ## The orders of the required arrays -/

mutual

/-- The orders of the required arrays of a body along a signature map. -/
theorem Body.reqOrders_mapSig : ∀ b : Body S Imp, (b.mapSig m mi).reqOrders = b.reqOrders
  | .ret .. | .yield | .abort _ => rfl
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k
  | .call _ _ _ k => by simp only [Body.mapSig, Body.reqOrders, Body.reqOrders_mapSig k]
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.reqOrders, Body.reqOrders_mapSig k₁, Body.reqOrders_mapSig k₂]
  | .find bs k => by
    simp only [Body.mapSig, Body.reqOrders, Branches.reqOrders_mapSig bs, Body.reqOrders_mapSig k]

/-- The orders of the required arrays of branches along a signature map. -/
theorem Branches.reqOrders_mapSig :
    ∀ bs : Branches S Imp, (bs.mapSig m mi).reqOrders = bs.reqOrders
  | .nil => rfl
  | .cons _ defd _ k rest => by
    simp only [Branches.mapSig, Branches.reqOrders, Facts.mapSig, mapFact, List.map_map,
      Function.comp_def, Body.reqOrders_mapSig k, Branches.reqOrders_mapSig rest]

end

/-- The orders of the required arrays along a signature map. -/
theorem Pkg.reqOrders_mapSig (G : Game S I) :
    Pkg.reqOrders (G.mapSig m (ImpSig.Map.empty m) mo) = Pkg.reqOrders G := by
  simp only [Pkg.reqOrders, Pkg.declCurs_mapSig, List.flatMap_map, mapDecl,
    Body.reqOrders_mapSig]

end CatCrypt.GameLang

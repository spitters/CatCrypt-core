/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.RemoveAssignArg
public import CatCryptCore.GameLang.Pass.SwapOver

/-!
# Reordering the required arrays of a `find`

The condition of a branch of a `find` checks each of its required arrays (`FindBr.holds`, a
`List.all`), so its value does not depend on the order of the list. The pass `reorderReqs O`
sorts the required arrays of each branch by the first order of `O` whose variables are a
permutation of the required variables of the branch, and leaves the branch when there is none.
`Pkg.reqOrders T` collects the orders of the branches of a target game `T`, so that the pass
brings the lists of a game to the orders of `T` before an exact hop to `T`.

The images have the runs of the bodies against every oracle (`Body.LEqOver`), so the pass is sound
at distance `0` for games and over every keyed game of the imports.

## Main definitions

* `reqSort` — a list of required arrays sorted by the first matching order.
* `Branches.reorderReqs`, `Body.reqNode` — the node map at a `find`.
* `Body.reqOrders`, `Pkg.reqOrders` — the orders of the branches of a body, of a package.
* `reorderReqs`, `PassCert.reorderReqs`, `Step.reorderReqs` — the pass, certificate and step.
* `Seq.hopTo` — the steps `reorderReqs` at the orders of a game `G'`, then the exact hop to `G'`.

## Main results

* `FindBr.holds_reqSort`, `FindQ.dist_reorderReqs` — the conditions and the `find` draw alike.
* `Body.leqOver_reorderReqs` — the bodies have equal runs against every oracle.
* `reorderReqs_sound`, `reorderReqs_sound_over` — soundness at distance `0`.
* `Seq.eq_of_run_hopTo`, `Seq.bound_hopTo`, `Seq.hopTo_sound` — the hop reaches `G'` at
  bound `0`.
* `reorderReqs_mapSig`, `Step.mapsTo_reorderReqs` — along a signature map.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## The sorted lists -/

/-- Insertion of `a` before the first element whose key is at least that of `a`. Defined here,
not through Mathlib's `List.insertionSort`, whose body the kernel of an importing module does
not see, so that the pass reduces under `decide +kernel`. -/
def reqIns {α : Type} (k : α → ℕ) (a : α) : List α → List α
  | [] => [a]
  | b :: l => if k a ≤ k b then a :: b :: l else b :: reqIns k a l

/-- Insertion sort by the key `k`. -/
def reqSortBy {α : Type} (k : α → ℕ) : List α → List α
  | [] => []
  | a :: l => reqIns k a (reqSortBy k l)

theorem reqIns_perm {α : Type} (k : α → ℕ) (a : α) : ∀ l : List α, (reqIns k a l).Perm (a :: l)
  | [] => .refl _
  | b :: l => by
    unfold reqIns
    split
    · exact .refl _
    · exact ((reqIns_perm k a l).cons b).trans (.swap a b l)

theorem reqSortBy_perm {α : Type} (k : α → ℕ) : ∀ l : List α, (reqSortBy k l).Perm l
  | [] => .refl _
  | a :: l => (reqIns_perm k a _).trans ((reqSortBy_perm k l).cons a)

theorem reqIns_map {α β : Type} (k : α → ℕ) (k' : β → ℕ) (f : α → β)
    (hk : ∀ x, k' (f x) = k x) (a : α) :
    ∀ l : List α, (reqIns k a l).map f = reqIns k' (f a) (l.map f)
  | [] => rfl
  | b :: l => by
    by_cases h : k a ≤ k b <;> simp [reqIns, h, hk, reqIns_map k k' f hk a l]

theorem reqSortBy_map {α β : Type} (k : α → ℕ) (k' : β → ℕ) (f : α → β)
    (hk : ∀ x, k' (f x) = k x) : ∀ l : List α, (reqSortBy k l).map f = reqSortBy k' (l.map f)
  | [] => rfl
  | a :: l => by simp [reqSortBy, reqIns_map k k' f hk, reqSortBy_map k k' f hk l]

/-- The required arrays `defd` sorted by the position of their variables in the first order of
`O` that is a permutation of the required variables; `defd` when there is none. -/
def reqSort (O : List (List Var)) (defd : List (Var × List (Exp S))) :
    List (Var × List (Exp S)) :=
  match O.find? fun o => decide (o.Perm (defd.map Prod.fst)) with
  | some o => reqSortBy (fun a => o.idxOf a.1) defd
  | none => defd

/-- `reqSort` returns a permutation of its list. -/
theorem reqSort_perm (O : List (List Var)) (defd : List (Var × List (Exp S))) :
    (reqSort O defd).Perm defd := by
  unfold reqSort
  split
  · exact reqSortBy_perm _ _
  · exact List.Perm.refl _

/-- The condition of a branch holds alike with its required arrays sorted. -/
theorem FindBr.holds_reqSort (O : List (List Var)) (m : Mem S) (ι : IdxEnv) (br : FindBr S)
    (vs : List ℕ) :
    FindBr.holds m ι (br.1, reqSort O br.2.1, br.2.2) vs = br.holds m ι vs := by
  simp only [FindBr.holds, (reqSort_perm O br.2.1).all_eq]

/-! ## The node map -/

/-- The branches of a `find` with the required arrays of each branch sorted by `reqSort O`. -/
def Branches.reorderReqs (O : List (List Var)) : Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd c k rest => .cons us (reqSort O defd) c k (Branches.reorderReqs O rest)

/-- The node map of the pass: a `find` with its branches reordered. -/
def Body.reqNode (O : List (List Var)) : Body S Imp → Option (Body S Imp)
  | .find bs k => some (.find (Branches.reorderReqs O bs) k)
  | _ => none

/-- `Branches.reorderReqs` sorts the required arrays of each branch condition. -/
theorem Branches.query_reorderReqs (O : List (List Var)) :
    ∀ bs : Branches S Imp, (Branches.reorderReqs O bs).query =
      bs.query.map fun br => (br.1, reqSort O br.2.1, br.2.2)
  | .nil => rfl
  | .cons us defd c k rest => by
    simp only [Branches.reorderReqs, Branches.query, List.map_cons,
      Branches.query_reorderReqs O rest]

/-- `Branches.reorderReqs` keeps the index variables of the branches. -/
theorem Branches.vars_reorderReqs (O : List (List Var)) (bs : Branches S Imp) (j : ℕ) :
    (Branches.reorderReqs O bs).vars j = bs.vars j := by
  unfold Branches.vars
  rw [Branches.query_reorderReqs, List.getElem?_map]
  cases bs.query[j]? <;> rfl

/-- `Branches.reorderReqs` keeps the bodies of the branches. -/
theorem Branches.lowerAt_reorderReqs (ρ : ParamVal) (ι : IdxEnv) (O : List (List Var)) :
    ∀ (bs : Branches S Imp) (j : ℕ),
      Branches.lowerAt ρ ι (Branches.reorderReqs O bs) j = Branches.lowerAt ρ ι bs j
  | .nil, _ => rfl
  | .cons _ _ _ _ _, 0 => rfl
  | .cons _ _ _ _ rest, j + 1 => Branches.lowerAt_reorderReqs ρ ι O rest j

/-- **The `find` with its required arrays sorted draws alike.** -/
theorem FindQ.dist_reorderReqs (ρ : ParamVal) (O : List (List Var)) (q : FindQ S) (m : Mem S)
    (ι : IdxEnv) :
    FindQ.dist ρ (q.map fun br => (br.1, reqSort O br.2.1, br.2.2)) m ι = q.dist ρ m ι := by
  refine FindQ.dist_congr_holds ρ _ _ m m ι (by simp [List.map_map, Function.comp_def])
    fun j br br' h₁ h₂ vs => ?_
  rw [List.getElem?_map, h₂, Option.map_some, Option.some.injEq] at h₁
  subst h₁
  exact FindBr.holds_reqSort O m ι br' vs

section Leq

variable {ρ : ParamVal}

/-- Equal runs of the continuation of `find`s that draw alike at every memory. -/
theorem ProgEqOver.liftBind_find_dist {τ : Type} {O : τ → Imp.Q → PMF (Imp.A × τ)} {α : Type}
    {q q' : FindQ S} (ι : IdxEnv) (hq : ∀ m, q.dist ρ m ι = q'.dist ρ m ι)
    {k k' : Option (ℕ × List ℕ) → Prog S Imp α} (h : ∀ r, ProgEqOver ρ O (k r) (k' r)) :
    ProgEqOver ρ O (.liftBind (CvOp.find q ι) k) (.liftBind (CvOp.find q' ι) k') := by
  refine ProgEqOver.trans (q := .liftBind (CvOp.find q' ι) k) (fun s u => ?_)
    (ProgEqOver.liftBind _ h)
  simp only [Prog.run, memH]
  rw [hq]
  rfl

/-- **A `find` and the `find` with its branches reordered have equal runs against every
oracle.** -/
theorem Body.leqOver_find_reorderReqs (O : List (List Var)) (bs : Branches S Imp)
    (k : Body S Imp) :
    Body.LEqOver ρ (.find bs k) (.find (Branches.reorderReqs O bs) k) := by
  intro τ Or ι
  refine ProgEqOver.liftBind_find_dist ι (fun m => ?_) fun r => ?_
  · rw [Branches.query_reorderReqs]
    exact (FindQ.dist_reorderReqs ρ O _ m ι).symm
  · cases r with
    | none => exact ProgEqOver.refl _
    | some jv =>
      exact ProgEqOver.liftBind_write _ (by rw [Branches.vars_reorderReqs])
        (by rw [Branches.lowerAt_reorderReqs]; exact ProgEqOver.refl _)

/-- **`Body.rw (Body.reqNode O)` keeps the runs against every oracle.** -/
theorem Body.leqOver_reorderReqs (O : List (List Var)) (b : Body S Imp) :
    Body.LEqOver ρ b (b.rw (Body.reqNode O)) :=
  Body.leqOver_rw (fun b b' h => by
    cases b <;> simp only [Body.reqNode, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact Body.leqOver_find_reorderReqs O _ _) b

end Leq

/-! ## The pass -/

mutual

/-- The orders of the required variables of the branches of the `find`s of a body. -/
def Body.reqOrders : Body S Imp → List (List Var)
  | .ret _ _ | .yield | .abort _ => []
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k
  | .call _ _ _ k => k.reqOrders
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.reqOrders ++ k₂.reqOrders
  | .find bs k => Branches.reqOrders bs ++ k.reqOrders

/-- The orders of the required variables of branches and of the `find`s of their bodies. -/
def Branches.reqOrders : Branches S Imp → List (List Var)
  | .nil => []
  | .cons _ defd _ k rest => defd.map Prod.fst :: (k.reqOrders ++ Branches.reqOrders rest)

end

/-- The orders of the required variables of the branches of the `find`s of a package. -/
def Pkg.reqOrders (P : Pkg S Imp I) : List (List Var) :=
  P.declCurs.flatMap fun dc => dc.1.2.2.reqOrders

/-- **The pass `reorderReqs O`**: the required arrays of each branch of a `find` sorted by the
first order of `O` that is a permutation of its required variables. -/
def reorderReqs (O : List (List Var)) (P : Pkg S Imp I) : Pkg S Imp I :=
  P.mapBody (Body.rw (Body.reqNode O))

/-- **Soundness of `reorderReqs`** at bound `0`. -/
theorem reorderReqs_sound (ρ : ParamVal) (enc : ExportEnc S I) (O : List (List Var))
    (G : Game S I) :
    Realizes (G.game ρ enc).sys ((reorderReqs O G).game ρ enc).sys fun _ _ => 0 :=
  Pkg.realizes_of_leq ρ enc G _ fun b ι s => Body.leqOver_reorderReqs O b (noOracle Unit) ι s ()

/-- **Soundness of `reorderReqs` over imports.** A package and the package `reorderReqs O`
returns realize each other at distance `0` over every keyed game `K` of the imports. -/
theorem reorderReqs_sound_over (ρ : ParamVal) (enc : ExportEnc S I) (O : List (List Var))
    (P : Pkg S Imp I) (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) ((reorderReqs O P).sysOver ρ enc K) fun _ _ => 0 :=
  P.realizes_sysOver_of_leqOver ρ enc _ (Body.leqOver_reorderReqs O) K

/-- The certified pass of `reorderReqs O`: no hypothesis, bound `0`. -/
def PassCert.reorderReqs (O : List (List Var)) : PassCert S I where
  pass G := some (GameLang.reorderReqs O G)
  Hyp _ _ _ := True
  bound _ _ _ _ _ := 0
  sound ρ enc _ _ _ _ hs := by
    cases hs
    exact reorderReqs_sound ρ enc O _

/-- **The step `reorderReqs O`.** -/
def Step.reorderReqs {Sd : Exp S → Exp S → PathFacts S → Prop} (O : List (List Var)) :
    Step S I Sd :=
  .cert (.reorderReqs O)

/-- **The hop to a game `G'` up to the order of required arrays**: `reorderReqs` at the orders
of `G'`, then the exact hop to `G'`. -/
def Seq.hopTo {Sd : Exp S → Exp S → PathFacts S → Prop} (G' : Game S I) :
    List (Step S I Sd) :=
  [.reorderReqs (Pkg.reqOrders G'), .exactHop G']

/-- The game `Seq.hopTo G'` returns is `G'`. -/
theorem Seq.eq_of_run_hopTo {Sd : Exp S → Exp S → PathFacts S → Prop} {G G' G'' : Game S I}
    (h : Seq.run (Seq.hopTo (Sd := Sd) G') G = some G'') : G'' = G' := by
  simp only [Seq.hopTo, Seq.run, Option.bind_eq_some_iff] at h
  obtain ⟨G₁, -, G₂, h₂, h₃⟩ := h
  cases h₃
  have hp := (Step.run_eq_some h₂).1
  simp only [Step.pass] at hp
  split_ifs at hp
  exact (Option.some.inj hp).symm

/-- The bound of `Seq.hopTo G'` is `0`. -/
theorem Seq.bound_hopTo {Sd : Exp S → Exp S → PathFacts S → Prop} (ρ : ParamVal)
    (enc : ExportEnc S I) (G G' : Game S I) :
    Seq.bound ρ enc (Seq.hopTo (Sd := Sd) G') G = fun _ _ => 0 := by
  simp only [Seq.hopTo, Seq.bound]
  cases (Step.reorderReqs (Sd := Sd) (Pkg.reqOrders G')).run G with
  | none => rfl
  | some G₁ =>
    funext ζ Z
    simp only [Step.bound, Step.reorderReqs, PassCert.reorderReqs, add_zero, zero_add]
    rcases (Step.exactHop (Sd := Sd) G').run G₁ with _ | G₂ <;> simp only

/-- **Soundness of `Seq.hopTo`** at bound `0`: a well-formed game and the game `G'` the hop
reaches realize each other, under the hypotheses of the two steps. -/
theorem Seq.hopTo_sound (ρ : ParamVal) (enc : ExportEnc S I) {G G' : Game S I} (hG : G.WF)
    (hH : Seq.Hyp ρ enc (Seq.hopTo (Sd := Rule.Valid) G') G)
    (h : Seq.run (Seq.hopTo (Sd := Rule.Valid) G') G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  have hs := Seq.sound ρ enc _ hG hH h
  rwa [Seq.bound_hopTo] at hs

/-! ## Along a signature map -/

section Maps

variable {S' : CvSig} (m : CvSig.Map S S') {Imp' : ImpSig S'} (mi : ImpSig.Map m Imp Imp')

/-- `reqSort` along a signature map. -/
theorem reqSort_mapSig (O : List (List Var)) (defd : List (Var × List (Exp S))) :
    reqSort O (Facts.mapSig m defd) = Facts.mapSig m (reqSort O defd) := by
  have hf : (Facts.mapSig m defd).map Prod.fst = defd.map Prod.fst := by
    simp [Facts.mapSig, mapFact, List.map_map, Function.comp_def]
  unfold reqSort
  rw [hf]
  split
  · unfold Facts.mapSig
    exact (reqSortBy_map _ _ (mapFact m) (fun _ => rfl) defd).symm
  · rfl

/-- `Branches.reorderReqs` along a signature map. -/
theorem Branches.reorderReqs_mapSig (O : List (List Var)) :
    ∀ bs : Branches S Imp,
      Branches.reorderReqs O (bs.mapSig m mi) = (Branches.reorderReqs O bs).mapSig m mi
  | .nil => rfl
  | .cons _ _ _ _ rest => by
    simp only [Branches.mapSig, Branches.reorderReqs, reqSort_mapSig,
      Branches.reorderReqs_mapSig O rest]

/-- `Body.reqNode` along a signature map. -/
theorem Body.reqNode_mapSig (O : List (List Var)) (b : Body S Imp) :
    Body.reqNode O (b.mapSig m mi) = (Body.reqNode O b).map (Body.mapSig m mi) := by
  cases b <;> simp [Body.mapSig, Body.reqNode, Branches.reorderReqs_mapSig]

variable {I' : CvIface} (mo : I.Orc → I'.Orc)

/-- `reorderReqs` along a signature map. -/
theorem reorderReqs_mapSig (O : List (List Var)) (P : Pkg S Imp I) :
    reorderReqs O (P.mapSig m mi mo) = (reorderReqs O P).mapSig m mi mo :=
  Pkg.mapBody_mapSig m mi mo _ _ (Body.rw_mapSig m mi (Body.reqNode_mapSig m mi O)) P

variable {Sd : Exp S → Exp S → PathFacts S → Prop} {Sd' : Exp S' → Exp S' → PathFacts S' → Prop}

/-- `reorderReqs` as a step along a signature map. -/
theorem Step.mapsTo_reorderReqs (O : List (List Var)) :
    Step.MapsTo (Sd := Sd) (Sd' := Sd') m mo (.reorderReqs O) (.reorderReqs O) :=
  Step.mapsTo_cert m mo fun G G' h => by
    have h' : some (GameLang.reorderReqs O G) = some G' := h
    change some (GameLang.reorderReqs O _) = _
    rw [reorderReqs_mapSig m _ mo, ← Option.some.inj h']

end Maps

end CatCrypt.GameLang

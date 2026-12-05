/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Runs

/-!
# Monotone cells of the game language

A syntactic check that designated cells of a package only grow along a preorder: every write
`setCell c M` to a designated cell `c` is an insertion into the cell (a function symbol applied
to arguments one of which is the term `cell c`, at a position whose law states that the result
is above that argument, as for an insertion into a set or a union with it), a constant at the top
of the preorder (a flag set to true), or the cell itself. The check is sound for the lowering:
every `setCell` effect of a run of a checked body writes a value above the current value of the
cell, and a run of a checked body ends with every designated cell above its value at the start.

## Main results

* `MonoSpec` — the designated cells, a preorder per cell, and the function symbols that may write
  each cell, with their laws.
* `MonoSpec.writeOk`, `Body.monoB`, `Branches.monoB`, `Pkg.monoB` — the check.
* `MonoSpec.writeOk_le` — a checked write evaluates above the current value of the cell.
* `CvOp.CellMono` — the effect predicate: a `setCell` of a designated cell writes a value above
  its current value.
* `Body.lower_cellMono` — every effect of a run of a checked body satisfies `CvOp.CellMono`.
* `MonoSpec.MemLe` — the preorder of memories induced by the designated cells (an `IsPreorder`).
* `memH_memLe`, `Prog.run_memLe`, `Body.run_memLe` — the memory after a run is above the memory
  before it.
* `MonoSpec.Stable`, `MonoSpec.stable_cell`, `Body.run_recall` — stable predicates, the stability
  of upward-closed predicates of a designated cell, and **recall**: a stable predicate that holds
  before a run of a checked body holds after it, in the monotonic-state reading of Ahman,
  Fournet, Hriţcu, Maillard, Rastogi and Swamy, *Recalling a witness* (POPL 2018).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-- **Monotone cells.** The designated cells, a preorder per cell, the function symbols that may
write a cell by insertion, each with the argument position holding the old value and the law
that the result is above that argument, and the function symbols whose values are at the top of
the preorder of a cell (a constant `true` for a flag). -/
structure MonoSpec (S : CvSig) where
  /-- The designated cells. -/
  cells : List CellId
  /-- The preorder of each cell. -/
  le : CellId → Val S → Val S → Prop
  /-- Reflexivity of the preorder. -/
  refl : ∀ c v, le c v v
  /-- Transitivity of the preorder. -/
  trans : ∀ c u v w, le c u v → le c v w → le c u w
  /-- The insertions of each cell: a function symbol and the position of the old value. -/
  ins : CellId → List (S.Fn × ℕ)
  /-- An insertion evaluates above its argument at the position of the old value. -/
  ins_le : ∀ c f p, (f, p) ∈ ins c → ∀ vs : List (Val S),
    le c (vs.getD p S.dfltVal) (S.interp f vs)
  /-- The function symbols whose values are at the top of the preorder of each cell. -/
  top : CellId → List S.Fn
  /-- A top symbol evaluates above every value. -/
  top_le : ∀ c f, f ∈ top c → ∀ (u : Val S) (vs : List (Val S)), le c u (S.interp f vs)

namespace MonoSpec

variable (M : MonoSpec S)

/-- A term written to the cell `c` is checked monotone: an insertion `f(M̃)` with `M̃[p] = cell c`
for some `(f, p)` of `M.ins c`, a top symbol of `c` applied to any terms, or the term `cell c`. -/
def writeOk (c : CellId) : Exp S → Bool
  | .app f ms =>
    (M.ins c).any (fun fp => decide (fp.1 = f) && decide (ms[fp.2]? = some (.cell c))) ||
      decide (f ∈ M.top c)
  | .cell d => decide (d = c)
  | _ => false

/-- A checked write evaluates above the current value of the cell. -/
theorem writeOk_le {c : CellId} {m : Exp S} (h : M.writeOk c m = true) (e : ExpEnv S) :
    M.le c (e.cell c) (m.eval e) := by
  cases m with
  | app f ms =>
    simp only [writeOk, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with ⟨⟨g, p⟩, hfp, rfl, hp⟩ | h
    · have hg : (Exp.evalList e ms).getD p S.dfltVal = e.cell c := by
        simp [Exp.evalList_eq_map, List.getD_eq_getElem?_getD, hp, Exp.eval]
      have hl := M.ins_le c _ p hfp (Exp.evalList e ms)
      rw [hg] at hl
      simpa only [Exp.eval] using hl
    · simpa [Exp.eval] using M.top_le c f h (e.cell c) (Exp.evalList e ms)
  | cell d =>
    simp only [writeOk, decide_eq_true_eq] at h
    subst h
    simpa [Exp.eval] using M.refl d (e.cell d)
  | _ => simp [writeOk] at h

end MonoSpec

mutual

/-- **The monotonicity check of a body.** Every `setCell c M` with `c` designated writes a term
accepted by `MonoSpec.writeOk`. -/
def Body.monoB (M : MonoSpec S) : Body S Imp → Bool
  | .ret _ _ | .yield | .abort _ => true
  | .sample _ _ k | .assign _ _ k | .event _ _ k | .insert _ _ k | .call _ _ _ k => k.monoB M
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.monoB M && k₂.monoB M
  | .setCell c m k => (!decide (c ∈ M.cells) || M.writeOk c m) && k.monoB M
  | .find bs k => Branches.monoB M bs && k.monoB M

/-- The monotonicity check of the branches of a `find`. -/
def Branches.monoB (M : MonoSpec S) : Branches S Imp → Bool
  | .nil => true
  | .cons _ _ _ k rest => k.monoB M && Branches.monoB M rest

end

/-- The monotonicity check of a package: every oracle body passes `Body.monoB`. -/
def Pkg.monoB (M : MonoSpec S) (P : Pkg S Imp I) : Bool :=
  P.decls.all fun d => d.2.2.monoB M

/-- The body of every oracle of a checked package passes the check. -/
theorem Pkg.monoB_decl {M : MonoSpec S} {P : Pkg S Imp I} (hP : P.monoB M = true)
    {d : I.Orc × List (Var × S.Ty) × Body S Imp} (hd : d ∈ P.decls) : d.2.2.monoB M = true := by
  grind [Pkg.monoB]

/-- **Monotone effect.** A `setCell` of a designated cell writes a value above the current value
of the cell; every other effect satisfies the predicate. -/
def CvOp.CellMono (M : MonoSpec S) : CvOp S Imp → HSt S → Prop
  | .setCell c v, s => c ∈ M.cells → M.le c (s.1.cell c) v
  | _, _ => True

variable (ρ : ParamVal)

mutual

/-- **Monotone effects of a checked body.** Every effect of a run of a body that passes
`Body.monoB` satisfies `CvOp.CellMono`. -/
theorem Body.lower_cellMono (M : MonoSpec S) (ι : IdxEnv) : ∀ (b : Body S Imp),
    b.monoB M = true → ∀ s : HSt S,
    Prog.Safe (memH ρ) (fun op s => op.CellMono M s) (fun _ _ => True) (b.lower ρ ι) s
  | .ret ms n, _, s => ⟨trivial, fun _ _ => trivial⟩
  | .yield, _, s => trivial
  | .abort e, _, s => ⟨trivial, fun _ _ => trivial⟩
  | .sample x t k, hb, s =>
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => Body.lower_cellMono M ι k (by
      simpa [Body.monoB] using hb) _⟩⟩
  | .assign x m k, hb, s =>
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => Body.lower_cellMono M ι k (by
      simpa [Body.monoB] using hb) _⟩⟩
  | .letPat p m k₁ k₂, hb, s => by
    simp only [Body.monoB, Bool.and_eq_true] at hb
    refine ⟨trivial, fun _ _ => ⟨trivial, fun r _ => ?_⟩⟩
    rcases r with ⟨_ | bs, s'⟩
    · exact Body.lower_cellMono M ι k₂ hb.2 _
    · exact ⟨trivial, fun _ _ => Body.lower_cellMono M ι k₁ hb.1 _⟩
  | .setCell c m k, hb, s => by
    simp only [Body.monoB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hb
    refine ⟨trivial, fun r hr => ⟨?_, fun _ _ => Body.lower_cellMono M ι k hb.2 _⟩⟩
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    intro hc
    have hw : M.writeOk c m = true := hb.1.resolve_left (not_not.2 hc)
    simpa [Exp.evalList, Mem.env] using M.writeOk_le hw (s.1.env ι)
  | .ite c k₁ k₂, hb, s => by
    simp only [Body.monoB, Bool.and_eq_true] at hb
    refine ⟨trivial, fun r _ => ?_⟩
    dsimp only
    split
    · exact Body.lower_cellMono M ι k₁ hb.1 _
    · exact Body.lower_cellMono M ι k₂ hb.2 _
  | .find bs k, hb, s => by
    simp only [Body.monoB, Bool.and_eq_true] at hb
    refine ⟨trivial, fun r _ => ?_⟩
    rcases r with ⟨_ | jv, s'⟩
    · exact Body.lower_cellMono M ι k hb.2 _
    · exact ⟨trivial, fun _ _ => Branches.lowerAt_cellMono M ι bs hb.1 jv.1 _⟩
  | .event e ms k, hb, s =>
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => Body.lower_cellMono M ι k (by
      simpa [Body.monoB] using hb) _⟩⟩
  | .insert t ms k, hb, s =>
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => Body.lower_cellMono M ι k (by
      simpa [Body.monoB] using hb) _⟩⟩
  | .get t ps c k₁ k₂, hb, s => by
    simp only [Body.monoB, Bool.and_eq_true] at hb
    refine ⟨trivial, fun r _ => ?_⟩
    rcases r with ⟨_ | bs, s'⟩
    · exact Body.lower_cellMono M ι k₂ hb.2 _
    · exact ⟨trivial, fun _ _ => Body.lower_cellMono M ι k₁ hb.1 _⟩
  | .call xs q ms k, hb, s =>
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => Body.lower_cellMono M ι k (by
      simpa [Body.monoB] using hb) _⟩⟩⟩
  | .hybrid i n b₁ b₀, hb, s => by
    simp only [Body.monoB, Bool.and_eq_true] at hb
    simp only [Body.lower]
    split
    · exact Body.lower_cellMono M ι b₁ hb.1 _
    · exact Body.lower_cellMono M ι b₀ hb.2 _

/-- Monotone effects of the branches of a checked `find`. -/
theorem Branches.lowerAt_cellMono (M : MonoSpec S) (ι : IdxEnv) : ∀ (bs : Branches S Imp),
    Branches.monoB M bs = true → ∀ (j : ℕ) (s : HSt S),
    Prog.Safe (memH ρ) (fun op s => op.CellMono M s) (fun _ _ => True)
      (Branches.lowerAt ρ ι bs j) s
  | .nil, _, _, _ => trivial
  | .cons _ _ _ k _, hb, 0, s =>
    Body.lower_cellMono M ι k (by simp only [Branches.monoB, Bool.and_eq_true] at hb; exact hb.1) s
  | .cons _ _ _ _ rest, hb, j + 1, s =>
    Branches.lowerAt_cellMono M ι rest
      (by simp only [Branches.monoB, Bool.and_eq_true] at hb; exact hb.2) j s

end

/-! ## The preorder of memories, stability and recall -/

namespace MonoSpec

variable (M : MonoSpec S)

/-- **The preorder of memories** induced by the designated cells: `m'` is above `m` when every
designated cell of `m'` is above the one of `m`; the other cells, the arrays and the tables are
unconstrained. -/
def MemLe (m m' : Mem S) : Prop := ∀ c ∈ M.cells, M.le c (m.cell c) (m'.cell c)

/-- Reflexivity of `MemLe`. -/
theorem memLe_refl (m : Mem S) : M.MemLe m m := fun c _ => M.refl c _

/-- Transitivity of `MemLe`. -/
theorem memLe_trans {m₁ m₂ m₃ : Mem S} (h₁ : M.MemLe m₁ m₂) (h₂ : M.MemLe m₂ m₃) :
    M.MemLe m₁ m₃ := fun c hc => M.trans c _ _ _ (h₁ c hc) (h₂ c hc)

instance : IsPreorder (Mem S) M.MemLe where
  refl := M.memLe_refl
  trans _ _ _ := M.memLe_trans

/-- **Stability** of a predicate on memories: it holds of every memory above one where it
holds. -/
def Stable (P : Mem S → Prop) : Prop := ∀ m m', P m → M.MemLe m m' → P m'

/-- A predicate of the value of a designated cell that is upward closed in the preorder of the
cell is stable. -/
theorem stable_cell {c : CellId} (hc : c ∈ M.cells) {Q : Val S → Prop}
    (hQ : ∀ u v, Q u → M.le c u v → Q v) : M.Stable fun m => Q (m.cell c) :=
  fun _ _ hm hle => hQ _ _ hm (hle c hc)

end MonoSpec

/-- The memory after a monotone effect of the memory handler is above the memory before it. -/
theorem memH_memLe {M : MonoSpec S} {op : CvOp S Imp} {s : HSt S} {r : op.Res × HSt S}
    (hr : (memH ρ op s).Returns r) (hm : op.CellMono M s) : M.MemLe s.1 r.2.1 := by
  intro c hc
  cases op <;> simp only [memH, OracleAdv.returns_ret_iff, OracleAdv.returns_rand_iff,
    OracleAdv.returns_query_iff] at hr
  case setCell d v =>
    subst hr
    by_cases h : c = d
    · subst h
      simpa using hm hc
    · simpa [Function.update_of_ne h] using M.refl c (s.1.cell c)
  case write =>
    subst hr
    simpa using M.refl c (s.1.cell c)
  all_goals first
    | (subst hr; exact M.refl c _)
    | (obtain ⟨_, _, rfl⟩ := hr; exact M.refl c _)

/-- The memory after a run whose effects are monotone is above the memory before it. -/
theorem Prog.run_memLe {M : MonoSpec S} {α : Type} (prog : Prog S Imp α) (s : HSt S)
    (hs : Prog.Safe (memH ρ) (fun op s => op.CellMono M s) (fun _ _ => True) prog s)
    {a : α} {s' : HSt S} (hr : (Prog.run (memH ρ) prog s).Returns (a, s')) :
    M.MemLe s.1 s'.1 := by
  induction prog generalizing s with
  | pure x =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((OracleAdv.returns_ret_iff _ _).1 hr)
    exact M.memLe_refl _
  | liftBind op k ih =>
    obtain ⟨r, hr1, hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    exact M.memLe_trans (memH_memLe ρ hr1 hs.1) (ih r.1 r.2 (hs.2 r hr1) hr2)

/-- **Monotone memory of a run.** Every possible outcome of a run of a body that passes
`Body.monoB` has its memory above the memory the run starts from. -/
theorem Body.run_memLe {M : MonoSpec S} {b : Body S Imp} (hb : b.monoB M = true)
    (ι : IdxEnv) (s : HSt S) {o : Out S} {s' : HSt S}
    (hr : (Prog.run (memH ρ) (b.lower ρ ι) s).Returns (o, s')) : M.MemLe s.1 s'.1 :=
  Prog.run_memLe ρ _ s (Body.lower_cellMono ρ M ι b hb s) hr

/-- **Recall.** A stable predicate that holds of the memory a run of a checked body starts from
holds of the memory of every possible outcome. -/
theorem Body.run_recall {M : MonoSpec S} {b : Body S Imp} (hb : b.monoB M = true)
    {P : Mem S → Prop} (hP : M.Stable P) (ι : IdxEnv) (s : HSt S) (h0 : P s.1) {o : Out S}
    {s' : HSt S} (hr : (Prog.run (memH ρ) (b.lower ρ ι) s).Returns (o, s')) : P s'.1 :=
  hP _ _ h0 (Body.run_memLe ρ hb ι s hr)

end CatCrypt.GameLang

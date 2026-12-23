/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.Reach
public import CatCryptCore.Squirrel.State.HistStore

/-!
# The dependency order and the executed prefixes of reachable histories

The facts that Squirrel's `depends` and `executable` establish, for the reachable histories of a
protocol with cells: an executed entry follows executed entries of every instance it depends on,
directly or along a chain of dependencies, and the entries before an executed entry are executed.
The chains are those of the dependency relation `P.dep` of the protocol (`SqProtoS.DependsOn`),
given one step at a time or along a chain of instances indexed by consecutive numbers, the
blocks of a session of a flow.

## Main results

* `SqProtoS.Reach.exec_of_cons`, `SqProtoS.Reach.exec_of_mem_histBefore`,
  `SqProtoS.Reach.exec_of_histExec` — the entries before an executed entry are executed.
* `SqProtoS.DependsOn` — the transitive closure of the dependency relation of a protocol.
* `SqProtoS.DependsOn.of_dep`, `SqProtoS.DependsOn.of_chain` — a dependency, and a chain of
  dependencies along consecutive numbers.
* `SqProtoS.Reach.dep_mem`, `SqProtoS.Reach.dependsOn_mem` — **the dependency order**: an
  executed newest entry follows an executed entry of every instance it depends on.
* `SqProtoS.Reach.dependsOn_mem_histBefore`, `SqProtoS.Reach.dependsOn_mem_of_mem` — the same for
  an executed entry of a history.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

/-! ## Executed prefixes -/

/-- The entries of a reachable history before an executed entry are executed. -/
theorem Reach.exec_of_cons {P : SqProtoS N F A C} {ν : NameVal N} :
    ∀ {pre : SqHist F A} {x : Entry A (SqMsg F)}, P.Reach ν (x :: pre) → x.exec = true →
      ∀ y ∈ pre, y.exec = true
  | [], _, _, _, y, hy => by simp at hy
  | z :: pre, x, hR, hx, y, hy => by
    obtain ⟨hRpre, -, hxe⟩ := hR.cons_inv x (z :: pre) rfl
    have h1 := congrArg Entry.exec hxe
    simp only [stepEntry, histExec_cons] at h1
    rw [hx] at h1
    have hz : z.exec = true := by
      revert h1
      cases z.exec <;> simp
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hz
    · exact Reach.exec_of_cons hRpre hz y hy

/-- The entries of a reachable history older than an executed entry `z` are executed. -/
theorem Reach.exec_of_mem_histBefore {P : SqProtoS N F A C} {ν : NameVal N} {h : SqHist F A}
    (hR : P.Reach ν h) {z : Entry A (SqMsg F)} (hz : z ∈ h) (hzx : z.exec = true) :
    ∀ y ∈ histBefore h z, y.exec = true :=
  (hR.cons_histBefore z hz).exec_of_cons hzx

/-- Every entry of a reachable history whose `exec` value is true is executed. -/
theorem Reach.exec_of_histExec {P : SqProtoS N F A C} {ν : NameVal N} {h : SqHist F A}
    (hR : P.Reach ν h) (hx : histExec h = true) : ∀ y ∈ h, y.exec = true := by
  rcases h with _ | ⟨x, pre⟩
  · intro y hy
    simp at hy
  · intro y hy
    rw [histExec_cons] at hx
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hR.exec_of_cons hx y hy

/-! ## The dependency order -/

/-- The instance `u` depends on the instance `v` in the protocol `P`: a chain of dependencies of
`P` leads from `u` to `v`, so that `v` runs before `u` in every trace. -/
def DependsOn (P : SqProtoS N F A C) (u v : (a : A.Act) × A.Ix a) : Prop :=
  Relation.TransGen (fun u v : (a : A.Act) × A.Ix a => P.dep u.1 u.2 v.1 v.2 = true) u v

/-- A dependency of the protocol. -/
theorem DependsOn.of_dep {P : SqProtoS N F A C} {a : A.Act} {i : A.Ix a} {b : A.Act}
    {j : A.Ix b} (hd : P.dep a i b j = true) : P.DependsOn ⟨a, i⟩ ⟨b, j⟩ :=
  Relation.TransGen.single hd

/-- The dependency order is transitive. -/
theorem DependsOn.trans {P : SqProtoS N F A C} {u v w : (a : A.Act) × A.Ix a}
    (huv : P.DependsOn u v) (hvw : P.DependsOn v w) : P.DependsOn u w :=
  Relation.TransGen.trans huv hvw

/-- **A chain of dependencies along consecutive numbers.** If the instance `f (l + 1)` depends on
`f l` for every `l ≥ k₀`, then `f k` depends on `f k₀` for every `k > k₀`: the blocks of a
session of a flow, each depending on the block before it. -/
theorem DependsOn.of_chain (P : SqProtoS N F A C) {len : ℕ}
    (f : (k : ℕ) → k < len → (a : A.Act) × A.Ix a) {k₀ k : ℕ} (hk : k < len) (h : k₀ < k)
    (hf : ∀ l (hl : l + 1 < len), k₀ ≤ l →
      P.dep (f (l + 1) hl).1 (f (l + 1) hl).2 (f l (Nat.lt_of_succ_lt hl)).1
        (f l (Nat.lt_of_succ_lt hl)).2 = true) :
    P.DependsOn (f k hk) (f k₀ (Nat.lt_trans h hk)) := by
  induction k with
  | zero => omega
  | succ l ih =>
    by_cases hl : l = k₀
    · subst hl
      exact Relation.TransGen.single (hf l hk le_rfl)
    · exact Relation.TransGen.head (hf l hk (by omega)) (ih (Nat.lt_of_succ_lt hk) (by omega))

/-- **A dependency of an executed entry.** An executed newest entry of a reachable history
follows an executed entry of every instance it depends on. -/
theorem Reach.dep_mem {P : SqProtoS N F A C} {ν : NameVal N} {pre : SqHist F A}
    {x : Entry A (SqMsg F)} (hR : P.Reach ν (x :: pre)) (hx : x.exec = true) {b : A.Act}
    {j : A.Ix b} (hd : P.dep x.act x.ix b j = true) :
    ∃ inp out, (⟨b, j, inp, true, out⟩ : Entry A (SqMsg F)) ∈ pre := by
  obtain ⟨-, hE, -⟩ := hR.cons_inv x pre rfl
  obtain ⟨⟨b', j', inp', ex', out'⟩, hy, hyk⟩ := List.mem_map.mp (hE.2 b j hd)
  simp only [Entry.key] at hyk
  obtain ⟨rfl, hj⟩ := Sigma.mk.inj hyk
  obtain rfl := eq_of_heq hj
  obtain rfl : ex' = true := hR.exec_of_cons hx _ hy
  exact ⟨inp', out', hy⟩

/-- **The dependency order.** An executed newest entry of a reachable history follows an
executed entry of every instance it depends on along a chain of dependencies. -/
theorem Reach.dependsOn_mem {P : SqProtoS N F A C} {ν : NameVal N} {pre : SqHist F A}
    {x : Entry A (SqMsg F)} (hR : P.Reach ν (x :: pre)) (hx : x.exec = true) {b : A.Act}
    {j : A.Ix b} (hd : P.DependsOn x.key ⟨b, j⟩) :
    ∃ inp out, (⟨b, j, inp, true, out⟩ : Entry A (SqMsg F)) ∈ pre := by
  have hRpre := (hR.cons_inv x pre rfl).1
  suffices H : ∀ v, P.DependsOn x.key v →
      ∃ inp out, (⟨v.1, v.2, inp, true, out⟩ : Entry A (SqMsg F)) ∈ pre from H ⟨b, j⟩ hd
  intro v hv
  induction hv with
  | single hd => exact hR.dep_mem hx hd
  | tail _ hd ih =>
    obtain ⟨inp, out, hy⟩ := ih
    obtain ⟨inp', out', hz⟩ := (hRpre.cons_histBefore _ hy).dep_mem rfl hd
    exact ⟨inp', out', (List.dropWhile_sublist _).subset (List.mem_of_mem_tail hz)⟩

/-- **The dependency order at an entry of a history.** An executed entry `z` of a reachable
history follows an executed entry of every instance it depends on. -/
theorem Reach.dependsOn_mem_histBefore {P : SqProtoS N F A C} {ν : NameVal N} {h : SqHist F A}
    (hR : P.Reach ν h) {z : Entry A (SqMsg F)} (hz : z ∈ h) (hzx : z.exec = true) {b : A.Act}
    {j : A.Ix b} (hd : P.DependsOn z.key ⟨b, j⟩) :
    ∃ inp out, (⟨b, j, inp, true, out⟩ : Entry A (SqMsg F)) ∈ histBefore h z :=
  (hR.cons_histBefore z hz).dependsOn_mem hzx hd

/-- An executed entry `z` of a reachable history and an executed entry of every instance it
depends on are entries of the history. -/
theorem Reach.dependsOn_mem_of_mem {P : SqProtoS N F A C} {ν : NameVal N} {h : SqHist F A}
    (hR : P.Reach ν h) {z : Entry A (SqMsg F)} (hz : z ∈ h) (hzx : z.exec = true) {b : A.Act}
    {j : A.Ix b} (hd : P.DependsOn z.key ⟨b, j⟩) :
    ∃ inp out, (⟨b, j, inp, true, out⟩ : Entry A (SqMsg F)) ∈ h := by
  obtain ⟨inp, out, hm⟩ := hR.dependsOn_mem_histBefore hz hzx hd
  exact ⟨inp, out, (List.dropWhile_sublist _).subset (List.mem_of_mem_tail hm)⟩

end SqProtoS

end CatCrypt.Crypto.SquirrelLogic

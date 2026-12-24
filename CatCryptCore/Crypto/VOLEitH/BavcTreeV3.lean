/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.VOLEitH.GgmTreeV3
import CatCryptCore.Tactics.AutoDispatchExt

/-!
# The FAEST v3 BAVC tree: opening with `T_open`, reconstruction and the hybrid schedule

The FAEST v3 batch all-but-one vector commitment (specification v3.0, §5.1-5.4)
stores the `τ` vectors in one heap tree of `2L − 1` nodes: node `α ∈ [0, L − 2]` has
the children `2α + 1`, `2α + 2`, expanded by the node PRG with tweak `α`, and leaf
`x` of vector `j` sits at heap index `PosInTree(j, x) ∈ [L − 1, 2L − 1)`; the leaf PRG
of `FAEST.LeafCommit`, which gives its seed and mask `(sd, x₁)`, uses the tweak
`L − 1 + j`.

`BAVC.Open` at the hidden leaves `I` marks every hidden leaf and its ancestors,
returns `⊥` when the number of revealed seeds exceeds `T_open`, and otherwise reveals,
for `i = L − 2` down to `0`, the unmarked child of each node with exactly one marked
child, zero-padded to `T_open` seeds. `BAVC.Reconstruct` recomputes every unmarked
node from the revealed seeds and rejects a missing seed or a nonzero padding.

## Main definitions

* `BavcShape` — the tree shape: `L`, `PosInTree`, `T_open`.
* `marked`, `cpIdx`, `openSize`, `openOk` — the marked nodes, the revealed nodes in
  the order of `BAVC.Open`, their number, and the `T_open` check.
* `kOf`, `openNodes`, `recSeed`, `recOk` — the seeds of the commit, the padded
  opening, the reconstructed seeds and the padding check of `BAVC.Reconstruct`.
* `seedR`, `updAt`, `updChildren` — the seeds of the tree with the seeds of a set of nodes
  replaced by the coordinates of a vector, and the updates of that vector.
* `TreeOut`, `outOf` — the tree part of the joint output: the opening and the seeds and masks
  of all leaves.
* `treeR`, `levelR`, `treeQ` — the replaced nodes and vectors along the hybrid schedule.
* `joint`, `rootChoose`, `nodeChoose`, `leafChoose` — a sampler paired with the choice of
  its parameter, and the choices of the reductions to the IV-adaptive root generator and the
  tweak-adaptive node and leaf PRGs.

## Main results

* `openSize_add` — `openSize I + 2τ = |marked I| + 1`, so the check of `BAVC.Open`
  (`n_h − 2τ + 1 > T_open`) is `openOk`.
* `recSeed_openNodes` — specification Prop. 5.1: the opening recovers the seed of
  every unmarked node.
* `recOk_openNodes` — the opening passes the padding check.
* `seedR_updAt_of_mem`, `seedR_updAt_of_not_isAnc`, `outOf_seedR_updAt` — replacing one
  seed changes only the seeds below it.
* `treeR_top_iff` — after the last vector the replaced inner nodes are the marked ones.
* `joint_node_hop`, `joint_leaf_hop` — two joint samplers that are the real and ideal node
  (leaf) PRG games followed by the same post-processing are distinguished with the advantage
  of a tweak-adaptive node (leaf) PRG adversary.

## References

* FAEST specification v3.0, §5.1-5.4 (Fig. 5.2, 5.4, 5.5), Prop. 5.1, and
  Lemma 10.24 (the PRG hops of one tree).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FAEST.BavcTreeV3

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.HybridArgument CatCrypt.Relational
open CatCrypt.Crypto.FAEST.GgmTreeV3 (GgmPrg nodeScheme leafScheme pick
  nodeTwAdv nodeTwReal nodeTwIdeal leafTwAdv leafTwReal leafTwIdeal)
open scoped ENNReal

/-! ## Heap indices -/

/-- The parent `⌊(a − 1)/2⌋` of heap node `a`. -/
def parent (a : ℕ) : ℕ := (a - 1) / 2

/-- The parent of a nonroot node has a smaller heap index. -/
theorem parent_lt {a : ℕ} (h : a ≠ 0) : parent a < a := by unfold parent; omega

/-- The side of heap node `a` below its parent: `true` for a right child `2p + 2`. -/
def side (a : ℕ) : Bool := decide (a % 2 = 0)

/-- The depth `⌊log₂ (a + 1)⌋` of heap node `a`. -/
def depthOf (a : ℕ) : ℕ := Nat.log 2 (a + 1)

/-- The ancestor of heap node `α` at depth `ℓ ≤ depthOf α`. -/
def anc (α ℓ : ℕ) : ℕ := (α + 1) / 2 ^ (depthOf α - ℓ) - 1

/-- Heap node `a` is `b` or an ancestor of `b`. -/
def IsAnc (a b : ℕ) : Prop := ∃ m, m < b + 1 ∧ (b + 1) / 2 ^ m = a + 1

/-- The ancestor relation is decidable. -/
instance (a b : ℕ) : Decidable (IsAnc a b) := by unfold IsAnc; infer_instance

/-- Every node is its own ancestor. -/
theorem isAnc_self (b : ℕ) : IsAnc b b := ⟨0, by omega, by simp⟩

/-- Node `a` lies at depth `depthOf a`: `2 ^ depthOf a ≤ a + 1`. -/
theorem pow_depthOf_le (a : ℕ) : 2 ^ depthOf a ≤ a + 1 :=
  Nat.pow_log_le_self 2 (by omega)

/-- Node `a` lies at depth `depthOf a`: `a + 1 < 2 ^ (depthOf a + 1)`. -/
theorem lt_pow_depthOf (a : ℕ) : a + 1 < 2 ^ (depthOf a + 1) :=
  Nat.lt_pow_succ_log_self (by norm_num) _

/-- The depth is monotone in the heap index. -/
theorem depthOf_mono {a b : ℕ} (h : a ≤ b) : depthOf a ≤ depthOf b :=
  Nat.log_mono_right (by omega)

/-- A nonroot node has positive depth. -/
theorem depthOf_pos {a : ℕ} (h : a ≠ 0) : 0 < depthOf a :=
  Nat.log_pos (by norm_num) (by omega)

/-- The parent of a nonroot ancestor of `b` is an ancestor of `b`. -/
theorem isAnc_parent {c b : ℕ} (h : IsAnc c b) (hc : c ≠ 0) : IsAnc (parent c) b := by
  obtain ⟨m, -, he⟩ := h
  have h2 : 2 * 2 ^ m ≤ b + 1 :=
    (Nat.le_div_iff_mul_le (by positivity)).1 (by rw [he]; omega)
  refine ⟨m + 1, ?_, ?_⟩
  · have := @Nat.lt_two_pow_self (m + 1)
    rw [pow_succ] at this; omega
  · rw [pow_succ, ← Nat.div_div_eq_div_mul, he]; unfold parent; omega

/-- An ancestor of the parent of a nonroot node is an ancestor of the node. -/
theorem isAnc_of_parent {p b : ℕ} (h : IsAnc p (parent b)) (hb : b ≠ 0) : IsAnc p b := by
  obtain ⟨m, hm, he⟩ := h
  have hpb : (b + 1) / 2 = parent b + 1 := by unfold parent; omega
  have hlt := parent_lt hb
  refine ⟨m + 1, by omega, ?_⟩
  rw [pow_succ, mul_comm, ← Nat.div_div_eq_div_mul, hpb, he]

/-- A proper ancestor of `b` has a child that is an ancestor of `b`. -/
theorem isAnc_child {i b : ℕ} (h : IsAnc i b) (hib : i ≠ b) :
    IsAnc (2 * i + 1) b ∨ IsAnc (2 * i + 2) b := by
  obtain ⟨m, hm, he⟩ := h
  cases m with
  | zero => simp at he; omega
  | succ m =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at he
    have hq : (b + 1) / 2 ^ m = 2 * i + 2 ∨ (b + 1) / 2 ^ m = 2 * i + 3 := by omega
    rcases hq with hq | hq
    · exact Or.inl ⟨m, by omega, by rw [hq]⟩
    · exact Or.inr ⟨m, by omega, by rw [hq]⟩

/-- A leaf of a tree with `L` leaves is an ancestor of a node of the tree only of itself. -/
theorem eq_of_isAnc_leaf {L c b : ℕ} (h : IsAnc c b) (hc : L - 1 ≤ c) (hb : b < 2 * L - 1) :
    c = b := by
  obtain ⟨m, -, he⟩ := h
  cases m with
  | zero => simp at he; omega
  | succ m =>
    have h1 : (b + 1) / 2 ^ (m + 1) ≤ (b + 1) / 2 :=
      Nat.div_le_div_left (by
        have := Nat.one_le_two_pow (n := m)
        rw [pow_succ]; omega) (by norm_num)
    omega

/-- The root is an ancestor of every node. -/
theorem isAnc_zero (b : ℕ) : IsAnc 0 b := by
  refine ⟨depthOf b, ?_, ?_⟩
  · have := @Nat.lt_two_pow_self (depthOf b)
    have := pow_depthOf_le b
    omega
  · have h1 := pow_depthOf_le b
    have h2 := lt_pow_depthOf b
    rw [pow_succ] at h2
    exact Nat.div_eq_of_lt_le (by simpa using h1) (by rw [mul_comm]; simpa using h2)

/-- Dividing `α + 1` by `2 ^ depthOf α` gives `1`. -/
theorem div_pow_depthOf (α : ℕ) : (α + 1) / 2 ^ depthOf α = 1 := by
  obtain ⟨m, -, he⟩ := isAnc_zero α
  have h1 := pow_depthOf_le α
  have h2 := lt_pow_depthOf α
  rw [pow_succ] at h2
  exact Nat.div_eq_of_lt_le (by simpa using h1) (by rw [mul_comm]; simpa using h2)

/-- The ancestor of `α` at depth `0` is the root. -/
theorem anc_zero (α : ℕ) : anc α 0 = 0 := by
  simp [anc, div_pow_depthOf]

/-- The ancestor of `α` at its own depth is `α`. -/
theorem anc_depthOf (α : ℕ) : anc α (depthOf α) = α := by
  simp [anc]

/-- For `m` at most the depth of `α`, `(α + 1) / 2 ^ m` is positive. -/
theorem one_le_div_pow {α m : ℕ} (hm : m ≤ depthOf α) : 1 ≤ (α + 1) / 2 ^ m :=
  (Nat.le_div_iff_mul_le (by positivity)).2 (by
    rw [one_mul]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) hm) (pow_depthOf_le α))

/-- The ancestor of `α` at depth `ℓ` is an ancestor of `α`. -/
theorem anc_isAnc (α ℓ : ℕ) : IsAnc (anc α ℓ) α := by
  have h1 := one_le_div_pow (α := α) (Nat.sub_le (depthOf α) ℓ)
  refine ⟨depthOf α - ℓ, ?_, ?_⟩
  · have := @Nat.lt_two_pow_self (depthOf α)
    have := pow_depthOf_le α
    omega
  · unfold anc; omega

/-- An ancestor of a node of the tree above the node's depth is an inner node. -/
theorem anc_lt {L α ℓ : ℕ} (hℓ : ℓ < depthOf α) (hα : α < 2 * L - 1) : anc α ℓ < L - 1 := by
  have h1 := one_le_div_pow (α := α) (Nat.sub_le (depthOf α) ℓ)
  have h2 : (α + 1) / 2 ^ (depthOf α - ℓ) ≤ (α + 1) / 2 :=
    Nat.div_le_div_left (by
      have : 2 ^ 1 ≤ 2 ^ (depthOf α - ℓ) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this) (by norm_num)
  unfold anc; omega

/-- The parent of the ancestor at depth `ℓ ≥ 1` is the ancestor at depth `ℓ - 1`. -/
theorem parent_anc {α ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ depthOf α) :
    parent (anc α ℓ) = anc α (ℓ - 1) := by
  have hx : 2 ≤ (α + 1) / 2 ^ (depthOf α - ℓ) := by
    refine (Nat.le_div_iff_mul_le (by positivity)).2 ?_
    have : 2 ^ ℓ * 2 ^ (depthOf α - ℓ) = 2 ^ depthOf α := by
      rw [← pow_add]; congr 1; omega
    have h3 : 2 ≤ 2 ^ ℓ := by
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) h1; simpa using this
    calc 2 * 2 ^ (depthOf α - ℓ) ≤ 2 ^ ℓ * 2 ^ (depthOf α - ℓ) :=
          Nat.mul_le_mul_right _ h3
      _ = 2 ^ depthOf α := this
      _ ≤ α + 1 := pow_depthOf_le α
  have he : depthOf α - (ℓ - 1) = depthOf α - ℓ + 1 := by omega
  unfold anc
  rw [he, pow_succ, ← Nat.div_div_eq_div_mul]
  unfold parent; omega

/-- Every ancestor of `α` is the ancestor at some depth, below the depth of `α` when it is a proper
ancestor. -/
theorem exists_anc_of_isAnc {c α : ℕ} (h : IsAnc c α) :
    ∃ ℓ, ℓ ≤ depthOf α ∧ anc α ℓ = c ∧ (c ≠ α → ℓ < depthOf α) := by
  obtain ⟨m, -, he⟩ := h
  have hpow : 2 ^ m ≤ α + 1 := by
    by_contra hlt
    rw [Nat.div_eq_of_lt (by omega)] at he; omega
  have hm : m ≤ depthOf α := Nat.le_log_of_pow_le (by norm_num) hpow
  refine ⟨depthOf α - m, by omega, ?_, ?_⟩
  · unfold anc; rw [show depthOf α - (depthOf α - m) = m by omega, he]; omega
  · intro hc
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at he; omega
    · omega

/-! ## The tree shape and the opening -/

/-- The shape of a FAEST v3 BAVC tree for `τ` vectors with leaf index types `X j`:
`L` leaves, `pos j x = PosInTree(j, NumRec x)` (an injective map into the leaf range
`[L − 1, 2L − 1)`) and the opening bound `T_open`. -/
structure BavcShape (τ : ℕ) (X : Fin τ → Type) where
  /-- The number of leaves; the tree has `2L − 1` nodes. -/
  L : ℕ
  /-- The heap index of leaf `x` of vector `j`. -/
  pos : (j : Fin τ) → X j → ℕ
  pos_inj : ∀ (j j' : Fin τ) (x : X j) (x' : X j'), pos j x = pos j' x' →
    (⟨j, x⟩ : (j : Fin τ) × X j) = ⟨j', x'⟩
  pos_mem : ∀ (j : Fin τ) (x : X j), L - 1 ≤ pos j x ∧ pos j x < 2 * L - 1
  /-- The maximal number of revealed seeds `T_open`. -/
  tOpen : ℕ
  hτ : 0 < τ
  hL : 2 ≤ L

variable {τ : ℕ} {X : Fin τ → Type}

namespace BavcShape

variable (S : BavcShape τ X)

/-- The number `2L − 1` of tree nodes. -/
abbrev nNodes : ℕ := 2 * S.L - 1

/-- The depth `D` of the deepest leaf `2L − 2`. -/
def depth : ℕ := depthOf (2 * S.L - 2)

/-- The tree has depth at least `1`. -/
theorem one_le_depth : 1 ≤ S.depth := depthOf_pos (by have := S.hL; omega)

end BavcShape

/-- The heap index of the hidden leaf of vector `j`. -/
def hidLeaf (S : BavcShape τ X) (I : (j : Fin τ) → X j) (j : Fin τ) : ℕ := S.pos j (I j)

/-- The nodes marked by `BAVC.Open` at the hidden leaves `I`: every hidden leaf and its
ancestors (lines 7-15). -/
def marked (S : BavcShape τ X) (I : (j : Fin τ) → X j) : Finset ℕ :=
  (Finset.range (2 * S.L - 1)).filter fun a => ∃ j, IsAnc a (S.pos j (I j))

/-- Exactly one child of node `i` is in `M`. -/
def oneMarked (M : Finset ℕ) (i : ℕ) : Bool :=
  decide (2 * i + 1 ∈ M) != decide (2 * i + 2 ∈ M)

/-- The revealed nodes of `BAVC.Open` in their order (lines 19-22): for `i = L − 2`
down to `0`, the unmarked child of each node with exactly one marked child. -/
def cpIdx (S : BavcShape τ X) (I : (j : Fin τ) → X j) : List ℕ :=
  ((List.range (S.L - 1)).reverse.filter (oneMarked (marked S I))).map fun i =>
    if 2 * i + 1 ∈ marked S I then 2 * i + 2 else 2 * i + 1

/-- The number of revealed seeds. -/
def openSize (S : BavcShape τ X) (I : (j : Fin τ) → X j) : ℕ := (cpIdx S I).length

/-- The `T_open` check of `BAVC.Open` (line 16): the opening is not `⊥`. -/
def openOk (S : BavcShape τ X) (I : (j : Fin τ) → X j) : Bool :=
  decide (openSize S I ≤ S.tOpen)

section Marked

variable (S : BavcShape τ X) (I : (j : Fin τ) → X j)

/-- The marked nodes are the nodes of the tree that are ancestors of a hidden leaf. -/
theorem mem_marked {a : ℕ} :
    a ∈ marked S I ↔ a < 2 * S.L - 1 ∧ ∃ j, IsAnc a (S.pos j (I j)) := by
  simp [marked]

/-- The root is marked. -/
theorem zero_mem_marked : 0 ∈ marked S I :=
  (mem_marked S I).2 ⟨by have := S.hL; omega, ⟨⟨0, S.hτ⟩, isAnc_zero _⟩⟩

/-- Every hidden leaf is marked. -/
theorem hidLeaf_mem_marked (j : Fin τ) : hidLeaf S I j ∈ marked S I :=
  (mem_marked S I).2 ⟨(S.pos_mem j (I j)).2, ⟨j, isAnc_self _⟩⟩

/-- The parent of a marked nonroot node is marked. -/
theorem parent_mem_marked {a : ℕ} (h : a ∈ marked S I) (ha : a ≠ 0) :
    parent a ∈ marked S I := by
  obtain ⟨hlt, j, hj⟩ := (mem_marked S I).1 h
  exact (mem_marked S I).2 ⟨lt_of_le_of_lt (le_of_lt (parent_lt ha)) hlt, j, isAnc_parent hj ha⟩

/-- A marked inner node has a marked child. -/
theorem child_mem_marked {i : ℕ} (h : i ∈ marked S I) (hi : i < S.L - 1) :
    2 * i + 1 ∈ marked S I ∨ 2 * i + 2 ∈ marked S I := by
  obtain ⟨-, j, hj⟩ := (mem_marked S I).1 h
  have hm := S.pos_mem j (I j)
  rcases isAnc_child hj (by omega) with h1 | h1
  · exact Or.inl ((mem_marked S I).2 ⟨by omega, j, h1⟩)
  · exact Or.inr ((mem_marked S I).2 ⟨by omega, j, h1⟩)

/-- A node with a marked child is marked. -/
theorem mem_marked_of_child {i : ℕ}
    (h : 2 * i + 1 ∈ marked S I ∨ 2 * i + 2 ∈ marked S I) : i ∈ marked S I := by
  rcases h with h | h
  · have := parent_mem_marked S I h (by omega)
    rwa [parent, show (2 * i + 1 - 1) / 2 = i by omega] at this
  · have := parent_mem_marked S I h (by omega)
    rwa [parent, show (2 * i + 2 - 1) / 2 = i by omega] at this

/-- A marked leaf is a hidden leaf. -/
theorem leaf_of_mem_marked {c : ℕ} (h : c ∈ marked S I) (hc : S.L - 1 ≤ c) :
    ∃ j, c = hidLeaf S I j := by
  obtain ⟨-, j, hj⟩ := (mem_marked S I).1 h
  exact ⟨j, eq_of_isAnc_leaf hj hc (S.pos_mem j (I j)).2⟩

/-- A hidden leaf is an ancestor of no other node of the tree. -/
theorem not_isAnc_hidLeaf {j : Fin τ} {b : ℕ} (hb : b < 2 * S.L - 1) (hne : b ≠ hidLeaf S I j) :
    ¬IsAnc (hidLeaf S I j) b := fun h =>
  hne (eq_of_isAnc_leaf h (S.pos_mem j (I j)).1 hb).symm

/-- Distinct vectors have distinct hidden leaves. -/
theorem hidLeaf_injective : Function.Injective (hidLeaf S I) := by
  intro j j' h
  exact (Sigma.mk.inj_iff.1 (S.pos_inj j j' (I j) (I j') h)).1

/-- The revealed nodes are the unmarked nonroot nodes of the tree with a marked parent. -/
theorem mem_cpIdx {c : ℕ} :
    c ∈ cpIdx S I ↔ 0 < c ∧ c < 2 * S.L - 1 ∧ c ∉ marked S I ∧ parent c ∈ marked S I := by
  have hL := S.hL
  constructor
  · intro h
    simp only [cpIdx, List.mem_map, List.mem_filter, List.mem_reverse, List.mem_range] at h
    obtain ⟨i, ⟨hi, hone⟩, rfl⟩ := h
    by_cases h1 : 2 * i + 1 ∈ marked S I <;> by_cases h2 : 2 * i + 2 ∈ marked S I <;>
      simp only [oneMarked, h1, h2, decide_true, decide_false, bne_self_eq_false,
        Bool.false_eq_true] at hone
    · rw [ite_eq_left h1]
      refine ⟨by omega, by omega, h2, ?_⟩
      rw [parent, show (2 * i + 2 - 1) / 2 = i by omega]
      exact mem_marked_of_child S I (Or.inl h1)
    · rw [ite_eq_right h1]
      refine ⟨by omega, by omega, h1, ?_⟩
      rw [parent, show (2 * i + 1 - 1) / 2 = i by omega]
      exact mem_marked_of_child S I (Or.inr h2)
  · rintro ⟨h0, hlt, hc, hp⟩
    simp only [cpIdx, List.mem_map, List.mem_filter, List.mem_reverse, List.mem_range]
    have hpl : parent c < S.L - 1 := by unfold parent; omega
    have hch : c = 2 * parent c + 1 ∨ c = 2 * parent c + 2 := by unfold parent; omega
    refine ⟨parent c, ?_⟩
    rcases hch with h2 | h2 <;> rw [h2] at hc <;>
      rcases child_mem_marked S I hp hpl with h1 | h1 <;>
      first
      | exact absurd h1 hc
      | (refine ⟨⟨hpl, by simp [oneMarked, hc, h1]⟩, ?_⟩
         first
         | (rw [ite_eq_right hc]; exact h2.symm)
         | (rw [ite_eq_left h1]; exact h2.symm))

/-- The number of revealed nodes is the number of inner nodes with exactly one marked child. -/
theorem openSize_eq_sum :
    openSize S I = ∑ i ∈ Finset.range (S.L - 1), if oneMarked (marked S I) i then 1 else 0 := by
  have key : ∀ (p : ℕ → Bool) (n : ℕ),
      ((List.range n).filter p).length = ∑ i ∈ Finset.range n, if p i then 1 else 0 := by
    intro p n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
      cases h : p n <;> simp [h]
  rw [openSize, cpIdx, List.length_map, List.filter_reverse, List.length_reverse, key]

/-- A sum over the nodes `0, …, 2n` is the root term plus the sums over the children of the nodes
below `n`. -/
theorem sum_children (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (2 * i + 1) + f (2 * i + 2)) + f 0 =
      ∑ c ∈ Finset.range (2 * n + 1), f c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    ring_nf

/-- The counting identity behind the `T_open` check of `BAVC.Open`: the number of
revealed seeds is `n_h − 2τ + 1`, for `n_h` the number of marked nodes. -/
theorem openSize_add : openSize S I + 2 * τ = (marked S I).card + 1 := by
  have hL := S.hL
  set M := marked S I with hM
  set n := S.L - 1 with hn
  have hN : 2 * S.L - 1 = 2 * n + 1 := by omega
  let ind : ℕ → ℕ := fun c => if c ∈ M then 1 else 0
  let A : ℕ → ℕ := fun i => if oneMarked M i then 1 else 0
  let B : ℕ → ℕ := fun i => if 2 * i + 1 ∈ M ∧ 2 * i + 2 ∈ M then 1 else 0
  have hAB : ∀ i, A i + 2 * B i = ind (2 * i + 1) + ind (2 * i + 2) := by
    intro i
    by_cases h1 : 2 * i + 1 ∈ M <;> by_cases h2 : 2 * i + 2 ∈ M <;>
      simp [A, B, ind, oneMarked, h1, h2]
  have hAB' : ∀ i ∈ Finset.range n, A i + B i = ind i := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    by_cases h1 : 2 * i + 1 ∈ M <;> by_cases h2 : 2 * i + 2 ∈ M
    · have h : i ∈ M := mem_marked_of_child S I (Or.inl h1)
      simp [A, B, ind, oneMarked, h1, h2, h]
    · have h : i ∈ M := mem_marked_of_child S I (Or.inl h1)
      simp [A, B, ind, oneMarked, h1, h2, h]
    · have h : i ∈ M := mem_marked_of_child S I (Or.inr h2)
      simp [A, B, ind, oneMarked, h1, h2, h]
    · have h : i ∉ M := fun h => (child_mem_marked S I h hi').elim h1 h2
      simp [A, B, ind, oneMarked, h1, h2, h]
  have hcard : M.card = ∑ c ∈ Finset.range (2 * n + 1), ind c := by
    rw [← hN, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h; exact ⟨((mem_marked S I).1 h).1, h⟩
    · exact fun h => h.2
  have hleaf : ∑ c ∈ Finset.Ico n (2 * n + 1), ind c = τ := by
    rw [Finset.sum_boole, Nat.cast_id]
    have : (Finset.Ico n (2 * n + 1)).filter (· ∈ M) = Finset.univ.image (hidLeaf S I) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩
        obtain ⟨j, hj⟩ := leaf_of_mem_marked S I h2 h1
        exact ⟨j, hj.symm⟩
      · rintro ⟨j, rfl⟩
        have := S.pos_mem j (I j)
        exact ⟨⟨this.1, by simp only [hidLeaf]; omega⟩, hidLeaf_mem_marked S I j⟩
    rw [this, Finset.card_image_of_injective _ (hidLeaf_injective S I), Finset.card_univ,
      Fintype.card_fin]
  have hsplit := Finset.sum_range_add_sum_Ico ind (show n ≤ 2 * n + 1 by omega)
  have hpair := sum_children ind n
  have h0 : ind 0 = 1 := ite_eq_left (zero_mem_marked S I)
  have hsA : openSize S I = ∑ i ∈ Finset.range n, A i := openSize_eq_sum S I
  have e1 : ∑ i ∈ Finset.range n, (ind (2 * i + 1) + ind (2 * i + 2)) =
      ∑ i ∈ Finset.range n, A i + 2 * ∑ i ∈ Finset.range n, B i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hAB i).symm
  have e2 : ∑ i ∈ Finset.range n, A i + ∑ i ∈ Finset.range n, B i =
      ∑ i ∈ Finset.range n, ind i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hAB'
  omega

end Marked

/-! ## Seeds, opening and reconstruction -/

/-- The seeds of `BAVC.Commit` (lines 3-5): `k₀ = r` and the children of node `α`
expanded by the node PRG with tweak `α`. -/
def kOf (P : GgmPrg) (iv : P.Iv) (r : P.Seed) (a : ℕ) : P.Seed :=
  if _h : a = 0 then r else pick (side a) (P.node iv (parent a) (kOf P iv r (parent a)))
termination_by a
decreasing_by exact parent_lt _h

/-- The seed of the root is the root seed. -/
theorem kOf_zero (P : GgmPrg) (iv : P.Iv) (r : P.Seed) : kOf P iv r 0 = r := by
  rw [kOf]; simp

/-- The seed of a nonroot node is its side of the node PRG at its parent. -/
theorem kOf_pos (P : GgmPrg) (iv : P.Iv) (r : P.Seed) {a : ℕ} (h : a ≠ 0) :
    kOf P iv r a = pick (side a) (P.node iv (parent a) (kOf P iv r (parent a))) := by
  rw [kOf, dite_eq_right h]

/-- The seed and mask of a leaf of vector `j` (line 10, `FAEST.LeafCommit` line 1): the leaf
PRG with tweak `L − 1 + j`. -/
def leafC (P : GgmPrg) (iv : P.Iv) (S : BavcShape τ X) (j : Fin τ) (k : P.Seed) : P.Sd × P.X1 :=
  P.leaf iv (S.L - 1 + j.val) k

/-- The seeds part of `BAVC.Open` (lines 19-23): the seeds `k` of the revealed nodes,
zero-padded to `T_open` seeds. -/
def openNodes (P : GgmPrg) (zero : P.Seed) (S : BavcShape τ X) (I : (j : Fin τ) → X j)
    (k : ℕ → P.Seed) : Fin S.tOpen → P.Seed :=
  fun t => if h : t.val < (cpIdx S I).length then k (cpIdx S I)[t.val] else zero

/-- `BAVC.Reconstruct` (Fig. 5.5): the seed of node `a` recomputed from the revealed
seeds `nodes`; `none` at a marked node or when a revealed seed is missing. -/
def recSeed (P : GgmPrg) (iv : P.Iv) (S : BavcShape τ X) (I : (j : Fin τ) → X j)
    (nodes : Fin S.tOpen → P.Seed) (a : ℕ) : Option P.Seed :=
  if a ∈ marked S I then none
  else if _h : a = 0 then none
  else if parent a ∈ marked S I then
    if ht : (cpIdx S I).idxOf a < S.tOpen then some (nodes ⟨_, ht⟩) else none
  else (recSeed P iv S I nodes (parent a)).map fun k => pick (side a) (P.node iv (parent a) k)
termination_by a
decreasing_by exact parent_lt _h

/-- The checks of `BAVC.Reconstruct` (lines 15-21): at most `T_open` revealed seeds and
a zero padding. -/
def recOk (P : GgmPrg) (zero : P.Seed) (S : BavcShape τ X) (I : (j : Fin τ) → X j)
    (nodes : Fin S.tOpen → P.Seed) : Bool :=
  decide (openSize S I ≤ S.tOpen) &&
    decide (∀ t : Fin S.tOpen, openSize S I ≤ t.val → nodes t = zero)

/-- **Specification Prop. 5.1.** When the opening is not `⊥`, `BAVC.Reconstruct`
recovers the seed of every unmarked node of the tree from the padded opening. -/
theorem recSeed_openNodes (P : GgmPrg) (iv : P.Iv) (zero : P.Seed) (S : BavcShape τ X)
    (I : (j : Fin τ) → X j) (r : P.Seed) (hok : openSize S I ≤ S.tOpen) :
    ∀ a, a ∉ marked S I → a < 2 * S.L - 1 →
      recSeed P iv S I (openNodes P zero S I (kOf P iv r)) a = some (kOf P iv r a) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro ha hlt
  have ha0 : a ≠ 0 := fun h => ha (h ▸ zero_mem_marked S I)
  rw [recSeed, ite_eq_right ha, dite_eq_right ha0]
  by_cases hp : parent a ∈ marked S I
  · rw [ite_eq_left hp]
    have hmem : a ∈ cpIdx S I := (mem_cpIdx S I).2 ⟨by omega, hlt, ha, hp⟩
    have hidx : (cpIdx S I).idxOf a < (cpIdx S I).length := List.idxOf_lt_length_of_mem hmem
    rw [dite_eq_left (lt_of_lt_of_le hidx hok)]
    simp only [openNodes, dite_eq_left hidx, List.getElem_idxOf]
  · rw [ite_eq_right hp, ih _ (parent_lt ha0) hp (lt_trans (parent_lt ha0) hlt), Option.map_some,
      kOf_pos P iv r ha0]

/-- The padded opening passes the checks of `BAVC.Reconstruct`. -/
theorem recOk_openNodes (P : GgmPrg) (zero : P.Seed) (S : BavcShape τ X)
    (I : (j : Fin τ) → X j) (k : ℕ → P.Seed) (hok : openSize S I ≤ S.tOpen) :
    recOk P zero S I (openNodes P zero S I k) = true := by
  simp only [recOk, hok, decide_true, Bool.true_and, decide_eq_true_eq]
  intro t ht
  simp only [openNodes]
  rw [dite_eq_right (by rw [← openSize]; omega)]

/-! ## Uniform samples -/

/-- Resampling one coordinate of a uniform function leaves it uniform. -/
theorem sample_bind_update {ι γ β : Type} [Fintype ι] [DecidableEq ι] [Fintype γ]
    [Nonempty γ] (i : ι) (g : (ι → γ) → SPComp β) :
    (SPComp.sample (ι → γ)).bind g =
      (SPComp.sample (ι → γ)).bind fun u =>
        (SPComp.sample γ).bind fun s => g (Function.update u i s) := by
  let e : (ι → γ) × γ ≃ (ι → γ) × γ :=
    Function.Involutive.toPerm (fun p => (Function.update p.1 i p.2, p.1 i)) (by
      intro p; simp)
  have h1 := SPComp.sample_bind_equiv e (fun p => g p.1)
  simp only [SPComp.sample_prod_eq, SPComp.bind_assoc, SPComp.pure_bind, e,
    CatCrypt.Relational.dead_sample] at h1
  exact h1.symm

/-- Coordinate `p` of `u` replaced by `s`. -/
def updAt {γ : Type} {N : ℕ} (u : Fin N → γ) (p : ℕ) (s : γ) : Fin N → γ :=
  fun i => if i.val = p then s else u i

/-- Coordinate `b` of `u`, and `zero` outside `[0, N)`. -/
def uAt {γ : Type} (zero : γ) {N : ℕ} (u : Fin N → γ) (b : ℕ) : γ :=
  if h : b < N then u ⟨b, h⟩ else zero

/-- Coordinates `2a + 1` and `2a + 2` of `u` (the children of node `a`) replaced by `c`. -/
def updChildren {γ : Type} {N : ℕ} (u : Fin N → γ) (a : ℕ) (c : γ × γ) : Fin N → γ :=
  updAt (updAt u (2 * a + 1) c.1) (2 * a + 2) c.2

section Coordinates

variable {γ : Type} (zero : γ) {N : ℕ}

/-- Sampling a uniform vector is sampling it with coordinate `p` replaced by an independent uniform
value. -/
theorem sample_bind_updAt {β : Type} [Fintype γ] [Nonempty γ] {p : ℕ} (hp : p < N)
    (g : (Fin N → γ) → SPComp β) :
    (SPComp.sample (Fin N → γ)).bind g =
      (SPComp.sample (Fin N → γ)).bind fun u =>
        (SPComp.sample γ).bind fun s => g (updAt u p s) := by
  have e : ∀ (u : Fin N → γ) s, updAt u p s = Function.update u ⟨p, hp⟩ s := by
    intro u s; funext i; simp only [updAt, Function.update_apply, Fin.ext_iff]
  simp only [e]
  exact sample_bind_update _ g

/-- Updating coordinate `p` leaves every other coordinate unchanged. -/
theorem uAt_updAt_ne (u : Fin N → γ) {p b : ℕ} (s : γ) (h : b ≠ p) :
    uAt zero (updAt u p s) b = uAt zero u b := by
  unfold uAt updAt; split_ifs <;> simp_all

/-- Updating coordinate `p` sets it. -/
theorem uAt_updAt_self (u : Fin N → γ) {p : ℕ} (s : γ) (hp : p < N) :
    uAt zero (updAt u p s) p = s := by
  simp [uAt, updAt, hp]

/-- Updating the children of `a` leaves every other coordinate unchanged. -/
theorem uAt_updChildren_ne (u : Fin N → γ) {a b : ℕ} (c : γ × γ) (h1 : b ≠ 2 * a + 1)
    (h2 : b ≠ 2 * a + 2) : uAt zero (updChildren u a c) b = uAt zero u b := by
  rw [updChildren, uAt_updAt_ne zero _ _ h2, uAt_updAt_ne zero _ _ h1]

/-- Updating the children of `a` sets the left child. -/
theorem uAt_updChildren_left (u : Fin N → γ) {a : ℕ} (c : γ × γ) (h : 2 * a + 2 < N) :
    uAt zero (updChildren u a c) (2 * a + 1) = c.1 := by
  rw [updChildren, uAt_updAt_ne zero _ _ (by omega), uAt_updAt_self zero _ _ (by omega)]

/-- Updating the children of `a` sets the right child. -/
theorem uAt_updChildren_right (u : Fin N → γ) {a : ℕ} (c : γ × γ) (h : 2 * a + 2 < N) :
    uAt zero (updChildren u a c) (2 * a + 2) = c.2 := by
  rw [updChildren, uAt_updAt_self zero _ _ h]

/-- Coordinate `0` of a uniform vector of positive length is uniform. -/
theorem sample_bind_uAt {β : Type} [Fintype γ] [Nonempty γ] (hN : 0 < N)
    (g : γ → SPComp β) :
    (SPComp.sample (Fin N → γ)).bind (fun u => g (uAt zero u 0)) = (SPComp.sample γ).bind g := by
  rw [sample_bind_updAt hN]
  simp only [uAt_updAt_self zero _ _ hN]
  exact CatCrypt.Relational.dead_sample _

/-- Sampling a uniform vector is sampling it with the children of `a` replaced by an independent
uniform pair. -/
theorem sample_bind_updChildren {β : Type} [Fintype γ] [Nonempty γ] {a : ℕ}
    (h : 2 * a + 2 < N) (g : (Fin N → γ) → SPComp β) :
    (SPComp.sample (Fin N → γ)).bind g =
      (SPComp.sample γ).bind fun c1 => (SPComp.sample γ).bind fun c2 =>
        (SPComp.sample (Fin N → γ)).bind fun u => g (updChildren u a (c1, c2)) := by
  rw [sample_bind_updAt (p := 2 * a + 1) (by omega) g, sample_bind_updAt h]
  have hsw : ∀ (u : Fin N → γ) (c1 c2 : γ),
      updAt (updAt u (2 * a + 2) c2) (2 * a + 1) c1 = updChildren u a (c1, c2) := by
    intro u c1 c2; funext i; simp only [updChildren, updAt]; split_ifs <;> first | rfl | omega
  simp only [hsw]
  calc _ = (SPComp.sample (Fin N → γ)).bind fun u => (SPComp.sample γ).bind fun c1 =>
          (SPComp.sample γ).bind fun c2 => g (updChildren u a (c1, c2)) := by bind_swap_nf
    _ = (SPComp.sample γ).bind fun c1 => (SPComp.sample (Fin N → γ)).bind fun u =>
          (SPComp.sample γ).bind fun c2 => g (updChildren u a (c1, c2)) :=
        SPComp.isPure_bind_comm _ _ _ (SPComp.sample_isPure _) (SPComp.sample_isPure _)
    _ = _ := by bind_swap_nf

end Coordinates

/-! ## Seeds from a table of uniform seeds -/

/-- The seeds of the hybrids: node `0` and every child of a node of `R` read their seed
from the table `u`; every other node is expanded from its parent by the node PRG. -/
def seedR (P : GgmPrg) (iv : P.Iv) (zero : P.Seed) {N : ℕ} (R : Finset ℕ) (u : Fin N → P.Seed)
    (b : ℕ) : P.Seed :=
  if _h : b = 0 then uAt zero u 0
  else if parent b ∈ R then uAt zero u b
  else pick (side b) (P.node iv (parent b) (seedR P iv zero R u (parent b)))
termination_by b
decreasing_by exact parent_lt _h

section SeedR

variable (P : GgmPrg) (iv : P.Iv) (zero : P.Seed) {N : ℕ}

/-- The seed of the root is coordinate `0`. -/
theorem seedR_zero (R : Finset ℕ) (u : Fin N → P.Seed) :
    seedR P iv zero R u 0 = uAt zero u 0 := by
  rw [seedR]; simp

/-- The seed of a nonroot node: its coordinate when its parent is replaced, else its side of the
node PRG at its parent. -/
theorem seedR_pos (R : Finset ℕ) (u : Fin N → P.Seed) {b : ℕ} (h : b ≠ 0) :
    seedR P iv zero R u b = if parent b ∈ R then uAt zero u b
      else pick (side b) (P.node iv (parent b) (seedR P iv zero R u (parent b))) := by
  rw [seedR, dite_eq_right h]

/-- With no replaced node the seeds are the seeds of the commit. -/
theorem seedR_empty (u : Fin N → P.Seed) (b : ℕ) :
    seedR P iv zero ∅ u b = kOf P iv (uAt zero u 0) b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  by_cases hb : b = 0
  · subst hb; rw [seedR_zero, kOf_zero]
  · rw [seedR_pos P iv zero _ _ hb, ite_eq_right (Finset.notMem_empty _), ih _ (parent_lt hb),
      kOf_pos P iv _ hb]

/-- The seeds below `K` depend only on the replaced nodes whose children lie below `K`. -/
theorem seedR_congr (u : Fin N → P.Seed) {R R' : Finset ℕ} {K : ℕ}
    (hR : ∀ c, 2 * c + 1 < K → (c ∈ R ↔ c ∈ R')) (b : ℕ) (hb : b < K) :
    seedR P iv zero R u b = seedR P iv zero R' u b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  by_cases h0 : b = 0
  · subst h0; rw [seedR_zero, seedR_zero]
  · have hK : 2 * parent b + 1 < K := by unfold parent; omega
    rw [seedR_pos P iv zero _ _ h0, seedR_pos P iv zero _ _ h0]
    by_cases hp : parent b ∈ R
    · rw [ite_eq_left hp, ite_eq_left ((hR _ hK).1 hp)]
    · rw [ite_eq_right hp, ite_eq_right (fun h => hp ((hR _ hK).2 h)),
        ih _ (parent_lt h0) (lt_trans (parent_lt h0) hb)]

/-- Updating the coordinate of a replaced node changes no seed other than its own. -/
theorem seedR_updAt_of_mem (R : Finset ℕ) (u : Fin N → P.Seed) (s : P.Seed) {a : ℕ}
    (ha : a ∈ R) (b : ℕ) (hb : b ≠ a) :
    seedR P iv zero R (updAt u a s) b = seedR P iv zero R u b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  by_cases h0 : b = 0
  · subst h0; rw [seedR_zero, seedR_zero, uAt_updAt_ne zero _ _ hb]
  · rw [seedR_pos P iv zero _ _ h0, seedR_pos P iv zero _ _ h0]
    by_cases hp : parent b ∈ R
    · rw [ite_eq_left hp, ite_eq_left hp, uAt_updAt_ne zero _ _ hb]
    · rw [ite_eq_right hp, ite_eq_right hp, ih _ (parent_lt h0) (fun h => hp (h ▸ ha))]

/-- Updating the coordinate of `p` leaves the seed of every node of which `p` is not an ancestor. -/
theorem seedR_updAt_of_not_isAnc (R : Finset ℕ) (u : Fin N → P.Seed) (s : P.Seed) {p : ℕ}
    (b : ℕ) (hb : ¬IsAnc p b) :
    seedR P iv zero R (updAt u p s) b = seedR P iv zero R u b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  have hbp : b ≠ p := fun h => hb (h ▸ isAnc_self b)
  by_cases h0 : b = 0
  · subst h0; rw [seedR_zero, seedR_zero, uAt_updAt_ne zero _ _ hbp]
  · rw [seedR_pos P iv zero _ _ h0, seedR_pos P iv zero _ _ h0]
    by_cases hp : parent b ∈ R
    · rw [ite_eq_left hp, ite_eq_left hp, uAt_updAt_ne zero _ _ hbp]
    · rw [ite_eq_right hp, ite_eq_right hp,
        ih _ (parent_lt h0) (fun h => hb (isAnc_of_parent h h0))]

/-- The node-PRG hop on the seeds: when node `a` takes its seed from the table and its
children are expanded by the node PRG, the seeds are those of `R ∪ {a}` with the
children's entries of the table set to the PRG output. -/
theorem seedR_children (R : Finset ℕ) (u : Fin N → P.Seed) {a : ℕ} (haN : 2 * a + 2 < N)
    (hR : a ∉ R) (hp : a = 0 ∨ parent a ∈ R) (b : ℕ) :
    seedR P iv zero R u b =
      seedR P iv zero (insert a R) (updChildren u a (P.node iv a (uAt zero u a))) b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  by_cases h0 : b = 0
  · subst h0; rw [seedR_zero, seedR_zero, uAt_updChildren_ne zero _ _ (by omega) (by omega)]
  · rw [seedR_pos P iv zero _ _ h0, seedR_pos P iv zero _ _ h0]
    by_cases hpa : parent b = a
    · have hsa : seedR P iv zero R u a = uAt zero u a := by
        rcases hp with h | h
        · subst h; exact seedR_zero P iv zero R u
        · have ha0 : a ≠ 0 := by
            intro h'; subst h'; exact hR (by simpa [parent] using h)
          rw [seedR_pos P iv zero _ _ ha0, ite_eq_left h]
      rw [ite_eq_right (hpa ▸ hR), ite_eq_left (by simp [hpa]), hpa, hsa]
      have hb : b = 2 * a + 1 ∨ b = 2 * a + 2 := by unfold parent at hpa; omega
      rcases hb with hb | hb
      · subst hb
        rw [uAt_updChildren_left zero _ _ haN]
        simp [side, pick]
      · subst hb
        rw [uAt_updChildren_right zero _ _ haN]
        simp [side, pick]
    · have hb1 : b ≠ 2 * a + 1 := fun h => hpa (by unfold parent; omega)
      have hb2 : b ≠ 2 * a + 2 := fun h => hpa (by unfold parent; omega)
      by_cases hpR : parent b ∈ R
      · rw [ite_eq_left hpR, ite_eq_left (Finset.mem_insert_of_mem hpR),
          uAt_updChildren_ne zero _ _ hb1 hb2]
      · rw [ite_eq_right hpR, ite_eq_right (by simp [hpa, hpR]), ih _ (parent_lt h0)]

end SeedR

/-! ## The samplers -/

/-- The tree part of the joint output: the padded opening seeds and the `(sd, x₁)` pair of
every leaf of every vector. -/
abbrev TreeOut (P : GgmPrg) (S : BavcShape τ X) : Type :=
  (Fin S.tOpen → P.Seed) × ((j : Fin τ) → X j → P.Sd × P.X1)

/-- The tree part of the joint output of the seeds `k`, with the hidden leaves of the vectors
in `Q` replaced by `z`. -/
def outOf (P : GgmPrg) (iv : P.Iv) (zero : P.Seed) (S : BavcShape τ X) (I : (j : Fin τ) → X j)
    (k : ℕ → P.Seed) (Q : Finset (Fin τ)) (z : Fin τ → P.Sd × P.X1) : TreeOut P S :=
  (openNodes P zero S I k, fun j x =>
    if j ∈ Q ∧ S.pos j x = S.pos j (I j) then z j else leafC P iv S j (k (S.pos j x)))

/-- The seeds recovered from a table `u` of uniform seeds: every revealed node reads its
seed from `u`, and every other unmarked node is expanded from its parent. -/
def recSeedU (P : GgmPrg) (iv : P.Iv) (zero : P.Seed) (S : BavcShape τ X)
    (I : (j : Fin τ) → X j) (u : Fin S.nNodes → P.Seed) : ℕ → P.Seed :=
  seedR P iv zero (marked S I) u

section Hops

variable (P : GgmPrg) (iv : P.Iv) (zero : P.Seed) (S : BavcShape τ X)
  (I : (j : Fin τ) → X j)

/-- The tree part depends only on the seeds of the revealed nodes and of the leaves not replaced. -/
theorem outOf_congr {k k' : ℕ → P.Seed} {Q : Finset (Fin τ)} (z : Fin τ → P.Sd × P.X1)
    (hcp : ∀ c ∈ cpIdx S I, k c = k' c)
    (hl : ∀ j x, ¬(j ∈ Q ∧ S.pos j x = S.pos j (I j)) → k (S.pos j x) = k' (S.pos j x)) :
    outOf P iv zero S I k Q z = outOf P iv zero S I k' Q z := by
  simp only [outOf, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · funext t; simp only [openNodes]
    split_ifs with h
    · exact hcp _ (List.getElem_mem h)
    · rfl
  · funext j x
    split_ifs with h
    · rfl
    · rw [hl j x h]

/-- The node-PRG hop on the tree part: when node `a` is marked and internal, not in `R`, and
is the root or a child of a node of `R`, reading its seed `s` from the table and expanding its
children by the node PRG gives the tree part of `R ∪ {a}` with the children's entries of the
table set to the PRG output. -/
theorem outOf_seedR_updAt {R : Finset ℕ} {Q : Finset (Fin τ)} {a : ℕ} (ha : a < S.L - 1)
    (hm : a ∈ marked S I) (hR : a ∉ R) (hp : a = 0 ∨ parent a ∈ R)
    (u : Fin S.nNodes → P.Seed) (s : P.Seed) (z : Fin τ → P.Sd × P.X1) :
    outOf P iv zero S I (seedR P iv zero R (updAt u a s)) Q z =
      outOf P iv zero S I
        (seedR P iv zero (insert a R) (updChildren u a (P.node iv a s))) Q z := by
  have hN : 2 * a + 2 < S.nNodes := by unfold BavcShape.nNodes; omega
  have haN : a < S.nNodes := by omega
  rw [funext (seedR_children P iv zero R (updAt u a s) hN hR hp), uAt_updAt_self zero u s haN]
  have e : updChildren (updAt u a s) a (P.node iv a s) =
      updAt (updChildren u a (P.node iv a s)) a s := by
    funext i; simp only [updChildren, updAt]; split_ifs <;> first | rfl | omega
  rw [e]
  apply outOf_congr
  · intro c hc
    have hc' := (mem_cpIdx S I).1 hc
    exact seedR_updAt_of_mem P iv zero _ _ _ (Finset.mem_insert_self a R) _
      (fun h => hc'.2.2.1 (h ▸ hm))
  · intro j x _
    exact seedR_updAt_of_mem P iv zero _ _ _ (Finset.mem_insert_self a R) _
      (by have := S.pos_mem j x; omega)

end Hops

/-! ## The hop schedule

The hops are fixed independently of `I`: first the root, then for each vector `j` the
path nodes at depths `1, …, D − 1` and the hidden leaf of `j`. A path node at a depth
not below its hidden leaf's depth, or already replaced, gives an identical pair of
hybrids. -/

/-- The nodes replaced before the hops of vector `k`: the root and the internal path
nodes of the vectors `j < k`. -/
def treeR (S : BavcShape τ X) (I : (j : Fin τ) → X j) (k : ℕ) : Finset ℕ :=
  insert 0 ((Finset.univ.filter fun j' : Fin τ => j'.val < k).biUnion fun j' =>
    (Finset.range (depthOf (hidLeaf S I j'))).image (anc (hidLeaf S I j')))

/-- The nodes replaced before the hop at depth `ℓ` of vector `j`. -/
def levelR (S : BavcShape τ X) (I : (j : Fin τ) → X j) (j : Fin τ) (ℓ : ℕ) : Finset ℕ :=
  treeR S I j.val ∪
    (Finset.range (min ℓ (depthOf (hidLeaf S I j)))).image (anc (hidLeaf S I j))

/-- The vectors whose hidden leaf is replaced before the hops of vector `k`. -/
def treeQ (τ k : ℕ) : Finset (Fin τ) := Finset.univ.filter fun j => j.val < k

section Schedule

variable (S : BavcShape τ X) (I : (j : Fin τ) → X j)

/-- The replaced nodes after `k` vectors: the root and the proper ancestors of the hidden leaves of
the first `k` vectors. -/
theorem mem_treeR {k c : ℕ} : c ∈ treeR S I k ↔
    c = 0 ∨ ∃ j' : Fin τ, j'.val < k ∧ ∃ ℓ < depthOf (hidLeaf S I j'),
      anc (hidLeaf S I j') ℓ = c := by
  simp [treeR]

/-- A hidden leaf has heap index at most `2L - 2`. -/
theorem hidLeaf_le (j : Fin τ) : hidLeaf S I j ≤ 2 * S.L - 2 := by
  have := S.pos_mem j (I j); unfold hidLeaf; omega

/-- A hidden leaf has depth at least `1`. -/
theorem one_le_depthOf_hidLeaf (j : Fin τ) : 1 ≤ depthOf (hidLeaf S I j) :=
  depthOf_pos (by have := S.pos_mem j (I j); have := S.hL; unfold hidLeaf; omega)

/-- A hidden leaf has depth at most the depth of the tree. -/
theorem depthOf_hidLeaf_le (j : Fin τ) : depthOf (hidLeaf S I j) ≤ S.depth :=
  depthOf_mono (hidLeaf_le S I j)

/-- Every ancestor of a hidden leaf is marked. -/
theorem anc_mem_marked (j : Fin τ) (ℓ : ℕ) : anc (hidLeaf S I j) ℓ ∈ marked S I := by
  have h1 : anc (hidLeaf S I j) ℓ ≤ hidLeaf S I j := by
    have := Nat.div_le_self (hidLeaf S I j + 1) (2 ^ (depthOf (hidLeaf S I j) - ℓ))
    unfold anc; omega
  have h2 : hidLeaf S I j < 2 * S.L - 1 := (S.pos_mem j (I j)).2
  exact (mem_marked S I).2 ⟨by omega, j, anc_isAnc _ _⟩

/-- Before the first vector only the root is replaced. -/
theorem treeR_zero : treeR S I 0 = {0} := by
  simp [treeR]

/-- Before the first vector no vector is replaced. -/
theorem treeQ_zero : treeQ τ 0 = ∅ := by
  simp [treeQ]

/-- The replaced vectors after vector `j` are those before it and `j`. -/
theorem treeQ_succ (j : Fin τ) : treeQ τ (j.val + 1) = insert j (treeQ τ j.val) := by
  ext j'; simp only [treeQ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]; omega

/-- After the last vector every vector is replaced. -/
theorem treeQ_top : treeQ τ τ = Finset.univ := by
  ext j; simp [treeQ]

/-- The replaced nodes at level `1` of vector `j` are those after the vectors before `j`. -/
theorem levelR_one (j : Fin τ) : levelR S I j 1 = treeR S I j.val := by
  have := one_le_depthOf_hidLeaf S I j
  rw [levelR, show min 1 (depthOf (hidLeaf S I j)) = 1 by omega]
  simp [anc_zero, treeR]

/-- The replaced nodes at the depth of the tree for vector `j` are those after vector `j`. -/
theorem levelR_depth (j : Fin τ) : levelR S I j S.depth = treeR S I (j.val + 1) := by
  rw [levelR, min_eq_right (depthOf_hidLeaf_le S I j)]
  ext c
  simp only [Finset.mem_union, mem_treeR, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · obtain ⟨j', hj', h⟩ := h; exact Or.inr ⟨j', by omega, h⟩
    · exact Or.inr ⟨j, by omega, h⟩
  · rintro (h | ⟨j', hj', h⟩)
    · exact Or.inl (Or.inl h)
    · by_cases hjj : j'.val < j.val
      · exact Or.inl (Or.inr ⟨j', hjj, h⟩)
      · have : j' = j := Fin.ext (by omega)
        subst this; exact Or.inr h

/-- Below the depth of the hidden leaf, one level adds its ancestor at that depth. -/
theorem levelR_succ (j : Fin τ) {ℓ : ℕ} (hℓ : ℓ < depthOf (hidLeaf S I j)) :
    levelR S I j (ℓ + 1) = insert (anc (hidLeaf S I j) ℓ) (levelR S I j ℓ) := by
  rw [levelR, levelR, min_eq_left (by omega : ℓ + 1 ≤ _), min_eq_left (by omega : ℓ ≤ _),
    Finset.range_add_one, Finset.image_insert, Finset.union_insert]

/-- From the depth of the hidden leaf on, the levels add no node. -/
theorem levelR_succ_of_le (j : Fin τ) {ℓ : ℕ} (hℓ : depthOf (hidLeaf S I j) ≤ ℓ) :
    levelR S I j (ℓ + 1) = levelR S I j ℓ := by
  rw [levelR, levelR, min_eq_right (by omega : depthOf (hidLeaf S I j) ≤ ℓ + 1),
    min_eq_right hℓ]

/-- At level `ℓ ≥ 1` the parent of the ancestor at depth `ℓ` is replaced. -/
theorem parent_anc_mem_levelR (j : Fin τ) {ℓ : ℕ} (h1 : 1 ≤ ℓ)
    (hℓ : ℓ < depthOf (hidLeaf S I j)) :
    parent (anc (hidLeaf S I j) ℓ) ∈ levelR S I j ℓ := by
  rw [parent_anc h1 (le_of_lt hℓ)]
  exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨ℓ - 1, Finset.mem_range.2 (by omega), rfl⟩)

/-- After vector `j` the parent of its hidden leaf is replaced. -/
theorem parent_hidLeaf_mem_treeR (j : Fin τ) :
    parent (hidLeaf S I j) ∈ treeR S I (j.val + 1) := by
  have h1 := one_le_depthOf_hidLeaf S I j
  have e : parent (hidLeaf S I j) = anc (hidLeaf S I j) (depthOf (hidLeaf S I j) - 1) := by
    conv_lhs => rw [← anc_depthOf (hidLeaf S I j)]
    exact parent_anc h1 le_rfl
  rw [e, mem_treeR]
  exact Or.inr ⟨j, by omega, _, by omega, rfl⟩

/-- After the last vector the replaced inner nodes are the marked inner nodes. -/
theorem treeR_top_iff (c : ℕ) (hc : c < S.L - 1) : c ∈ treeR S I τ ↔ c ∈ marked S I := by
  rw [mem_treeR]
  constructor
  · rintro (rfl | ⟨j, -, ℓ, -, rfl⟩)
    · exact zero_mem_marked S I
    · exact anc_mem_marked S I j ℓ
  · intro h
    obtain ⟨-, j, hj⟩ := (mem_marked S I).1 h
    obtain ⟨ℓ, -, he, hne⟩ := exists_anc_of_isAnc hj
    have := (S.pos_mem j (I j)).1
    exact Or.inr ⟨j, j.isLt, ℓ, hne (by omega), he⟩

end Schedule

/-- The root is replaced at every level. -/
theorem zero_mem_levelR (S : BavcShape τ X) (I : (j : Fin τ) → X j) (j : Fin τ) (ℓ : ℕ) :
    0 ∈ levelR S I j ℓ :=
  Finset.mem_union_left _ (Finset.mem_insert_self _ _)

section ScheduleHops

variable (P : GgmPrg) (iv : P.Iv) (zero : P.Seed) (S : BavcShape τ X)
  (I : (j : Fin τ) → X j)

/-- The real node-PRG game followed by a computation that ignores its output is that computation. -/
theorem prg_real_bind_unused {β : Type} (b : ℕ) (c : SPComp β) :
    (FAEST.PRG_Real (nodeScheme P iv b)).bind (fun _ => c) = c := by
  simp only [FAEST.PRG_Real, SPComp.monad_bind_eq, SPComp.bind_assoc, SPComp.pure_bind,
    CatCrypt.Relational.dead_sample]

/-- The ideal node-PRG game followed by a computation that ignores its output is that computation.
-/
theorem prg_ideal_bind_unused {β : Type} (b : ℕ) (c : SPComp β) :
    (FAEST.PRG_Ideal (nodeScheme P iv b)).bind (fun _ => c) = c := by
  simp only [FAEST.PRG_Ideal, SPComp.monad_bind_eq, SPComp.bind_assoc, SPComp.pure_bind,
    CatCrypt.Relational.dead_sample]

end ScheduleHops

/-! ## Hiding at hidden leaves sampled by an earlier computation -/

/-- The IV and the hidden leaves at which the joint games open the tree. -/
abbrev IvHid (P : GgmPrg) (τ : ℕ) (X : Fin τ → Type) : Type := P.Iv × ((j : Fin τ) → X j)

/-- A sampler at the parameter chosen by `pre`, paired with `pre`'s result. -/
noncomputable def joint {Y β St : Type} (pre : SPComp (Y × St)) (G : Y → SPComp β) :
    SPComp ((Y × St) × β) :=
  pre.bind fun x => (G x.1).bind fun o => SPComp.pure (x, o)

/-- The first stage of the reduction to the joint root generator: the IV chosen by `pre`. -/
noncomputable def rootChoose (P : GgmPrg) {St : Type} (pre : SPComp (IvHid P τ X × St)) :
    SPComp (P.Iv × (IvHid P τ X × St)) :=
  pre.bind fun x => SPComp.pure (x.1.1, x)

/-- The first stage of the reduction to the node PRG at depth `ℓ` of vector `j`: the IV
chosen by `pre` and the path node at depth `ℓ` of the hidden leaf chosen by `pre`. -/
noncomputable def nodeChoose (P : GgmPrg) (S : BavcShape τ X) {St : Type}
    (pre : SPComp (IvHid P τ X × St)) (j : Fin τ) (ℓ : ℕ) :
    SPComp ((P.Iv × ℕ) × (IvHid P τ X × St)) :=
  pre.bind fun x => SPComp.pure ((x.1.1, anc (hidLeaf S x.1.2 j) ℓ), x)

/-- The first stage of the reduction to the leaf PRG of vector `j`: the IV chosen by
`pre` and the tweak `L − 1 + j`. -/
noncomputable def leafChoose (P : GgmPrg) (S : BavcShape τ X) {St : Type}
    (pre : SPComp (IvHid P τ X × St)) (j : Fin τ) :
    SPComp ((P.Iv × ℕ) × (IvHid P τ X × St)) :=
  pre.bind fun x => SPComp.pure ((x.1.1, S.L - 1 + j.val), x)

/-- A pair of joint hybrids that are the node-PRG real and ideal games followed by the
same post-processing has the advantage of the tweak-adaptive node-PRG adversary. -/
theorem joint_node_hop (P : GgmPrg) {β St : Type} (pre : SPComp (IvHid P τ X × St))
    (G G' : IvHid P τ X → SPComp β) (a : IvHid P τ X → ℕ)
    (post : IvHid P τ X → P.Seed × P.Seed → SPComp β)
    (h1 : ∀ y, G y = (FAEST.PRG_Real (nodeScheme P y.1 (a y))).bind (post y))
    (h2 : ∀ y, G' y = (FAEST.PRG_Ideal (nodeScheme P y.1 (a y))).bind (post y))
    (D : (IvHid P τ X × St) × β → SPComp Bool) :
    AdvantageA (joint pre G) (joint pre G') D =
      nodeTwAdv P (pre.bind fun x => SPComp.pure ((x.1.1, a x.1), x))
        (fun x c => (post x.1 c).bind fun o => D (x, o)) := by
  unfold nodeTwAdv AdvantageA
  congr 1
  · simp only [joint, nodeTwReal, h1, SPComp.bind_assoc, SPComp.pure_bind]
  · simp only [joint, nodeTwIdeal, h2, SPComp.bind_assoc, SPComp.pure_bind]

/-- A pair of joint hybrids that are the leaf-PRG real and ideal games followed by the
same post-processing has the advantage of the tweak-adaptive leaf-PRG adversary. -/
theorem joint_leaf_hop (P : GgmPrg) {β St : Type} (pre : SPComp (IvHid P τ X × St))
    (G G' : IvHid P τ X → SPComp β) (a : IvHid P τ X → ℕ)
    (post : IvHid P τ X → P.Sd × P.X1 → SPComp β)
    (h1 : ∀ y, G y = (CatCrypt.Examples.PRG.PRG_Real (leafScheme P y.1 (a y))).bind (post y))
    (h2 : ∀ y, G' y =
      (CatCrypt.Examples.PRG.PRG_Ideal (leafScheme P y.1 (a y))).bind (post y))
    (D : (IvHid P τ X × St) × β → SPComp Bool) :
    AdvantageA (joint pre G) (joint pre G') D =
      leafTwAdv P (pre.bind fun x => SPComp.pure ((x.1.1, a x.1), x))
        (fun x y => (post x.1 y).bind fun o => D (x, o)) := by
  unfold leafTwAdv AdvantageA
  congr 1
  · simp only [joint, leafTwReal, h1, SPComp.bind_assoc, SPComp.pure_bind]
  · simp only [joint, leafTwIdeal, h2, SPComp.bind_assoc, SPComp.pure_bind]

end CatCrypt.Crypto.FAEST.BavcTreeV3

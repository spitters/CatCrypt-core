/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.VOLEitH.PrgScheme
public import CatCryptCore.Examples.PRG
public import CatCryptCore.Core.CodeSequence
import CatCryptCore.Tactics.AutoDispatchExt
import CatCryptCore.Tactics.VC

/-!
# The FAEST v3 GGM seed tree: all-but-one opening and hiding

The FAEST v3 batch all-but-one vector commitment (specification v3.0, §5.1-5.4)
expands a root seed `k₀` into a GGM tree with the tweaked node PRG
`(k_{2a+1}, k_{2a+2}) ← PRG(k_a, iv, a; 2λ)` and maps each leaf seed `k_a` through
the leaf PRG `(sd, x₁) ← PRG(k_a, iv, twk; 4λ)` of `FAEST.LeafCommit`, a PRG from `λ` bits to
the leaf seed and the leaf mask; the commitment `LeafHash(uhash, (sd, x₁))` of the leaf
is formed from that pair outside the tree. Opening at the hidden leaf `α` reveals the
co-path seeds (the siblings of the nodes on the path to `α`); the seeds of every other
leaf are recomputed from the co-path.

This file models one tree of depth `d` with heap-indexed nodes (node `a` has
children `2a + 1`, `2a + 2`) over a `GgmPrg`: a node PRG and a leaf PRG, each
tweaked by the IV `iv` and the heap index. The hidden leaf is a path `α : Fin d → Bool`
(bit `ℓ` chooses the child at level `ℓ`, `true` the right one).

The joint output of the tree is `Out P d`: the co-path seeds and the
`(sd, x₁)` pair of every leaf. Two samplers produce it.

* `real P iv d a α`: the GGM tree of a uniform root seed.
* `ideal P iv d a α`: uniform co-path seeds, every leaf other than `α` recomputed
  from them, and a uniform `(sd, x₁)` pair at leaf `α`.

The hybrid `hyb P iv d a α i` replaces the first `i` path nodes by uniform seeds;
step `i < d` is one node-PRG instance, at the heap index `pathIdx d a α i`, and
step `d` is the leaf-PRG instance at leaf `α`.

## Main definitions

* `GgmPrg` — node and leaf PRGs, tweaked by the IV and the heap index.
* `expandTree`, `leafOut` — the GGM expansion and its leaves.
* `reconstruct` — the leaves recovered from the co-path (all but `α`).
* `real`, `ideal`, `hyb` — the samplers and their hybrids.
* `nodeRed`, `leafRed` — the reductions to the node and leaf PRG.
* `nodeTwAdv`, `leafTwAdv` — the tweak-adaptive node and leaf PRG games: the
  adversary chooses the IV and the heap index before it receives the challenge.

## Main results

* `expandTree_leaf` — the leaves of `expandTree` are the GGM leaves.
* `reconstruct_expandTree` — the co-path recovers every leaf other than `α`.
* `ggm_hiding` — for every distinguisher `D` of the joint output,
  `AdvantageA (real) (ideal) D ≤ ∑_{i<d} Adv_PRG(nodeRed i D) + Adv_PRG(leafRed D)`.
* `nodeTwAdv_pure`, `leafTwAdv_pure` — with a fixed choice the adaptive
  games are the PRG games at that IV and index.

## References

* FAEST specification v3.0, §5.1-5.4 (BAVC commit, open, reconstruct) and the
  PRG terms of the EUF-CMA bound (Theorem 10.42).
* [Goldreich, Goldwasser, Micali — *How to Construct Random Functions*, JACM 1986].
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FAEST.GgmTreeV3

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.HybridArgument CatCrypt.Relational
open scoped ENNReal

/-! ## Parameters -/

/-- The PRGs of a FAEST v3 GGM tree: the node PRG `node iv a k = PRG(k, iv, a; 2λ)`
and the leaf PRG `leaf iv a k = PRG(k, iv, a; 4λ)` of `FAEST.LeafCommit`, both tweaked
by the IV `iv` and the heap index `a`. -/
structure GgmPrg where
  /-- Node seeds, `{0,1}^λ`. -/
  Seed : Type
  /-- Leaf seeds `sd`. -/
  Sd : Type
  /-- Leaf masks `x₁`. -/
  X1 : Type
  /-- IVs. -/
  Iv : Type
  [finSeed : Fintype Seed]
  [neSeed : Nonempty Seed]
  [decSeed : DecidableEq Seed]
  [finSd : Fintype Sd]
  [neSd : Nonempty Sd]
  [finX1 : Fintype X1]
  [neX1 : Nonempty X1]
  /-- The node PRG at the IV `iv` and heap index `a`: the seeds of the children
  `2a + 1`, `2a + 2`. -/
  node : Iv → ℕ → Seed → Seed × Seed
  /-- The leaf PRG at the IV `iv` and heap index `a`: the leaf seed and its mask. -/
  leaf : Iv → ℕ → Seed → Sd × X1

attribute [instance] GgmPrg.finSeed GgmPrg.neSeed GgmPrg.decSeed GgmPrg.finSd
  GgmPrg.neSd GgmPrg.finX1 GgmPrg.neX1

/-- The node PRG at the IV `iv` and heap index `a`, as a doubling PRG. -/
abbrev nodeScheme (P : GgmPrg) (iv : P.Iv) (a : ℕ) : FAEST.PRGScheme where
  Seed := P.Seed
  expand := P.node iv a

/-- The leaf PRG at the IV `iv` and heap index `a`, as a PRG from seeds to `(sd, x₁)`
pairs. -/
abbrev leafScheme (P : GgmPrg) (iv : P.Iv) (a : ℕ) : CatCrypt.Examples.PRG.PRGScheme where
  Seed := P.Seed
  Output := P.Sd × P.X1
  stretch := P.leaf iv a

/-! ## The tree -/

/-- The heap index of child `b` of node `a`: `2a + 1` on the left, `2a + 2` on the
right. -/
def childIdx (a : ℕ) (b : Bool) : ℕ := if b then 2 * a + 2 else 2 * a + 1

/-- Child `b` of a pair of child seeds. -/
def pick {S : Type} (b : Bool) (c : S × S) : S := if b then c.2 else c.1

/-- The sibling of child `b` of a pair of child seeds. -/
def other {S : Type} (b : Bool) (c : S × S) : S := if b then c.1 else c.2

/-- The joint output of a tree of depth `d`: the co-path seeds (level `ℓ` holds the
sibling of the path node at level `ℓ + 1`) and the `(sd, x₁)` pair of every leaf. -/
abbrev Out (P : GgmPrg) (d : ℕ) : Type :=
  (Fin d → P.Seed) × ((Fin d → Bool) → P.Sd × P.X1)

/-- The `(sd, x₁)` pair of leaf `p` of the GGM tree of depth `d` rooted at heap
index `a` with seed `k`. -/
def leafOut (P : GgmPrg) (iv : P.Iv) :
    (d : ℕ) → ℕ → P.Seed → (Fin d → Bool) → P.Sd × P.X1
  | 0, a, k, _ => P.leaf iv a k
  | d + 1, a, k, p => leafOut P iv d (childIdx a (p 0)) (pick (p 0) (P.node iv a k)) (Fin.tail p)

/-- One level of the punctured tree at node `a` with path `α`: the co-path seed
`off` of the top level, the output `sub` of the subtree on the path, and the leaves
of the subtree off the path expanded from `off`. -/
def combine (P : GgmPrg) (iv : P.Iv) {d : ℕ} (a : ℕ) (α : Fin (d + 1) → Bool) (off : P.Seed)
    (sub : Out P d) : Out P (d + 1) :=
  (Fin.cons off sub.1, fun p =>
    if p 0 = α 0 then sub.2 (Fin.tail p) else leafOut P iv d (childIdx a (p 0)) off (Fin.tail p))

/-- The GGM expansion (BAVC.Commit, lines 3-12) of seed `k` at heap index `a`, with
the co-path of the hidden leaf `α`. -/
def expandTree (P : GgmPrg) (iv : P.Iv) :
    (d : ℕ) → ℕ → (Fin d → Bool) → P.Seed → Out P d
  | 0, a, _, k => (fun i => i.elim0, fun _ => P.leaf iv a k)
  | d + 1, a, α, k =>
    combine P iv a α (other (α 0) (P.node iv a k))
      (expandTree P iv d (childIdx a (α 0)) (Fin.tail α) (pick (α 0) (P.node iv a k)))

/-- The co-path seeds of the hidden leaf `α` together with the mask of leaf `α`. -/
def opening (P : GgmPrg) {d : ℕ} (α : Fin d → Bool) (o : Out P d) :
    (Fin d → P.Seed) × P.X1 :=
  (o.1, (o.2 α).2)

/-- BAVC.Reconstruct: the `(sd, x₁)` pair of leaf `p` recomputed from the co-path
`cp` of the hidden leaf `α`; `none` at `α`. -/
def reconstruct (P : GgmPrg) (iv : P.Iv) :
    (d : ℕ) → ℕ → (Fin d → Bool) → (Fin d → P.Seed) → (Fin d → Bool) → Option (P.Sd × P.X1)
  | 0, _, _, _, _ => none
  | d + 1, a, α, cp, p =>
    if p 0 = α 0 then
      reconstruct P iv d (childIdx a (α 0)) (Fin.tail α) (Fin.tail cp) (Fin.tail p)
    else some (leafOut P iv d (childIdx a (p 0)) (cp 0) (Fin.tail p))

/-- The component not chosen by `b` is the one chosen by the other bit `b'`. -/
theorem other_eq_pick_of_ne {S : Type} {b b' : Bool} (h : b' ≠ b) (c : S × S) :
    other b c = pick b' c := by
  cases b <;> cases b' <;> simp_all [other, pick]

/-- The leaves of `expandTree` are the leaves of the GGM tree. -/
theorem expandTree_leaf (P : GgmPrg) (iv : P.Iv) (d : ℕ) (a : ℕ) (α : Fin d → Bool)
    (k : P.Seed) (p : Fin d → Bool) : (expandTree P iv d a α k).2 p = leafOut P iv d a k p := by
  induction d generalizing a k with
  | zero => rfl
  | succ d ih =>
    simp only [expandTree, combine, leafOut]
    split_ifs with h
    · rw [ih, h]
    · rw [other_eq_pick_of_ne h]

/-- BAVC correctness: the co-path of `α` recovers every leaf other than `α`. -/
theorem reconstruct_expandTree (P : GgmPrg) (iv : P.Iv) (d : ℕ) (a : ℕ) (α : Fin d → Bool)
    (k : P.Seed) (p : Fin d → Bool) (hp : p ≠ α) :
    reconstruct P iv d a α (expandTree P iv d a α k).1 p = some (leafOut P iv d a k p) := by
  induction d generalizing a k with
  | zero => exact absurd (funext fun i => i.elim0) hp
  | succ d ih =>
    simp only [expandTree, combine, reconstruct, Fin.tail_cons, Fin.cons_zero, leafOut]
    split_ifs with h
    · have ht : Fin.tail p ≠ Fin.tail α := fun ht =>
        hp (by rw [← Fin.cons_self_tail p, ← Fin.cons_self_tail α, h, ht])
      rw [ih (hp := ht), h]
    · rw [other_eq_pick_of_ne h]

/-- The hidden leaf is not recovered from the co-path. -/
theorem reconstruct_self (P : GgmPrg) (iv : P.Iv) (d : ℕ) (a : ℕ) (α : Fin d → Bool)
    (cp : Fin d → P.Seed) : reconstruct P iv d a α cp α = none := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => simp only [reconstruct, ite_true, ih]

/-! ## The samplers and the hybrids -/

/-- The real sampler: the GGM tree of a uniform root seed. -/
noncomputable def real (P : GgmPrg) (iv : P.Iv) (d : ℕ) (a : ℕ) (α : Fin d → Bool) :
    SPComp (Out P d) :=
  (SPComp.sample P.Seed).bind fun k => SPComp.pure (expandTree P iv d a α k)

/-- The hybrid `i`: the first `i` nodes of the path to `α` (from the root) replaced
by uniform seeds, so that the co-path seeds of levels `< i` are uniform; at
`i = d + 1` the `(sd, x₁)` pair of leaf `α` is uniform as well. -/
noncomputable def hyb (P : GgmPrg) (iv : P.Iv) :
    (d : ℕ) → ℕ → (Fin d → Bool) → ℕ → SPComp (Out P d)
  | d, a, α, 0 => real P iv d a α
  | 0, _, _, _ + 1 =>
    (SPComp.sample (P.Sd × P.X1)).bind fun x => SPComp.pure (fun i => i.elim0, fun _ => x)
  | d + 1, a, α, i + 1 =>
    (SPComp.sample P.Seed).bind fun off =>
      (hyb P iv d (childIdx a (α 0)) (Fin.tail α) i).bind fun sub =>
        SPComp.pure (combine P iv a α off sub)

/-- The ideal sampler: uniform co-path seeds, the leaves other than `α` recomputed
from them, and a uniform `(sd, x₁)` pair at leaf `α`. -/
noncomputable def ideal (P : GgmPrg) (iv : P.Iv) (d : ℕ) (a : ℕ) (α : Fin d → Bool) :
    SPComp (Out P d) :=
  hyb P iv d a α (d + 1)

/-- The heap index of the node at level `i` of the path to `α`. -/
def pathIdx : (d : ℕ) → ℕ → (Fin d → Bool) → ℕ → ℕ
  | _, a, _, 0 => a
  | 0, a, _, _ + 1 => a
  | d + 1, a, α, i + 1 => pathIdx d (childIdx a (α 0)) (Fin.tail α) i

/-- The heap index of leaf `α`. -/
def leafIdx (d : ℕ) (a : ℕ) (α : Fin d → Bool) : ℕ := pathIdx d a α d

/-- The post-processing of the node-PRG hop at level `i`: the challenge pair
`c` stands for the children of the path node at level `i`; the levels above it
receive uniform co-path seeds and the levels below it are expanded. -/
noncomputable def nodePost (P : GgmPrg) (iv : P.Iv) :
    (d : ℕ) → ℕ → (Fin d → Bool) → ℕ → P.Seed × P.Seed → SPComp (Out P d)
  | 0, a, _, _, c => SPComp.pure (fun i => i.elim0, fun _ => P.leaf iv a c.1)
  | d + 1, a, α, 0, c =>
    SPComp.pure (combine P iv a α (other (α 0) c)
      (expandTree P iv d (childIdx a (α 0)) (Fin.tail α) (pick (α 0) c)))
  | d + 1, a, α, i + 1, c =>
    (SPComp.sample P.Seed).bind fun off =>
      (nodePost P iv d (childIdx a (α 0)) (Fin.tail α) i c).bind fun sub =>
        SPComp.pure (combine P iv a α off sub)

/-- The post-processing of the leaf-PRG hop: the challenge `x` stands for the
`(sd, x₁)` pair of leaf `α`, and every co-path seed is uniform. -/
noncomputable def leafPost (P : GgmPrg) (iv : P.Iv) :
    (d : ℕ) → ℕ → (Fin d → Bool) → P.Sd × P.X1 → SPComp (Out P d)
  | 0, _, _, x => SPComp.pure (fun i => i.elim0, fun _ => x)
  | d + 1, a, α, x =>
    (SPComp.sample P.Seed).bind fun off =>
      (leafPost P iv d (childIdx a (α 0)) (Fin.tail α) x).bind fun sub =>
        SPComp.pure (combine P iv a α off sub)

/-- The reduction `B_i D` to the node PRG at heap index `pathIdx d a α i`. -/
noncomputable def nodeRed (P : GgmPrg) (iv : P.Iv) (d : ℕ) (a : ℕ) (α : Fin d → Bool)
    (i : ℕ) (D : Out P d → SPComp Bool) : P.Seed × P.Seed → SPComp Bool :=
  fun c => (nodePost P iv d a α i c).bind D

/-- The reduction `C D` to the leaf PRG at heap index `leafIdx d a α`. -/
noncomputable def leafRed (P : GgmPrg) (iv : P.Iv) (d : ℕ) (a : ℕ) (α : Fin d → Bool)
    (D : Out P d → SPComp Bool) : P.Sd × P.X1 → SPComp Bool :=
  fun x => (leafPost P iv d a α x).bind D

/-! ## The hybrid steps -/

/-- A uniform sample commutes with any computation. -/
theorem sample_bind_comm {γ δ β : Type} [Fintype γ] [Nonempty γ] (c : SPComp δ)
    (k : γ → δ → SPComp β) :
    (SPComp.sample γ).bind (fun s => c.bind (k s)) =
      c.bind (fun x => (SPComp.sample γ).bind fun s => k s x) :=
  SPComp.isPure_bind_comm_left _ _ (fun s x => k s x) (SPComp.sample_isPure _)

/-- The hybrid with no replaced path node is the real sampler. -/
theorem hyb_zero (P : GgmPrg) (iv : P.Iv) (d : ℕ) (a : ℕ) (α : Fin d → Bool) :
    hyb P iv d a α 0 = real P iv d a α := by
  cases d <;> rfl

/-- Hybrid `i < d` is the node-PRG real game post-processed by `nodePost`. -/
theorem hyb_eq_node_real (P : GgmPrg) (iv : P.Iv) (d : ℕ) (a : ℕ) (α : Fin d → Bool)
    (i : ℕ) (hi : i < d) :
    hyb P iv d a α i = (FAEST.PRG_Real (nodeScheme P iv (pathIdx d a α i))).bind
      (nodePost P iv d a α i) := by
  induction d generalizing a i with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero =>
      simp only [hyb, real, FAEST.PRG_Real, nodeScheme, pathIdx, SPComp.monad_bind_eq,
        SPComp.bind_assoc, SPComp.pure_bind, nodePost, expandTree]
    | succ i =>
      simp only [hyb, ih _ _ i (by omega), pathIdx, nodePost]
      simp only [SPComp.bind_assoc]
      exact sample_bind_comm _ _

/-- Hybrid `i + 1` (for `i < d`) is the node-PRG ideal game post-processed by
`nodePost`. -/
theorem hyb_succ_eq_node_ideal (P : GgmPrg) (iv : P.Iv) (d : ℕ) (a : ℕ) (α : Fin d → Bool)
    (i : ℕ) (hi : i < d) :
    hyb P iv d a α (i + 1) = (FAEST.PRG_Ideal (nodeScheme P iv (pathIdx d a α i))).bind
      (nodePost P iv d a α i) := by
  induction d generalizing a i with
  | zero => omega
  | succ d ih =>
    cases i with
    | zero =>
      simp only [hyb, hyb_zero, real, FAEST.PRG_Ideal, nodeScheme, pathIdx,
        SPComp.monad_bind_eq, SPComp.bind_assoc, SPComp.pure_bind, nodePost]
      cases α 0 <;> simp only [other, pick, Bool.false_eq_true, ite_false, ite_true]
      bind_swap_nf
    | succ i =>
      simp only [hyb, ih _ _ i (by omega), pathIdx, nodePost]
      simp only [SPComp.bind_assoc]
      exact sample_bind_comm _ _

/-- Hybrid `d` is the leaf-PRG real game post-processed by `leafPost`. -/
theorem hyb_eq_leaf_real (P : GgmPrg) (iv : P.Iv) (d : ℕ) (a : ℕ) (α : Fin d → Bool) :
    hyb P iv d a α d =
      (CatCrypt.Examples.PRG.PRG_Real (leafScheme P iv (leafIdx d a α))).bind
        (leafPost P iv d a α) := by
  induction d generalizing a with
  | zero =>
    simp only [hyb, real, CatCrypt.Examples.PRG.PRG_Real, leafScheme, leafIdx, pathIdx,
      SPComp.monad_bind_eq, SPComp.bind_assoc, SPComp.pure_bind, leafPost, expandTree]
  | succ d ih =>
    simp only [hyb, ih, leafPost]
    simp only [SPComp.bind_assoc]
    exact sample_bind_comm _ _

/-- Hybrid `d + 1` is the leaf-PRG ideal game post-processed by `leafPost`. -/
theorem hyb_succ_eq_leaf_ideal (P : GgmPrg) (iv : P.Iv) (d : ℕ) (a : ℕ) (α : Fin d → Bool) :
    hyb P iv d a α (d + 1) =
      (CatCrypt.Examples.PRG.PRG_Ideal (leafScheme P iv (leafIdx d a α))).bind
        (leafPost P iv d a α) := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    simp only [hyb, ih, leafPost]
    simp only [SPComp.bind_assoc]
    exact sample_bind_comm _ _

/-! ## Hiding of one tree -/

/-- **GGM hiding.** For every distinguisher `D` of the joint output (co-path
seeds and all leaves), the advantage between the real sampler and the ideal one
(uniform co-path, uniform leaf `α`) is at most the sum over the `d` levels of the
node-PRG advantages of `nodeRed P iv d a α i D` plus the leaf-PRG advantage of
`leafRed P iv d a α D`. -/
theorem ggm_hiding (P : GgmPrg) (iv : P.Iv) (d : ℕ) (a : ℕ) (α : Fin d → Bool)
    (D : Out P d → SPComp Bool) :
    AdvantageA (real P iv d a α) (ideal P iv d a α) D ≤
      ∑ i ∈ Finset.range d,
          FAEST.PRG_Adv (nodeScheme P iv (pathIdx d a α i)) (nodeRed P iv d a α i D) +
        CatCrypt.Examples.PRG.PRG_Adv (leafScheme P iv (leafIdx d a α))
          (leafRed P iv d a α D) := by
  have hstep : ∀ i ∈ Finset.range d,
      AdvantageA (hyb P iv d a α i) (hyb P iv d a α (i + 1)) D =
      FAEST.PRG_Adv (nodeScheme P iv (pathIdx d a α i)) (nodeRed P iv d a α i D) := by
    intro i hi
    rw [hyb_eq_node_real P iv d a α i (Finset.mem_range.mp hi),
      hyb_succ_eq_node_ideal P iv d a α i (Finset.mem_range.mp hi), advantage_factorization]
    rfl
  have hleaf : AdvantageA (hyb P iv d a α d) (hyb P iv d a α (d + 1)) D =
      CatCrypt.Examples.PRG.PRG_Adv (leafScheme P iv (leafIdx d a α))
        (leafRed P iv d a α D) := by
    rw [hyb_eq_leaf_real, hyb_succ_eq_leaf_ideal, advantage_factorization]
    rfl
  calc AdvantageA (real P iv d a α) (ideal P iv d a α) D
      = AdvantageA (hyb P iv d a α 0) (hyb P iv d a α (d + 1)) D := by rw [hyb_zero]; rfl
    _ ≤ ∑ i ∈ Finset.range (d + 1),
          AdvantageA (hyb P iv d a α i) (hyb P iv d a α (i + 1)) D :=
        advantage_hybrid_dep (hyb P iv d a α) D (d + 1)
    _ = _ := by rw [Finset.sum_range_succ, Finset.sum_congr rfl hstep, hleaf]

/-- Every hybrid is pure. -/
theorem hyb_isPure (P : GgmPrg) (iv : P.Iv) (d : ℕ) (a : ℕ) (α : Fin d → Bool) (i : ℕ) :
    SPComp.IsPure (hyb P iv d a α i) := by
  induction d generalizing a i <;> cases i <;> ssprove_ispure [hyb]
  apply_assumption

/-! ## Tweak-adaptive PRG games

In FAEST v3 the node and leaf PRGs are tweaked by the IV and the heap index (§5.1). In
the tweak-adaptive games the adversary is a pair `(choose, guess)`: `choose` returns an
IV, a heap index and a state, and `guess` receives the state and the challenge, which is
the PRG at the chosen IV and index of a uniform seed (real) or a uniform value
(ideal). -/

/-- The real tweak-adaptive node-PRG game: `choose` returns an IV `iv`, a heap index `b`
and a state `s`; the output is `s` and the node PRG at `(iv, b)` of a uniform seed. -/
noncomputable def nodeTwReal (P : GgmPrg) {St : Type} (choose : SPComp ((P.Iv × ℕ) × St)) :
    SPComp (St × (P.Seed × P.Seed)) :=
  choose.bind fun x =>
    (FAEST.PRG_Real (nodeScheme P x.1.1 x.1.2)).bind fun c => SPComp.pure (x.2, c)

/-- The ideal tweak-adaptive node-PRG game: the state of `choose` and two uniform
seeds. -/
noncomputable def nodeTwIdeal (P : GgmPrg) {St : Type} (choose : SPComp ((P.Iv × ℕ) × St)) :
    SPComp (St × (P.Seed × P.Seed)) :=
  choose.bind fun x =>
    (FAEST.PRG_Ideal (nodeScheme P x.1.1 x.1.2)).bind fun c => SPComp.pure (x.2, c)

/-- The advantage of the tweak-adaptive node-PRG adversary `(choose, guess)`. -/
noncomputable def nodeTwAdv (P : GgmPrg) {St : Type} (choose : SPComp ((P.Iv × ℕ) × St))
    (guess : St → P.Seed × P.Seed → SPComp Bool) : ℝ≥0∞ :=
  AdvantageA (nodeTwReal P choose) (nodeTwIdeal P choose) fun y => guess y.1 y.2

/-- The real tweak-adaptive leaf-PRG game: `choose` returns an IV `iv`, a heap index `b`
and a state `s`; the output is `s` and the leaf PRG at `(iv, b)` of a uniform seed. -/
noncomputable def leafTwReal (P : GgmPrg) {St : Type} (choose : SPComp ((P.Iv × ℕ) × St)) :
    SPComp (St × (P.Sd × P.X1)) :=
  choose.bind fun x =>
    (CatCrypt.Examples.PRG.PRG_Real (leafScheme P x.1.1 x.1.2)).bind fun c =>
      SPComp.pure (x.2, c)

/-- The ideal tweak-adaptive leaf-PRG game: the state of `choose` and a uniform
`(sd, x₁)` pair. -/
noncomputable def leafTwIdeal (P : GgmPrg) {St : Type} (choose : SPComp ((P.Iv × ℕ) × St)) :
    SPComp (St × (P.Sd × P.X1)) :=
  choose.bind fun x =>
    (CatCrypt.Examples.PRG.PRG_Ideal (leafScheme P x.1.1 x.1.2)).bind fun c =>
      SPComp.pure (x.2, c)

/-- The advantage of the tweak-adaptive leaf-PRG adversary `(choose, guess)`. -/
noncomputable def leafTwAdv (P : GgmPrg) {St : Type} (choose : SPComp ((P.Iv × ℕ) × St))
    (guess : St → P.Sd × P.X1 → SPComp Bool) : ℝ≥0∞ :=
  AdvantageA (leafTwReal P choose) (leafTwIdeal P choose) fun y => guess y.1 y.2

/-- With a fixed choice the tweak-adaptive node game is the node-PRG game at that IV
and index. -/
theorem nodeTwAdv_pure (P : GgmPrg) {St : Type} (iv : P.Iv) (b : ℕ) (s : St)
    (guess : St → P.Seed × P.Seed → SPComp Bool) :
    nodeTwAdv P (SPComp.pure ((iv, b), s)) guess =
      FAEST.PRG_Adv (nodeScheme P iv b) (guess s) := by
  simp only [nodeTwAdv, nodeTwReal, nodeTwIdeal, FAEST.PRG_Adv, AdvantageA, SPComp.pure_bind,
    SPComp.bind_assoc]

/-- With a fixed choice the tweak-adaptive leaf game is the leaf-PRG game at that IV
and index. -/
theorem leafTwAdv_pure (P : GgmPrg) {St : Type} (iv : P.Iv) (b : ℕ) (s : St)
    (guess : St → P.Sd × P.X1 → SPComp Bool) :
    leafTwAdv P (SPComp.pure ((iv, b), s)) guess =
      CatCrypt.Examples.PRG.PRG_Adv (leafScheme P iv b) (guess s) := by
  simp only [leafTwAdv, leafTwReal, leafTwIdeal, CatCrypt.Examples.PRG.PRG_Adv, AdvantageA,
    SPComp.pure_bind, SPComp.bind_assoc]

end CatCrypt.Crypto.FAEST.GgmTreeV3

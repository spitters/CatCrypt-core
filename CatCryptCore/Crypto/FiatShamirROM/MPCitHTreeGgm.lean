/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.MPCitHTree
public import CatCryptCore.Crypto.VOLEitH.GgmTreeV3
public import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.TimeCertTry

/-!
# The GGM seed tree as an all-but-one vector commitment

The GGM tree of `GgmTreeV3` of depth `d` with `N + 1 = 2^d` leaves, indexed through an
equivalence `Fin (N + 1) ≃ (Fin d → Bool)`, is an all-but-one vector commitment: the root is a
node seed, a leaf is the `(sd, x₁)` pair of the leaf PRG, the opening at a hidden leaf is its
co-path, and the other leaves are recomputed from the co-path by `reconstruct`.

Its hiding advantage at an expansion `expand` of the leaves is at most the GGM hiding bound
(the node-PRG and leaf-PRG advantages of the reductions of `ggm_hiding`) plus the PRG advantage
of `expand`: in the ideal GGM sampler the co-path and the hidden leaf are uniform and
independent (`ideal_marginal`), so the expanded hidden leaf is the output of the PRG `expand`
on a uniform seed.

## Main definitions

* `ggmAboVC` — the GGM instance of `AboVC`
* `ggmNodeRed`, `ggmLeafRed`, `expandRed` — the reductions of the hiding bound

## Main statements

* `ideal_marginal` — the co-path and the hidden leaf of the ideal GGM sampler are uniform
* `ggmAboVC_hiding` — the hiding bound of `ggmAboVC`

## References

* [Goldreich, Goldwasser, Micali — *How to Construct Random Functions*, JACM 1986].
* FAEST specification v3.0, §5.1-5.4.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.MPCitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FAEST.GgmTreeV3
open CatCrypt.Relational
open scoped ENNReal

/-! ## Uniform sampling -/

/-- Uniform sampling through an equivalence. -/
theorem sample_equiv_bind {A B γ : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (f : A ≃ B) (k : B → SPComp γ) :
    (SPComp.sample B).bind k = (SPComp.sample A).bind fun x => k (f x) := by
  rw [sample_eq_liftPMF, sample_eq_liftPMF, ← PMF.uniformFintype_map_equiv f]
  funext h
  rw [liftPMF_bind_apply, liftPMF_bind_apply, PMF.bind_map]
  rfl

/-- A uniform pair is a uniform first component followed by a uniform second component. -/
theorem sample_prod_bind {A B γ : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (k : A × B → SPComp γ) :
    (SPComp.sample (A × B)).bind k =
      (SPComp.sample A).bind fun x => (SPComp.sample B).bind fun y => k (x, y) := by
  funext h
  simp [sample_eq_liftPMF, PMF.uniform_prod_eq_bind, liftPMF_bind_apply]
  rfl

/-- A uniform vector of length `d + 1` is a uniform head followed by a uniform tail. -/
theorem sample_cons_bind {S γ : Type} [Fintype S] [Nonempty S] (d : ℕ)
    (k : (Fin (d + 1) → S) → SPComp γ) :
    (SPComp.sample (Fin (d + 1) → S)).bind k =
      (SPComp.sample S).bind fun s => (SPComp.sample (Fin d → S)).bind fun t =>
        k (Fin.cons s t) := by
  rw [sample_equiv_bind (Fin.consEquiv fun _ => S), sample_prod_bind]
  rfl

/-! ## The ideal GGM sampler -/

variable (P : GgmPrg) (iv : P.Iv)

/-- **The marginal of the ideal GGM sampler.** The co-path and the hidden leaf of the ideal
sampler are uniform and independent. -/
theorem ideal_marginal (d : ℕ) (a : ℕ) (α : Fin d → Bool) {γ : Type}
    (k : (Fin d → P.Seed) × (P.Sd × P.X1) → SPComp γ) :
    (ideal P iv d a α).bind (fun o => k (o.1, o.2 α)) =
      (SPComp.sample ((Fin d → P.Seed) × (P.Sd × P.X1))).bind k := by
  induction d generalizing a with
  | zero =>
    rw [sample_equiv_bind (Equiv.uniqueProd (P.Sd × P.X1) (Fin 0 → P.Seed)).symm]
    simp only [ideal, hyb, SPComp.bind_assoc, SPComp.pure_bind]
    congr 1
  | succ d ih =>
    rw [sample_prod_bind, sample_cons_bind]
    simp only [ideal, hyb, SPComp.bind_assoc, SPComp.pure_bind]
    congr 1
    funext off
    have h := ih (childIdx a (α 0)) (Fin.tail α) fun y => k (Fin.cons off y.1, y.2)
    simp only [ideal, sample_prod_bind] at h
    simp only [combine]
    grind

/-! ## The GGM instance -/

variable (d a : ℕ) {N : ℕ} (e : Fin (N + 1) ≃ (Fin d → Bool))

/-- **The GGM all-but-one vector commitment.** The root is a node seed at heap index `a`, the
leaf `c` is the `(sd, x₁)` pair of the GGM leaf `e c`, the opening at `c` is the co-path of
`e c`, and the leaf `c.succAbove i` is recomputed from the opening by `reconstruct`. -/
noncomputable def ggmAboVC : AboVC N where
  Root := P.Seed
  Leaf := P.Sd × P.X1
  Open := Fin d → P.Seed
  decLeaf := Classical.decEq _
  leaf r c := leafOut P iv d a r (e c)
  openAt r c := (expandTree P iv d a (e c) r).1
  recon c o i := (reconstruct P iv d a (e c) o (e (c.succAbove i))).getD (Classical.arbitrary _)
  recon_openAt r c i := by
    rw [reconstruct_expandTree P iv d a (e c) r _
      (fun h => Fin.succAbove_ne c i (e.injective h))]
    rfl

/-! ## Hiding -/

/-- The PRG `expand` from leaves to values. -/
abbrev expandScheme {L Sh : Type} [Fintype L] [Nonempty L] [Fintype Sh] [Nonempty Sh]
    (expand : L → Sh) : CatCrypt.Examples.PRG.PRGScheme where
  Seed := L
  Output := Sh
  stretch := expand

/-- The reduction to the PRG `expand`: a uniform opening with the challenge value. -/
noncomputable def expandRed {O Sh : Type} [Fintype O] [Nonempty O] (D : O × Sh → SPComp Bool) :
    Sh → SPComp Bool :=
  fun y => (SPComp.sample O).bind fun u => D (u, y)

/-- The distinguisher of the GGM output: the co-path and the expansion of the leaf `α`. -/
noncomputable def ggmDist {Sh : Type} (α : Fin d → Bool) (expand : P.Sd × P.X1 → Sh)
    (D : (Fin d → P.Seed) × Sh → SPComp Bool) : Out P d → SPComp Bool :=
  fun o => D (o.1, expand (o.2 α))

/-- The reduction to the node PRG at level `i` of the path to the hidden leaf `e c`. -/
noncomputable def ggmNodeRed {Sh : Type} (expand : P.Sd × P.X1 → Sh) (c : Fin (N + 1)) (i : ℕ)
    (D : (Fin d → P.Seed) × Sh → SPComp Bool) : P.Seed × P.Seed → SPComp Bool :=
  nodeRed P iv d a (e c) i (ggmDist P d (e c) expand D)

/-- The reduction to the leaf PRG at the hidden leaf `e c`. -/
noncomputable def ggmLeafRed {Sh : Type} (expand : P.Sd × P.X1 → Sh) (c : Fin (N + 1))
    (D : (Fin d → P.Seed) × Sh → SPComp Bool) : P.Sd × P.X1 → SPComp Bool :=
  leafRed P iv d a (e c) (ggmDist P d (e c) expand D)

/-- A uniform opening with the expansion of a uniform leaf against a uniform opening with a
uniform value is the PRG game of `expand` with the reduction `expandRed`. -/
theorem advantageA_sample_expand {O L Sh : Type} [Fintype O] [Nonempty O] [Fintype L]
    [Nonempty L] [Fintype Sh] [Nonempty Sh] (expand : L → Sh) (D : O × Sh → SPComp Bool) :
    AdvantageA ((SPComp.sample (O × L)).bind fun y => SPComp.pure (y.1, expand y.2))
        (liftPMF (PMF.uniformFintype (O × Sh))) D =
      CatCrypt.Examples.PRG.PRG_Adv (expandScheme expand) (expandRed D) := by
  have hR : ((SPComp.sample (O × L)).bind fun y => SPComp.pure (y.1, expand y.2)).bind D =
      (CatCrypt.Examples.PRG.PRG_Real (expandScheme expand)).bind (expandRed D) := by
    simp only [CatCrypt.Examples.PRG.PRG_Real, SPComp.bind_assoc, SPComp.pure_bind,
      sample_prod_bind]
    simp only [CatCrypt.Core.SPComp.monad_bind_eq]
    unfold CatCrypt.Crypto.FiatShamirROM.MPCitH.expandRed
    bind_swap_nf
  have hI : (liftPMF (PMF.uniformFintype (O × Sh))).bind D =
      (CatCrypt.Examples.PRG.PRG_Ideal (expandScheme expand)).bind (expandRed D) := by
    rw [← sample_eq_liftPMF, sample_prod_bind]
    exact sample_bind_comm (SPComp.sample Sh) fun u s => D (u, s)
  simp only [AdvantageA, CatCrypt.Examples.PRG.PRG_Adv, hR, hI]

/-- **Hiding of the GGM all-but-one vector commitment.** The hiding advantage at the hidden
leaf `c` and the expansion `expand` is at most the node-PRG advantages along the path to
`e c`, the leaf-PRG advantage at `e c` and the PRG advantage of `expand`, each of an
explicit reduction of the distinguisher. -/
theorem ggmAboVC_hiding {Sh : Type} [Fintype Sh] [Nonempty Sh] (expand : P.Sd × P.X1 → Sh)
    (c : Fin (N + 1)) (D : (Fin d → P.Seed) × Sh → SPComp Bool) :
    (ggmAboVC P iv d a e).hideAdv expand c D ≤
      (∑ i ∈ Finset.range d,
          FAEST.PRG_Adv (nodeScheme P iv (pathIdx d a (e c) i))
            (ggmNodeRed P iv d a e expand c i D) +
        CatCrypt.Examples.PRG.PRG_Adv (leafScheme P iv (leafIdx d a (e c)))
          (ggmLeafRed P iv d a e expand c D)) +
      CatCrypt.Examples.PRG.PRG_Adv (expandScheme expand) (expandRed D) := by
  unfold AboVC.hideAdv
  change AdvantageA (liftPMF ((PMF.uniformFintype P.Seed).map fun r =>
      ((expandTree P iv d a (e c) r).1, expand (leafOut P iv d a r (e c)))))
    (liftPMF (PMF.uniformFintype ((Fin d → P.Seed) × Sh))) D ≤ _
  have hreal : liftPMF ((PMF.uniformFintype P.Seed).map fun r =>
      ((expandTree P iv d a (e c) r).1, expand (leafOut P iv d a r (e c)))) =
      (real P iv d a (e c)).bind fun o => SPComp.pure (o.1, expand (o.2 (e c))) := by
    rw [← liftPMF_bind_pure, ← sample_eq_liftPMF]
    simp only [real, SPComp.bind_assoc, SPComp.pure_bind, expandTree_leaf]
  have hideal : ((ideal P iv d a (e c)).bind fun o => SPComp.pure (o.1, expand (o.2 (e c)))) =
      (SPComp.sample ((Fin d → P.Seed) × (P.Sd × P.X1))).bind
        fun y => SPComp.pure (y.1, expand y.2) :=
    ideal_marginal P iv d a (e c) fun y => SPComp.pure (y.1, expand y.2)
  have h1 : AdvantageA ((real P iv d a (e c)).bind fun o => SPComp.pure (o.1, expand (o.2 (e c))))
      ((ideal P iv d a (e c)).bind fun o => SPComp.pure (o.1, expand (o.2 (e c)))) D ≤
      ∑ i ∈ Finset.range d,
          FAEST.PRG_Adv (nodeScheme P iv (pathIdx d a (e c) i))
            (ggmNodeRed P iv d a e expand c i D) +
        CatCrypt.Examples.PRG.PRG_Adv (leafScheme P iv (leafIdx d a (e c)))
          (ggmLeafRed P iv d a e expand c D) := by
    rw [advantage_factorization]
    simp only [SPComp.pure_bind]
    exact ggm_hiding P iv d a (e c) (ggmDist P d (e c) expand D)
  have h2 := advantageA_sample_expand (O := Fin d → P.Seed) expand D
  rw [← hideal] at h2
  rw [hreal]
  exact (advantageA_triangle _ _ _ D).trans (add_le_add h1 h2.le)

/-! ## Time certificates -/

time_cert_try derive_reduction expandRed
time_cert_try derive_reduction ggmDist
time_cert_try derive_reduction ggmNodeRed
time_cert_try derive_reduction ggmLeafRed

end CatCrypt.Crypto.FiatShamirROM.MPCitH

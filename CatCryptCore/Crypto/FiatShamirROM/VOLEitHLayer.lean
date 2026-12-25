/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.MPCitHPoly
public import CatCryptCore.Crypto.FiatShamirROM.MPCitHTree
public import CatCryptCore.Crypto.VOLEitH.UCBavc

/-!
# VOLE layers and batch all-but-one vector commitments

The two interfaces of the seven-round VOLE-in-the-head signature of Baum et al. below its
Fiat–Shamir protocol.

* A batch all-but-one vector commitment `BAVC X` has `τ` vectors of leaves of one root and
  an opening that hides one leaf of each vector and may be rejected. `AboVC.batch` is the
  commitment of `τ` independent all-but-one commitments.
* A VOLE layer `VoleLayer F K n nm` maps leaf strings to the hashed vectors `outU`, `outV` of
  the prover and `outQ` of the verifier with `outQ = outV + Δ • outU`, and projects a hashed
  vector to `n` witness rows and `nm` masks. `PolyRel.Layer` is the layer of a polynomial
  relation of degree `d`, with `d - 1` masks.
* `baumLayer` is the layer of Baum et al.: `τ` small VOLEs whose positions lie in a subfield
  `G` of `K`, made to share the vector `u` of the first one by corrections and combined by
  elements `b` of `K` linearly independent over `G`; the masks are combinations of `lam`
  rows. Its VOLE relation is `UCBavc.vole_correlation` and the injectivity of `Δ` is the
  linear independence of `b`.

## Main definitions

* `BAVC`, `AboVC.batch`, `BAVC.hideAdv` — batch all-but-one vector commitments
* `VoleLayer`, `PolyRel.Layer` — VOLE layers
* `baumLayer` — the VOLE layer of Baum et al.

## References

* C. Baum, L. Braun, C. Delpech de Saint Guilhem, M. Klooß, E. Orsini, L. Roy, P. Scholl,
  *Publicly verifiable zero-knowledge and post-quantum signatures from VOLE-in-the-head*,
  CRYPTO 2023.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.VOLEitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open CatCrypt.Crypto.FiatShamirROM.MPCitH (PolyRel AboVC)
open scoped ENNReal

/-! ## Batch all-but-one vector commitments -/

/-- The choices of one hidden leaf in each of `τ` vectors. -/
abbrev Hid {τ : ℕ} (X : Fin τ → Type) : Type := (j : Fin τ) → X j

/-- A batch all-but-one vector commitment without its hash layer: `τ` vectors of leaves of
one root, the opening that hides one leaf of each vector, which may be rejected, and the
leaves recomputed from an opening. -/
structure BAVC {τ : ℕ} (X : Fin τ → Type) : Type 1 where
  /-- Roots. -/
  Root : Type
  /-- Leaf seeds. -/
  Leaf : Type
  /-- Openings. -/
  Open : Type
  [finRoot : Fintype Root]
  [neRoot : Nonempty Root]
  [finLeaf : Fintype Leaf]
  [neLeaf : Nonempty Leaf]
  [decLeaf : DecidableEq Leaf]
  [finOpen : Fintype Open]
  [neOpen : Nonempty Open]
  /-- The leaves of a root. -/
  leaf : Root → (j : Fin τ) → X j → Leaf
  /-- The opening that hides the leaves `i`, or nothing when it is rejected. -/
  openAt : Root → Hid X → Option Open
  /-- The leaves from an opening; the value at a hidden leaf is not used. -/
  recon : Hid X → Open → (j : Fin τ) → X j → Leaf
  /-- An accepted opening recovers the leaves other than the hidden ones. -/
  recon_openAt : ∀ r i o, openAt r i = some o → ∀ j x, x ≠ i j → recon i o j x = leaf r j x

attribute [instance] BAVC.finRoot BAVC.neRoot BAVC.finLeaf BAVC.neLeaf BAVC.decLeaf
  BAVC.finOpen BAVC.neOpen

/-- The batch commitment of `τ` independent all-but-one commitments. -/
noncomputable def AboVC.batch {N : ℕ} (V : AboVC N) (τ : ℕ) :
    BAVC (fun _ : Fin τ => Fin (N + 1)) where
  Root := Fin τ → V.Root
  Leaf := V.Leaf
  Open := Fin τ → V.Open
  leaf r j x := V.leaf (r j) x
  openAt r i := some fun j => V.openAt (r j) (i j)
  recon i o j x :=
    if h : x = i j then Classical.arbitrary V.Leaf
    else V.recon (i j) (o j) (Classical.choose (Fin.exists_succAbove_eq h))
  recon_openAt := by
    intro r i o ho j x hx
    obtain rfl : (fun j => V.openAt (r j) (i j)) = o := by simpa using ho
    simp only [hx, ↓reduceDIte, V.recon_openAt]
    rw [Classical.choose_spec (Fin.exists_succAbove_eq hx)]

/-- The hiding advantage of a distinguisher at the hidden leaves `i` for the expansion
`expand`: the opening of a uniform root with the expansions of its hidden leaves against
the opening with uniform values. -/
noncomputable def BAVC.hideAdv {τ : ℕ} {X : Fin τ → Type} (B : BAVC X) {Sh : Type}
    [Fintype Sh] [Nonempty Sh] (expand : B.Leaf → Sh) (i : Hid X)
    (D : Option B.Open × (Fin τ → Sh) → SPComp Bool) : ℝ≥0∞ :=
  AdvantageA
    (liftPMF ((PMF.uniformFintype B.Root).map fun r =>
      (B.openAt r i, fun j => expand (B.leaf r j (i j)))))
    (liftPMF ((PMF.uniformFintype (B.Root × (Fin τ → Sh))).map fun p => (B.openAt p.1 i, p.2)))
    D

/-! ## VOLE layers -/

section Layer

variable (F K : Type) [Field F] [Field K] [Algebra F K]

/-- A VOLE layer with `n` witness rows over `F` and `nm` masks over `K`: `τ` vectors of
leaf strings, the element `delta i` of `K` of the hidden leaves `i`, the published
corrections, the hashed vectors `outU` and `outV` of the prover and `outQ` of the verifier
in `K^N`, and the projection of a hashed vector to the witness rows and the masks. -/
structure VoleLayer (n nm : ℕ) : Type 1 where
  /-- The number of vectors. -/
  τ : ℕ
  /-- The leaf indices of each vector. -/
  X : Fin τ → Type
  [finX : ∀ j, Fintype (X j)]
  [decX : ∀ j, DecidableEq (X j)]
  [neX : ∀ j, Nonempty (X j)]
  /-- Leaf strings. -/
  Str : Type
  [finStr : Fintype Str]
  [neStr : Nonempty Str]
  /-- Corrections. -/
  Corr : Type
  [finCorr : Fintype Corr]
  [decCorr : DecidableEq Corr]
  /-- The length of the hashed vectors. -/
  N : ℕ
  /-- The element of the hidden leaves. -/
  delta : Hid X → K
  /-- Distinct hidden leaves have distinct elements. -/
  delta_inj : Function.Injective delta
  /-- The corrections of the leaf strings. -/
  corr : ((j : Fin τ) → X j → Str) → Corr
  /-- The prover's vector `u`. -/
  outU : ((j : Fin τ) → X j → Str) → Fin N → K
  /-- The prover's vector `v`. -/
  outV : ((j : Fin τ) → X j → Str) → Fin N → K
  /-- The verifier's vector `q` at the hidden leaves `i`. -/
  outQ : Hid X → ((j : Fin τ) → X j → Str) → Corr → Fin N → K
  /-- The verifier's vector reads only the opened leaf strings. -/
  outQ_congr : ∀ i r r' c, (∀ j x, x ≠ i j → r j x = r' j x) → outQ i r c = outQ i r' c
  /-- The VOLE relation `q = v + Δ • u`. -/
  vole : ∀ i r, outQ i r (corr r) = outV r + delta i • outU r
  /-- The witness rows and the masks of a hashed vector. -/
  proj : (Fin N → K) →ₗ[K] (Fin (n + nm) → K)
  /-- The witness rows of `u` over `F`. -/
  uW : ((j : Fin τ) → X j → Str) → Fin n → F
  /-- The witness rows of `u` lie in `F`. -/
  proj_outU : ∀ r l, proj (outU r) (Fin.castAdd nm l) = algebraMap F K (uW r l)

attribute [instance] VoleLayer.finX VoleLayer.decX VoleLayer.neX VoleLayer.finStr
  VoleLayer.neStr VoleLayer.finCorr VoleLayer.decCorr

end Layer

/-- The VOLE layers of a polynomial relation of degree `d`: `n` witness rows and `d - 1`
masks. -/
abbrev PolyRel.Layer {F K : Type} [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
    [DecidableEq K] [Algebra F K] (R : PolyRel F K) : Type 1 :=
  VoleLayer F K R.n (R.d - 1)

/-! ## The VOLE layer of Baum et al. -/

section Baum

variable {F G K : Type} [Field F] [Field G] [Field K] [Algebra F K] [Algebra G K]
  {t : ℕ} (X : Fin (t + 1) → Type) [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
  (e : ∀ j, X j → G) (b : Fin (t + 1) → K) (n nm lam p : ℕ) (β : Fin lam → K)

/-- The length `n + nm·lam + p` of the hashed vectors: the witness rows, `lam` rows for each
mask and `p` pad rows. -/
abbrev baumN : ℕ := n + nm * lam + p

/-- The embedding of a vector over `F` into `K`. -/
noncomputable def baumEmb (N : ℕ) : (Fin N → F) →+ (Fin N → K) :=
  (algebraMap F K).toAddMonoidHom.compLeft (Fin N)

/-- The position of the leaf `x` of vector `j` in `K`. -/
def baumPos (j : Fin (t + 1)) (x : X j) : K := algebraMap G K (e j x)

/-- The vector `u_j = ∑ r_j x` of the small VOLE `j`. -/
def baumU (r : (j : Fin (t + 1)) → X j → Fin (baumN n nm lam p) → F) (j : Fin (t + 1)) :
    Fin (baumN n nm lam p) → F :=
  ∑ x, r j x

/-- The projection to the witness rows and the masks, each mask the combination of its
`lam` rows by `β`; the `p` pad rows are ignored. -/
noncomputable def baumProj : (Fin (baumN n nm lam p) → K) →ₗ[K] (Fin (n + nm) → K) :=
  LinearMap.pi fun o => Fin.addCases (motive := fun _ => (Fin (baumN n nm lam p) → K) →ₗ[K] K)
    (fun l => LinearMap.proj (Fin.castAdd p (Fin.castAdd _ l)))
    (fun s => ∑ k, β k • LinearMap.proj (Fin.castAdd p (Fin.natAdd n (finProdFinEquiv (s, k)))))
    o

/-- The element `Δ = ∑ j, e j (i j) • b j` of the hidden leaves `i`. -/
def baumDelta (i : Hid X) : K := ∑ j, e j (i j) • b j

/-- The corrections `u_0 - u_j`. -/
def baumCorr (r : (j : Fin (t + 1)) → X j → Fin (baumN n nm lam p) → F) :
    Fin (t + 1) → Fin (baumN n nm lam p) → F :=
  fun j => baumU X n nm lam p r 0 - baumU X n nm lam p r j

/-- The prover's vector `v = -∑ j, b j • ∑ x, e j x • r j x`. -/
noncomputable def baumV (r : (j : Fin (t + 1)) → X j → Fin (baumN n nm lam p) → F) :
    Fin (baumN n nm lam p) → K :=
  -∑ j, b j • ∑ x, baumPos (K := K) X e j x • baumEmb (K := K) _ (r j x)

/-- The verifier's vector: the combination by `b` of the values `∑_{x ≠ i j} (e j (i j) - e j x)
• r j x` of the small VOLEs, each shifted by its correction. -/
noncomputable def baumQ (i : Hid X) (r : (j : Fin (t + 1)) → X j → Fin (baumN n nm lam p) → F)
    (c : Fin (t + 1) → Fin (baumN n nm lam p) → F) : Fin (baumN n nm lam p) → K :=
  ∑ j, b j • (∑ x ∈ Finset.univ.erase (i j),
      (baumPos (K := K) X e j (i j) - baumPos (K := K) X e j x) • baumEmb (K := K) _ (r j x) +
    baumPos (K := K) X e j (i j) • baumEmb (K := K) _ (c j))

omit [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)] in
/-- Distinct hidden leaves have distinct elements `Δ` when the positions are injective and
the elements `b` are linearly independent over `G`. -/
theorem baumDelta_injective (he : ∀ j, Function.Injective (e j)) (hb : LinearIndependent G b) :
    Function.Injective (baumDelta X e b) := by
  intro i i' h
  have hc : ∀ j, e j (i j) = e j (i' j) := by
    have h0 := Fintype.linearIndependent_iff.mp hb (fun j => e j (i j) - e j (i' j))
      (by simpa [baumDelta, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using h)
    exact fun j => sub_eq_zero.mp (h0 j)
  funext j
  exact he j (hc j)

/-- The verifier's vector reads only the opened leaf strings. -/
theorem baumQ_congr (i : Hid X) (r r' : (j : Fin (t + 1)) → X j → Fin (baumN n nm lam p) → F)
    (c : Fin (t + 1) → Fin (baumN n nm lam p) → F) (h : ∀ j x, x ≠ i j → r j x = r' j x) :
    baumQ X e b n nm lam p i r c = baumQ X e b n nm lam p i r' c := by
  unfold baumQ
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun x hx => ?_
  grind

/-- The shifted value of the small VOLE `j` is `e j (i j) • u_0 - ∑ x, e j x • r j x`, by
`UCBavc.vole_correlation`. -/
theorem baumQ_term (i : Hid X) (r : (j : Fin (t + 1)) → X j → Fin (baumN n nm lam p) → F)
    (j : Fin (t + 1)) :
    ∑ x ∈ Finset.univ.erase (i j),
      (baumPos (K := K) X e j (i j) - baumPos (K := K) X e j x) • baumEmb (K := K) _ (r j x) +
      baumPos (K := K) X e j (i j) • baumEmb (K := K) _ (baumCorr X n nm lam p r j) =
      baumPos (K := K) X e j (i j) • baumEmb (K := K) _ (baumU X n nm lam p r 0) -
        ∑ x, baumPos (K := K) X e j x • baumEmb (K := K) _ (r j x) := by
  rw [FAEST.UCBavc.vole_correlation]
  simp only [baumCorr, baumU, map_sub, map_sum, smul_sub]
  abel

/-- **The VOLE relation** of the layer, from `UCBavc.vole_correlation` at each small VOLE. -/
theorem baumQ_corr (i : Hid X) (r : (j : Fin (t + 1)) → X j → Fin (baumN n nm lam p) → F) :
    baumQ X e b n nm lam p i r (baumCorr X n nm lam p r) =
      baumV X e b n nm lam p r +
        baumDelta X e b i • baumEmb (K := K) _ (baumU X n nm lam p r 0) := by
  unfold baumQ baumV baumDelta
  simp only [baumQ_term]
  rw [Finset.sum_smul, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_sub, smul_smul, baumPos, mul_comm, ← Algebra.smul_def]

/-- **The VOLE layer of Baum et al.** The `t + 1` small VOLEs have the leaf strings `r j x`
over `F`, the positions `e j x` in `G` and the hidden element `e j (i j)`; the corrections
`u_0 - u_j` give every small VOLE the vector `u_0`, and the elements `b j` combine them into
`Δ = ∑ j, e j (i j) • b j`. -/
noncomputable def baumLayer [Fintype F] [DecidableEq F] [∀ j, Nonempty (X j)]
    (he : ∀ j, Function.Injective (e j)) (hb : LinearIndependent G b) :
    VoleLayer F K n nm where
  τ := t + 1
  X := X
  Str := Fin (baumN n nm lam p) → F
  Corr := Fin (t + 1) → Fin (baumN n nm lam p) → F
  N := baumN n nm lam p
  delta := baumDelta X e b
  delta_inj := baumDelta_injective X e b he hb
  corr := baumCorr X n nm lam p
  outU r := baumEmb (K := K) _ (baumU X n nm lam p r 0)
  outV := baumV X e b n nm lam p
  outQ := baumQ X e b n nm lam p
  outQ_congr := baumQ_congr X e b n nm lam p
  vole := baumQ_corr X e b n nm lam p
  proj := baumProj n nm lam p β
  uW r l := baumU X n nm lam p r 0 (Fin.castAdd p (Fin.castAdd _ l))
  proj_outU := by
    intro r l
    simp [baumProj, baumEmb]

end Baum

end CatCrypt.Crypto.FiatShamirROM.VOLEitH

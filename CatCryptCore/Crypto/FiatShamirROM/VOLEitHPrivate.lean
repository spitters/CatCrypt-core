/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.SDitHSig
public import CatCryptCore.Crypto.FiatShamirROM.PERKSig

/-!
# Privacy of the VOLE layer of Baum et al.

The layer of Baum et al. (`baumLayer`) is private at every witness of a complete relation
(`Params7.Private`) when the kernel of each consistency hash reaches every shift of the
witness rows and of the masks (`Params7.HashMask`). The argument is a one-time pad on the
strings of the hidden leaves (Baum et al., CRYPTO 2023, zero-knowledge of the
VOLE-in-the-head signature): adding one vector `s` to every hidden string leaves the
corrections and shifts the vector `u` by `s`. For `s` in the kernel of the hash whose
witness rows carry the difference of the two witnesses and whose masks cancel the difference
of the two constraint polynomials in the coefficients `1, …, d - 1`, the honest messages on
the shifted strings are the simulated messages; the shift is a bijection of the hidden
strings, so the two laws agree.

## Main definitions

* `VoleLayer.HidShift` — the vector `u` of the hidden strings can be shifted by the vector
  `u` of any leaf strings, by an injective map that leaves the corrections
* `Params7.HashMask` — the kernel of each consistency hash reaches every shift of the
  witness rows and of the masks
* `maskFix` — the mask shift that cancels a polynomial in the coefficients `1, …, d - 1`

## Main statements

* `baumLayer_hidShift` — the layer of Baum et al. has hidden shifts
* `Params7.private_of_hidShift` — a layer with hidden shifts is private at every witness of
  a complete relation under `HashMask`
* `baumLayer_hashMask` — a hash `[H₀ | I]` with the identity on the pad rows satisfies
  `HashMask` for the layer of Baum et al. when the mask combination spans `K` over `F`
* `baumLayer_private` — the layer of Baum et al. is private under `HashMask`
* `sdith_eufcma_le'`, `PERKSig.Spec.perk_eufcma_le'` — EUF-CMA of the two instances with the
  privacy hypothesis replaced by the spanning of the mask combination
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.VOLEitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open scoped ENNReal Matrix

/-! ## Hidden shifts of a layer -/

section Shift

variable {F K : Type} [Field F] [Field K] [Algebra F K] {n nm : ℕ}

/-- The leaf strings `r` with the strings `h` at the hidden leaves `i`. -/
def VoleLayer.fillAt (L : VoleLayer F K n nm) (i : Hid L.X) (r : (j : Fin L.τ) → L.X j → L.Str)
    (h : Fin L.τ → L.Str) : (j : Fin L.τ) → L.X j → L.Str := fun j x =>
  if x = i j then h j else r j x

/-- **Hidden shifts.** For all hidden leaves `i`, leaf strings `r` and `r'`, an injective
map of the strings at the hidden leaves leaves the corrections and adds the vector `u` of
`r'` to the vector `u`. -/
def VoleLayer.HidShift (L : VoleLayer F K n nm) : Prop :=
  ∀ (i : Hid L.X) (r r' : (j : Fin L.τ) → L.X j → L.Str),
    ∃ S : (Fin L.τ → L.Str) → (Fin L.τ → L.Str), Function.Injective S ∧
      ∀ h, L.corr (L.fillAt i r (S h)) = L.corr (L.fillAt i r h) ∧
        L.outU (L.fillAt i r (S h)) = L.outU (L.fillAt i r h) + L.outU r'

end Shift

section Baum

variable {F G K : Type} [Field F] [Field G] [Field K] [Algebra F K] [Algebra G K]
  [Fintype F] [DecidableEq F]
  {t : ℕ} (X : Fin (t + 1) → Type) [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
  [∀ j, Nonempty (X j)]
  (e : ∀ j, X j → G) (b : Fin (t + 1) → K) (n nm lam p : ℕ) (β : Fin lam → K)
  (he : ∀ j, Function.Injective (e j)) (hb : LinearIndependent G b)

omit [Fintype F] [DecidableEq F] [∀ j, Nonempty (X j)] in
/-- Adding `s` to every hidden string adds `s` to every vector `u_j`. -/
theorem baumU_fill_add (i : Hid X) (r : (j : Fin (t + 1)) → X j → Fin (baumN n nm lam p) → F)
    (h : Fin (t + 1) → Fin (baumN n nm lam p) → F) (s : Fin (baumN n nm lam p) → F)
    (j : Fin (t + 1)) :
    baumU X n nm lam p (fun j x => if x = i j then h j + s else r j x) j =
      baumU X n nm lam p (fun j x => if x = i j then h j else r j x) j + s := by
  unfold baumU
  have hx : ∀ x, (if x = i j then h j + s else r j x) =
      (if x = i j then h j else r j x) + if x = i j then s else 0 := by
    intro x
    split_ifs <;> simp
  simp only [hx, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The layer of Baum et al. has hidden shifts**: adding the vector `u_0` of `r'` to every
hidden string. -/
theorem baumLayer_hidShift : (baumLayer (F := F) (K := K) X e b n nm lam p β he hb).HidShift := by
  unfold VoleLayer.HidShift VoleLayer.fillAt baumLayer
  dsimp only
  intro i r r'
  refine ⟨fun (h : Fin (t + 1) → Fin (baumN n nm lam p) → F) (j : Fin (t + 1)) =>
    (h j + baumU X n nm lam p r' 0 : Fin (baumN n nm lam p) → F), ?_, fun h => ⟨?_, ?_⟩⟩
  · intro h1 h2 h12
    funext j
    exact add_right_cancel (congrFun h12 j)
  · change baumCorr X n nm lam p
        (fun j x => if x = i j then h j + baumU X n nm lam p r' 0 else r j x)
      = baumCorr X n nm lam p (fun j x => if x = i j then h j else r j x)
    funext j
    simp only [baumCorr, baumU_fill_add]
    abel
  · change baumEmb (K := K) _ (baumU X n nm lam p
        (fun j x => if x = i j then h j + baumU X n nm lam p r' 0 else r j x) 0) =
      baumEmb (K := K) _ (baumU X n nm lam p (fun j x => if x = i j then h j else r j x) 0) +
        baumEmb (K := K) _ (baumU X n nm lam p r' 0)
    rw [baumU_fill_add, map_add]

/-- **The padded hash masks the layer of Baum et al.** When the mask combination `β` spans
`K` over `F`, for every hash `[H₀ | I]` with the identity on the `p` pad rows, every shift
`δ` of the witness rows and every shift `m` of the masks, some leaf strings have a vector
`u` in the kernel of the hash with witness rows `δ` and masks `m`: the mask rows combine to
`m` and the pad rows cancel `H₀` on the rest. -/
theorem baumLayer_hashMask (hβ : Submodule.span F (Set.range β) = ⊤)
    (H₀ : Matrix (Fin p) (Fin (n + nm * lam)) F) (δ : Fin n → F) (m : Fin nm → K) :
    ∃ r' : (j : Fin (t + 1)) → X j → Fin (baumN n nm lam p) → F,
      (baumLayer (F := F) (K := K) X e b n nm lam p β he hb).uW r' = δ ∧
      (∀ s, (baumLayer (F := F) (K := K) X e b n nm lam p β he hb).proj
        ((baumLayer (F := F) (K := K) X e b n nm lam p β he hb).outU r') (Fin.natAdd _ s) =
          m s) ∧
      ((Matrix.fromCols H₀ 1).submatrix id finSumFinEquiv.symm).map (algebraMap F K) *ᵥ
        (baumLayer (F := F) (K := K) X e b n nm lam p β he hb).outU r' = 0 := by
  classical
  have hμ : ∀ s, ∃ c : Fin lam → F, ∑ k, c k • β k = m s := fun s =>
    (Submodule.mem_span_range_iff_exists_fun F).1 (hβ ▸ Submodule.mem_top)
  choose μ hμ using hμ
  set um : Fin (n + nm * lam) → F :=
    Fin.append δ (fun i => μ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) with hum
  set u : Fin (baumN n nm lam p) → F := Fin.append um (-(H₀ *ᵥ um)) with hu
  set r' : (j : Fin (t + 1)) → X j → Fin (baumN n nm lam p) → F :=
    fun j x => if j = 0 then (if x = Classical.arbitrary (X j) then u else 0) else 0 with hr'
  have h0 : baumU X n nm lam p r' 0 = u := by
    simp [baumU, hr']
  refine ⟨r', ?_, ?_, ?_⟩
  · funext l
    change baumU (F := F) X n nm lam p r' 0 (Fin.castAdd p (Fin.castAdd _ l)) = δ l
    rw [h0]
    simp [hu, hum]
  · intro s
    change baumProj n nm lam p β (baumEmb (K := K) _ (baumU (F := F) X n nm lam p r' 0))
      (Fin.natAdd _ s) = m s
    rw [h0, ← hμ s]
    simp [baumProj, baumEmb, hu, hum, Algebra.smul_def, mul_comm, -finProdFinEquiv_symm_apply]
  · change _ *ᵥ baumEmb (K := K) _ (baumU (F := F) X n nm lam p r' 0) = 0
    rw [h0]
    have hM0 : (Matrix.fromCols H₀ 1).submatrix id finSumFinEquiv.symm *ᵥ u = 0 := by
      simp only [hu, Matrix.submatrix_mulVec_equiv, Matrix.fromCols_mulVec]
      funext i
      simp [Function.comp_def, Fin.append]
    funext i
    have := RingHom.map_mulVec (algebraMap F K)
      ((Matrix.fromCols H₀ 1).submatrix id finSumFinEquiv.symm) u i
    rw [hM0] at this
    exact this.symm.trans (by simp)

end Baum

/-! ## The mask shift -/

section MaskFix

variable {K : Type} [Field K]

/-- The mask shift `m_k = ∑_{k < u < d} Δ^(u - k - 1)·E_u`: the polynomial
`(X - Δ)·∑_k m_k X^k` has the coefficients of `E` in the degrees `1, …, d - 1`. -/
noncomputable def maskFix (d : ℕ) (Δ : K) (E : Polynomial K) (k : ℕ) : K :=
  ∑ u ∈ Finset.Ico (k + 1) d, Δ ^ (u - k - 1) * E.coeff u

/-- The mask shift vanishes from `d - 1` on. -/
theorem maskFix_eq_zero (d : ℕ) (Δ : K) (E : Polynomial K) (k : ℕ) (hk : d ≤ k + 1) :
    maskFix d Δ E k = 0 := by
  simp [maskFix, Finset.Ico_eq_empty_of_le hk]

/-- The coefficients of `∑_{s < d} C (g s)·X^s` are the values of `g` when `g` vanishes from
`d` on. -/
theorem coeff_sum_C_mul_X_pow (d : ℕ) (g : ℕ → K) (hg : ∀ k, d ≤ k → g k = 0) (k : ℕ) :
    (∑ s : Fin d, Polynomial.C (g s) * Polynomial.X ^ (s : ℕ)).coeff k = g k := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Fin.sum_univ_eq_sum_range (fun s => if k = s then g s else 0)]
  simp_all

/-- **The mask shift cancels** `E` in the degrees `1, …, d - 1`. -/
theorem coeff_X_sub_C_mul_maskFix (d : ℕ) (Δ : K) (E : Polynomial K) (t : ℕ) (h1 : 1 ≤ t)
    (ht : t < d) :
    ((Polynomial.X - Polynomial.C Δ) *
      ∑ s : Fin (d - 1), Polynomial.C (maskFix d Δ E s) * Polynomial.X ^ (s : ℕ)).coeff t =
      E.coeff t := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hg : ∀ k, d - 1 ≤ k → maskFix d Δ E k = 0 := fun k hk =>
    maskFix_eq_zero d Δ E k (by omega)
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
    coeff_sum_C_mul_X_pow _ _ hg, coeff_sum_C_mul_X_pow _ _ hg]
  unfold maskFix
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : t + 1 < d), Finset.mul_sum]
  have hterm : ∀ u ∈ Finset.Ico (t + 1 + 1) d,
      Δ ^ (u - t - 1) * E.coeff u = Δ * (Δ ^ (u - (t + 1) - 1) * E.coeff u) := by
    intro u hu
    have hu' := (Finset.mem_Ico.mp hu).1
    rw [← mul_assoc, ← pow_succ']
    congr 2
    omega
  rw [Finset.sum_congr rfl hterm]
  simp

end MaskFix

/-! ## Privacy from hidden shifts -/

namespace Params7

variable {F K : Type} [Field F] [Field K] [Algebra F K] (P : Params7 F K)

/-- **Masking by the hash kernel.** For every first challenge, every shift `δ` of the witness
rows and every shift `m` of the masks, some leaf strings have a vector `u` in the kernel of
the consistency hash with witness rows `δ` and masks `m`. -/
def HashMask : Prop :=
  ∀ (c1 : P.C1) (δ : Fin P.R.n → F) (m : Fin (P.R.d - 1) → K), ∃ r' : P.Leaves,
    P.L.uW r' = δ ∧ (∀ s, P.L.proj (P.L.outU r') (Fin.natAdd _ s) = m s) ∧
      P.hash c1 *ᵥ P.L.outU r' = 0

/-- **Privacy from hidden shifts.** A layer with hidden shifts is private at every witness of
a complete relation of positive degree when the kernel of the hash masks the witness rows and
the masks. -/
theorem private_of_hidShift (hC : P.R.Complete) (hd : 0 < P.R.d) (hS : P.L.HidShift)
    (hM : P.HashMask) (x : P.R.X) : P.Private x := by
  classical
  intro i r c1 ch
  set x0 := Classical.arbitrary P.R.X with hx0
  set Δ := P.L.delta i with hΔ
  set δ : Fin P.R.n → F := fun l => P.R.enc x0 l - P.R.enc x l with hδ
  set δK : Fin P.R.n → K := fun l => algebraMap F K (δ l) with hδK
  set E : (Fin P.R.n → K) → Polynomial K := fun w =>
    P.R.checkPoly (P.R.stmt x) ch (fun l => algebraMap F K (P.R.enc x l)) w -
      P.R.checkPoly (P.R.stmt x0) ch (fun l => algebraMap F K (P.R.enc x0 l)) (w - Δ • δK)
    with hE
  set mf : (Fin P.R.n → K) → Fin (P.R.d - 1) → K := fun w s => maskFix P.R.d Δ (E w) s
    with hmf
  choose rt hrtW hrtM hrtH using fun w => hM c1 δ (mf w)
  choose S hSinj hS using fun w => hS i r (rt w)
  set σ : (Fin P.L.τ → P.L.Str) → (Fin P.L.τ → P.L.Str) := fun h =>
    S (P.macW (P.fillHid i r h)) h with hσ
  have hcorr : ∀ h, P.L.corr (P.fillHid i r (σ h)) = P.L.corr (P.fillHid i r h) := fun h =>
    (hS _ h).1
  have hU : ∀ h, P.L.outU (P.fillHid i r (σ h)) =
      P.L.outU (P.fillHid i r h) + P.L.outU (rt (P.macW (P.fillHid i r h))) := fun h =>
    (hS _ h).2
  have hQ : ∀ h, P.L.outQ i (P.fillHid i r (σ h)) (P.L.corr (P.fillHid i r (σ h))) =
      P.L.outQ i (P.fillHid i r h) (P.L.corr (P.fillHid i r h)) := by
    intro h
    rw [hcorr]
    exact P.L.outQ_congr _ _ _ _ fun j x hx => by simp [fillHid, hx]
  have hV : ∀ h, P.L.outV (P.fillHid i r (σ h)) =
      P.L.outV (P.fillHid i r h) - Δ • P.L.outU (rt (P.macW (P.fillHid i r h))) := by
    intro h
    have h1 := P.L.vole i (P.fillHid i r (σ h))
    have h2 := P.L.vole i (P.fillHid i r h)
    rw [hQ h, hU h, h2, smul_add] at h1
    rw [eq_sub_iff_add_eq]
    grind
  have hW : ∀ h, P.macW (P.fillHid i r (σ h)) = P.macW (P.fillHid i r h) - Δ • δK := by
    intro h
    funext l
    simp only [macW, hV, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, P.L.proj_outU, hrtW,
      hδK]
  have hσinj : Function.Injective σ := by
    intro h1 h2 h12
    have hw : P.macW (P.fillHid i r h1) = P.macW (P.fillHid i r h2) := by
      have := congrArg (fun h => P.macW (P.fillHid i r h)) h12
      simp only [hW] at this
      exact sub_left_injective this
    have h12' : S (P.macW (P.fillHid i r h2)) h1 = S (P.macW (P.fillHid i r h2)) h2 := by
      rw [← hw]
      grind
    exact hSinj _ h12'
  have huW : ∀ h, P.L.uW (P.fillHid i r (σ h)) = P.L.uW (P.fillHid i r h) + δ := by
    intro h
    funext l
    apply (algebraMap F K).injective
    have := congrArg (fun v => P.L.proj v (Fin.castAdd _ l)) (hU h)
    simp only [map_add, Pi.add_apply, P.L.proj_outU, hrtW] at this
    simpa [map_add] using this
  have hd' : ∀ h, P.dOf x0 (P.fillHid i r (σ h)) = P.dOf x (P.fillHid i r h) := by
    intro h
    funext l
    simp only [dOf, huW, hδ, Pi.add_apply]
    ring
  have hmask : ∀ h, P.maskPoly (P.fillHid i r (σ h)) = P.maskPoly (P.fillHid i r h) +
      (Polynomial.X - Polynomial.C Δ) *
        ∑ s : Fin (P.R.d - 1), Polynomial.C (mf (P.macW (P.fillHid i r h)) s) *
          Polynomial.X ^ (s : ℕ) := by
    intro h
    simp only [maskPoly, hV, hU, map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hrtM, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Polynomial.C_mul]
    ring
  have hcoef : ∀ h (u : Fin P.R.d), (u : ℕ) ≠ 0 →
      P.qsMsg x0 ch (P.fillHid i r (σ h)) u = P.qsMsg x ch (P.fillHid i r h) u := by
    intro h u hu
    have ht : 1 ≤ (u : ℕ) := Nat.one_le_iff_ne_zero.mpr hu
    simp only [qsMsg, hW, hmask, Polynomial.coeff_add, hmf]
    rw [coeff_X_sub_C_mul_maskFix _ _ _ _ ht u.isLt]
    simp only [hE, Polynomial.coeff_sub]
    ring
  have hmsg : ∀ h, P.msgs x c1 ch (P.fillHid i r h) =
      P.simMsgs (P.R.stmt x) i c1 ch (P.fillHid i r (σ h)) := by
    intro h
    simp only [msgs, simMsgs, ← hx0]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · exact (hcorr h).symm
    · simp only [uHash, hU, Matrix.mulVec_add, hrtH, add_zero]
    · simp only [vHash, hV, Matrix.mulVec_sub, Matrix.mulVec_smul, hrtH, smul_zero, sub_zero]
    · exact (hd' h).symm
    · funext u
      by_cases hu : (u : ℕ) = 0
      · have hc := P.complete_qs hC hd x ch (P.fillHid i r h) i
        unfold qsOK at hc
        have hsum : ∑ v : Fin P.R.d, P.qsMsg x ch (P.fillHid i r h) v * Δ ^ (v : ℕ) -
            ∑ v : Fin P.R.d, P.qsMsg x0 ch (P.fillHid i r (σ h)) v * Δ ^ (v : ℕ) =
            P.qsMsg x ch (P.fillHid i r h) u - P.qsMsg x0 ch (P.fillHid i r (σ h)) u := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single u]
          · rw [hu, pow_zero]
            ring
          · intro v _ hv
            rw [hcoef h v fun h0 => hv (Fin.ext (h0.trans hu.symm))]
            ring
          · intro hu'
            exact absurd (Finset.mem_univ u) hu'
        simp only [simA, hu, ite_true, hQ, hd']
        rw [← hc, ← hΔ, hsum]
        ring
      · simp only [simA, hu, ite_false]
        exact (hcoef h u hu).symm
  have hbij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσinj
  calc (PMF.uniformFintype (Fin P.L.τ → P.L.Str)).map
        (fun h => P.msgs x c1 ch (P.fillHid i r h))
      = (PMF.uniformFintype (Fin P.L.τ → P.L.Str)).map
        ((fun h => P.simMsgs (P.R.stmt x) i c1 ch (P.fillHid i r h)) ∘ σ) := by
        congr 1
        funext h
        exact hmsg h
    _ = _ := by
        rw [← PMF.map_comp]
        congr 1
        exact PMF.uniformFintype_map_equiv (Equiv.ofBijective σ hbij)

end Params7

/-! ## The layer of Baum et al. and the two instances -/

section BaumPrivate

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [DecidableEq F]

/-- **The layer of Baum et al. is private** at every witness of a complete relation of positive
degree when the kernel of the hash masks the witness rows and the masks (`HashMask`). -/
theorem baumLayer_private (P : Params7 F K) {G : Type} [Field G] [Algebra G K] {t : ℕ}
    {X : Fin (t + 1) → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    [∀ j, Nonempty (X j)] (e : ∀ j, X j → G) (b : Fin (t + 1) → K) {lam p : ℕ}
    (β : Fin lam → K) (he : ∀ j, Function.Injective (e j)) (hb : LinearIndependent G b)
    (hL : P.L = baumLayer X e b P.R.n (P.R.d - 1) lam p β he hb) (hC : P.R.Complete)
    (hd : 0 < P.R.d) (hM : P.HashMask) (x : P.R.X) : P.Private x := by
  refine P.private_of_hidShift hC hd ?_ hM x
  rw [hL]
  exact baumLayer_hidShift X e b _ _ lam p β he hb

end BaumPrivate

open CatCrypt.Crypto.FiatShamirROM.MPCitH in
/-- **EUF-CMA of the VOLE-in-the-head signature of the relaxed syndrome decoding relation**
(`sdith_eufcma_le`) with the privacy of the layer discharged by `baumLayer_private` and
`baumLayer_hashMask`: the mask combination `β` spans `K` over `F`. -/
theorem sdith_eufcma_le' {F K : Type} [Field F] [Field K] [Algebra F K] {m W D b : ℕ}
    [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] [NeZero D]
    (Q : SDitHVoleParams F K m W D b) (M : Type) [DecidableEq M]
    {εH εΔ : ℝ≥0∞}
    (hH : ∀ z : Fin (baumN (W * (D * b)) (D - 1) Q.lam Q.kc) → K, z ≠ 0 →
      (PMF.uniformFintype Q.C1).toOuterMeasure {c1 | Q.hash c1 *ᵥ z = 0} ≤ εH)
    (hΔ : ∀ δ : K, (PMF.uniformFintype Q.C3).toOuterMeasure
      {c3 | Q.acc c3 = true ∧ baumDelta Q.X Q.e Q.bv (Q.decode c3) = δ} ≤ εΔ)
    (hAcc : Q.toParams7.AccFixed) (hβ : Submodule.span F (Set.range Q.β) = ⊤)
    {N qH qS : ℕ}
    (hN : qH + (Q.toParams7.protocol M).V + (Q.toParams7.protocol M).μ * qS ≤ N)
    (A : (Q.toParams7.protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      (Q.toParams7.protocol M).relAdvantage (fun y w => Q.toParams7.R.stmt w = y)
        (slReductionCls (Q.toParams7.logExtractor M Q.slopes
          (sdith_arithSound F K m W D b Q.gen) (Q.laws hH hΔ) N) A) +
      (Q.toParams7.extTerm M εH (Fintype.card K : ℝ≥0∞)⁻¹ εΔ N qH qS +
        Q.toParams7.keyTerm M qH qS) +
      ∑ k ∈ Finset.range qS, Q.toParams7.hybTermNF M k A :=
  sdith_eufcma_le Q M hH hΔ hAcc
    (fun x _ => baumLayer_private Q.toParams7 Q.e Q.bv Q.β Q.e_inj Q.bv_indep rfl
      (sdith_complete F K m W D b Q.gen) (Nat.pos_of_ne_zero (NeZero.ne D))
      (fun c1 δ μ => baumLayer_hashMask Q.X Q.e Q.bv _ _ Q.lam Q.kc Q.β Q.e_inj Q.bv_indep hβ
        (Q.hash₀ c1) δ μ) x) hN A

namespace PERKSig.Spec

open CatCrypt.Crypto.FiatShamirROM.MPCitH (perk_arithSound perk_complete)

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [DecidableEq F]
  [Fintype K] [DecidableEq K] {D b r t : ℕ} [NeZero b] (S : Spec F K D b r t)

/-- **EUF-CMA of PERK** (`perk_eufcma_le`) with the privacy of the layer discharged by
`baumLayer_private` and `baumLayer_hashMask`: the mask combination `β` spans `K` over
`F`. -/
theorem perk_eufcma_le' (M : Type) [DecidableEq M] {εH εΔ : ℝ≥0∞}
    (hH : ∀ z : Fin (baumN S.rel.n (S.rel.d - 1) S.lam S.kc) → K, z ≠ 0 →
      (PMF.uniformFintype S.C1).toOuterMeasure {c1 | S.hash c1 *ᵥ z = 0} ≤ εH)
    (hΔ : ∀ δ : K, (PMF.uniformFintype S.C3).toOuterMeasure
      {c3 | S.acc c3 = true ∧ baumDelta S.X S.e S.basis (S.decode c3) = δ} ≤ εΔ)
    (hAcc : S.params.AccFixed) (hβ : Submodule.span F (Set.range S.β) = ⊤)
    {N qH qS : ℕ}
    (hN : qH + (S.params.protocol M).V + (S.params.protocol M).μ * qS ≤ N)
    (A : (S.params.protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      (S.params.protocol M).relAdvantage (fun y w => S.params.R.stmt w = y)
        (slReductionCls (S.params.logExtractor M S.slopes (perk_arithSound K S.gen)
          (S.perk_laws hH hΔ) N) A) +
      (S.params.extTerm M εH (Fintype.card K : ℝ≥0∞)⁻¹ εΔ N qH qS + S.params.keyTerm M qH qS) +
      ∑ k ∈ Finset.range qS, S.params.hybTermNF M k A := by
  have hd : 0 < S.params.R.d := lt_of_lt_of_le two_pos (le_max_left 2 D)
  exact S.perk_eufcma_le M hH hΔ hAcc
    (fun x _ => baumLayer_private S.params S.e S.basis S.β S.e_inj S.basis_li rfl
      (perk_complete K S.gen) hd
      (fun c1 δ μ => baumLayer_hashMask S.X S.e S.basis _ _ S.lam S.kc S.β S.e_inj S.basis_li hβ
        (S.hash₀ c1) δ μ) x) hN A

end PERKSig.Spec

end CatCrypt.Crypto.FiatShamirROM.VOLEitH

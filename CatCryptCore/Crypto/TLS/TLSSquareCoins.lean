/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquare
public import CatCryptCore.Crypto.UCCoupling
public import CatCryptCore.Crypto.TVHops

/-!
# The TLS 1.3 real protocol over a coin map

For algorithms `A : TLSAlg S W Tr VK SK Sig Sec` and a coin map `f : S' → S`, the algorithms
`A.comap f` draw their ephemeral secrets in `S'` and use `f` of them as secrets of `A`. The real
protocol of `A.comap f` realizes the real protocol of `A` with bound `Z.input.rounds` times the
statistical distance of the image of the uniform law of `S'` under `f` from the uniform law of
`S`: each activation draws at most one ephemeral secret (`hello` the client's, `srvRecv` the
server's), and the two draws are coupled within that distance with `f` of the left draw equal to
the right draw.

## Main definitions

* `TLSAlg.comap`: the algorithms with the coin map `f`.
* `ephMap`: the state map applying `f` to the recorded ephemeral secrets.

## Main results

* `liftRApprox_ofPMF_comap`: two laws whose image under `G` and second law have one-sided
  statistical distances at most `ε` are coupled at grade `ε` on the graph of `G`.
* `gameK_comap_oracle_coupling`: one query of the oracle game of `A.comap f` and of `A`, from
  states related by `ephMap f`, coupled on the graph of `Prod.map id (ephMap f)`.
* `tlsRealOfK_comap_realizes`: the realization statement.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSSquare

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational CatCrypt.NonUniform
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCCoupling
open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp)
open scoped ENNReal

/-! ## Couplings of `PMF` laws -/

section Couplings

variable {α β γ δ : Type}

/-- The one-sided statistical distance is at most the total-variation distance. -/
theorem tvMargin_le_tvDist_of (d₁ d₂ : SDistr α) : tvMargin d₁ d₂ ≤ tvDist d₁ d₂ := by
  classical
  set p : α → Prop := fun a => d₂ (some a) ≤ d₁ (some a) with hp
  set f : Option α → ℝ≥0∞ :=
    fun x => match x with | none => 0 | some a => if p a then 1 else 0 with hf
  set A₁ : α → ℝ≥0∞ := fun a => if p a then d₁ (some a) else 0 with hA₁
  set A₂ : α → ℝ≥0∞ := fun a => if p a then d₂ (some a) else 0 with hA₂
  have hf_le : ∀ x, f x ≤ 1 := by
    intro x; cases x with
    | none => simp [hf]
    | some a => by_cases ha : p a <;> simp [hf, ha]
  have hmargin : tvMargin d₁ d₂ = ∑' a, (A₁ a - A₂ a) := by
    unfold tvMargin
    refine tsum_congr fun a => ?_
    by_cases ha : p a
    · grind
    · simp [hA₁, hA₂, ha, tsub_eq_zero_of_le (le_of_lt (not_le.mp ha))]
  have hA₂_le : ∑' a, A₂ a ≤ 1 := by
    refine le_trans (ENNReal.tsum_le_tsum fun a => ?_) (SDistr.tsum_some_le_one d₂)
    by_cases ha : p a <;> simp [hA₂, ha]
  have hA₂_ne : ∑' a, A₂ a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hA₂_le
  have hle : ∀ a, A₂ a ≤ A₁ a := by
    intro a; by_cases ha : p a
    · simp only [hA₁, hA₂, ite_eq_left ha]; exact ha
    · grind
  have htsub : ∑' a, (A₁ a - A₂ a) = (∑' a, A₁ a) - ∑' a, A₂ a := by
    have hadd : ∑' a, A₁ a = (∑' a, (A₁ a - A₂ a)) + ∑' a, A₂ a := by
      rw [← ENNReal.tsum_add]
      exact tsum_congr fun a => (tsub_add_cancel_of_le (hle a)).symm
    rw [hadd, ENNReal.add_sub_cancel_right hA₂_ne]
  have hAf : ∀ (d : SDistr α) (A : α → ℝ≥0∞),
      (∀ a, A a = if p a then d (some a) else 0) →
      ∑' a, A a = ∑' x, d x * f x := by
    intro d A hA
    rw [SDistr.tsum_option_none_zero (fun x => d x * f x) (by simp [hf])]
    refine tsum_congr fun a => ?_
    rw [hA a]
    by_cases ha : p a <;> simp [hf, ha]
  rw [hmargin, htsub, hAf d₁ A₁ (fun a => rfl), hAf d₂ A₂ (fun a => rfl)]
  refine le_trans ?_ (le_iSup₂_of_le f hf_le le_rfl)
  exact le_sup_left

/-- `ofPMF` of an image law is the bind into point masses. -/
theorem ofPMF_map_eq_bind (μ : PMF α) (G : α → β) :
    ofPMF (μ.map G) = (ofPMF μ).bind fun a => SDistr.pure (G a) := by
  simp only [ofPMF, SDistr.bind, SDistr.pure, PMF.bind_map, PMF.map_comp]
  rfl

/-- `ofPMF` sends `PMF.bind` to `SDistr.bind`. -/
theorem ofPMF_bind (μ : PMF α) (k : α → PMF β) :
    ofPMF (μ.bind k) = (ofPMF μ).bind fun a => ofPMF (k a) := by
  simp only [ofPMF, SDistr.bind, PMF.bind_map, PMF.map_bind]
  rfl

open Classical in
/-- The weight of a point `b` under the image law `μ.map G`, as a sum over the fibre. -/
theorem map_apply_eq_tsum (μ : PMF α) (G : α → β) (b : β) :
    (μ.map G) b = ∑' a, if G a = b then μ a else 0 := by
  rw [PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases h : G a = b
  · simp [h]
  · simp [h, Ne.symm h]

open Classical in
/-- **Coupling on the graph of a map.** If the image law `μ.map G` and `ν` have one-sided
statistical distances at most `ε`, then `μ` and `ν` are coupled at grade `ε` on the graph of
`G`: the joint law draws `a` from `μ` and keeps `(a, G a)` with probability
`min (m b) (ν b) / m b` at `b = G a`, where `m` is the image law. -/
theorem liftRApprox_ofPMF_comap (G : α → β) (μ : PMF α) (ν : PMF β) {ε : ℝ≥0∞}
    (hl : tvMargin (ofPMF (μ.map G)) (ofPMF ν) ≤ ε)
    (hr : tvMargin (ofPMF ν) (ofPMF (μ.map G)) ≤ ε) :
    liftRApprox ε (fun a b => G a = b) (ofPMF μ) (ofPMF ν) := by
  set m : β → ℝ≥0∞ := fun b => (μ.map G) b with hm
  set r : β → ℝ≥0∞ := fun b => min (m b) (ν b) / m b with hr'
  have hm_top : ∀ b, m b ≠ ⊤ := fun b => PMF.apply_ne_top _ b
  have hmr : ∀ b, m b * r b = min (m b) (ν b) := by
    intro b
    by_cases h0 : m b = 0
    · simp [hr', h0]
    · exact ENNReal.mul_div_cancel h0 (hm_top b)
  have hr1 : ∀ b, r b ≤ 1 := fun b =>
    ENNReal.div_le_of_le_mul (by rw [one_mul]; exact min_le_left _ _)
  let j : α × β → ℝ≥0∞ := fun p => if G p.1 = p.2 then μ p.1 * r p.2 else 0
  have hjrow : ∀ a, ∑' b, j (a, b) = μ a * r (G a) := fun a => by
    rw [tsum_eq_single (G a) (fun b hb => by simp [j, Ne.symm hb])]
    simp [j]
  have hfib : ∀ (c : β → ℝ≥0∞) b, ∑' a, (if G a = b then μ a * c b else 0) = m b * c b := by
    intro c b
    change _ = (μ.map G) b * c b
    rw [map_apply_eq_tsum, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun a => by by_cases h : G a = b <;> simp [h]
  have hjcol : ∀ b, ∑' a, j (a, b) = min (m b) (ν b) := fun b => by
    rw [← hmr b, ← hfib r b]
  have hsplit : ∀ F : α → ℝ≥0∞, ∑' a, F a = ∑' b, ∑' a, if G a = b then F a else 0 := by
    intro F
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun a => ?_
    rw [tsum_eq_single (G a) (fun b hb => by simp [Ne.symm hb])]
    simp
  have hjsum : ∑' p, j p ≤ 1 := by
    rw [ENNReal.tsum_prod']
    calc ∑' a, ∑' b, j (a, b) = ∑' a, μ a * r (G a) := tsum_congr hjrow
      _ ≤ ∑' a, μ a := ENNReal.tsum_le_tsum fun a => mul_le_of_le_one_right' (hr1 _)
      _ = 1 := μ.tsum_coe
  let J : SDistr (α × β) := ⟨fun o => match o with
    | none => 1 - ∑' p, j p
    | some p => j p, by
      refine ENNReal.summable.hasSum_iff.mpr ?_
      rw [SDistr.tsum_option_eq_add]
      exact tsub_add_cancel_of_le hjsum⟩
  refine ⟨⟨J, fun a => ?_, fun b => ?_, ?_, ?_⟩, fun a b h => ?_⟩
  · change ∑' b, j (a, b) ≤ ofPMF μ (some a)
    rw [hjrow, ofPMF_apply_some]
    exact mul_le_of_le_one_right' (hr1 _)
  · change ∑' a, j (a, b) ≤ ofPMF ν (some b)
    rw [hjcol, ofPMF_apply_some]
    exact min_le_right _ _
  · change ∑' a, (ofPMF μ (some a) - ∑' b, j (a, b)) ≤ ε
    simp only [ofPMF_apply_some, hjrow]
    refine le_trans (le_of_eq ?_) hl
    calc ∑' a, (μ a - μ a * r (G a)) = ∑' a, μ a * (1 - r (G a)) :=
          tsum_congr fun a => by rw [ENNReal.mul_sub (fun _ _ => PMF.apply_ne_top μ a), mul_one]
      _ = ∑' b, m b * (1 - r b) := by
          rw [hsplit]
          refine tsum_congr fun b => ?_
          rw [← hfib (fun b => 1 - r b) b]
          exact tsum_congr fun a => by by_cases h : G a = b <;> simp [h]
      _ = ∑' b, (m b - ν b) := tsum_congr fun b => by
          rw [ENNReal.mul_sub (fun _ _ => hm_top b), mul_one, hmr, tsub_min']
      _ = tvMargin (ofPMF (μ.map G)) (ofPMF ν) := by simp [tvMargin, ofPMF_apply_some, hm]
  · change ∑' b, (ofPMF ν (some b) - ∑' a, j (a, b)) ≤ ε
    simp only [ofPMF_apply_some, hjcol]
    refine le_trans (le_of_eq ?_) hr
    simp only [tvMargin, ofPMF_apply_some, min_comm, tsub_min', hm]
  · change j (a, b) ≠ 0 at h
    by_contra hne
    exact h (by simp [j, hne])

/-- Equal image laws are coupled exactly on the graph of the map. -/
theorem liftRApprox_ofPMF_of_map_eq (G : α → β) (μ : PMF α) (ν : PMF β) (h : μ.map G = ν)
    (ε : ℝ≥0∞) : liftRApprox ε (fun a b => G a = b) (ofPMF μ) (ofPMF ν) := by
  subst h
  have h0 : tvMargin (ofPMF (μ.map G)) (ofPMF (μ.map G)) = 0 := by
    simp [tvMargin]
  exact liftRApprox_ofPMF_comap G μ _ (h0 ▸ zero_le) (h0 ▸ zero_le)

/-- The bind rule for couplings of `PMF` laws. -/
theorem liftRApprox_ofPMF_bind {μ : PMF α} {ν : PMF β} {k₁ : α → PMF γ} {k₂ : β → PMF δ}
    {R : α → β → Prop} {Q : γ → δ → Prop} {ε₁ ε₂ : ℝ≥0∞}
    (h : liftRApprox ε₁ R (ofPMF μ) (ofPMF ν))
    (hk : ∀ a b, R a b → liftRApprox ε₂ Q (ofPMF (k₁ a)) (ofPMF (k₂ b))) :
    liftRApprox (ε₁ + ε₂) Q (ofPMF (μ.bind k₁)) (ofPMF (ν.bind k₂)) := by
  rw [ofPMF_bind, ofPMF_bind]
  exact liftRApprox_bind h hk

/-- A coupling on the graph of `Prod.map id g` is preserved by a map of the first
components. -/
theorem liftRApprox_ofPMF_map_fst {O O' σ σ' : Type} {g : σ → σ'} {μ : PMF (O × σ)}
    {ν : PMF (O × σ')} {ε : ℝ≥0∞} (φ : O → O')
    (h : liftRApprox ε (fun a b => Prod.map id g a = b) (ofPMF μ) (ofPMF ν)) :
    liftRApprox ε (fun a b => Prod.map id g a = b) (ofPMF (μ.map fun p => (φ p.1, p.2)))
      (ofPMF (ν.map fun p => (φ p.1, p.2))) := by
  rw [ofPMF_map_eq_bind, ofPMF_map_eq_bind, ← add_zero ε]
  refine liftRApprox_bind h fun a b hab => liftRApprox_of_liftR (liftR_pure ?_)
  subst hab
  rfl

/-- A coupling of samples is a judgment on `sampleFrom` with equal heaps. -/
theorem rHoareApprox_sampleFrom {d₁ : SDistr α} {d₂ : SDistr β} {R : α → β → Prop}
    {ε : ℝ≥0∞} (h : liftRApprox ε R d₁ d₂) :
    rHoareApprox ε eqPre (sampleFrom d₁) (sampleFrom d₂) (fun a h₁ b h₂ => R a b ∧ h₁ = h₂) := by
  intro h₁ h₂ hh
  have hh' : h₁ = h₂ := hh
  subst hh'
  exact liftRApprox_bind_pure_heap h h₁

end Couplings

/-! ## The coin map -/

variable {S S' W Tr VK SK Sig Sec T : Type}

/-- **The algorithms `A` with the coin map `f`**: secrets in `S'`, key share and shared value of
`f` of the secret. -/
def TLSAlg.comap (A : TLSAlg S W Tr VK SK Sig Sec) (f : S' → S) : TLSAlg S' W Tr VK SK Sig Sec :=
  { A with pub := A.pub ∘ f, dh := fun k Y => A.dh (f k) Y }

/-- The state map of the coin map `f`: `f` applied to the ephemeral secret of each client
session. -/
def ephMap (f : S' → S) (s : TRStT S' W Tr VK SK Sec T) : TRStT S W Tr VK SK Sec T :=
  { s with eph := fun x => (s.eph x).map f }

/-- The session records under `ephMap`. -/
@[simp] theorem ephMap_st (f : S' → S) (s : TRStT S' W Tr VK SK Sec T) :
    (ephMap f s).st = s.st := rfl

/-- The signing key pairs under `ephMap`. -/
@[simp] theorem ephMap_lt (f : S' → S) (s : TRStT S' W Tr VK SK Sec T) :
    (ephMap f s).lt = s.lt := rfl

/-- The ephemeral secrets under `ephMap`. -/
@[simp] theorem ephMap_eph (f : S' → S) (s : TRStT S' W Tr VK SK Sec T) (x : Inst) :
    (ephMap f s).eph x = (s.eph x).map f := rfl

/-- The server records under `ephMap`. -/
@[simp] theorem ephMap_srv (f : S' → S) (s : TRStT S' W Tr VK SK Sec T) :
    (ephMap f s).srv = s.srv := rfl

/-- The signature logs under `ephMap`. -/
@[simp] theorem ephMap_log (f : S' → S) (s : TRStT S' W Tr VK SK Sec T) :
    (ephMap f s).log = s.log := rfl

/-- The key-derivation state under `ephMap`. -/
@[simp] theorem ephMap_ro (f : S' → S) (s : TRStT S' W Tr VK SK Sec T) :
    (ephMap f s).ro = s.ro := rfl

section Real

variable [Fintype S] [Nonempty S] [Fintype S'] [Nonempty S'] [DecidableEq Tr] [DecidableEq Sec]
  (κ : KDFOp T (TInp Tr W) Sec) (A : TLSAlg S W Tr VK SK Sig Sec) (f : S' → S)

omit [Fintype S] [Nonempty S] [Fintype S'] [Nonempty S'] [DecidableEq Tr] [DecidableEq Sec] in
/-- The signing key pair of a party commutes with the state map. -/
theorem ltAt_comap (s : TRStT S' W Tr VK SK Sec T) (p : PartyId) :
    (ltAt (A.comap f) s p).map (Prod.map id (ephMap f)) = ltAt A (ephMap f s) p := by
  simp only [ltAt, ephMap]
  cases s.lt p <;> simp [PMF.map_comp, PMF.pure_map] <;> rfl

omit [Fintype S] [Nonempty S] [Fintype S'] [Nonempty S'] in
/-- The check of `cliRecv` commutes with the state map. -/
theorem cliCheckK_comap (filt : Bool) (s : TRStT S' W Tr VK SK Sec T) (x : Inst) (Y : W)
    (σ : Sig) (sf : Sec) :
    (cliCheckK κ (A.comap f) filt s x Y σ sf).map (Prod.map id (ephMap f)) =
      cliCheckK κ A filt (ephMap f s) x Y σ sf := by
  simp only [cliCheckK, ephMap_st, ephMap_eph]
  cases s.st.recs x with
  | none => simp only [PMF.pure_map]; rfl
  | some r =>
    cases s.eph x with
    | none => simp only [Option.map_none, PMF.pure_map]; rfl
    | some xs =>
      simp only [Option.map_some]
      by_cases hc : r.role = Role.initiator ∧ r.key.isNone = true
      · rw [ite_eq_left hc, ite_eq_left hc, PMF.map_bind, ← ltAt_comap, PMF.bind_map]
        congr 1
        funext l
        simp only [Function.comp_apply, PMF.map_bind, Prod.map_fst, Prod.map_snd, ephMap_st,
          ephMap_log, ephMap_ro, id]
        congr 1
        funext sv
        split
        · rw [PMF.map_comp]
          exact (ite_eq_left ‹_›).symm
        · rw [PMF.pure_map]
          exact (ite_eq_right ‹_›).symm
      · simp only [hc, ite_false, PMF.pure_map]
        rfl

/-- The draw of a secret of `A.comap f` and of `A`, coupled with `f` of the left draw equal to
the right draw. -/
theorem uniform_comap_coupling :
    liftRApprox (tvDist ((SDistr.uniform S').bind (SDistr.pure ∘ f)) (SDistr.uniform S))
      (fun a b => f a = b) (ofPMF (PMF.uniformFintype S')) (ofPMF (PMF.uniformFintype S)) := by
  have he : ofPMF ((PMF.uniformFintype S').map f) =
      (SDistr.uniform S').bind (SDistr.pure ∘ f) := ofPMF_map_eq_bind _ _
  refine liftRApprox_ofPMF_comap f _ _ ?_ ?_
  · rw [he]; exact tvMargin_le_tvDist_of _ _
  · rw [he, tvDist_sym]; exact tvMargin_le_tvDist_of _ _

/-- **One query.** The oracle of the game of `A.comap f` at `s` and the oracle of the game of
`A` at `ephMap f s` are coupled on the graph of `Prod.map id (ephMap f)` at the grade of one
draw. -/
theorem gameK_comap_oracle_coupling (filt : Bool) (s : TRStT S' W Tr VK SK Sec T)
    (q : TOEv W Tr Sig Sec) :
    liftRApprox (tvDist ((SDistr.uniform S').bind (SDistr.pure ∘ f)) (SDistr.uniform S))
      (fun a b => Prod.map id (ephMap f) a = b)
      (ofPMF ((gameK κ (A.comap f) filt).oracle () s q))
      (ofPMF ((gameK κ A filt).oracle () (ephMap f s) q)) := by
  rcases q with h | a
  · refine liftRApprox_ofPMF_map_fst (fun o => (Sum.inl o : TOOut W VK SK Sig Sec)) ?_
    refine liftRApprox_ofPMF_of_map_eq _ _ _ ?_ _
    cases h with
    | newSession sid pid peer role =>
      by_cases hc : (s.st.recs (sid, pid)).isNone = true
      · simp only [realHonK, ephMap_st, hc, ite_true, PMF.map_comp]
        rfl
      · simp only [realHonK, ephMap_st, hc, Bool.false_eq_true, ite_false, PMF.pure_map]
        rfl
    | getKey sid pid => simp only [realHonK, ephMap_st, PMF.pure_map]; rfl
  · refine liftRApprox_ofPMF_map_fst (fun o => (Sum.inr o : TOOut W VK SK Sig Sec)) ?_
    cases a with
    | hello sid pid =>
      simp only [realAdvK, helloStep, ephMap_st, ephMap_eph]
      cases s.st.recs (sid, pid) with
      | none => exact liftRApprox_ofPMF_of_map_eq _ _ _ (PMF.pure_map _ _) _
      | some r =>
        by_cases hr : r.role = Role.initiator
        · simp only [hr, ite_true]
          cases s.eph (sid, pid) with
          | some xs =>
            refine liftRApprox_ofPMF_of_map_eq _ _ _ ?_ _
            simp only [Option.map_some, PMF.pure_map]
            rfl
          | none =>
            simp only [Option.map_none]
            rw [ofPMF_map_eq_bind, ofPMF_map_eq_bind, ← add_zero (tvDist _ _)]
            refine liftRApprox_bind (uniform_comap_coupling f) fun a b hab =>
              liftRApprox_of_liftR (liftR_pure ?_)
            subst hab
            refine Prod.ext rfl ?_
            change ephMap f _ = _
            simp only [ephMap]
            congr 1
            funext y
            by_cases hy : y = (sid, pid)
            · subst hy; simp
            · simp [Function.update, hy]
        · simp only [hr, ite_false]
          exact liftRApprox_ofPMF_of_map_eq _ _ _ (PMF.pure_map _ _) _
    | srvRecv sid pid X =>
      simp only [realAdvK, srvRecvK, ephMap_st, ephMap_srv]
      cases s.st.recs (sid, pid) with
      | none => exact liftRApprox_ofPMF_of_map_eq _ _ _ (PMF.pure_map _ _) _
      | some r =>
        by_cases hc : r.role = Role.responder ∧ r.key.isNone = true ∧
            (s.srv (sid, pid)).isNone = true
        · simp only [hc, and_self, ite_true]
          rw [← zero_add (tvDist _ _), ← add_zero (tvDist _ _)]
          refine liftRApprox_ofPMF_bind
            (liftRApprox_ofPMF_of_map_eq _ _ _ (ltAt_comap A f s pid) 0) fun l l' hl => ?_
          subst hl
          refine liftRApprox_ofPMF_bind (uniform_comap_coupling f) fun y y' hy => ?_
          subst hy
          refine liftRApprox_ofPMF_of_map_eq _ _ _ ?_ 0
          simp only [PMF.map_bind, PMF.map_comp]
          rfl
        · simp only [hc, ite_false]
          exact liftRApprox_ofPMF_of_map_eq _ _ _ (PMF.pure_map _ _) _
    | idle => exact liftRApprox_ofPMF_of_map_eq _ _ _ (PMF.pure_map _ _) _
    | poll => exact liftRApprox_ofPMF_of_map_eq _ _ _ (PMF.pure_map _ _) _
    | kdf x =>
      refine liftRApprox_ofPMF_of_map_eq _ _ _ ?_ _
      simp only [realAdvK, PMF.map_comp]
      rfl
    | pub pid =>
      refine liftRApprox_ofPMF_of_map_eq _ _ _ ?_ _
      simp only [realAdvK, ← ltAt_comap, PMF.map_comp]
      rfl
    | corrupt pid =>
      refine liftRApprox_ofPMF_of_map_eq _ _ _ ?_ _
      have hP : Pending (ephMap f s) pid = Pending s pid := rfl
      by_cases hp : Pending s pid = true
      · simp only [realAdvK, corruptK, hP, hp, ite_true, PMF.pure_map]
        rfl
      · simp only [realAdvK, corruptK, hP, hp, Bool.false_eq_true, ite_false, ← ltAt_comap,
          PMF.map_comp]
        rfl
    | srvFin sid pid cfin =>
      refine liftRApprox_ofPMF_of_map_eq _ _ _ ?_ _
      have hF : srvFinCheck (ephMap f s) (sid, pid) cfin = srvFinCheck s (sid, pid) cfin := rfl
      simp only [realAdvK, hF]
      cases srvFinCheck s (sid, pid) cfin with
      | none => simp only [PMF.pure_map]; rfl
      | some p => simp only [PMF.map_comp]; rfl
    | cliRecv sid pid Y σ sf =>
      refine liftRApprox_ofPMF_of_map_eq _ _ _ ?_ _
      simp only [realAdvK, PMF.map_bind, ← cliCheckK_comap, PMF.bind_map]
      congr 1
      funext c
      rcases c with ⟨_ | p, c⟩
      · simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, PMF.pure_map]
        rfl
      · simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, PMF.map_comp]
        rfl

/-- **The real protocol over a coin map.** The real protocol of `A.comap f` realizes the real
protocol of `A` with bound `Z.input.rounds` times the statistical distance of the image of the
uniform law of `S'` under `f` from the uniform law of `S`. -/
theorem tlsRealOfK_comap_realizes :
    Realizes (tlsRealOfK κ (A.comap f)) (tlsRealOfK κ A)
      (fun _ Z => Z.input.rounds *
        tvDist ((SDistr.uniform S').bind (SDistr.pure ∘ f)) (SDistr.uniform S)) := by
  refine realizes_of_couplingApprox _ _ (fun t u => t.1 = u.1 ∧ ephMap f t.2.2 = u.2.2) _
    ⟨rfl, rfl⟩ ?_
  rintro ⟨k, ⟨⟩, s⟩ ⟨k', ⟨⟩, s'⟩ e ⟨hk, hs⟩
  subst hk hs
  have hq := gameK_comap_oracle_coupling κ A f false s e
  have hrun : liftRApprox
      (tvDist ((SDistr.uniform S').bind (SDistr.pure ∘ f)) (SDistr.uniform S))
      (fun a b => a.1 = b.1 ∧ ephMap f a.2 = b.2)
      (ofPMF (OracleAdv.run ((realGameK κ (A.comap f)).oracle ())
        (OracleAdv.query e fun a => OracleAdv.ret ((), a)) s))
      (ofPMF (OracleAdv.run ((realGameK κ A).oracle ())
        (OracleAdv.query e fun a => OracleAdv.ret ((), a)) (ephMap f s))) := by
    simp only [OracleAdv.run_query, OracleAdv.run_ret]
    rw [← add_zero (tvDist _ _)]
    refine liftRApprox_ofPMF_bind hq fun a b hab => ?_
    subst hab
    simp only [ofPMF, OracleAdv.run_ret, PMF.pure_map]
    exact liftRApprox_of_liftR (liftR_pure ⟨rfl, rfl⟩)
  have hk : liftRApprox 0 (fun (a b : Unit) => (fun _ => ()) a = b) (ofPMF (PMF.pure ()))
      (ofPMF (PMF.pure ())) := liftRApprox_ofPMF_of_map_eq _ _ _ (PMF.pure_map _ _) 0
  have htail : ∀ k : Unit, rHoareApprox
      (tvDist ((SDistr.uniform S').bind (SDistr.pure ∘ f)) (SDistr.uniform S)) eqPre
      ((sampleFrom (ofPMF (OracleAdv.run ((realGameK κ (A.comap f)).oracle k)
        (OracleAdv.query e fun a => OracleAdv.ret ((), a)) s))).bind
          fun a => SPComp.pure ((some k, a.1.1, a.2), a.1.2))
      ((sampleFrom (ofPMF (OracleAdv.run ((realGameK κ A).oracle k)
        (OracleAdv.query e fun a => OracleAdv.ret ((), a)) (ephMap f s)))).bind
          fun a => SPComp.pure ((some k, a.1.1, a.2), a.1.2))
      (stepPost fun t u => t.1 = u.1 ∧ ephMap f t.2.2 = u.2.2) := by
    rintro ⟨⟩
    rw [← add_zero (tvDist _ _)]
    refine rHoareApprox_bind (rHoareApprox_sampleFrom hrun) fun a b => ?_
    exact rHoareApprox_of_rHoare (rHoare_ret fun h₁ h₂ hh =>
      ⟨hh.2, ⟨rfl, hh.1.2⟩, congrArg Prod.snd hh.1.1⟩)
  cases k with
  | none =>
    simp only [tlsRealOfK, OProt.sys, KeyedSys.lazy, KeyedSys.lazyStep, OProt.keyed,
      OProt.plugStep, OProt.oracle, ite_true, SPComp.bind_assoc, SPComp.pure_bind]
    rw [← zero_add (tvDist _ _)]
    refine rHoareApprox_bind (rHoareApprox_sampleFrom hk) fun k₁ k₂ => ?_
    cases k₁; cases k₂
    exact rHoareApprox_conseq (fun _ _ hh => hh.2) (fun _ _ _ _ => id) le_rfl (htail ())
  | some k =>
    cases k
    simp only [tlsRealOfK, OProt.sys, KeyedSys.lazy, KeyedSys.lazyStep, OProt.keyed,
      OProt.plugStep, OProt.oracle, SPComp.bind_assoc, SPComp.pure_bind]
    exact htail ()

end Real

end CatCrypt.Crypto.AKE.TLSSquare

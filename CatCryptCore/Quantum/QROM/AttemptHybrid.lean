/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SignProgSplit
public import CatCryptCore.Quantum.QROM.SigGameV

/-!
# Fiat–Shamir signers in the QROM: the hybrid over the signing attempts

A hybrid argument over the signing attempts of a Fiat–Shamir signer in the QROM, for a
protocol `G`. The start system `AttStart` is the split data (`SplitData`) of a challenger whose
marked steps are the attempts: at an attempt the prefix instrument has a classical result `p`,
the continuation depends on the coins of the attempt only through an observable `G.Obs`, and
the index of the attempt is the number of attempts made before it.

Hybrid `i` (`attHybSys`) answers the attempts of index below `i` by a draw `f₁` and the
others by a draw `f₀`, on a uniform coin of `W₀ × W₁`. Hybrid `0` answers every attempt by
`f₀` and, when every attempt has index below `k`, hybrid `k` answers every attempt by `f₁`.
By the affine form of the view (`viewAcc_splitSys_eq`), hybrids `i` and `i + 1` differ only
in the conditional acceptance at the prefixes of the attempt `i`, so a per-attempt bound
`AttStepBound` gives one step of the hybrid, with the views averaged over the key generation
(`keyAvg`).

## Main definitions

* `keyAvg` — the view of a family of challengers averaged over the key generation
* `Protocol.Obs` — the observable of a signing attempt
* `AttStart` — the split data of a challenger whose marked steps are the attempts
* `attHybDraw`, `attHybSys` — the draws and the hybrids over the attempts
* `attRest`, `attMass`, `attAcc`, `AttStepBound` — the affine data of an attempt and the
  per-attempt bound

## Main results

* `AttStart.once` — the attempts of a given index occur at most once
* `attHybSys_zero`, `attHybSys_top` — the end hybrids
* `attHyb_le_succ_of_bound` — one attempt, from `AttStepBound`
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM CatCrypt.Quantum.QROM
open _root_.Quantum

noncomputable section

/-- The observable of a signing attempt of the protocol `G`: for each value vector, its points,
its public marks and its answer, or nothing. -/
abbrev CatCrypt.Crypto.FiatShamirROM.Protocol.Obs (G : Protocol) : Type :=
  (Fin G.μ → G.Ch) → Option ((Fin G.μ → G.Key) × (Fin G.μ → Bool) × Option G.Sig)

namespace CatCrypt.Quantum.QROM.AttemptHybrid

/-- The view of a family of environments against a family of challengers, averaged over the key
generation of the signature scheme of the protocol `G`. -/
def keyAvg (G : Protocol) {H σ ζ E O : Type} [Fintype H] [DecidableEq H] {d : ℕ}
    (Sys : G.Stmt → G.Wit → QSys H σ E O d) (Env : G.Stmt → QStratAcc ζ E O d) : ℝ≥0∞ :=
  ∑' ks, (protoSig G).keygen ks * viewAcc (Sys ks.2.1 ks.2.2) (Env ks.1)

variable {m n w c a : ℕ} {σ Pfx : Type}

variable (m n w c a σ Pfx) in
/-- **The start system of a hybrid over the attempts**, per key pair: the split data of a
challenger whose marked steps are the signing attempts of the protocol `G`, with continuation a
function of the prefix and of the observable of the attempt; the index of the attempt as a
function of the prefix, and the number `rank` of attempts made as a function of the state. -/
structure AttStart (G : Protocol) where
  /-- The split data of the challenger. -/
  data : SplitData (Fin ((n + 1) ^ m)) σ (QROMEvent c) (QROMOut a) Pfx G.Obs (m * n * w)
  /-- The index of the attempt. -/
  idx : Pfx → ℕ
  /-- The number of attempts made. -/
  rank : σ → ℕ
  /-- The index of an attempt is the number of attempts made before it. -/
  idx_eq : ∀ t e p, data.mark t e = true → (data.pre t e).branch p ≠ 0 → idx p = rank t
  /-- An attempt raises the number of attempts made. -/
  post_rank : ∀ p y (q : σ × QROMOut a), (data.post p y).branch q ≠ 0 → rank q.1 = idx p + 1
  /-- The other steps do not lower the number of attempts made. -/
  step_rank : ∀ t e (q : σ × QROMOut a), data.mark t e = false →
    (data.base.step t e).branch q ≠ 0 → rank t ≤ rank q.1

variable {G : Protocol}

/-- The attempts of index `i` occur at most once. -/
theorem AttStart.once (B : AttStart m n w c a σ Pfx G) (i : ℕ) :
    SplitOnce B.data (fun p => B.idx p = i) (fun t => i < B.rank t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t e p hm hs hp hsel
    have := B.idx_eq t e p hm hp
    omega
  · intro p y q hsel hq
    have := B.post_rank p y q hq
    omega
  · intro t e q hs hm hq
    have := B.step_rank t e q hm hq
    omega
  · intro t e p y q hs hm hp hq
    have := B.post_rank p y q hq
    have := B.idx_eq t e p hm hp
    omega

variable {W₀ W₁ : Type} [Fintype W₀] [Nonempty W₀] [Fintype W₁] [Nonempty W₁]

/-- The observable of an attempt in the hybrid `i`: the attempts of index below `i` answer by
`f₁` on the coin `ω.2`, the others by `f₀` on the coin `ω.1`. -/
def attHybDraw (B : AttStart m n w c a σ Pfx G) (f₀ : Pfx → W₀ → G.Obs) (f₁ : Pfx → W₁ → G.Obs)
    (i : ℕ) (p : Pfx) (ω : W₀ × W₁) : G.Obs :=
  if B.idx p < i then f₁ p ω.2 else f₀ p ω.1

/-- **Hybrid `i` over the attempts.** -/
def attHybSys (B : G.Stmt → G.Wit → AttStart m n w c a σ Pfx G)
    (f₀ : G.Stmt → G.Wit → Pfx → W₀ → G.Obs) (f₁ : G.Stmt → G.Wit → Pfx → W₁ → G.Obs) (i : ℕ)
    (x : G.Stmt) (w' : G.Wit) : QSys (Fin ((n + 1) ^ m)) σ (QROMEvent c) (QROMOut a) (m * n * w) :=
  splitSys (B x w').data (fun _ => cardLaw (W₀ × W₁)) (fun _ => cardLaw_sum (W₀ × W₁))
    (attHybDraw (B x w') (f₀ x w') (f₁ x w') i)

/-- The first marginal of the uniform law on a product is uniform. -/
theorem sum_cardLaw_pair_fst (A B : Type) [Fintype A] [Fintype B] [Nonempty B] (x : A) :
    ∑ y : B, cardLaw (A × B) (x, y) = cardLaw A x := by
  simp only [cardLaw, Fintype.card_prod, Nat.cast_mul, mul_inv, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one]

/-- The second marginal of the uniform law on a product is uniform. -/
theorem sum_cardLaw_pair_snd (A B : Type) [Fintype A] [Nonempty A] [Fintype B] (y : B) :
    ∑ x : A, cardLaw (A × B) (x, y) = cardLaw B y := by
  simp only [cardLaw, Fintype.card_prod, Nat.cast_mul, mul_inv, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- A function of the first component of a uniform pair averages as on the first factor. -/
theorem sum_cardLaw_prod_mul_fst (A B : Type) [Fintype A] [Fintype B] [Nonempty B]
    (f : A → ℝ≥0∞) :
    ∑ ω : A × B, (cardLaw (A × B) ω : ℝ≥0∞) * f ω.1 = ∑ x, (cardLaw A x : ℝ≥0∞) * f x := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, sum_cardLaw_pair_fst]

/-- A function of the second component of a uniform pair averages as on the second factor. -/
theorem sum_cardLaw_prod_mul_snd (A B : Type) [Fintype A] [Nonempty A] [Fintype B]
    (f : B → ℝ≥0∞) :
    ∑ ω : A × B, (cardLaw (A × B) ω : ℝ≥0∞) * f ω.2 = ∑ y, (cardLaw B y : ℝ≥0∞) * f y := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum, sum_cardLaw_pair_snd]

/-- Hybrid `0` over the attempts answers every attempt by `f₀`. -/
theorem attHybSys_zero (B : G.Stmt → G.Wit → AttStart m n w c a σ Pfx G)
    (f₀ : G.Stmt → G.Wit → Pfx → W₀ → G.Obs) (f₁ : G.Stmt → G.Wit → Pfx → W₁ → G.Obs) :
    attHybSys B f₀ f₁ 0 = fun x w' =>
      splitSys (B x w').data (fun _ => cardLaw W₀) (fun _ => cardLaw_sum W₀) (f₀ x w') := by
  funext x w'
  unfold attHybSys splitSys
  congr 1
  funext t e
  split
  · refine bind_congr_of_branch fun p _ => ?_
    have hd : (fun ω : W₀ × W₁ =>
        (B x w').data.post p (attHybDraw (B x w') (f₀ x w') (f₁ x w') 0 p ω)) =
          fun ω => (B x w').data.post p (f₀ x w' p ω.1) := by
      funext ω
      simp [attHybDraw]
    rw [hd]
    exact sampleLaw_bind_fst (cardLaw (W₀ × W₁)) (cardLaw_sum _) (cardLaw W₀) (cardLaw_sum _)
      (sum_cardLaw_pair_fst W₀ W₁) (fun y => (B x w').data.post p (f₀ x w' p y))
  · rfl

/-- If every attempt has index below `k`, hybrid `k` answers every attempt by `f₁`. -/
theorem attHybSys_top (B : G.Stmt → G.Wit → AttStart m n w c a σ Pfx G)
    (f₀ : G.Stmt → G.Wit → Pfx → W₀ → G.Obs) (f₁ : G.Stmt → G.Wit → Pfx → W₁ → G.Obs) (k : ℕ)
    (hk : ∀ x w' t e p, (B x w').data.mark t e = true →
      ((B x w').data.pre t e).branch p ≠ 0 → (B x w').idx p < k) :
    attHybSys B f₀ f₁ k = fun x w' =>
      splitSys (B x w').data (fun _ => cardLaw W₁) (fun _ => cardLaw_sum W₁) (f₁ x w') := by
  funext x w'
  unfold attHybSys splitSys
  congr 1
  funext t e
  split
  · next hm =>
    refine bind_congr_of_branch fun p hp => ?_
    have hd : (fun ω : W₀ × W₁ =>
        (B x w').data.post p (attHybDraw (B x w') (f₀ x w') (f₁ x w') k p ω)) =
          fun ω => (B x w').data.post p (f₁ x w' p ω.2) := by
      funext ω
      simp only [attHybDraw, hk x w' t e p hm hp, ite_true]
    rw [hd]
    exact sampleLaw_bind_snd (cardLaw (W₀ × W₁)) (cardLaw_sum _) (cardLaw W₁) (cardLaw_sum _)
      (sum_cardLaw_pair_snd W₀ W₁) (fun y => (B x w').data.post p (f₁ x w' p y))
  · rfl

section Step

variable [Fintype Pfx] {ζ' : Type}

/-- The rest term of the attempt `i` of hybrid `i` at the key pair `ks`. -/
def attRest (B : G.Stmt → G.Wit → AttStart m n w c a σ Pfx G)
    (f₀ : G.Stmt → G.Wit → Pfx → W₀ → G.Obs) (f₁ : G.Stmt → G.Wit → Pfx → W₁ → G.Obs)
    (E : G.Stmt → QStratAcc ζ' (QROMEvent c) (QROMOut a) (m * n * w))
    (i : ℕ) (ks : G.Stmt × (G.Stmt × G.Wit)) : ℝ≥0∞ :=
  splitRest (B ks.2.1 ks.2.2).data (fun _ => cardLaw (W₀ × W₁)) (fun _ => cardLaw_sum (W₀ × W₁))
    (attHybDraw (B ks.2.1 ks.2.2) (f₀ ks.2.1 ks.2.2) (f₁ ks.2.1 ks.2.2) i)
    (fun p => (B ks.2.1 ks.2.2).idx p = i) (E ks.1)

/-- The weights of the prefixes of the attempt `i` of hybrid `i` at the key pair `ks`. -/
def attMass (B : G.Stmt → G.Wit → AttStart m n w c a σ Pfx G)
    (f₀ : G.Stmt → G.Wit → Pfx → W₀ → G.Obs) (f₁ : G.Stmt → G.Wit → Pfx → W₁ → G.Obs)
    (E : G.Stmt → QStratAcc ζ' (QROMEvent c) (QROMOut a) (m * n * w))
    (i : ℕ) (ks : G.Stmt × (G.Stmt × G.Wit)) : Pfx → ℝ≥0∞ :=
  splitMass (B ks.2.1 ks.2.2).data (fun _ => cardLaw (W₀ × W₁)) (fun _ => cardLaw_sum (W₀ × W₁))
    (attHybDraw (B ks.2.1 ks.2.2) (f₀ ks.2.1 ks.2.2) (f₁ ks.2.1 ks.2.2) i)
    (fun p => (B ks.2.1 ks.2.2).idx p = i) (E ks.1)

/-- The conditional acceptance probabilities of the attempt `i` of hybrid `i` at the key pair
`ks`. -/
def attAcc (B : G.Stmt → G.Wit → AttStart m n w c a σ Pfx G)
    (f₀ : G.Stmt → G.Wit → Pfx → W₀ → G.Obs) (f₁ : G.Stmt → G.Wit → Pfx → W₁ → G.Obs)
    (E : G.Stmt → QStratAcc ζ' (QROMEvent c) (QROMOut a) (m * n * w))
    (i : ℕ) (ks : G.Stmt × (G.Stmt × G.Wit)) : Pfx → G.Obs → ℝ≥0∞ :=
  splitAcc (B ks.2.1 ks.2.2).data (fun _ => cardLaw (W₀ × W₁)) (fun _ => cardLaw_sum (W₀ × W₁))
    (attHybDraw (B ks.2.1 ks.2.2) (f₀ ks.2.1 ks.2.2) (f₁ ks.2.1 ks.2.2) i)
    (fun p => (B ks.2.1 ks.2.2).idx p = i) (E ks.1)

/-- **The per-attempt bound of a hybrid over the attempts**: at the attempt `i`, averaged over
the key generation and the prefixes, the conditional acceptance on the draw `f₀` is at most the
conditional acceptance on the draw `f₁` plus `δ`. -/
def AttStepBound (B : G.Stmt → G.Wit → AttStart m n w c a σ Pfx G)
    (f₀ : G.Stmt → G.Wit → Pfx → W₀ → G.Obs) (f₁ : G.Stmt → G.Wit → Pfx → W₁ → G.Obs)
    (E : G.Stmt → QStratAcc ζ' (QROMEvent c) (QROMOut a) (m * n * w)) (i : ℕ) (δ : ℝ≥0∞) :
    Prop :=
  ∑' ks, (protoSig G).keygen ks * ∑ p, attMass B f₀ f₁ E i ks p *
      ∑ y : W₀, (cardLaw W₀ y : ℝ≥0∞) * attAcc B f₀ f₁ E i ks p (f₀ ks.2.1 ks.2.2 p y) ≤
    ∑' ks, (protoSig G).keygen ks * ∑ p, attMass B f₀ f₁ E i ks p *
      ∑ z : W₁, (cardLaw W₁ z : ℝ≥0∞) * attAcc B f₀ f₁ E i ks p (f₁ ks.2.1 ks.2.2 p z) + δ

omit [Fintype W₀] [Nonempty W₀] [Fintype W₁] [Nonempty W₁] [Fintype Pfx] in
/-- The draws of hybrids `i` and `i + 1` agree at the attempts of index other than `i`. -/
theorem attHybDraw_succ_of_ne (B : AttStart m n w c a σ Pfx G) (f₀ : Pfx → W₀ → G.Obs)
    (f₁ : Pfx → W₁ → G.Obs) (i : ℕ) (p : Pfx) (hp : B.idx p ≠ i) :
    attHybDraw B f₀ f₁ (i + 1) p = attHybDraw B f₀ f₁ i p := by
  funext ω
  grind [attHybDraw]

/-- **One attempt of a hybrid over the attempts**, from the per-attempt bound. -/
theorem attHyb_le_succ_of_bound (B : G.Stmt → G.Wit → AttStart m n w c a σ Pfx G)
    (f₀ : G.Stmt → G.Wit → Pfx → W₀ → G.Obs) (f₁ : G.Stmt → G.Wit → Pfx → W₁ → G.Obs)
    (E : G.Stmt → QStratAcc ζ' (QROMEvent c) (QROMOut a) (m * n * w)) (i : ℕ) (δ : ℝ≥0∞)
    (h : AttStepBound B f₀ f₁ E i δ) :
    keyAvg G (attHybSys B f₀ f₁ i) E ≤ keyAvg G (attHybSys B f₀ f₁ (i + 1)) E + δ := by
  have hL : ∀ (j : ℕ) (hj : j = i ∨ j = i + 1) ks,
      viewAcc (attHybSys B f₀ f₁ j ks.2.1 ks.2.2) (E ks.1) = attRest B f₀ f₁ E i ks +
        ∑ p, attMass B f₀ f₁ E i ks p * ∑ ω, (cardLaw (W₀ × W₁) ω : ℝ≥0∞) *
          attAcc B f₀ f₁ E i ks p
            (attHybDraw (B ks.2.1 ks.2.2) (f₀ ks.2.1 ks.2.2) (f₁ ks.2.1 ks.2.2) j p ω) :=
    fun j hj ks =>
    viewAcc_splitSys_eq (B ks.2.1 ks.2.2).data (fun _ => cardLaw (W₀ × W₁))
      (fun _ => cardLaw_sum _)
      (attHybDraw (B ks.2.1 ks.2.2) (f₀ ks.2.1 ks.2.2) (f₁ ks.2.1 ks.2.2) i)
      (fun p => (B ks.2.1 ks.2.2).idx p = i) (fun t => i < (B ks.2.1 ks.2.2).rank t)
      ((B ks.2.1 ks.2.2).once i) (E ks.1) (fun _ => cardLaw (W₀ × W₁))
      (fun _ => cardLaw_sum _)
      (attHybDraw (B ks.2.1 ks.2.2) (f₀ ks.2.1 ks.2.2) (f₁ ks.2.1 ks.2.2) j)
      (fun p hp => ⟨rfl, by
        rcases hj with rfl | rfl
        · rfl
        · exact attHybDraw_succ_of_ne _ _ _ _ _ hp⟩)
  have hS1 : ∀ ks, ∑ p, attMass B f₀ f₁ E i ks p * ∑ ω, (cardLaw (W₀ × W₁) ω : ℝ≥0∞) *
      attAcc B f₀ f₁ E i ks p
        (attHybDraw (B ks.2.1 ks.2.2) (f₀ ks.2.1 ks.2.2) (f₁ ks.2.1 ks.2.2) i p ω) =
      ∑ p, attMass B f₀ f₁ E i ks p * ∑ y : W₀, (cardLaw W₀ y : ℝ≥0∞) *
        attAcc B f₀ f₁ E i ks p (f₀ ks.2.1 ks.2.2 p y) := by
    intro ks
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : (B ks.2.1 ks.2.2).idx p = i
    · congr 1
      have hdraw : ∀ ω : W₀ × W₁,
          attHybDraw (B ks.2.1 ks.2.2) (f₀ ks.2.1 ks.2.2) (f₁ ks.2.1 ks.2.2) i p ω =
            f₀ ks.2.1 ks.2.2 p ω.1 := fun ω => by
        simp [attHybDraw, hp]
      simp only [hdraw, sum_cardLaw_prod_mul_fst W₀ W₁
        (fun y => attAcc B f₀ f₁ E i ks p (f₀ ks.2.1 ks.2.2 p y))]
    · have h0 : attMass B f₀ f₁ E i ks p = 0 := splitMass_eq_zero _ _ _ _ _ _ _ hp
      rw [h0, zero_mul, zero_mul]
  have hS2 : ∀ ks, ∑ p, attMass B f₀ f₁ E i ks p * ∑ ω, (cardLaw (W₀ × W₁) ω : ℝ≥0∞) *
      attAcc B f₀ f₁ E i ks p
        (attHybDraw (B ks.2.1 ks.2.2) (f₀ ks.2.1 ks.2.2) (f₁ ks.2.1 ks.2.2) (i + 1) p ω) =
      ∑ p, attMass B f₀ f₁ E i ks p * ∑ z : W₁, (cardLaw W₁ z : ℝ≥0∞) *
        attAcc B f₀ f₁ E i ks p (f₁ ks.2.1 ks.2.2 p z) := by
    intro ks
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : (B ks.2.1 ks.2.2).idx p = i
    · congr 1
      have hdraw : ∀ ω : W₀ × W₁,
          attHybDraw (B ks.2.1 ks.2.2) (f₀ ks.2.1 ks.2.2) (f₁ ks.2.1 ks.2.2) (i + 1) p ω =
            f₁ ks.2.1 ks.2.2 p ω.2 := fun ω => by
        simp [attHybDraw, hp]
      simp only [hdraw, sum_cardLaw_prod_mul_snd W₀ W₁
        (fun z => attAcc B f₀ f₁ E i ks p (f₁ ks.2.1 ks.2.2 p z))]
    · have h0 : attMass B f₀ f₁ E i ks p = 0 := splitMass_eq_zero _ _ _ _ _ _ _ hp
      rw [h0, zero_mul, zero_mul]
  unfold keyAvg
  simp only [hL i (Or.inl rfl), hL (i + 1) (Or.inr rfl), hS1, hS2, mul_add, tsum_add]
  unfold AttStepBound at h
  calc _ ≤ _ := add_le_add le_rfl h
    _ = _ := by rw [add_assoc]

end Step

end CatCrypt.Quantum.QROM.AttemptHybrid

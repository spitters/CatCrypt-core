/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SignChall1
public import CatCryptCore.Quantum.QROM.SignChall1Hit
public import CatCryptCore.Quantum.QROM.SignProg
public import CatCryptCore.Quantum.QROM.SignerCutSearch

/-!
# Fiat–Shamir signers in the QROM: the signer, the loop and the hit fibres of the sharp hop

The signer `sigD` has one deferred attempt per signing call and reads and writes otherwise, and
the number of calls left bounds its deferred attempts. The cut loop of the signer, the points
its prefix steps write, and the fibres of the hit measurement under reads and writes are
the parts of the sharp chall₁ hop that do not mention a concrete signature scheme.

## Main definitions

* `ptOut` — the point of the deferred attempt in an output of the loop
* `foundPt` — the outputs of the loop whose point lies in a set

## Main results

* `sigD_oneDef`, `sigD_defCount_le`, `sigD_ops_le` — the signer meets the hypotheses of the cut
* `cutHit_eq_hitAt` — the hit probability of the cut as the hit probability of the measurement
* `hitAt_exec_pt_le`, `sum_hitAt_exec_le` — the hit probability after a read–write program
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM CatCrypt.Quantum.QROM
open _root_.Quantum
open CatCrypt.Quantum.OpenSystem (frameLeft)
open CatCrypt.Quantum.QROM.SignChall1

namespace CatCrypt.Quantum.QROM.SignChall1Sharp

section Signer

variable {m n c a T : ℕ} (G : Protocol)

/-- The image of the reads `entriesS` among the programs with searches is a program of reads
and writes when its continuation is. -/
theorem entriesS_toSearch_plain (x : G.Stmt) (w' : G.Wit) (μ : G.Msg) (r : G.Rand)
    (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n) {α : Type}
    (k : (Fin G.μ → G.Ch) → SignProg m n G.Rand α) (hk : ∀ v, (k v).toSearch.Plain) :
    ∀ j v, (entriesS G x w' μ r eX eY k j v).toSearch.Plain := by
  intro j
  induction j with
  | zero => simpa [entriesS] using hk
  | succ j ih =>
    intro v
    simp only [entriesS]
    split_ifs <;> simp [SignProg.toSearch, SearchProg.Plain, ih, hk]

variable [NeZero n] [NeZero G.μ]

omit [NeZero n] in
/-- The attempt `attProgD` has one deferred attempt, followed by reads. -/
theorem attProgD_oneDef (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (μ : G.Msg) (b : ℕ) (hb : b + 1 < G.μ) (r₀ : G.Rand) {β : Type} (f : Option G.Sig → β) :
    (attProgD G x w' eX eY μ b hb r₀ f).OneDef := by
  intro y₀ r c y
  exact entriesS_toSearch_plain G x w' μ r eX eY _
    (fun _ => by simp [SignProg.toSearch, SearchProg.Plain]) _ _

omit [NeZero n] in
/-- **Each round of `sigD` has at most one deferred attempt**, followed by reads. -/
theorem sigD_oneDef (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (b : ℕ) (hb : b + 1 < G.μ)
    (r₀ : G.Rand) (s : SignerState c a) (y : Fin c) :
    (sigD G x w' eX eY eQ eA b hb r₀ s y).OneDef := by
  unfold sigD signerRound
  split
  · trivial
  · split
    · trivial
    · exact attProgD_oneDef G x w' eX eY _ b hb r₀ _

omit [NeZero n] in
/-- **The calls left bound the deferred attempts of `sigD`**: a round of `sigD` makes at most
as many deferred attempts as the calls it consumes. -/
theorem sigD_defCount_le (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (b : ℕ) (hb : b + 1 < G.μ)
    (r₀ : G.Rand) (s : SignerState c a) (y : Fin c) (r : SignerState c a × Fin a)
    (hr : (sigD G x w' eX eY eQ eA b hb r₀ s y).Yields r) :
    (sigD G x w' eX eY eQ eA b hb r₀ s y).defCount + r.1.2 ≤ s.2 := by
  rcases hs : s.1 y with _ | b'
  · by_cases h0 : s.2 = 0
    · simp only [sigD, signerRound, hs, h0, ↓reduceIte, SearchProg.Yields] at hr ⊢
      subst hr
      simp [SearchProg.defCount, h0]
    · simp only [sigD, signerRound, hs, h0, ↓reduceIte] at hr ⊢
      obtain ⟨o, ho⟩ := attProgD_yields G x w' eX eY _ b hb r₀ _ _ hr
      subst ho
      have hcnt := attProgD_counts G x w' eX eY (eQ.symm y).1 b hb r₀
        (fun o => ((Function.update s.1 y (some (eA o)), s.2 - 1), eA o))
      grind
  · simp only [sigD, signerRound, hs, SearchProg.Yields] at hr ⊢
    subst hr
    simp [SearchProg.defCount]

omit [NeZero n] in
/-- **The calls left bound the operations of `sigD`**: a round of `sigD` makes at most `G.μ`
operations for each call it consumes. -/
theorem sigD_ops_le (x : G.Stmt) (w' : G.Wit) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (eQ : G.Msg × Fin T ≃ Fin c) (eA : Option G.Sig ≃ Fin a) (b : ℕ) (hb : b + 1 < G.μ)
    (r₀ : G.Rand) (s : SignerState c a) (y : Fin c) (r : SignerState c a × Fin a)
    (hr : (sigD G x w' eX eY eQ eA b hb r₀ s y).Yields r) :
    (sigD G x w' eX eY eQ eA b hb r₀ s y).ops + r.1.2 * G.μ ≤ s.2 * G.μ := by
  rcases hs : s.1 y with _ | b'
  · by_cases h0 : s.2 = 0
    · simp only [sigD, signerRound, hs, h0, ↓reduceIte, SearchProg.Yields] at hr ⊢
      subst hr
      simp [SearchProg.ops, h0]
    · simp only [sigD, signerRound, hs, h0, ↓reduceIte] at hr ⊢
      obtain ⟨o, ho⟩ := attProgD_yields G x w' eX eY _ b hb r₀ _ _ hr
      subst ho
      have hops := attProgD_ops_le G x w' eX eY (eQ.symm y).1 b hb r₀
        (fun o => ((Function.update s.1 y (some (eA o)), s.2 - 1), eA o))
      have e1 : (s.2 - 1) * G.μ + G.μ = s.2 * G.μ := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      grind
  · simp only [sigD, signerRound, hs, SearchProg.Yields] at hr ⊢
    subst hr
    simp [SearchProg.ops]

end Signer

/-! ## The cut through a prefix of the signing call -/

section Loop

variable {m n w c a : ℕ} [NeZero n] {σ ζ Ω Γ : Type} [Fintype Ω]

/-- One activation of the hybrid challenger with index `i`, in which the signing call with
counter `i` runs the instrument `pz`: its outcome is the result of the call or a prefix
outcome in `Γ`. -/
noncomputable def preStep (i : ℕ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (pz : σ → Fin c → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) ((σ × Fin a) ⊕ Γ)) (t : σ × ℕ) :
    QROMEvent c → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) (((σ × ℕ) × QROMOut a) ⊕ Γ)
  | .query => (hybObtStep i sig t .query).bind fun p => SubInstrument.pure (.inl p)
  | .round y =>
    if t.2 = i then
      (pz t.1 y).bind fun
        | .inl r => SubInstrument.pure (.inl ((r.1, t.2 + (sig t.1 y).defCount), .answer r.2))
        | .inr g => SubInstrument.pure (.inr g)
    else (hybObtStep i sig t (.round y)).bind fun p => SubInstrument.pure (.inl p)

/-- **The prefix of the cut**: the joint run of the hybrid challenger with index `i` and the
environment `Z`, stopped at the prefix outcome of the instrument `pz` in the signing call
with counter `i`. A run that ends before returns its final configuration. -/
noncomputable def preLoop (i : ℕ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (pz : σ → Fin c → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) ((σ × Fin a) ⊕ Γ))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ℕ → ζ × (σ × ℕ) → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) ((ζ × (σ × ℕ)) ⊕ Γ)
  | 0, cf => SubInstrument.pure (.inl cf)
  | N + 1, cf =>
    ((Z.next cf.1).frame (Fin ((n + 1) ^ m))).bind fun e =>
      (preStep i sig pz cf.2 e.2).bind fun
        | .inl p => ((Z.obs e.1 p.2).frame (Fin ((n + 1) ^ m))).bind fun z =>
            preLoop i sig pz Z N (z, p.1)
        | .inr g => SubInstrument.pure (.inr g)

/-- The point of the obtain step of an outcome of the cut, and nothing at a final
configuration. -/
def ptOut {X : Type} {a' : ℕ} : X ⊕ Pause m n a' σ ζ Ω → Option (Fin m)
  | .inl _ => none
  | .inr P => some P.node.pt

/-- The membership sets of an optional point: the databases that hold the point. -/
def foundPt (d : ℕ) : Option (Fin m) → Set (Fin d × Fin ((n + 1) ^ m))
  | none => ∅
  | some x => entrySet d x

/-- The hit probability of the cut is the hit probability of its point. -/
theorem cutHit_eq_hitAt (i : ℕ) (s₀ : σ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    cutHit i s₀ sig G =
      hitAt ((cutLoop i sig G.strat G.strat.rounds (G.strat.init, (s₀, 0))).bind fun o =>
          SubInstrument.pure (ptOut o))
        (foundPt (m * n * w)) (accInit G (dbEmptyIdx m n)) := by
  rw [CatCrypt.Quantum.QROM.SignChall1Hit.hitAt_eq_accept,
    accept_bind _ _ _ (accInit_psd _ _)]
  unfold cutHit qHitPrT
  refine tsum_congr fun o => ?_
  simp only [QTest.comp, accept_pure]
  cases o <;> rfl

/-- **The cut through a prefix.** When every signing call, run to its obtain step and read
at its point, is the instrument `pz` followed by `Kg` at a prefix outcome, the point of the
cut is the prefix `preLoop` followed by `Kg`. -/
theorem cutLoop_bind_ptOut (i : ℕ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (pz : σ → Fin c → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) ((σ × Fin a) ⊕ Γ))
    (Kg : Γ → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Option (Fin m)))
    (hstep : ∀ s y, ((sig s y).execTo (m * n * w)).bind
        (fun r => SubInstrument.pure (r.map id fun N => some N.pt)) =
      (pz s y).bind (Sum.elim (fun r => SubInstrument.pure (Sum.inl r))
        fun g => (Kg g).bind fun o => SubInstrument.pure (Sum.inr o)))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ N cf, (cutLoop i sig Z N cf).bind (fun o => SubInstrument.pure (ptOut o)) =
      (preLoop i sig pz Z N cf).bind (Sum.elim (fun _ => SubInstrument.pure none) Kg) := by
  intro N
  induction N with
  | zero =>
    intro cf
    simp [cutLoop, preLoop, ptOut]
  | succ N ih =>
    intro cf
    simp only [cutLoop, preLoop, SubInstrument.bind_assoc]
    refine congrArg _ (funext fun e => ?_)
    cases e.2 with
    | query =>
      simp only [cutStep, preStep, SubInstrument.bind_assoc, SubInstrument.pure_bind]
      refine congrArg _ (funext fun p => ?_)
      simp [ih]
    | round y =>
      by_cases ht : cf.2.2 = i
      · simp only [cutStep, preStep, ht, ↓reduceIte, SubInstrument.bind_assoc]
        refine Eq.trans (b := (((SearchProg.execTo (m * n * w) (sig cf.2.1 y)).bind fun r =>
          SubInstrument.pure (r.map id fun N => some N.pt)).bind
          (Sum.elim (fun r => ((Z.obs e.1 (.answer r.2)).frame (Fin ((n + 1) ^ m))).bind fun z =>
            (preLoop i sig pz Z N (z, (r.1, i + (sig cf.2.1 y).defCount))).bind
              (Sum.elim (fun _ => SubInstrument.pure none) Kg))
            (fun o => SubInstrument.pure o)))) ?_ ?_
        · simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind]
          refine congrArg _ (funext fun r => ?_)
          cases r with
          | inl r => simp [ptOut, ← ih, SubInstrument.bind_assoc]
          | inr r => simp [ptOut]
        · rw [hstep]
          simp only [SubInstrument.bind_assoc]
          refine congrArg _ (funext fun r => ?_)
          cases r with
          | inl r => simp [SubInstrument.bind_assoc]
          | inr r => simp [SubInstrument.bind_assoc]
      · simp only [cutStep, preStep, ht, ↓reduceIte, SubInstrument.bind_assoc,
          SubInstrument.pure_bind]
        refine congrArg _ (funext fun p => ?_)
        simp [ih]

omit [NeZero n] [Fintype Ω] in
/-- `pure a` maps a support into the support at `a`. -/
theorem mapsSupp_pure_at {A α : Type} [Fintype A] {a : α} {S : Set A} {S'' : α → Set A}
    (h : S ⊆ S'' a) : MapsSupp (SubInstrument.pure a : SubInstrument A A α) S S'' := by
  classical
  intro b M hM x y hxy
  by_cases hb : b = a
  · subst hb
    rw [SubInstrument.branch_pure_self] at hxy
    exact ⟨h (hM x y hxy).1, h (hM x y hxy).2⟩
  · rw [SubInstrument.branch_pure_of_ne hb] at hxy
    exact absurd rfl hxy

/-- One activation of `preStep` raises the weight of the database from `L` to `L + 1 + Φ s`
less the potential of the new signer state at a result, and to `L + 1 + Φ s` at a prefix
outcome. -/
theorem preStep_mapsSupp (i : ℕ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (pz : σ → Fin c → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) ((σ × Fin a) ⊕ Γ))
    (hsig : ∀ s y, (sig s y).OneDef) (Φ : σ → ℕ)
    (hΦ : ∀ s y r, (sig s y).Yields r → (sig s y).ops + Φ r.1 ≤ Φ s)
    (hpz : ∀ s y L, MapsSupp (pz s y) (Prod.snd ⁻¹' dbLe m n L)
      (Sum.elim (fun r => Prod.snd ⁻¹' dbLe m n (L + (Φ s - Φ r.1)))
        fun _ => Prod.snd ⁻¹' dbLe m n (L + Φ s)))
    (hpzΦ : ∀ s y r, (pz s y).branch (.inl r) ≠ 0 → Φ r.1 ≤ Φ s)
    (s : σ) (t : ℕ) (e : QROMEvent c) (L : ℕ) :
    MapsSupp (preStep i sig pz (s, t) e) (Prod.snd ⁻¹' dbLe m n L)
      (Sum.elim (fun p => Prod.snd ⁻¹' dbLe m n (L + 1 + Φ s - Φ p.1.1))
        fun _ => Prod.snd ⁻¹' dbLe m n (L + 1 + Φ s)) := by
  cases e with
  | query =>
    simp only [preStep, hybObtStep, SubInstrument.bind_assoc, SubInstrument.pure_bind]
    exact MapsSupp.bind' (cmpQuery_mapsSupp L) fun _ =>
      mapsSupp_pure_at (Set.preimage_mono (dbLe_mono (by dsimp only; omega)))
  | round y =>
    simp only [preStep]
    split
    · refine MapsSupp.bind_of_branch (hpz s y L) fun r hr => ?_
      rcases r with r | g
      · have := hpzΦ s y r hr
        exact mapsSupp_pure_at (Set.preimage_mono (dbLe_mono (by dsimp only; omega)))
      · exact mapsSupp_pure_at (Set.preimage_mono (dbLe_mono (by grind)))
    · simp only [hybObtStep, SubInstrument.bind_assoc, SubInstrument.pure_bind]
      refine MapsSupp.bind_of_branch ((sig s y).exec_mapsSupp_of_oneDef _ _ _
        (hybObt_mapsSupp _ _ _) (hsig s y) L) fun r hr => ?_
      have := hΦ s y r (SearchProg.yields_of_branch_ne_zero _ _ _ _ _ hr)
      exact mapsSupp_pure_at (Set.preimage_mono (dbLe_mono (by dsimp only; omega)))

/-- At a result of `preStep` with a nonzero branch, the potential of the new signer state is at
most the potential of the old one. -/
theorem preStep_inl_le (i : ℕ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (pz : σ → Fin c → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) ((σ × Fin a) ⊕ Γ)) (Φ : σ → ℕ)
    (hΦ : ∀ s y r, (sig s y).Yields r → (sig s y).ops + Φ r.1 ≤ Φ s)
    (hpzΦ : ∀ s y r, (pz s y).branch (.inl r) ≠ 0 → Φ r.1 ≤ Φ s)
    (s : σ) (t : ℕ) (e : QROMEvent c) (p : (σ × ℕ) × QROMOut a)
    (h : (preStep i sig pz (s, t) e).branch (.inl p) ≠ 0) : Φ p.1.1 ≤ Φ s := by
  cases e with
  | query =>
    simp only [preStep, hybObtStep, SubInstrument.bind_assoc, SubInstrument.pure_bind] at h
    obtain ⟨_, -, h'⟩ := exists_of_bind_branch_ne_zero _ _ _ h
    have he := eq_of_pure_branch_ne_zero h'
    grind
  | round y =>
    by_cases ht : t = i
    · simp only [preStep, ht, ↓reduceIte] at h
      obtain ⟨x, hx, h'⟩ := exists_of_bind_branch_ne_zero _ _ _ h
      rcases x with r | g
      · have he := eq_of_pure_branch_ne_zero h'
        have := hpzΦ s y r hx
        grind
      · exact absurd (eq_of_pure_branch_ne_zero h') (by simp)
    · simp only [preStep, ht, ↓reduceIte, hybObtStep, SubInstrument.bind_assoc,
        SubInstrument.pure_bind] at h
      obtain ⟨r, hr, h'⟩ := exists_of_bind_branch_ne_zero _ _ _ h
      have he := eq_of_pure_branch_ne_zero h'
      have := hΦ s y r (SearchProg.yields_of_branch_ne_zero _ _ _ _ _ hr)
      grind

/-- **The weight of the database along the prefix of the cut**: the run of `preLoop` adds at
most the operations of the signer programs and one entry for each query, measured by a
potential `Φ` of the signer state that bounds the operations of the remaining calls. -/
theorem preLoop_mapsSupp (i : ℕ) (sig : σ → Fin c → SearchProg m n Ω (σ × Fin a))
    (pz : σ → Fin c → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) ((σ × Fin a) ⊕ Γ))
    (hsig : ∀ s y, (sig s y).OneDef) (Φ : σ → ℕ)
    (hΦ : ∀ s y r, (sig s y).Yields r → (sig s y).ops + Φ r.1 ≤ Φ s)
    (hpz : ∀ s y L, MapsSupp (pz s y) (Prod.snd ⁻¹' dbLe m n L)
      (Sum.elim (fun r => Prod.snd ⁻¹' dbLe m n (L + (Φ s - Φ r.1)))
        fun _ => Prod.snd ⁻¹' dbLe m n (L + Φ s)))
    (hpzΦ : ∀ s y r, (pz s y).branch (.inl r) ≠ 0 → Φ r.1 ≤ Φ s)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ (N L : ℕ) (cf : ζ × (σ × ℕ)),
      MapsSupp (preLoop i sig pz Z N cf) (Prod.snd ⁻¹' dbLe m n L)
        (fun _ => Prod.snd ⁻¹' dbLe m n (L + N + Φ cf.2.1)) := by
  intro N
  induction N with
  | zero =>
    intro L cf
    exact MapsSupp.mono_right (mapsSupp_pure _ _) fun _ =>
      Set.preimage_mono (dbLe_mono (by omega))
  | succ N ih =>
    rintro L ⟨z, s, t⟩
    simp only [preLoop]
    refine MapsSupp.bind' (mapsSupp_frame_snd _ _) fun e => ?_
    refine MapsSupp.bind_of_branch (preStep_mapsSupp i sig pz hsig Φ hΦ hpz hpzΦ s t e.2 L)
      fun x hx => ?_
    rcases x with p | g
    · have hr := preStep_inl_le i sig pz Φ hΦ hpzΦ s t e.2 p hx
      refine MapsSupp.bind' (mapsSupp_frame_snd _ _) fun z' =>
        MapsSupp.mono_right (ih _ (z', p.1)) fun _ => Set.preimage_mono (dbLe_mono ?_)
      dsimp only
      omega
    · exact MapsSupp.mono_right (mapsSupp_pure _ _) fun _ =>
        Set.preimage_mono (dbLe_mono (by omega))

end Loop

section HitFiber

open CatCrypt.Quantum.OpenSystem (frameLeft frameLeft_bind frameLeft_pure)
open CatCrypt.Quantum.UnitaryChannel UCMonad.QuantumUC

variable {m n : ℕ}

/-- The complement of the projector onto the basis states outside `S` is the projector onto
the basis states outside the complement of `S`. -/
theorem one_sub_projOff_eq {A : Type} [DecidableEq A] (S : Set A) :
    1 - projOff S = projOff Sᶜ := by
  unfold projOff
  ext i j
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
  grind

/-- An operator that commutes with the projector outside `S` commutes with the projector
outside the complement of `S`. -/
theorem mul_projOff_compl_comm {A : Type} [Fintype A] [DecidableEq A] (S : Set A)
    (K : Matrix A A ℂ) (h : K * projOff S = projOff S * K) :
    K * projOff Sᶜ = projOff Sᶜ * K := by
  rw [← one_sub_projOff_eq, Matrix.mul_sub, Matrix.sub_mul, h, Matrix.mul_one, Matrix.one_mul]

variable [NeZero n]

/-- A read at a point outside `F` commutes with the compression to the databases with a
non-`⊥` entry in `F`. -/
theorem readOp_branch_fiberSet_compl (d : ℕ) (x : Fin m) (F : Finset (Fin m)) (hx : x ∉ F)
    (c : Fin (n + 1)) (M : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ) :
    (frameLeft (readOp x) (Fin d)).branch c
        (projOff (fiberSet (n := n) d F)ᶜ * M * projOff (fiberSet (n := n) d F)ᶜ) =
      projOff (fiberSet (n := n) d F)ᶜ * (frameLeft (readOp x) (Fin d)).branch c M *
        projOff (fiberSet (n := n) d F)ᶜ := by
  rw [readOp, frameLeft_ofKraus]
  simp only [DSubInstrument.branch_ofKraus_apply, MatrixMap.conj_apply]
  exact conj_projOff_of_comm _ _ _
    (mul_projOff_compl_comm _ _ (liftL_readK_mul_projOff_fiberSet d x c F hx))

/-- A write at a point outside `F` commutes with the compression to the databases with a
non-`⊥` entry in `F`. -/
theorem writeOp_branch_fiberSet_compl (d : ℕ) (x : Fin m) (v : Fin n) (F : Finset (Fin m))
    (hx : x ∉ F) (c : Unit)
    (M : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ) :
    (frameLeft (writeOp x v) (Fin d)).branch c
        (projOff (fiberSet (n := n) d F)ᶜ * M * projOff (fiberSet (n := n) d F)ᶜ) =
      projOff (fiberSet (n := n) d F)ᶜ * (frameLeft (writeOp x v) (Fin d)).branch c M *
        projOff (fiberSet (n := n) d F)ᶜ := by
  rw [writeOp, frameLeft_bind]
  simp only [frameLeft_pure, frameLeft_ofKraus, ofKraus_bind_pure_branch, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · exact conj_projOff_of_comm _ _ _
      (mul_projOff_compl_comm _ _ (liftL_writeK_mul_projOff_fiberSet d x v u F hx))
  · grind

/-- The run of a read program whose reads and writes avoid `F` commutes with the compression
to the databases with a non-`⊥` entry in `F`. -/
theorem RWProg.exec_branch_fiberSet_compl {β : Type} (d : ℕ) (F : Finset (Fin m))
    (p : RWProg m n β) (hp : p.Avoids F) (b : β)
    (M : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ) :
    (p.exec (fun x => frameLeft (readOp x) (Fin d))
        (fun x v => frameLeft (writeOp x v) (Fin d))).branch b
        (projOff (fiberSet (n := n) d F)ᶜ * M * projOff (fiberSet (n := n) d F)ᶜ) =
      projOff (fiberSet (n := n) d F)ᶜ *
        (p.exec (fun x => frameLeft (readOp x) (Fin d))
          (fun x v => frameLeft (writeOp x v) (Fin d))).branch b M *
        projOff (fiberSet (n := n) d F)ᶜ := by
  classical
  induction p generalizing M with
  | ret a =>
    rw [RWProg.exec]
    by_cases h : b = a
    · subst h
      simp
    · simp [SubInstrument.branch_pure_of_ne h]
  | read x k ih =>
    rw [RWProg.exec]
    exact bind_branch_conj _ _ _ (readOp_branch_fiberSet_compl d x F hp.1) b
      (fun c M => ih _ (hp.2 _) M) M
  | write x v k ih =>
    rw [RWProg.exec]
    exact bind_branch_conj _ _ _ (writeOp_branch_fiberSet_compl d x v F hp.1) b
      (fun _ M => ih hp.2 M) M

omit [NeZero n] in
/-- The hit probability of a challenger that returns the point `c` is the weight of the
membership set of `c`. -/
theorem hitAt_pure {d : ℕ} (c : Option (Fin m)) (M : Matrix (Fin d × Fin ((n + 1) ^ m))
    (Fin d × Fin ((n + 1) ^ m)) ℂ) :
    hitAt (SubInstrument.pure c) (foundPt (n := n) d) M =
      ENNReal.ofReal ((1 - projOff (foundPt (n := n) d c)) * M).trace.re := by
  classical
  unfold hitAt
  rw [Finset.sum_eq_single c]
  · simp
  · intro e _ he
    simp [SubInstrument.branch_pure_of_ne he]
  · simp

/-- **The hit of a point in a fibre after a program that avoids the fibre.** The hit probability
of the run of `p` followed by a point in `F` is at most the weight of the databases with a
non-`⊥` entry in `F`. -/
theorem hitAt_exec_pt_le {β : Type} [Finite β] (d : ℕ) (F : Finset (Fin m))
    (p : RWProg m n β) (hp : p.Avoids F) (pt : β → Fin m) (hpt : ∀ b, pt b ∈ F)
    {σ : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ}
    (hσ : σ.PosSemidef) :
    hitAt ((p.exec (fun x => frameLeft (readOp x) (Fin d))
        (fun x v => frameLeft (writeOp x v) (Fin d))).bind fun b =>
          SubInstrument.pure (some (pt b))) (foundPt (n := n) d) σ ≤
      ENNReal.ofReal ((1 - projOff (fiberSet (n := n) d F)) * σ).trace.re := by
  classical
  have := Fintype.ofFinite β
  set Q := projOff (fiberSet (n := n) d F)ᶜ with hQ
  set B := p.exec (fun x => frameLeft (readOp x) (Fin d))
    (fun x v => frameLeft (writeOp x v) (Fin d)) with hB
  have hpsd : (Q * σ * Q).PosSemidef := by
    simpa [hQ, projOff_conjTranspose] using hσ.mul_mul_conjTranspose_same Q
  have htr : ∀ X : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ,
      ((1 - projOff (fiberSet (n := n) d F)) * X).trace = (Q * X * Q).trace := by
    intro X
    grind [one_sub_projOff_eq, Matrix.trace_mul_comm, Matrix.mul_assoc, projOff_mul_self]
  rw [CatCrypt.Quantum.QROM.SignChall1Hit.hitAt_bind _ _ _ hσ]
  calc ∑' b, hitAt (SubInstrument.pure (some (pt b))) (foundPt (n := n) d) (B.branch b σ)
      ≤ ∑' b, ENNReal.ofReal (B.branch b (Q * σ * Q)).trace.re := by
        refine tsum_le_tsum fun b => ?_
        rw [hitAt_pure]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsub : foundPt (n := n) d (some (pt b)) ⊆ fiberSet (n := n) d F := by
          rw [foundPt, ← Finset.insert_eq_of_mem (hpt b), fiberSet_insert]
          exact Set.subset_union_left
        refine (trace_re_one_sub_projOff_mul_mono hsub (B.posSemidef_branch_apply b hσ)).trans
          (le_of_eq ?_)
        rw [htr, hQ, RWProg.exec_branch_fiberSet_compl d F p hp b σ]
    _ ≤ ENNReal.ofReal (Q * σ * Q).trace.re := tsum_ofReal_trace_le B hpsd
    _ = _ := by rw [htr]

/-- **The fibre bound after a program that avoids the fibre.** Let the point `pt ω b` lie in
`fib ω`, let every point lie in `fib ω` with probability at most `ε` under `μ`, and let the
program `p ω` avoid `fib ω`. On an input supported on the databases with at most `N` non-`⊥`
entries, the `μ`-average of the hit probabilities is at most `N ε` times its trace. -/
theorem sum_hitAt_exec_le {β Ω : Type} [Finite β] [Fintype Ω] (d : ℕ) (μ : Ω → ℝ≥0)
    (p : Ω → RWProg m n β) (pt : Ω → β → Fin m) (fib : Ω → Finset (Fin m))
    (hpt : ∀ ω b, pt ω b ∈ fib ω) (hav : ∀ ω, (p ω).Avoids (fib ω)) (ε : ℝ≥0)
    (hε : ∀ z, ∑ ω, (μ ω : ℝ) * (if z ∈ fib ω then 1 else 0) ≤ ε) (N : ℕ)
    {σ : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ}
    (hσ : σ.PosSemidef) (hS : SuppOn (Prod.snd ⁻¹' dbLe m n N) σ) :
    ∑ ω, (μ ω : ℝ≥0∞) * hitAt (((p ω).exec (fun x => frameLeft (readOp x) (Fin d))
        (fun x v => frameLeft (writeOp x v) (Fin d))).bind fun b =>
          SubInstrument.pure (some (pt ω b))) (foundPt (n := n) d) σ ≤
      ((N * ε : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal σ.trace.re := by
  classical
  have hdiag : ∀ y, 0 ≤ (σ y y).re := fun y => (Complex.nonneg_iff.mp hσ.diag_nonneg).1
  have hout : ∀ y, y ∉ Prod.snd ⁻¹' dbLe m n N → (σ y y).re = 0 := fun y hy => by
    by_contra h
    exact hy (hS y y fun h0 => h (by simp [h0])).1
  set t : Ω → ℝ := fun ω => ((1 - projOff (fiberSet (n := n) d (fib ω))) * σ).trace.re with ht
  have ht0 : ∀ ω, 0 ≤ t ω := fun ω => trace_re_one_sub_projOff_mul_nonneg _ hσ
  have hsum : ∑ ω, (μ ω : ℝ) * t ω ≤ ((N : ℝ) * ε) * σ.trace.re := by
    calc ∑ ω, (μ ω : ℝ) * t ω
        = ∑ y, (∑ ω, (μ ω : ℝ) * (if y ∈ fiberSet (n := n) d (fib ω) then 1 else 0)) *
            (σ y y).re := by
          simp only [ht, trace_re_one_sub_projOff_mul, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun ω _ => by
            split_ifs <;> simp
      _ ≤ ∑ y, ((N : ℝ) * ε) * (σ y y).re := Finset.sum_le_sum fun y _ => by
          by_cases hy : y ∈ Prod.snd ⁻¹' dbLe m n N
          · exact mul_le_mul_of_nonneg_right (sum_fiberSet_le d μ fib ε hε N y hy) (hdiag y)
          · simp [hout y hy]
      _ = ((N : ℝ) * ε) * σ.trace.re := by
          rw [← Finset.mul_sum, Matrix.trace, Complex.re_sum]
          rfl
  calc _ ≤ ∑ ω, (μ ω : ℝ≥0∞) * ENNReal.ofReal (t ω) :=
        Finset.sum_le_sum fun ω _ => by
          gcongr
          exact hitAt_exec_pt_le d (fib ω) (p ω) (hav ω) (pt ω) (hpt ω) hσ
    _ = ENNReal.ofReal (∑ ω, (μ ω : ℝ) * t ω) := by
        rw [ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun ω => (μ ω : ℝ) * t ω)
          fun ω _ => mul_nonneg (μ ω).2 (ht0 ω)]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal (((N : ℝ) * ε) * σ.trace.re) := ENNReal.ofReal_le_ofReal hsum
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← ENNReal.ofReal_coe_nnreal]
        simp

end HitFiber

end CatCrypt.Quantum.QROM.SignChall1Sharp

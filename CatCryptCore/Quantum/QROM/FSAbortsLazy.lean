/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.FSAborts

/-!
# The lazy-table hop for Fiat–Shamir with aborts

The games of `FSAborts` sample one transcript for every pair of `Msg × Fin T`: the table
`o : Msg × Fin T → Option (Com × Ch × Resp)` of `pairsOut` (real, at uniform pair coins) or of
`pairSimOut` (simulated, at uniform hint coins) has `|Msg| · T` independent entries with one
law per entry. A distinguisher that reads the table at `k` positions only, through a sum over
the read paths `j : Fin k → Msg × Fin T` of a weight of the `k` values read
(`pathRead`), has the same averages as the distinguisher `kRead` given `k` independent
samples, where a position read twice is answered by the sample of its first read
(`firstIdx`). The hint-ZK advantage over the whole table of such a distinguisher is therefore
the advantage of a distinguisher given `k` transcripts.

The generic statement is `avg_pathRead_eq`: the uniform average over `u : ι → α` of a
path reader at the table `att ∘ u` equals the uniform average over `h : Fin k → α` of the
`k`-sample reader at `att ∘ h`. Its core is `avg_comp_eq_avg_firstIdx`: the law of the
`k` values `u ∘ j` read along a path depends on the path only through the positions where it
repeats itself, as the law of `h ∘ firstIdx j`. Both reduce to the marginal of a uniform
function on an injective restriction (`avg_comp_injective`).

The real and the simulated tables of `FSAborts` have entries of one law each
(`pairOut` at uniform coins `Fin κ → Rand × Ch`, `pairSimOut` at uniform hint coins
`Fin κ → SimRand × Ch`), so the generic statement applies to both
(`tableZKAdvantage_pathRead_eq`).

## Main results

- `avg_comp_injective`: the restriction of a uniform function along an injection is uniform.
- `avg_comp_eq_avg_firstIdx`: the values read along a path have the law of `k` samples
  indexed by first reads.
- `avg_pathRead_eq`: a path reader of an i.i.d. table has the averages of its `k`-sample
  reader.
- `tableZKAdvantage_pathRead_eq`: the hint-ZK advantage of a path reader over the
  `|Msg| · T`-entry table equals the `k`-hint advantage of its `k`-sample reader.
- `tabOf_apply`, `tabOf_comp`: the table of a path at the positions of the path.
- `prOut_withFinalB_toQAdv_congr_path`: on the runs with round outcomes `j`, the acceptance
  probability of a flattened adversary depends on the round function only along `j`.
- `prOut_withFinalB_toQAdv_eq_sum_path`: the acceptance probability as a sum over paths.
- `notAccFinal_le_notAccRead`: the forgery test against the entries read in the rounds is
  weaker than `notAccFinal`.
- `fsProgWin_eq_sum_path`: the programmed game as a sum over paths, with the signing table
  read along the path.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace CatCrypt.Quantum.QROM

open CatCrypt.Crypto.FiatShamirROM

section Marginal

variable {Y R α : Type} [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R] [Fintype α]
  [Nonempty α]

/-- The restriction `u ∘ e` of a uniform function `u : Y → α` along an injection
    `e : R → Y` is uniform on `R → α`. -/
theorem avg_comp_injective (e : R → Y) (he : Function.Injective e) (G : (R → α) → ℝ≥0∞) :
    ∑ u : Y → α, (Fintype.card (Y → α) : ℝ≥0∞)⁻¹ * G (fun r => u (e r)) =
      ∑ t : R → α, (Fintype.card (R → α) : ℝ≥0∞)⁻¹ * G t := by
  classical
  set p : Y → Prop := fun y => y ∈ Set.range e
  set eR : R ≃ {y // p y} := Equiv.ofInjective e he
  set eS := Equiv.piEquivPiSubtypeProd p (fun _ => α)
  have hcomp : ∀ u : Y → α, (fun r => u (e r)) = fun r => (eS u).1 (eR r) := by
    intro u; funext r; rfl
  have hcard : (Fintype.card (Y → α) : ℝ≥0∞)⁻¹ *
      (Fintype.card ({y // ¬ p y} → α) : ℝ≥0∞) = (Fintype.card (R → α) : ℝ≥0∞)⁻¹ := by
    have h1 : Fintype.card (Y → α) =
        Fintype.card ({y // p y} → α) * Fintype.card ({y // ¬ p y} → α) := by
      rw [Fintype.card_congr eS, Fintype.card_prod]
    have h2 : Fintype.card ({y // p y} → α) = Fintype.card (R → α) :=
      Fintype.card_congr (eR.arrowCongr (Equiv.refl α)).symm
    rw [h1, h2, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  have hre : ∑ t : {y // p y} → α, (Fintype.card (R → α) : ℝ≥0∞)⁻¹ * G (fun r => t (eR r)) =
      ∑ t : R → α, (Fintype.card (R → α) : ℝ≥0∞)⁻¹ * G t := by
    rw [← (eR.arrowCongr (Equiv.refl α)).sum_comp]
    simp [Equiv.arrowCongr_apply, Function.comp_def]
  rw [← hre, ← eS.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hfun : ∀ s, (fun r => (eS.symm (t, s)) (e r)) = fun r => t (eR r) := by
    intro s; funext r
    simp [eS, eR, Equiv.piEquivPiSubtypeProd, p]
  simp only [hfun, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_comm (Fintype.card ({y // ¬ p y} → α) : ℝ≥0∞), hcard]

end Marginal

section FirstIdx

variable {ι : Type} [DecidableEq ι] {k : ℕ}

/-- The first read of the position read at step `i` of the path `j`: the least step `i'`
    with `j i' = j i`. -/
def firstIdx (j : Fin k → ι) (i : Fin k) : Fin k :=
  (Finset.univ.filter fun i' => j i' = j i).min' ⟨i, by simp⟩

/-- The first read of a step reads the same position. -/
theorem firstIdx_spec (j : Fin k → ι) (i : Fin k) : j (firstIdx j i) = j i := by
  have h := Finset.min'_mem (Finset.univ.filter fun i' => j i' = j i) ⟨i, by simp⟩
  grind [= firstIdx]

/-- Two steps reading the same position have the same first read. -/
theorem firstIdx_eq_of_eq (j : Fin k → ι) {i i' : Fin k} (h : j i = j i') :
    firstIdx j i = firstIdx j i' := by
  simp [firstIdx, h]

/-- The first read of a first read is itself. -/
theorem firstIdx_firstIdx (j : Fin k → ι) (i : Fin k) :
    firstIdx j (firstIdx j i) = firstIdx j i :=
  firstIdx_eq_of_eq j (firstIdx_spec j i)

end FirstIdx

section Lazy

variable {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] {k : ℕ}

/-- The values read along a path `j` from a uniform table `u : ι → α` have the law of `k`
    uniform samples `h : Fin k → α` read at the first reads `firstIdx j`. -/
theorem avg_comp_eq_avg_firstIdx (j : Fin k → ι) (F : (Fin k → α) → ℝ≥0∞) :
    ∑ u : ι → α, (Fintype.card (ι → α) : ℝ≥0∞)⁻¹ * F (fun i => u (j i)) =
      ∑ h : Fin k → α, (Fintype.card (Fin k → α) : ℝ≥0∞)⁻¹ * F (fun i => h (firstIdx j i)) := by
  have he₁ : Function.Injective (fun r : {i : Fin k // firstIdx j i = i} => j r.1) := by
    intro r r' h
    apply Subtype.ext
    rw [← r.2, ← r'.2]
    exact firstIdx_eq_of_eq j h
  have he₂ : Function.Injective (fun r : {i : Fin k // firstIdx j i = i} => r.1) :=
    Subtype.val_injective
  set G : ({i : Fin k // firstIdx j i = i} → α) → ℝ≥0∞ :=
    fun t => F fun i => t ⟨firstIdx j i, firstIdx_firstIdx j i⟩ with hG
  have hL : ∀ u : ι → α, F (fun i => u (j i)) = G (fun r => u (j r.1)) := by
    intro u
    simp only [hG, firstIdx_spec]
  have hR : ∀ h : Fin k → α, F (fun i => h (firstIdx j i)) = G (fun r => h r.1) :=
    fun _ => rfl
  simp only [hL, hR]
  rw [avg_comp_injective _ he₁, avg_comp_injective _ he₂]

/-- A table distinguisher that reads `k` entries: the sum over the read paths
    `j : Fin k → ι` of the weight `W j` of the values read along `j`. -/
noncomputable def pathRead (W : (Fin k → ι) → (Fin k → β) → ℝ≥0∞) (o : ι → β) : ℝ≥0∞ :=
  ∑ j : Fin k → ι, W j fun i => o (j i)

/-- The `k`-sample distinguisher of the path reader `pathRead W`: given `k` values `v`,
    the read at step `i` of the path `j` returns the value of its first read
    `v (firstIdx j i)`. -/
noncomputable def kRead (W : (Fin k → ι) → (Fin k → β) → ℝ≥0∞) (v : Fin k → β) : ℝ≥0∞ :=
  ∑ j : Fin k → ι, W j fun i => v (firstIdx j i)

/-- The lazy-table hop: a path reader of a table with independent entries of law `att` at
    uniform coins has the average of its `k`-sample reader at `k` independent samples. -/
theorem avg_pathRead_eq (att : α → β) (W : (Fin k → ι) → (Fin k → β) → ℝ≥0∞) :
    ∑ u : ι → α, (Fintype.card (ι → α) : ℝ≥0∞)⁻¹ * pathRead W (fun y => att (u y)) =
      ∑ h : Fin k → α, (Fintype.card (Fin k → α) : ℝ≥0∞)⁻¹ * kRead W (fun i => att (h i)) := by
  simp only [pathRead, kRead, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact avg_comp_eq_avg_firstIdx j fun v => W j fun i => att (v i)

end Lazy

section HintZK

variable {κ k : ℕ} {Msg : Type} [Fintype Msg] [DecidableEq Msg] {T : ℕ}

/-- The hint-ZK advantage of a table distinguisher `g`: the distance between its averages
    over the real table (`pairsOut` at uniform pair coins) and over the simulated table
    (`pairSimOut` at uniform hint coins, one hint per pair of `Msg × Fin T`). -/
noncomputable def tableZKAdvantage (P : Sigma) (x : P.Stmt) (w : P.Wit)
    (g : (Msg × Fin T → Option (P.Com × P.Ch × P.Resp)) → ℝ≥0∞) : ℝ≥0∞ :=
  absDiff
    (∑ u : Msg × Fin T → Fin κ → P.Rand × P.Ch,
      (Fintype.card (Msg × Fin T → Fin κ → P.Rand × P.Ch) : ℝ≥0∞)⁻¹ * g (pairsOut P x w u))
    (∑ s : Msg × Fin T → Fin κ → P.SimRand × P.Ch,
      (Fintype.card (Msg × Fin T → Fin κ → P.SimRand × P.Ch) : ℝ≥0∞)⁻¹ *
        g fun y => pairSimOut P x (s y))

/-- The `k`-hint ZK advantage of a distinguisher `D` of `k` transcripts: the distance between
    its averages at `k` real transcripts (`pairOut` at uniform coins) and at `k` simulated
    transcripts (`pairSimOut` at `k` uniform hint coins). -/
noncomputable def kHintZKAdvantage (P : Sigma) (x : P.Stmt) (w : P.Wit)
    (D : (Fin k → Option (P.Com × P.Ch × P.Resp)) → ℝ≥0∞) : ℝ≥0∞ :=
  absDiff
    (∑ u : Fin k → Fin κ → P.Rand × P.Ch,
      (Fintype.card (Fin k → Fin κ → P.Rand × P.Ch) : ℝ≥0∞)⁻¹ * D fun i => pairOut P x w (u i))
    (∑ s : Fin k → Fin κ → P.SimRand × P.Ch,
      (Fintype.card (Fin k → Fin κ → P.SimRand × P.Ch) : ℝ≥0∞)⁻¹ *
        D fun i => pairSimOut P x (s i))

/-- The hinted table read along `k` positions: a path reader of the simulated table of
    `|Msg| · T` hints has the average of its `k`-sample reader at `k` hints. -/
theorem avg_hintTable_pathRead_eq (P : Sigma) (x : P.Stmt)
    (W : (Fin k → Msg × Fin T) → (Fin k → Option (P.Com × P.Ch × P.Resp)) → ℝ≥0∞) :
    ∑ s : Msg × Fin T → Fin κ → P.SimRand × P.Ch,
        (Fintype.card (Msg × Fin T → Fin κ → P.SimRand × P.Ch) : ℝ≥0∞)⁻¹ *
          pathRead W (fun y => pairSimOut P x (s y)) =
      ∑ s : Fin k → Fin κ → P.SimRand × P.Ch,
        (Fintype.card (Fin k → Fin κ → P.SimRand × P.Ch) : ℝ≥0∞)⁻¹ *
          kRead W (fun i => pairSimOut P x (s i)) := by
  exact avg_pathRead_eq (fun v => pairSimOut P x v) W

/-- The lazy-table hop for the hint-ZK advantage: a distinguisher of the `|Msg| · T`-entry
    table that reads `k` entries (`pathRead W`) has the advantage of the explicit
    distinguisher `kRead W` given `k` transcripts, real or simulated from `k` hints. -/
theorem tableZKAdvantage_pathRead_eq (P : Sigma) (x : P.Stmt) (w : P.Wit)
    (W : (Fin k → Msg × Fin T) → (Fin k → Option (P.Com × P.Ch × P.Resp)) → ℝ≥0∞) :
    tableZKAdvantage (κ := κ) P x w (pathRead W) = kHintZKAdvantage (κ := κ) P x w (kRead W) := by
  unfold tableZKAdvantage kHintZKAdvantage pairsOut
  rw [avg_pathRead_eq (pairOut P x w) W, avg_pathRead_eq (fun v => pairSimOut P x v) W]

end HintZK

/-! ## The path-sum form of a diagonal final test -/

section TabOf

variable {ι β : Type} [DecidableEq ι] {k : ℕ}

open Classical in
/-- The table of the path `j` and the values `v`: the position `j i` holds the value
    `v (firstIdx j i)` of its first read, every position off the path holds `d`. -/
noncomputable def tabOf (j : Fin k → ι) (v : Fin k → β) (d : β) (y : ι) : β :=
  if h : ∃ i, j i = y then v (firstIdx j h.choose) else d

/-- The table of a path at a position of the path. -/
theorem tabOf_apply (j : Fin k → ι) (v : Fin k → β) (d : β) (i : Fin k) :
    tabOf j v d (j i) = v (firstIdx j i) := by
  have h : ∃ i', j i' = j i := ⟨i, rfl⟩
  simp only [tabOf, h, ↓reduceDIte]
  rw [firstIdx_eq_of_eq j h.choose_spec]

/-- The table of the values of `o` along a path agrees with `o` on the path. -/
theorem tabOf_comp (j : Fin k → ι) (o : ι → β) (d : β) (i : Fin k) :
    tabOf j (fun i => o (j i)) d (j i) = o (j i) := by
  simp only [tabOf_apply, firstIdx_spec]

end TabOf

section Path

variable {m n w q k c a : ℕ} [NeZero n] [NeZero c]

/-- On the runs whose recorded round outcomes are `j`, the acceptance probability of the
    flattened adversary depends on the round function only through its values along `j`. -/
theorem prOut_withFinalB_toQAdv_congr_path (A : QAdvMR m n w q k c a)
    (G : Fin (m * n * ancW c k w) → Bool) (j : Fin k → Fin c) {f f' : Fin c → Fin a}
    (hf : ∀ i, f' (j i) = f (j i)) (H : Fin m → Fin n) :
    prOut ((toQAdv A f').withFinalB fun i => G i && decide (roundOutcomes m n c i = j)) H =
      prOut ((toQAdv A f).withFinalB fun i => G i && decide (roundOutcomes m n c i = j)) H := by
  have hG : ∀ i, (G i && decide (roundOutcomes m n c i = j)) = true →
      ∀ r, roundOutcomes m n c i r ∉ (Finset.univ.filter fun y => ∀ i', j i' ≠ y) := by
    simp_all
  rw [prOut_withFinalB_toQAdv_eq, prOut_withFinalB_toQAdv_eq,
    prOutMRGen_recordGen_eq_prOutAvoidMRGen A _ _ hG,
    prOutMRGen_recordGen_eq_prOutAvoidMRGen A _ _ hG]
  refine prOutMRGen_congr_unread _ H fun y hy => ?_
  grind

/-- The path-sum form: the acceptance probability of a diagonal final test of the flattened
    adversary is the sum over the paths `j` of round outcomes of the acceptance probabilities
    on the runs with outcomes `j`, at the table of the values `f (j i)` read along `j`. -/
theorem prOut_withFinalB_toQAdv_eq_sum_path (A : QAdvMR m n w q k c a)
    (G : Fin (m * n * ancW c k w) → Bool) (f : Fin c → Fin a) (d : Fin a)
    (H : Fin m → Fin n) :
    prOut ((toQAdv A f).withFinalB G) H =
      ∑ j : Fin k → Fin c,
        prOut ((toQAdv A (tabOf j (fun i => f (j i)) d)).withFinalB fun i =>
          G i && decide (roundOutcomes m n c i = j)) H := by
  rw [prOut_withFinalB_eq_sum _ G (roundOutcomes m n c) H]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (prOut_withFinalB_toQAdv_congr_path A G j (fun i => tabOf_comp j f d i) H).symm

end Path

section PathGames

variable {κ : ℕ} {Msg : Type} {T m n c a wd q k : ℕ}

/-- The basis states whose forgery point is not an accepted point of an entry of `o` read in
    a round. -/
noncomputable def notAccRead (P : Sigma) (recom : P.Stmt → P.Ch → P.Resp → P.Com)
    (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (A : QSigAdv m n wd q k c a T Msg P.Stmt (P.Ch × P.Resp)) (x : P.Stmt)
    (o : Msg × Fin T → Option (P.Com × P.Ch × P.Resp)) : Fin (m * n * ancW c k wd) → Bool :=
  fun i => !decide (∃ r : Fin k,
    (accRow P eX eY eQ o (roundOutcomes m n c i r)).map Prod.fst =
      some (forgePoint (fsAbortSig P κ Msg recom) eX A x i))

/-- The test against the entries read is weaker than the test against all entries. -/
theorem notAccFinal_le_notAccRead (P : Sigma) (recom : P.Stmt → P.Ch → P.Resp → P.Com)
    (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (A : QSigAdv m n wd q k c a T Msg P.Stmt (P.Ch × P.Resp)) (x : P.Stmt)
    (o : Msg × Fin T → Option (P.Com × P.Ch × P.Resp)) (i : Fin (m * n * ancW c k wd))
    (h : notAccFinal (κ := κ) P recom eX eY eQ A x o i = true) :
    notAccRead (κ := κ) P recom eX eY eQ A x o i = true := by
  unfold notAccFinal at h
  unfold notAccRead
  grind

variable [Fintype Msg] [DecidableEq Msg] [NeZero n] [NeZero c]

/-- The programmed game as a sum over the paths of pairs read in the rounds: on the runs with
    path `j` the signing table is read along `j` only, while the programmed oracle and the
    final test still take the whole table `o`. -/
theorem fsProgWin_eq_sum_path (P : Sigma) (recom : P.Stmt → P.Ch → P.Resp → P.Com)
    (eX : Msg × P.Com ≃ Fin m) (eY : P.Ch ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option (P.Ch × P.Resp) ≃ Fin a)
    (A : QSigAdv m n wd q k c a T Msg P.Stmt (P.Ch × P.Resp)) (x : P.Stmt)
    (o : Msg × Fin T → Option (P.Com × P.Ch × P.Resp)) :
    fsProgWin (κ := κ) P recom eX eY eQ eA A x o =
      ∑ j : Fin k → Msg × Fin T, ∑ H : Fin m → Fin n,
        (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
          prWinProg (fsAbortSig P κ Msg recom) eX eY eQ A x
            (outTab P eQ eA (tabOf j (fun i => o (j i)) none))
            (prog1 (accRow P eX eY eQ o) H)
            fun i => notAccFinal (κ := κ) P recom eX eY eQ A x o i &&
              decide (∀ r, eQ.symm (roundOutcomes m n c i r) = j r) := by
  simp only [fsProgWin, prWinProg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [prOut_withFinalB_eq_sum _ _ (fun i r => eQ.symm (roundOutcomes m n c i r)) _]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : ∀ i : Fin (m * n * ancW c k wd),
      decide ((fun r => eQ.symm (roundOutcomes m n c i r)) = j) =
        decide (roundOutcomes m n c i = fun r => eQ (j r)) := by
    intro i
    refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
    · grind
    · grind
  have hf : ∀ i, outTab P eQ eA (tabOf j (fun i => o (j i)) none) (eQ (j i)) =
      outTab P eQ eA o (eQ (j i)) := by
    intro i
    simp only [outTab, Equiv.symm_apply_apply, tabOf_comp]
  have key := prOut_withFinalB_toQAdv_congr_path (A.run x)
    (fun i => forgeTest (fsAbortSig P κ Msg recom) eY eQ A x i
        (prog1 (accRow P eX eY eQ o) H (forgePoint (fsAbortSig P κ Msg recom) eX A x i)) &&
      notAccFinal (κ := κ) P recom eX eY eQ A x o i)
    (fun r => eQ (j r)) hf (prog1 (accRow P eX eY eQ o) H)
  refine (Eq.trans ?_ key.symm).trans ?_
  · simp only [hd]
  · congr 3
    funext i
    grind

end PathGames

end CatCrypt.Quantum.QROM

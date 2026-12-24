/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.CryptoVerif.UpToBad

/-!
# Guessing a branch

CryptoVerif's `guess_branch`: the branch that a test executed at most once will take is guessed,
and a game in which a wrong guess ends the run is proved instead; the probability of the query is
multiplied by the number of branches. Here a guess `j` of a finite set `s` of guesses is a system
`T j` that agrees with the system `S` of the game as long as no wrong branch for `j` has been
taken (`w j`, a predicate of the states kept along the runs of `S`): the steps of `S` and `T j`
from a state where `w j` is false agree once the transitions into states where `w j` holds are
discarded (the hypothesis of the up-to-bad lemma `adv_le_prBad`). When at every reachable bad
state some guess is still right, the bad event has probability at most the sum over the guesses
of its probabilities in the guessed systems (`prBad_le_sum_guess`): the runs of `S` and `T j`
on which `w j` never holds coincide (`restrictGood_loop_eq`), and a bad final state of `S` is one
of those runs for some `j`. With a bound `δ` for every guess, the loss factor is the number of
guesses (`prBad_le_card_mul_guess`). For games, a guess replaces the body of the game
(`CvGame.sysOf`), and a game event is the bad predicate (`CvGame.eventBound_guess`).

## Main results

* `loop_outcome_inv`, `map_state_loop_flag` — an invariant of the outcomes of a run, and the
  states of a run without its flag.
* `prTrue_bind_le_sum` — a finite union bound for the acceptance probability of a bind.
* `prBad_le_sum_guess`, `prBad_le_card_mul_guess` — the guess of a branch on systems.
* `CvGame.eventBound_guess` — the guess of a branch for an event of a game.

## References

* Blanchet, *CryptoVerif: a computationally-sound security protocol verifier* (manual, the
  `guess_branch` transformation).

Search words: guess branch, guessing, loss factor, number of branches, up to bad, restricted run.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.CryptoVerifLogic
open scoped ENNReal

section Loop

variable {τ E O ζ : Type}

/-- **An invariant of the outcomes of a run.** A predicate of the state and the flag kept by the
steps holds at every outcome of a run from a configuration where it holds. -/
theorem loop_outcome_inv (S : Sys τ E O) (bad : τ → Bool) (Z : Strat ζ E O)
    (P : τ → Bool → Prop)
    (hstep : ∀ t b e p, P t b → IsOutcome (S.step t e) p → P p.1 (b || bad p.1)) :
    ∀ (n : ℕ) (z : ζ) (t : τ) (b : Bool), P t b →
      ∀ c, IsOutcome (loop S bad Z n (z, t, b)) c → P c.2.1 c.2.2 := by
  intro n
  induction n with
  | zero =>
    intro z t b h c hc
    simp only [loop, isOutcome_pure_iff] at hc
    subst hc
    exact h
  | succ n ih =>
    intro z t b h c hc
    simp only [loop] at hc
    obtain ⟨a, -, hc⟩ := isOutcome_bind hc
    obtain ⟨p, hp, hc⟩ := isOutcome_bind hc
    obtain ⟨z', -, hc⟩ := isOutcome_bind hc
    exact ih _ _ _ (hstep _ _ _ _ h hp) c hc

/-- The environment states and system states of a run do not depend on the bad flag function. -/
theorem map_state_loop_flag (S : Sys τ E O) (bad bad' : τ → Bool) (Z : Strat ζ E O) :
    ∀ n c b, SPComp.map (fun c => (c.1, c.2.1)) (loop S bad Z n c) =
      SPComp.map (fun c => (c.1, c.2.1)) (loop S bad' Z n (c.1, c.2.1, b)) := by
  intro n
  induction n with
  | zero => intro c b; simp [loop, SPComp.map]
  | succ n ih =>
    intro c b
    simp only [loop, SPComp.map, SPComp.bind_assoc] at ih ⊢
    congr 1; funext a; congr 1; funext p; congr 1; funext z
    exact ih _ _

/-- A continuation of the states of a run has the same acceptance probability whatever the bad
flag function. -/
theorem prTrue_loop_flag (S : Sys τ E O) (bad bad' : τ → Bool) (Z : Strat ζ E O) (n : ℕ)
    (c : ζ × τ × Bool) (b : Bool) (K : ζ × τ → SPComp Bool) (h₀ : Heap) :
    prTrue (SPComp.bind (loop S bad Z n c) fun x => K (x.1, x.2.1)) h₀ =
      prTrue (SPComp.bind (loop S bad' Z n (c.1, c.2.1, b)) fun x => K (x.1, x.2.1)) h₀ := by
  have h := congrArg (fun X => SPComp.bind X K) (map_state_loop_flag S bad bad' Z n c b)
  simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind] at h
  rw [h]

end Loop

/-- **A finite union bound** for the acceptance probability of a bind. -/
theorem prTrue_bind_le_sum {α J : Type} (X : SPComp α) (K : α → SPComp Bool)
    (L : J → α → SPComp Bool) (s : Finset J) (h₀ : Heap)
    (hK : ∀ a h', prTrue (K a) h' ≤ ∑ j ∈ s, prTrue (L j a) h') :
    prTrue (SPComp.bind X K) h₀ ≤ ∑ j ∈ s, prTrue (SPComp.bind X (L j)) h₀ := by
  simp only [ForkingLemma.prTrue_bind_eq_weighted]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_le_tsum fun p => ?_
  rw [← Finset.mul_sum]
  gcongr
  cases p with
  | none => simp
  | some pp => obtain ⟨a, h'⟩ := pp; exact hK a h'

section Guess

variable {τ E O ζ : Type}

/-- **Guessing a branch, on systems.** For each guess `j` of `s`, the system `T j` agrees with
`S` from the states where `w j` is false, once the transitions into states where `w j` holds are
discarded. When the bad predicate and each `w j` stay true along the runs of `S` on the
invariant `Inv`, and at every bad state of the invariant some `w j` is false, the bad event of
`S` has probability at most the sum over the guesses of its probabilities in `T j`. -/
theorem prBad_le_sum_guess {J : Type} (S : Sys τ E O) (T : J → Sys τ E O) (s : Finset J)
    (bad : τ → Bool) (w : J → τ → Bool) (Inv : τ → Prop)
    (hinit : ∀ j ∈ s, (T j).init = S.init)
    (hagree : ∀ j ∈ s, ∀ t e, w j t = false →
      SPComp.bind (S.step t e) (goodK (w j)) = SPComp.bind ((T j).step t e) (goodK (w j)))
    (hInv0 : Inv S.init) (hInv : ∀ t e p, Inv t → IsOutcome (S.step t e) p → Inv p.1)
    (hbad : ∀ t e p, Inv t → IsOutcome (S.step t e) p → bad t = true → bad p.1 = true)
    (hw : ∀ j ∈ s, ∀ t e p, Inv t → IsOutcome (S.step t e) p → w j t = true → w j p.1 = true)
    (hw0 : ∀ j ∈ s, w j S.init = false)
    (hcover : ∀ t, Inv t → bad t = true → ∃ j ∈ s, w j t = false)
    (Z : Env (Strat ζ E O) ζ) :
    prBad S bad Z ≤ ∑ j ∈ s, prBad (T j) bad Z := by
  classical
  -- The flag of the run of `S` is the bad predicate of the final state, on the invariant.
  have hS : prBad S bad Z = prTrue (SPComp.bind (run S bad Z.input) fun c =>
      if Inv c.2.1 then SPComp.pure (bad c.2.1) else SPComp.fail) Z.heap := by
    unfold prBad
    congr 1
    refine bind_congr_isOutcome fun c hc => ?_
    have := loop_outcome_inv S bad Z.input (fun t b => Inv t ∧ b = bad t)
      (fun t b e p h hp => by
        obtain ⟨hI, rfl⟩ := h
        refine ⟨hInv t e p hI hp, ?_⟩
        cases hb : bad t
        · simp
        · simp [hbad t e p hI hp hb]) _ _ _ _ ⟨hInv0, rfl⟩ c hc
    simp [this.1, this.2]
  rw [hS]
  refine (prTrue_bind_le_sum _ _ (fun j c => SPComp.pure (bad c.2.1 && !w j c.2.1)) s _
    fun c h' => ?_).trans (Finset.sum_le_sum fun j hj => ?_)
  · split_ifs with hc
    · cases hb : bad c.2.1
      · simp [prTrue_pure]
      · obtain ⟨j, hj, hwj⟩ := hcover _ hc hb
        calc prTrue (SPComp.pure true) h' = prTrue (SPComp.pure (true && !w j c.2.1)) h' := by
              simp [hwj]
          _ ≤ ∑ j ∈ s, prTrue (SPComp.pure (true && !w j c.2.1)) h' :=
            Finset.single_le_sum (f := fun j => prTrue (SPComp.pure (true && !w j c.2.1)) h')
              (fun _ _ => zero_le) hj
    · simp [prTrue_fail]
  -- One guess: the runs on which `w j` never holds coincide.
  · have hflag : ∀ c, IsOutcome (run S (w j) Z.input) c → c.2.2 = w j c.2.1 := fun c hc =>
      (loop_outcome_inv S (w j) Z.input (fun t b => Inv t ∧ b = w j t)
        (fun t b e p h hp => by
          obtain ⟨hI, rfl⟩ := h
          refine ⟨hInv t e p hI hp, ?_⟩
          cases hb : w j t
          · simp
          · simp [hw j hj t e p hI hp hb]) _ _ _ _ ⟨hInv0, rfl⟩ c hc).2
    have hT : ∀ c, IsOutcome (run (T j) bad Z.input) c → bad c.2.1 = true → c.2.2 = true :=
      fun c hc => loop_outcome_inv (T j) bad Z.input (fun t b => bad t = true → b = true)
        (fun t b e p _ _ hp => by simp [hp]) _ _ _ _ (fun h => h) c hc
    calc prTrue (SPComp.bind (run S bad Z.input) fun c =>
          SPComp.pure (bad c.2.1 && !w j c.2.1)) Z.heap
        = prTrue (SPComp.bind (run S (w j) Z.input) fun c =>
            SPComp.pure (bad c.2.1 && !w j c.2.1)) Z.heap :=
          prTrue_loop_flag S bad (w j) Z.input _ _ _ (fun x => SPComp.pure (bad x.2 && !w j x.2)) _
      _ ≤ prTrue (SPComp.bind (run S (w j) Z.input) fun c =>
            if c.2.2 then SPComp.fail else SPComp.pure (bad c.2.1)) Z.heap := by
          rw [bind_congr_isOutcome (g := fun c => SPComp.pure (bad c.2.1 && !c.2.2))
            fun c hc => by rw [hflag c hc]]
          refine prTrue_bind_le_of_le _ _ _ _ fun c h' => ?_
          cases c.2.2 <;> cases bad c.2.1 <;> simp [prTrue_pure, prTrue_fail]
      _ = prTrue (SPComp.bind (restrictGood (run S (w j) Z.input)) fun c =>
            SPComp.pure (bad c.2.1)) Z.heap := by
          unfold restrictGood
          rw [SPComp.bind_assoc]
          congr 2
          funext c
          split_ifs
          · rw [SPComp.fail_bind]
          · rw [SPComp.pure_bind]
      _ = prTrue (SPComp.bind (restrictGood (run (T j) (w j) Z.input)) fun c =>
            SPComp.pure (bad c.2.1)) Z.heap := by
          unfold run
          rw [hinit j hj, restrictGood_loop_eq S (T j) (w j) Z.input (hagree j hj) _ _
            fun _ => hw0 j hj]
      _ ≤ prTrue (SPComp.bind (run (T j) (w j) Z.input) fun c =>
            SPComp.pure (bad c.2.1)) Z.heap := by
          unfold restrictGood
          rw [SPComp.bind_assoc]
          refine prTrue_bind_le_of_le _ _ _ _ fun c h' => ?_
          split_ifs
          · simp [SPComp.fail_bind, prTrue_fail]
          · rw [SPComp.pure_bind]
      _ = prTrue (SPComp.bind (run (T j) bad Z.input) fun c =>
            SPComp.pure (bad c.2.1)) Z.heap :=
          prTrue_loop_flag (T j) (w j) bad Z.input _ _ _ (fun x => SPComp.pure (bad x.2)) _
      _ ≤ prBad (T j) bad Z := by
          unfold prBad
          calc _ = prTrue (SPComp.bind (run (T j) bad Z.input) fun c =>
                SPComp.pure (bad c.2.1 && c.2.2)) Z.heap := by
                congr 1
                refine bind_congr_isOutcome fun c hc => ?_
                cases hb : bad c.2.1
                · rfl
                · simp [hT c hc hb]
            _ ≤ _ := prTrue_bind_le_of_le _ _ _ _ fun c h' => by
                cases c.2.2 <;> cases bad c.2.1 <;> simp [prTrue_pure]

/-- **The loss factor of a guess.** When the bad event has probability at most `δ` in every
guessed system, it has probability at most the number of guesses times `δ` in `S`. -/
theorem prBad_le_card_mul_guess {J : Type} (S : Sys τ E O) (T : J → Sys τ E O) (s : Finset J)
    (bad : τ → Bool) (w : J → τ → Bool) (Inv : τ → Prop)
    (hinit : ∀ j ∈ s, (T j).init = S.init)
    (hagree : ∀ j ∈ s, ∀ t e, w j t = false →
      SPComp.bind (S.step t e) (goodK (w j)) = SPComp.bind ((T j).step t e) (goodK (w j)))
    (hInv0 : Inv S.init) (hInv : ∀ t e p, Inv t → IsOutcome (S.step t e) p → Inv p.1)
    (hbad : ∀ t e p, Inv t → IsOutcome (S.step t e) p → bad t = true → bad p.1 = true)
    (hw : ∀ j ∈ s, ∀ t e p, Inv t → IsOutcome (S.step t e) p → w j t = true → w j p.1 = true)
    (hw0 : ∀ j ∈ s, w j S.init = false)
    (hcover : ∀ t, Inv t → bad t = true → ∃ j ∈ s, w j t = false)
    (Z : Env (Strat ζ E O) ζ) (δ : ℝ≥0∞) (hδ : ∀ j ∈ s, prBad (T j) bad Z ≤ δ) :
    prBad S bad Z ≤ s.card * δ := by
  refine (prBad_le_sum_guess S T s bad w Inv hinit hagree hInv0 hInv hbad hw hw0 hcover
    Z).trans ?_
  calc ∑ j ∈ s, prBad (T j) bad Z ≤ ∑ _j ∈ s, δ := Finset.sum_le_sum hδ
    _ = s.card * δ := by rw [Finset.sum_const, nsmul_eq_mul]

end Guess

/-! ## Games -/

section Games

variable {I : CvIface} {ζ : Type}

/-- **Guessing a branch, for an event of a game.** For each guess `j` of `s`, the body `call j`
agrees with the body of `G` from the configurations where `w j` is false, once the transitions
into configurations where `w j` holds are discarded. When the log of events and each `w j` stay
true along the runs of `G` on the invariant `Inv`, and at every configuration of the invariant
whose log has the event `e` some `w j` is false, the event `e` has in `G` at most the sum over
the guesses of its probabilities in `G` with the body `call j`. -/
theorem CvGame.eventBound_guess {J : Type} (G : CvGame I) (s : Finset J)
    (call : J → G.State → (o : I.Orc) → I.Idx o → I.Arg o →
      SPComp (G.State × CvRet (I.Res o) × List I.Ev))
    (e : I.Ev) (w : J → CvConf G → Bool) (Inv : CvConf G → Prop)
    (hagree : ∀ j ∈ s, ∀ c a, w j c = false →
      SPComp.bind (G.sys.step c a) (goodK (w j)) =
        SPComp.bind ((G.sysOf (call j)).step c a) (goodK (w j)))
    (hInv0 : Inv G.sys.init)
    (hInv : ∀ c a p, Inv c → IsOutcome (G.sys.step c a) p → Inv p.1)
    (hw : ∀ j ∈ s, ∀ c a p, Inv c → IsOutcome (G.sys.step c a) p → w j c = true →
      w j p.1 = true)
    (hw0 : ∀ j ∈ s, w j G.sys.init = false)
    (hcover : ∀ c, Inv c → G.evBad e c = true → ∃ j ∈ s, w j c = false)
    (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ) :
    prBad G.sys (G.evBad e) Z ≤ ∑ j ∈ s, prBad (G.sysOf (call j)) (G.evBad e) Z :=
  prBad_le_sum_guess G.sys (fun j => G.sysOf (call j)) s (G.evBad e) w Inv (fun _ _ => rfl)
    hagree hInv0 hInv
    (fun c a p _ hp hb => by
      simp only [CvGame.sys, isOutcome_map_iff] at hp
      obtain ⟨r, -, rfl⟩ := hp
      simp only [CvGame.evBad, decide_eq_true_eq] at hb ⊢
      rw [G.log_next]
      exact List.mem_append_left _ hb)
    hw hw0 hcover Z

end Games

end CatCrypt.GameLang

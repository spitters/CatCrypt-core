/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Rule
public import CatCryptCore.Quantum.BehavioralLift

/-!
# The `crypto` rule against quantum environments with a classical interface

A quantum environment `Z : QEnv E O d` interacts classically with a reactive system: it acts on
its own register `Fin d`, started in the density matrix `Z.state`; at every activation it is
called on the classical transcript of the run, returns the next event with the instrument
`Z.act`, and after `Z.rounds` activations returns its output bit with `Z.guess`. Its quantum state
is never copied: the run `drive S` of the system `S` is an oracle tree whose calls go to the
environment, and `interpQ Z.oracle` runs it with every call acting on the same register. This is
the safe quantum API of Baelde, Dallon, Delaune, Jacomme and Koutsos (CCS 2026, Sec. 5.4): one
oracle advancing the attacker on the last classical output.

`QEnvRealizes R I b` bounds the quantum gap `qGap` between `R` and `I` at every quantum
environment `Z` by `b d Z`. Through the behavioral strategy `behavOracle` of `Z`, which carries
the posterior density matrix as classical state, a quantum environment has a classical
environment `QEnv.behavEnv` with the same acceptance probability against every system
(`outProb_drive_eq_prTrue_view`). This gives:

* `QEnvRealizes.ofIndist` — a classical realization with bound `ε` is a quantum realization
  with bound `ε` at the classical behaviour of the environment. The behaviour is an inefficient
  classical strategy, so the bound is information-theoretic only.
* `crypto_rule_quantum` — the `crypto` rule against quantum environments: the bound at `Z` is
  the quantum advantage `qGameAdv E D.oprot Z` between the two sides of the game equivalence of
  the reduction that runs the simulator `D` against the game and the environment `Z` on its
  register (`qAccept`). A security proof by `crypto_rule` over a game assumed hard for quantum
  adversaries gets a concrete quantum bound from it.

## Main definitions

* `QEnv`, `QEnv.oracle` — quantum environments with a classical interface.
* `drive S n tr t h` — the run of `S` as an oracle tree calling the environment.
* `QEnvRealizes R I b` — realization against quantum environments.
* `behavStrat`, `behavDist`, `QEnv.behavEnv` — the classical environment of a classical stateful
  oracle, and the behavioral environment of a quantum environment.
* `qAccept G P Z`, `qGameAdv E P Z` — the acceptance probability of the game `G` against the
  quantum reduction of `P` and `Z`, and its gap between the two sides of `E`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Quantum CatCrypt.Quantum.OracleAdv
open scoped ENNReal

/-! ## Quantum environments and the run of a system -/

/-- A quantum environment with a classical interface on the register `Fin d`: it runs `rounds`
activations from the density matrix `state`; at each it chooses the next event with `act` on the
transcript so far (latest activation first), and at the end outputs a bit with `guess`. -/
structure QEnv (E O : Type) (d : ℕ) where
  /-- Number of activations. -/
  rounds : ℕ
  /-- The instrument choosing the next event on a transcript. -/
  act : List (E × O) → CPComp d E
  /-- The instrument of the output bit on the final transcript. -/
  guess : List (E × O) → CPComp d Bool
  /-- Initial state of the register. -/
  state : DensityMatrix d

/-- Calls of an environment: for an event (`inl`) or for the output bit (`inr`), on a
transcript. -/
abbrev EnvQ (E O : Type) : Type := List (E × O) ⊕ List (E × O)

/-- Answers of an environment: an event (`inl`) or an output bit (`inr`). -/
abbrev EnvA (E : Type) : Type := E ⊕ Bool

variable {E O : Type} {d : ℕ}

/-- The environment as one family of instruments on its register. -/
def QEnv.oracle (Z : QEnv E O d) : EnvQ E O → CPComp d (EnvA E)
  | .inl tr => (Z.act tr).qbind fun e => CPComp.qpure (.inl e)
  | .inr tr => (Z.guess tr).qbind fun b => CPComp.qpure (.inr b)

variable {τ υ : Type}

/-- The run of the system `S` for `n` activations from the transcript `tr`, the state `t` and the
heap `h`, as an oracle tree calling the environment: each activation asks the environment for an
event and steps `S`; the output bit is the environment's. A failed step, or an answer of the wrong
kind, ends with `false`. -/
def drive (S : Sys τ E O) : ℕ → List (E × O) → τ → Heap → OracleAdv (EnvQ E O) (EnvA E) Bool
  | 0, tr, _, _ => .query (.inr tr) fun y => y.elim (fun _ => .ret false) .ret
  | n + 1, tr, t, h => .query (.inl tr) fun y => y.elim
      (fun e => .rand (S.step t e h) fun o => match o with
        | none => .ret false
        | some ((t', o), h') => drive S n ((e, o) :: tr) t' h')
      (fun _ => .ret false)

/-- The run of `S` for `n` activations from the initial state, the empty transcript and the
empty heap. -/
def driveRun (S : Sys τ E O) (n : ℕ) : OracleAdv (EnvQ E O) (EnvA E) Bool :=
  drive S n [] S.init Heap.empty

/-- **Realization against quantum environments.** At every quantum environment `Z` on every
register, the gap between the probabilities that `Z` accepts against `R` and against `I` is at
most `b d Z`. -/
def QEnvRealizes (R : Sys τ E O) (I : Sys υ E O) (b : (d : ℕ) → QEnv E O d → ℝ≥0∞) : Prop :=
  ∀ (d : ℕ) (Z : QEnv E O d), qGap Z.oracle Z.state (driveRun R Z.rounds) (driveRun I Z.rounds) ≤
    b d Z

/-! ## The classical environment of a stateful oracle -/

section Behav

variable {σ : Type} (Orc : σ → EnvQ E O → SDistr (EnvA E × σ)) (e₀ : E)

/-- States of the classical environment of a stateful oracle: the oracle state and the
transcript, or `none` after a failure or an answer of the wrong kind, and the last event. -/
abbrev BehavState (σ E O : Type) : Type := Option (σ × List (E × O)) × E

/-- The state after an answer of the oracle to an event call. -/
def behavNext (tr : List (E × O)) : Option (EnvA E × σ) → BehavState σ E O × E
  | some (.inl e, s') => ((some (s', tr), e), e)
  | _ => ((none, e₀), e₀)

/-- The output bit from an answer of the oracle to a call for the output bit. -/
def behavVerdict : Option (EnvA E × σ) → Bool
  | some (.inr b, _) => b
  | _ => false

/-- The classical environment of the stateful oracle `Orc` from the state `s₀`, for `n`
activations: each activation calls `Orc` on the transcript; after a failure or an answer of the
wrong kind it continues with the event `e₀` and rejects. -/
def behavStrat (s₀ : σ) (n : ℕ) : Strat (BehavState σ E O) E O where
  rounds := n
  init := (some (s₀, []), e₀)
  next z := match z.1 with
    | none => SPComp.pure ((none, e₀), e₀)
    | some (s, tr) => SPComp.bind (liftPMF (Orc s (.inl tr))) fun r =>
        SPComp.pure (behavNext e₀ tr r)
  obs z o := SPComp.pure (match z.1 with
    | none => (none, z.2)
    | some (s, tr) => (some (s, (z.2, o) :: tr), z.2))
  next_noFail z := by
    rcases z with ⟨_ | ⟨s, tr⟩, e⟩
    · exact SPComp.pure_noFail _
    · exact CatCrypt.Crypto.Assumptions.SPComp.bind_noFail (liftPMF_noFail _)
        fun _ => SPComp.pure_noFail _
  obs_noFail _ _ := SPComp.pure_noFail _

/-- The output bit of the classical environment of `Orc`: the oracle's answer to a call for
the output bit. -/
def behavDist : BehavState σ E O → SPComp Bool
  | (none, _) => SPComp.pure false
  | (some (s, tr), _) => SPComp.bind (liftPMF (Orc s (.inr tr))) fun r =>
      SPComp.pure (behavVerdict r)

variable {Orc e₀}

/-- After a failure, the classical environment accepts with probability `0`. -/
theorem prTrue_loop_dead (S : Sys τ E O) (s₀ : σ) (n₀ : ℕ) :
    ∀ (n : ℕ) (e : E) (t : τ) (b : Bool) (h : Heap),
      prTrue (SPComp.bind (SPComp.map Prod.fst
        (loop S (fun _ => false) (behavStrat Orc e₀ s₀ n₀) n ((none, e), t, b)))
          (behavDist Orc)) h = 0 := by
  intro n
  induction n with
  | zero =>
    intro e t b h
    simp only [loop, SPComp.map, SPComp.pure_bind, behavDist]
    exact prTrue_pure false h
  | succ n ih =>
    intro e t b h
    simp only [loop, behavStrat, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    refine le_antisymm (prTrue_bind_le_const _ _ h 0 fun p h' => ?_) zero_le
    have hd := ih e₀ p.1 (b || false) h'
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind] at hd
    exact hd.le

/-- **The classical environment of a stateful oracle.** The run of the classical environment of
`Orc` against `S` accepts with the probability that `drive S` outputs `true` against `Orc`. -/
theorem prTrue_loop_behav (S : Sys τ E O) (s₀ : σ) (n₀ : ℕ) :
    ∀ (n : ℕ) (s : σ) (tr : List (E × O)) (e : E) (t : τ) (b : Bool) (h : Heap),
      prTrue (SPComp.bind (SPComp.map Prod.fst
        (loop S (fun _ => false) (behavStrat Orc e₀ s₀ n₀) n ((some (s, tr), e), t, b)))
          (behavDist Orc)) h = outRunD Orc (drive S n tr t h) s (some true) := by
  intro n
  induction n with
  | zero =>
    intro s tr e t b h
    simp only [loop, SPComp.map, SPComp.pure_bind, behavDist, drive, outRunD_query]
    rw [prTrue_bind_liftPMF, sdistr_bind_apply_some, SDistr.tsum_option_eq_add]
    simp only [behavVerdict, prTrue_pure false h, Bool.false_eq_true, ↓reduceIte, mul_zero,
      zero_add]
    refine tsum_congr fun r => ?_
    rcases r with ⟨_ | c, s'⟩
    · simp [outRunD_ret, prTrue_pure, SDistr.pure_apply_some]
    · cases c <;> simp [outRunD_ret, prTrue_pure, SDistr.pure_apply_some]
  | succ n ih =>
    intro s tr e t b h
    have hn : (behavStrat Orc e₀ s₀ n₀).next ((some (s, tr)), e) =
        SPComp.bind (liftPMF (Orc s (.inl tr))) fun r => SPComp.pure (behavNext e₀ tr r) := rfl
    simp only [loop, hn, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, drive, outRunD_query]
    rw [prTrue_bind_liftPMF, sdistr_bind_apply_some, SDistr.tsum_option_eq_add]
    have hdead : ∀ e' : E, prTrue (SPComp.bind (S.step t e') fun a =>
        SPComp.bind ((behavStrat Orc e₀ s₀ n₀).obs ((none, e₀)) a.2) fun z =>
          SPComp.bind (loop S (fun _ => false) (behavStrat Orc e₀ s₀ n₀) n (z, a.1, b || false))
            fun a => behavDist Orc a.1) h = 0 := by
      intro e'
      refine le_antisymm (prTrue_bind_le_const _ _ h 0 fun p h' => ?_) zero_le
      have hd := prTrue_loop_dead (Orc := Orc) (e₀ := e₀) S s₀ n₀ n e₀ p.1 (b || false) h'
      simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind] at hd
      have ho : (behavStrat Orc e₀ s₀ n₀).obs (none, e₀) p.2 = SPComp.pure (none, e₀) := rfl
      rw [ho, SPComp.pure_bind]
      exact hd.le
    simp only [behavNext] at hdead ⊢
    rw [hdead, mul_zero, zero_add]
    refine tsum_congr fun r => ?_
    rcases r with ⟨e' | c, s'⟩
    · dsimp only [Sum.elim_inl]
      rw [outRunD_rand, sdistr_bind_apply_some, prTrue_bind_eq_weighted]
      congr 1
      refine tsum_congr fun p => ?_
      rw [pmf_map_some_apply]
      congr 1
      rcases p with _ | ⟨⟨t', o⟩, h'⟩
      · simp [outRunD_ret, SDistr.pure_apply_some]
      · have hi := ih s' ((e', o) :: tr) e' t' (b || false) h'
        simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind] at hi
        have ho : (behavStrat Orc e₀ s₀ n₀).obs (some (s', tr), e') o =
            SPComp.pure (some (s', (e', o) :: tr), e') := rfl
        dsimp only
        rw [ho, SPComp.pure_bind]
        exact hi
    · dsimp only [Sum.elim_inr]
      rw [hdead]
      simp [outRunD_ret, SDistr.pure_apply_some]

/-- The view of the classical environment of `Orc` against `S` accepts with the probability
that `driveRun S n` outputs `true` against `Orc` from `s₀`. -/
theorem prTrue_view_behav (S : Sys τ E O) (s₀ : σ) (n : ℕ) :
    prTrue (SPComp.bind (view S (behavStrat Orc e₀ s₀ n)) (behavDist Orc)) Heap.empty =
      outRunD Orc (driveRun S n) s₀ (some true) :=
  prTrue_loop_behav S s₀ n n s₀ [] e₀ S.init false Heap.empty

end Behav

/-! ## The behavioral environment of a quantum environment -/

/-- The classical environment of the behavioral strategy of `Z`, whose state carries the
posterior density matrix. -/
def QEnv.behavEnv (Z : QEnv E O d) (e₀ : E) :
    Env (Strat (BehavState (DensityMatrix d) E O) E O) (BehavState (DensityMatrix d) E O) where
  input := behavStrat (behavOracle Z.oracle) e₀ Z.state Z.rounds
  heap := Heap.empty
  dist := behavDist (behavOracle Z.oracle)

/-- **Behavioral environment.** The probability that the quantum environment `Z` accepts against
`S` is the probability that its behavioral environment accepts against `S`. -/
theorem outProb_drive_eq_prTrue_view (S : Sys τ E O) (Z : QEnv E O d) (e₀ : E) :
    (interpQ Z.oracle (driveRun S Z.rounds)).outProb Z.state true =
      prTrue (SPComp.bind (view S (Z.behavEnv e₀).input) (Z.behavEnv e₀).dist)
        (Z.behavEnv e₀).heap := by
  rw [← CPComp.outD_some, outD_interpQ]
  exact (prTrue_view_behav S Z.state Z.rounds).symm

/-- The quantum gap at `Z` is the classical gap of its behavioral environment. -/
theorem qGap_driveRun_eq (R : Sys τ E O) (I : Sys υ E O) (Z : QEnv E O d) (e₀ : E) :
    qGap Z.oracle Z.state (driveRun R Z.rounds) (driveRun I Z.rounds) =
      Env.gap (view R) (view I) (Z.behavEnv e₀) := by
  simp only [qGap, Env.gap, outProb_drive_eq_prTrue_view _ Z e₀, Quantum.absDiff, absDiff]

/-- **Transfer of a realization.** A classical realization with bound `ε` is a realization
against quantum environments with bound `ε` at the behavioral environment of each quantum
environment. -/
theorem QEnvRealizes.ofIndist [Nonempty E] {R : Sys τ E O} {I : Sys υ E O}
    {ε : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞} (h : Indist R I ε) :
    QEnvRealizes R I fun _ Z => ε _ (Z.behavEnv (Classical.arbitrary E)) := by
  intro d Z
  rw [qGap_driveRun_eq R I Z (Classical.arbitrary E)]
  exact h _ _

/-! ## The quantum reduction against an oracle game -/

/-- The probability that the game `G` accepts against the quantum reduction of the oracle
protocol `P` and the quantum environment `Z`: the key is sampled, and `Z` runs on its register
against `P`, whose oracle programs are answered by the game with that key. -/
def qAccept {Q A : Type} (G : KeyedGame Q A) {τ : Type} (P : OProt τ E O Q A)
    (Z : QEnv E O d) : ℝ≥0∞ :=
  ((CPComp.sampleD (G.keyDist.map some)).qbind fun k =>
    interpQ Z.oracle (driveRun (P.plug (G.oracle k) G.init) Z.rounds)).outProb Z.state true

/-- The game acceptance of the quantum reduction is the game acceptance of the classical
reduction of the behavioral environment. -/
theorem qAccept_eq_accept {Q A : Type} (G : KeyedGame Q A) {τ : Type} (P : OProt τ E O Q A)
    (Z : QEnv E O d) (e₀ : E) : qAccept G P Z = G.accept (P.reduction (Z.behavEnv e₀)) := by
  unfold qAccept KeyedGame.accept
  rw [CPComp.outProb_sampleD_qbind, PMF.bind_apply]
  refine tsum_congr fun k => ?_
  rw [pmf_map_some_apply, outProb_drive_eq_prTrue_view _ Z e₀]
  congr 1
  exact OProt.prTrue_view_plug P (G.oracle k) G.init (Z.behavEnv e₀)

/-- The quantum advantage between the two sides of the game equivalence `E` of the quantum
reduction of the oracle protocol `P` and the quantum environment `Z`. -/
def qGameAdv {N : NameSig} {F : FunSig N} (E' : GameEquiv N F) {τ : Type}
    (P : OProt τ E O E'.I.Q E'.I.A) (Z : QEnv E O d) : ℝ≥0∞ :=
  CatCrypt.Crypto.absDiff (qAccept E'.L.game P Z) (qAccept E'.R.game P Z)

/-! ## The `crypto` rule against quantum environments -/

open SimProto in
/-- **The `crypto` rule against quantum environments.** If the simulator `D` deduces `P` against
the left side of `E` and `Q` against its right side, then every quantum environment `Z` with a
classical interface distinguishes `P` from `Q` with gap at most the quantum advantage between
the two sides of the reduction that runs `D` against the game and `Z` on its register. -/
theorem crypto_rule_quantum {N : NameSig} {F : FunSig N} {A : ActSig} [Nonempty (SqEv F A)]
    (E : GameEquiv N F) (P Q : SqProto N F A) (D : SimProto E.I A)
    {InvL InvR : NameVal N → SqHist F A → Prop}
    (hL : D.Deduces E.L P InvL) (hR : D.Deduces E.R Q InvR) :
    QEnvRealizes P.sys Q.sys fun _ Z => qGameAdv E D.oprot Z := by
  intro d Z
  refine (QEnvRealizes.ofIndist (crypto_rule E P Q D hL hR) d Z).trans (le_of_eq ?_)
  simp only [GameEquiv.adv, KeyedGame.advantage, qGameAdv,
    qAccept_eq_accept _ _ Z (Classical.arbitrary _)]

end CatCrypt.Crypto.SquirrelLogic

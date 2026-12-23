/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.QuantumHybrid
public import CatCryptCore.Crypto.TraceEquiv

/-!
# Realizations at distance `0` against quantum adversaries

A protocol whose activations are probability mass functions, `K : τ → E → PMF (τ × O)`, has an
output kernel `outKernel K t hs`: the probability that, from the state `t`, it answers the inputs
of the list `hs : List (E × O)` with its outputs. Embedded as a quantum implementation of the
interface `(E, O)` by the classical lift of its activations (`pmfImpl`), it gives every quantum
program the same distribution of results as every other protocol with the same output kernel
(`fst_run_pmfImpl_eq_of_outKernel`). The proof runs the program from a distribution of states
(`fst_run_pmfImpl_mix_eq`): an instrument commutes with the classical draw of the state
(`sampleD_comm`), and a call splits the joint distribution of the new state and the output into
the distribution of the output and the distribution of the new state conditioned on the output
(`condOut`, `bind_condOut`), which have equal kernels for the two protocols
(`mixKernel_condOut`).

The system of a GameLang game is the classical lift of the activations of the protocol of its
context (`Pkg.game_sys_step`), so its history probabilities `Sys.histProb` of core
`TraceEquiv` on histories with the empty heap are the output kernel of that protocol
(`Pkg.histProb_game`). A realization at distance `0` is trace equivalence
(`Sys.traceEq_iff_realizes_zero`), so it gives equal output kernels (`Pkg.outKernel_eq_of_indist`)
and hence the same game against every quantum adversary package
(`Pkg.toQGame_play_eq_of_indist`, `qGameAdvBound_zero_of_indist`). The ends of the hybrid
pass (`hybrid_ends_quantum_of_realizes`) and the passes proved by `Pkg.indist_mapBody`
(`Pkg.toQGame_play_mapBody`) follow.

## Main definitions

* `outKernel`, `mixKernel` — the output kernel of a protocol with probability mass functions as
  activations, from a state and from a distribution of states.
* `pmfImpl` — such a protocol as a quantum implementation of its interface.
* `condOut` — the distribution of the state conditioned on the output.
* `Pkg.stepPMF`, `Pkg.gameConf` — the activations of the protocol of a game, and its
  configurations as configurations of the game.

## Main results

* `bind_condOut`, `mixKernel_condOut` — the decomposition of a joint distribution by the output.
* `fst_run_pmfImpl_mix_eq`, `fst_run_pmfImpl_eq_of_outKernel` — the run of a quantum program
  against a protocol depends only on its output kernel.
* `Pkg.game_sys_step`, `Pkg.histProb_game`, `Pkg.outKernel_eq_of_indist` — a realization at
  distance `0` of games gives equal output kernels.
* `Pkg.toQGame_play_eq_of_indist`, `qGameAdvBound_zero_of_indist`,
  `hybrid_ends_quantum_of_realizes`, `Pkg.toQGame_play_mapBody` — transfer of realizations at
  distance `0` to quantum adversary packages.

## References

* [Lochbihler, Sefidgar, Basin, Maurer, Formalizing Constructive Cryptography using CryptHOL,
  CSF 2019]
* [Song, A Note on Quantum Security for Post-Quantum Cryptography, PQCrypto 2014]

Search words: GameLang, realization, trace equivalence, output kernel, history probability,
quantum adversary, quantum package, classical lift, conditional distribution, hybrid argument.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Quantum
open CatCrypt.Quantum.QuantumPackage CatCrypt.Quantum.QuantumPackage.QProg
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCMonad.CPCompUC
open scoped ENNReal ComplexOrder

variable {D : ℕ}

/-! ## Output kernels -/

section Kernel

variable {τ E O : Type}

/-- **The output kernel** of a protocol with activations `K`: the probability that, from the
state `t`, it answers the inputs of `hs` with its outputs. -/
def outKernel (K : τ → E → PMF (τ × O)) : τ → List (E × O) → ℝ≥0∞
  | _, [] => 1
  | t, (e, o) :: hs => ∑' t', K t e (t', o) * outKernel K t' hs

/-- The output kernel from a distribution of states. -/
def mixKernel (K : τ → E → PMF (τ × O)) (μ : PMF τ) (hs : List (E × O)) : ℝ≥0∞ :=
  ∑' t, μ t * outKernel K t hs

/-- The output kernel from a point mass is the output kernel from its state. -/
theorem mixKernel_pure (K : τ → E → PMF (τ × O)) (t : τ) (hs : List (E × O)) :
    mixKernel K (PMF.pure t) hs = outKernel K t hs := by
  simp [mixKernel, PMF.pure_apply]

/-- The second marginal of a joint distribution. -/
theorem map_snd_apply (ν : PMF (τ × O)) (o : O) : ν.map Prod.snd o = ∑' t, ν (t, o) := by
  rw [PMF.map_apply, tsum_prod']
  exact tsum_congr fun t => by simp

/-- The first marginal of a joint distribution. -/
theorem map_fst_apply (ν : PMF (τ × O)) (t : τ) : ν.map Prod.fst t = ∑' o, ν (t, o) := by
  rw [PMF.map_apply, tsum_prod', tsum_eq_single t] <;>
    simp (config := { contextual := true }) [eq_comm]

open Classical in
/-- **The state conditioned on the output** `o` under the joint distribution `ν`; the first
marginal when `o` has probability `0`. -/
def condOut (ν : PMF (τ × O)) (o : O) : PMF τ :=
  if h : ν.map Prod.snd o = 0 then ν.map Prod.fst
  else PMF.normalize (fun t => ν (t, o)) (by rwa [← map_snd_apply])
    (by rw [← map_snd_apply]; exact PMF.apply_ne_top _ _)

/-- **A joint distribution is its second marginal followed by the conditional distribution.** -/
theorem bind_condOut (ν : PMF (τ × O)) :
    (ν.map Prod.snd).bind (fun o => (condOut ν o).map fun t => (t, o)) = ν := by
  classical
  ext ⟨t, o⟩
  rw [PMF.bind_apply, tsum_eq_single o]
  · rw [PMF.map_apply (fun t : τ => (t, o)), tsum_eq_single t]
    · simp only [ite_true]
      unfold condOut
      split_ifs with h
      · have hle : ν (t, o) ≤ ν.map Prod.snd o := by
          rw [map_snd_apply]
          exact le_tsum (fun t => ν (t, o)) t
        rw [h] at hle ⊢
        rw [zero_mul]
        exact (nonpos_iff_eq_zero.1 hle).symm
      · rw [PMF.normalize_apply, ← map_snd_apply, mul_comm, mul_assoc,
          ENNReal.inv_mul_cancel h (PMF.apply_ne_top _ _), mul_one]
    · intro t' ht'
      simp [Ne.symm ht']
  · intro o' ho'
    rw [PMF.map_apply (fun t : τ => (t, o'))]
    simp [Ne.symm ho']

/-- The output kernel after one activation, as a sum over the joint distribution of the new
state and the output. -/
theorem tsum_bind_mul_outKernel (K : τ → E → PMF (τ × O)) (μ : PMF τ) (e : E) (o : O)
    (hs : List (E × O)) :
    ∑' t', (μ.bind fun t => K t e) (t', o) * outKernel K t' hs = mixKernel K μ ((e, o) :: hs) := by
  simp only [mixKernel, outKernel, PMF.bind_apply, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun t => tsum_congr fun t' => mul_assoc _ _ _

/-- The probability of the output `o` of one activation is the output kernel of `[(e, o)]`. -/
theorem map_snd_bind_apply (K : τ → E → PMF (τ × O)) (μ : PMF τ) (e : E) (o : O) :
    (μ.bind fun t => K t e).map Prod.snd o = mixKernel K μ [(e, o)] := by
  rw [map_snd_apply, ← tsum_bind_mul_outKernel]
  simp [outKernel]

/-- **The output kernel from the conditional distribution** of the state given the output. -/
theorem mixKernel_condOut (K : τ → E → PMF (τ × O)) (μ : PMF τ) (e : E) (o : O)
    (hs : List (E × O)) :
    mixKernel K (condOut (μ.bind fun t => K t e) o) hs =
      if mixKernel K μ [(e, o)] = 0 then ∑' o', mixKernel K μ ((e, o') :: hs)
      else mixKernel K μ ((e, o) :: hs) * (mixKernel K μ [(e, o)])⁻¹ := by
  have hp := map_snd_bind_apply K μ e o
  by_cases h : mixKernel K μ [(e, o)] = 0
  · have h' : (μ.bind fun t => K t e).map Prod.snd o = 0 := hp.trans h
    rw [condOut, dite_eq_left_of_eq_true (eq_true h'),
      ite_eq_left_of_eq_true _ _ (eq_true h), mixKernel]
    simp_rw [map_fst_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm]
    exact tsum_congr fun o' => tsum_bind_mul_outKernel K μ e o' hs
  · have h' : ¬(μ.bind fun t => K t e).map Prod.snd o = 0 := fun h'' => h (hp.symm.trans h'')
    rw [condOut, dite_eq_right_of_eq_false (eq_false h'),
      ite_eq_right_of_eq_false _ _ (eq_false h), mixKernel]
    simp_rw [PMF.normalize_apply]
    rw [← map_snd_apply, hp, ← tsum_bind_mul_outKernel K μ e o hs, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun t => by ring

end Kernel

/-! ## Protocols with probability mass functions as quantum implementations -/

section Impl

variable {τ τ₁ τ₂ E O : Type}

/-- **A protocol with probability mass functions as activations, as a quantum implementation**
of its interface: each activation is the classical lift of its distribution. -/
def pmfImpl (K : τ → E → PMF (τ × O)) : QImpl D τ (QIface.oneShot E O) :=
  fun e t => (fun x => (x.2, x.1)) <$> pmfLift (K t e)

/-- A classical draw followed by a computation that ignores its outcome is the computation. -/
theorem pmfLift_bind_const {α β : Type} (μ : PMF α) (c : CPComp D β) :
    (pmfLift μ >>= fun _ => c) = c := by
  have h : Function.const α () <$> (pmfLift μ : CPComp D α) = pure () := by
    rw [← pmfLift_map, PMF.map_const, pmfLift_pure]
  calc (pmfLift μ >>= fun _ => c) = (Function.const α () <$> pmfLift μ) >>= fun _ => c := by
        rw [bind_map_left]
    _ = c := by rw [h, pure_bind]

/-- Unfolding lemma of `pmfImpl`. -/
theorem pmfImpl_run (K : τ → E → PMF (τ × O)) (e : E) (t : τ) :
    ((pmfImpl (D := D) K e).run t) = (fun x => (x.2, x.1)) <$> pmfLift (K t e) :=
  rfl

/-- A classical draw followed by classical draws of its continuations. -/
theorem pmfLift_bind_bind {α β γ : Type} (μ : PMF α) (f : α → PMF β) (g : β → CPComp D γ) :
    (pmfLift μ >>= fun a => pmfLift (f a) >>= g) = pmfLift (μ.bind f) >>= g := by
  rw [pmfLift_bind, bind_assoc]

/-- A classical draw commutes with every instrument. -/
theorem pmfLift_bind_comm {α β γ : Type} (μ : PMF α) (L : CPComp D β)
    (F : α → β → CPComp D γ) :
    (pmfLift μ >>= fun a => L >>= fun b => F a b) =
      L >>= fun b => pmfLift μ >>= fun a => F a b := by
  have h := congrArg (fun X => X >>= fun p : α × β => F p.1 p.2)
    (sampleD_comm (D := D) (μ.map some) L)
  simp only [bind_assoc, pure_bind] at h
  exact h

/-- A classical draw of a joint distribution is the draw of the output followed by the draw of
the state conditioned on it. -/
theorem pmfLift_bind_split {β : Type} (ν : PMF (τ × O)) (g : τ × O → CPComp D β) :
    (pmfLift ν >>= g) =
      pmfLift (ν.map Prod.snd) >>= fun o => pmfLift (condOut ν o) >>= fun t => g (t, o) := by
  conv_lhs => rw [← bind_condOut ν]
  rw [pmfLift_bind, bind_assoc]
  refine congrArg (pmfLift (ν.map Prod.snd) >>= ·) (funext fun o => ?_)
  rw [pmfLift_map, bind_map_left]

/-- **The run of a quantum program from a distribution of states depends only on the output
kernel.** Two protocols with the same output kernel from the distributions `μ₁` and `μ₂` give
the same distribution of results. -/
theorem fst_run_pmfImpl_mix_eq (K₁ : τ₁ → E → PMF (τ₁ × O)) (K₂ : τ₂ → E → PMF (τ₂ × O))
    {R : Set (QReg D)} {α : Type} (X : QProg D R (QIface.oneShot E O) α) :
    ∀ (μ₁ : PMF τ₁) (μ₂ : PMF τ₂), (∀ hs, mixKernel K₁ μ₁ hs = mixKernel K₂ μ₂ hs) →
      (pmfLift μ₁ >>= fun t => Prod.fst <$> (run X (pmfImpl K₁)).run t) =
        (pmfLift μ₂ >>= fun t => Prod.fst <$> (run X (pmfImpl K₂)).run t) := by
  induction X with
  | ret a =>
    intro μ₁ μ₂ _
    simp only [run_ret, StateT.run_pure, map_pure]
    rw [pmfLift_bind_const, pmfLift_bind_const]
  | op r C k ih =>
    intro μ₁ μ₂ hμ
    simp only [run_op, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
    rw [pmfLift_bind_comm, pmfLift_bind_comm]
    exact congrArg (_ >>= ·) (funext fun b => ih b μ₁ μ₂ hμ)
  | call e k ih =>
    intro μ₁ μ₂ hμ
    simp only [run_call, StateT.run_bind, map_bind]
    unfold pmfImpl
    simp only [StateT.run, bind_map_left]
    rw [pmfLift_bind_bind, pmfLift_bind_bind, pmfLift_bind_split, pmfLift_bind_split]
    have hp : (μ₁.bind fun t => K₁ t e).map Prod.snd = (μ₂.bind fun t => K₂ t e).map Prod.snd :=
      PMF.ext fun o => by rw [map_snd_bind_apply, map_snd_bind_apply, hμ]
    rw [hp]
    refine congrArg (_ >>= ·) (funext fun o => ih o _ _ fun hs => ?_)
    rw [mixKernel_condOut, mixKernel_condOut]
    simp only [hμ]

/-- **The run of a quantum program depends only on the output kernel.** -/
theorem fst_run_pmfImpl_eq_of_outKernel (K₁ : τ₁ → E → PMF (τ₁ × O))
    (K₂ : τ₂ → E → PMF (τ₂ × O)) (t₁ : τ₁) (t₂ : τ₂)
    (h : ∀ hs, outKernel K₁ t₁ hs = outKernel K₂ t₂ hs)
    {R : Set (QReg D)} {α : Type} (X : QProg D R (QIface.oneShot E O) α) :
    Prod.fst <$> (run X (pmfImpl K₁)).run t₁ = Prod.fst <$> (run X (pmfImpl K₂)).run t₂ := by
  have e := fst_run_pmfImpl_mix_eq K₁ K₂ X (PMF.pure t₁) (PMF.pure t₂) fun hs => by
    rw [mixKernel_pure, mixKernel_pure, h]
  rwa [pmfLift_pure, pmfLift_pure, pure_bind, pure_bind] at e

end Impl

/-! ## Games -/

section Game

variable {S : CvSig} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)

/-- The activations of the protocol of the context of a game, as probability mass functions. -/
def Pkg.stepPMF (G : Game S I) (c : CvConf (G.den ρ enc).skel) (a : CvCall I) :
    PMF (CvConf (G.den ρ enc).skel × CvOut I) :=
  (OracleAdv.run (noOracle Unit) ((G.den ρ enc).prot.step c a) ()).map Prod.fst

/-- A configuration of the protocol of the context of a game as a configuration of the game. -/
def Pkg.gameConf (G : Game S I) (c : CvConf (G.den ρ enc).skel) : CvConf (G.game ρ enc) :=
  ⟨(c.st, ()), c.used, c.log, c.stopped⟩

/-- **The system of a game is the classical lift of the activations of its protocol.** -/
theorem Pkg.game_sys_step (G : Game S I) (c : CvConf (G.den ρ enc).skel) (a : CvCall I) :
    (G.game ρ enc).sys.step (G.gameConf ρ enc c) a =
      liftPMF ((G.stepPMF ρ enc c a).map (Prod.map (G.gameConf ρ enc) id)) := by
  by_cases hb : (G.den ρ enc).skel.blocked c a = true
  · have hb' : (G.game ρ enc).blocked (G.gameConf ρ enc c) a = true := hb
    rw [sys_step_blocked _ _ a hb']
    simp only [Pkg.stepPMF, CvCtx.prot, hb, ↓reduceIte]
    erw [OracleAdv.run_ret]
    simp only [PMF.pure_map, liftPMF_pure]
    rfl
  · have hb' : (G.game ρ enc).blocked (G.gameConf ρ enc c) a = false :=
      Bool.eq_false_of_ne_true hb
    rw [pGame_step_unblocked _ a hb']
    simp only [Pkg.stepPMF, CvCtx.prot, hb, Bool.false_eq_true, ↓reduceIte]
    erw [run_bind_ret]
    simp only [PMF.map_comp]
    rfl

/-- The quantum semantics of a game is simulated by the implementation of its activations. -/
theorem Pkg.toQGame_sem_simulates (G : Game S I) :
    QImpl.Simulates Prod.fst ((G.toQGame (D := D) ρ enc).sem emptyImpl)
      (pmfImpl (G.stepPMF ρ enc)) := by
  rintro a ⟨c, ⟨⟩⟩
  erw [Pkg.toQGame_sem_run, Functor.map_map]
  rfl

/-- An activation of a system that is the classical lift of `K` along `m`, at the history of
`K` with a fixed heap, answers with the output kernel of `K`. -/
theorem accept_eq_outKernel {τ υ E O : Type} (Sy : Sys υ E O) (K : τ → E → PMF (τ × O))
    (m : τ → υ) (hstep : ∀ t e, Sy.step (m t) e = liftPMF ((K t e).map (Prod.map m id)))
    (h : Heap) (hs : List (E × O)) (t : τ) :
    Sy.accept (m t) (hs.map fun p => ((p.1, h), (p.2, h))) = outKernel K t hs := by
  induction hs generalizing t with
  | nil => rfl
  | cons p hs ih =>
    obtain ⟨e, o⟩ := p
    rw [List.map_cons, Sys.accept_cons, outKernel]
    simp only [hstep, liftPMF, PMF.map_comp, PMF.map_apply, ← ENNReal.tsum_mul_right]
    rw [tsum_comm, tsum_prod']
    refine tsum_congr fun t' => ?_
    rw [tsum_eq_single o, tsum_eq_single (m t')]
    · simp [ih]
    · intro u hu
      simp [hu]
    · intro o' ho'
      simp [Ne.symm ho']

/-- **The history probabilities of a game** on histories with the empty heap are the output
kernel of its protocol. -/
theorem Pkg.histProb_game (G : Game S I) (hs : List (CvCall I × CvOut I)) :
    (G.game ρ enc).sys.histProb (hs.map fun p => ((p.1, Heap.empty), (p.2, Heap.empty))) =
      outKernel (G.stepPMF ρ enc) (G.den ρ enc).prot.init hs :=
  accept_eq_outKernel _ _ (G.gameConf ρ enc) (G.game_sys_step ρ enc) Heap.empty hs
    (G.den ρ enc).prot.init

/-- **A realization at distance `0` of games gives equal output kernels** of their protocols. -/
theorem Pkg.outKernel_eq_of_indist {G G' : Game S I}
    (h : Indist (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0)
    (hs : List (CvCall I × CvOut I)) :
    outKernel (G.stepPMF ρ enc) (G.den ρ enc).prot.init hs =
      outKernel (G'.stepPMF ρ enc) (G'.den ρ enc).prot.init hs := by
  rw [← Pkg.histProb_game, ← Pkg.histProb_game]
  exact Sys.traceEq_iff_realizes_zero.2 h _

/-- **Transfer of a realization at distance `0`.** Games whose systems realize each other at
distance `0` have the same game against every quantum adversary package. -/
theorem Pkg.toQGame_play_eq_of_indist {G G' : Game S I}
    (h : Indist (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0) {hon : Type}
    (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) (x : hon) :
    (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x =
      (Ad.link (G'.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x := by
  have hX : ∀ G₀ : Game S I,
      Prod.fst <$> (Ad.sem ((G₀.toQGame (D := D) ρ enc).sem emptyImpl) x).run
          (Ad.init, ((G₀.toQGame (D := D) ρ enc).init, ())) =
        Prod.fst <$> (Prod.fst <$> (run ((Ad.oracle x).run Ad.init)
          (pmfImpl (D := D) (G₀.stepPMF ρ enc))).run (G₀.den ρ enc).prot.init) := by
    intro G₀
    have e₁ : (run ((Ad.oracle x).run Ad.init) (pmfImpl (D := D) (G₀.stepPMF ρ enc))).run
          (G₀.den ρ enc).prot.init =
        Prod.map id Prod.fst <$> (run ((Ad.oracle x).run Ad.init)
          ((G₀.toQGame (D := D) ρ enc).sem emptyImpl)).run ((G₀.toQGame (D := D) ρ enc).init, ()) :=
      run_simulates (Pkg.toQGame_sem_simulates (D := D) ρ enc G₀) ((Ad.oracle x).run Ad.init)
        ((G₀.toQGame (D := D) ρ enc).init, ())
    rw [QPkg.sem_run, e₁]
    simp only [Functor.map_map]
    erw [Functor.map_map, Functor.map_map]
    rfl
  rw [play_link_eq, play_link_eq, hX G, hX G',
    fst_run_pmfImpl_eq_of_outKernel _ _ _ _ (Pkg.outKernel_eq_of_indist ρ enc h)]
  all_goals exact regsDisjoint_coinRegs_right _

/-- **Transfer of a realization at distance `0`, as an advantage bound.** -/
theorem qGameAdvBound_zero_of_indist {G G' : Game S I}
    (h : Indist (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0) {hon : Type}
    (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) :
    QGameAdvBound (fun x => (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x)
      (fun x => (Ad.link (G'.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x) 0 :=
  QGameAdvBound.mk fun x σ => by
    rw [Pkg.toQGame_play_eq_of_indist ρ enc h Ad x, CatCrypt.Quantum.absDiff_self]

/-- **Realization from a simulation of the calls, against quantum adversaries.** Under the
hypotheses of `Pkg.indist_mapBody`, a game and the game with its bodies mapped by `T` have the
same game against every quantum adversary package. -/
theorem Pkg.toQGame_play_mapBody (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (F : Mem S → Mem S)
    (Inv : DenSt S → Prop) (h0 : Inv G.initSt) (hF0 : F G.initMem = G.initMem)
    (hguard : ∀ st, Inv st → ∀ o ĩ vs,
      G.guardOk ρ (F st.mem) st.avail o ĩ vs = G.guardOk ρ st.mem st.avail o ĩ vs)
    (hkeep : ∀ st o i a r, Inv st → ((G.den ρ enc).body st o i a).Returns r → Inv r.1)
    (hstep : ∀ (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b, Inv st →
      G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      Sim ρ F id (G.callProg ρ st.started ι xs (enc.arg o a) b)
        (G.callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, []) (F st.mem, []))
    {hon : Type} (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon))
    (x : hon) :
    (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x =
      (Ad.link ((G.mapBody T).toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x :=
  Pkg.toQGame_play_eq_of_indist ρ enc
    (Pkg.indist_mapBody (ρ := ρ) (enc := enc) G T F Inv h0 hF0 hguard hkeep hstep) Ad x

end Game

/-! ## The hybrid pass -/

section Hybrid

variable {S : CvSig} {I : CvIface} (enc : ExportEnc S I)

/-- **The ends of the hybrid against quantum adversaries, from their realizations.** The ends of
`hybrid_ends`, transferred by `Pkg.toQGame_play_eq_of_indist`. -/
theorem hybrid_ends_quantum_of_realizes {s : Option Site} {p : Path} {i : RepIdx}
    {n k : ParamId} {b₁ : Body S (ImpSig.empty S)} {G H : Game S I}
    (h : hybridIntro s p i n k b₁ G = some H) :
    (∀ ρ : ParamVal, ρ k = 0 → ∀ {hon : Type}
      (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) (x : hon),
      (Ad.link (H.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x =
        (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x) ∧
    (∀ ρ : ParamVal, ρ n ≤ ρ k → ∀ {hon : Type}
      (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) (x : hon),
      (Ad.link (H.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x =
        (Ad.link ((G.replace s p b₁).toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x) :=
  ⟨fun ρ hk _ Ad x =>
      Pkg.toQGame_play_eq_of_indist ρ enc ((hybrid_ends (enc := enc) h).1 ρ hk) Ad x,
    fun ρ hk _ Ad x =>
      Pkg.toQGame_play_eq_of_indist ρ enc ((hybrid_ends (enc := enc) h).2 ρ hk) Ad x⟩

end Hybrid

end CatCrypt.GameLang

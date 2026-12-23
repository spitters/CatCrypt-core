/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCRealizesComp

/-!
# Simulators bounded in D

A one-call simulator (`Hybrid`) over first-order D types is in the class `HybridSized` at time
`a` and size `sa` when its `pre` and `post` steps are realized by closed D-terms of size at
most `sa` within `a` steps and its initial state is the value of a closed term within these
bounds (Unruh 2010, Definition 4, for the machine that is the simulator).

## Main definitions

* `HybridSized`: the class of simulators bounded in D.
* `Hybrid.seq`: the composite of two one-call simulators, as a one-call simulator.
* `RealizesSimD`: concrete realization behind a simulator of the class.
* `RealizesSimComp`: asymptotic realization behind a polynomial family of simulators of the class,
  against the D-realized environments of `RealizesComp`.
* `Hybrid.onAdv`: a simulator on the adversary port, with the honest port forwarded.

## Main results

* `otpSim_sized`: the simulator of the one-time-pad channel is in the class at `(2, 8)`.
* `HybridSized.reduceEnv`: an environment of the class composed with a simulator of the class is
  an environment of the class.
* `Hybrid.indist_comp_seq_withSub`: `Hybrid.seq` runs as `Simulator.comp` of the two simulators.
* `HybridSized.seq`: the composite of two simulators is in the class at
  `(a₁ + a₂ + 17, sa₁ + sa₂ + 87)`.
* `RealizesSimD.comp`, `RealizesSimComp.comp`: composition, concrete and asymptotic.
* `RealizesSimD.toComp`: from concrete to asymptotic realization.
* `hybridSized_onAdv`: the class is closed under forwarding the honest port.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Complexity.D
open scoped ENNReal

/-! ## 1. The class -/

section Class

variable (Or : CTree.Oracle)

/-- The one-call simulator `π` over first-order D types is realized at time `a` and size `sa`:
its `pre` step and its `post` step are each realized by a closed D-term of size at most `sa`
within `a` steps, on every state and message, and its initial state is the value of a closed
term within these bounds. The bound is uniform in the state (Unruh 2010, Definition 4, for the
machine that is the simulator). -/
structure HybridSized (σ e o eG oG : Ty) (a sa : ℕ)
    (π : Hybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)) : Prop where
  /-- The state type is first-order. -/
  fo : σ.FO
  /-- The initial state is the value of a closed term of size at most `sa` within `a` steps. -/
  init : ∃ (m : Tm [] σ) (c : ℕ), m.EvalsTo c π.init ∧ c ≤ a ∧ m.size ≤ sa
  /-- The step from an outer event to the subroutine event. -/
  pre : SizedTimeAdm (a := .prod σ e) (b := .prod σ eG) Or a sa fun p => π.pre p.1 p.2
  /-- The step from the subroutine answer to the outer output. -/
  post : SizedTimeAdm (a := .prod σ oG) (b := .prod σ o) Or a sa fun p => π.post p.1 p.2

variable {Or} {σ σ₁ σ₂ z e o eM oM eG oG : Ty}

/-- A simulator realized at `(a, sa)` is realized at every larger time and size. -/
theorem HybridSized.mono {a sa a' sa' : ℕ}
    {π : Hybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)}
    (h : HybridSized Or σ e o eG oG a sa π) (ha : a ≤ a') (hs : sa ≤ sa') :
    HybridSized Or σ e o eG oG a' sa' π :=
  ⟨h.fo, h.init.imp fun _ ⟨c, hc⟩ => ⟨c, hc.1, hc.2.1.trans ha, hc.2.2.trans hs⟩,
    h.pre.mono ha hs, h.post.mono ha hs⟩

/-- **The class of environments is closed under simulators of the class** (the composition
condition of Canetti 2020 and of Hofheinz, Unruh and Müller-Quade: the environment that runs the
simulator is again an admissible environment). -/
theorem HybridSized.reduceEnv {a sa t s q : ℕ}
    {π : Hybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)}
    (h : HybridSized Or σ e o eG oG a sa π)
    {Z : Env (Strat (Val z) (Val e) (Val o)) (Val z)} (hZ : EnvSized Or z e o t s q Z) :
    EnvSized Or (.prod z σ) eG oG (t + a + 13) (s + sa + 66) q (π.reduceEnv Z) :=
  Hybrid.reduceEnv_sized_explicit π h.fo h.init h.pre h.post hZ

/-- A simulator of the class as a sized environment reduction. -/
noncomputable def HybridSized.sizedEnvReduction {a sa : ℕ}
    {π : Hybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)}
    (h : HybridSized Or σ e o eG oG a sa π) : SizedEnvReduction Or eG oG e o :=
  Hybrid.sizedEnvReduction a sa π h.fo h.init h.pre h.post

end Class

/-! ## 2. Example: the simulator of the one-time-pad channel -/

section OTP

/-- The real one-time-pad channel on one bit: on a message it outputs the message masked by a
fresh uniform bit. -/
noncomputable def otpReal : Sys Unit Bool Bool where
  init := ()
  step _ m := SPComp.bind (SPComp.sample Bool) fun k => SPComp.pure ((), xor m k)

/-- The ideal channel: on a message it outputs only the notice that a message was sent. -/
noncomputable def otpIdeal : Sys Unit Unit Unit where
  init := ()
  step _ _ := SPComp.pure ((), ())

/-- The simulator: it passes the notice of a message to the ideal channel and answers with a
fresh uniform bit in place of the ciphertext. -/
noncomputable def otpSim :
    Hybrid (Val .unit) (Val .bool) (Val .bool) (Val .unit) (Val .unit) where
  init := ()
  pre s _ := SPComp.pure (s, ())
  post s _ := SPComp.bind (SPComp.sample Bool) fun c => SPComp.pure (s, c)
  pre_noFail _ _ := SPComp.pure_noFail _
  post_noFail _ _ := Assumptions.SPComp.bind_noFail Assumptions.SPComp.sample_noFail fun _ =>
    SPComp.pure_noFail _

/-- The D-term of the `post` step of `otpSim`: `λp. (fst p, sample bool)`. -/
def otpPostBody : Tm [.prod .unit .unit] (.prod .unit .bool) :=
  .pair (.fst (.var .here)) (.sample .bool)

/-- The D-term of the `pre` step of `otpSim`: `λp. (fst p, ())`. -/
def otpPreBody : Tm [.prod .unit .bool] (.prod .unit .unit) :=
  .pair (.fst (.var .here)) (.lit .unit ())

/-- **The simulator of the one-time-pad channel is bounded in D**: two steps, terms of size at
most `8`. -/
theorem otpSim_sized (Or : CTree.Oracle) :
    HybridSized Or .unit .bool .bool .unit .unit 2 8 otpSim where
  fo := trivial
  init := ⟨.lit .unit (), 0, rfl, by decide, by simp [Tm.size, FTy.bits]⟩
  pre := (sizedTimeAdm_ofBody (a := .prod .unit .bool) (b := .prod .unit .unit)
    ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ otpPreBody 0 (fun _ => le_of_eq rfl) _
      (fun _ => rfl)).mono (by decide) (by simp [otpPreBody, Tm.size, FTy.bits])
  post := (sizedTimeAdm_ofBody (a := .prod .unit .unit) (b := .prod .unit .bool)
    ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ otpPostBody 1 (fun _ => le_of_eq rfl) _
      (fun _ => rfl)).mono (by decide) (by simp [otpPostBody, Tm.size])

/-- The one-time-pad channel realizes the ideal channel behind `otpSim`, at distance `0`. -/
theorem otp_indist : Realizes otpReal (otpSim.withSub otpIdeal) (fun _ _ => 0) := by
  refine realizes_zero_of_stepMap _ _ (fun _ => ((), ())) rfl ?_
  intro t m
  simp only [otpReal, otpSim, otpIdeal, Hybrid.withSub, SPComp.map, SPComp.bind_assoc,
    SPComp.pure_bind]
  exact (SPComp.sample_bind_pure_equiv
    ⟨xor m, xor m, fun k => by cases m <;> cases k <;> rfl, fun k => by cases m <;> cases k <;> rfl⟩
    (fun c => ((((), ()), c) : (Unit × Unit) × Bool))).trans
    (SPComp.pure_bind (((), ()) : Unit × Unit) (fun q : Unit × Unit =>
      SPComp.bind (SPComp.sample Bool) fun a =>
        SPComp.pure ((((), q.1), a) : (Unit × Unit) × Bool))).symm

end OTP

/-! ## 3. Composition -/

section Seq

variable {σ₁ σ₂ τ E O EM OM EG OG : Type}

/-- **The composite of two one-call simulators**: `π₁` with its call answered by an activation
of `π₂`. -/
noncomputable def Hybrid.seq (π₁ : Hybrid σ₁ E O EM OM) (π₂ : Hybrid σ₂ EM OM EG OG) :
    Hybrid (σ₁ × σ₂) E O EG OG where
  init := (π₁.init, π₂.init)
  pre s e := SPComp.bind (π₁.pre s.1 e) fun a =>
    SPComp.bind (π₂.pre s.2 a.2) fun b => SPComp.pure ((a.1, b.1), b.2)
  post s o := SPComp.bind (π₂.post s.2 o) fun r =>
    SPComp.bind (π₁.post s.1 r.2) fun q => SPComp.pure ((q.1, r.1), q.2)
  pre_noFail _ _ := Assumptions.SPComp.bind_noFail (π₁.pre_noFail _ _) fun _ =>
    Assumptions.SPComp.bind_noFail (π₂.pre_noFail _ _) fun _ => SPComp.pure_noFail _
  post_noFail _ _ := Assumptions.SPComp.bind_noFail (π₂.post_noFail _ _) fun _ =>
    Assumptions.SPComp.bind_noFail (π₁.post_noFail _ _) fun _ => SPComp.pure_noFail _

/-- The composite over `X` and `π₁` over `π₂.withSub X` realize each other at distance `0`. -/
theorem Hybrid.realizes_seq_withSub (π₁ : Hybrid σ₁ E O EM OM) (π₂ : Hybrid σ₂ EM OM EG OG)
    (X : Sys τ EG OG) :
    Realizes (π₁.withSub (π₂.withSub X)) ((π₁.seq π₂).withSub X) (fun _ _ => 0) := by
  refine realizes_zero_of_stepMap _ _ (fun p => ((p.1, p.2.1), p.2.2)) rfl ?_
  rintro ⟨s₁, s₂, t⟩ e
  simp only [Hybrid.withSub, Hybrid.seq, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

/-- The composite `π₁.seq π₂` over `X` and the composite `Simulator.comp` of the two simulators
over `X` realize each other at distance `0`. -/
theorem Hybrid.indist_comp_seq_withSub {V : PubView E O} {U : PubView EM OM}
    {W : PubView EG OG} (π₁ : Hybrid σ₁ E O EM OM) (π₂ : Hybrid σ₂ EM OM EG OG)
    (h₁ : (MultiHybrid.ofHybrid π₁).Opaque V U) (h₂ : (MultiHybrid.ofHybrid π₂).Opaque U W)
    (X : Sys τ EG OG) :
    Realizes (((Simulator.ofMultiHybrid _ h₁).comp (Simulator.ofMultiHybrid _ h₂)).withSub X)
      ((π₁.seq π₂).withSub X) (fun _ _ => 0) := by
  simpa only [Simulator.comp, Simulator.ofMultiHybrid, MultiHybrid.ofHybrid_withSub] using
    π₁.realizes_seq_withSub π₂ X

end Seq

section SizedSeq

variable {Or : CTree.Oracle} {σ σ₁ σ₂ e o eM oM eG oG : Ty}

/-- **The class is closed under composition**: the composite of simulators realized at
`(a₁, sa₁)` and `(a₂, sa₂)` is realized at `(a₁ + a₂ + 17, sa₁ + sa₂ + 87)` on the state type
`.prod σ₁ σ₂`. -/
theorem HybridSized.seq {a₁ sa₁ a₂ sa₂ : ℕ}
    {π₁ : Hybrid (Val σ₁) (Val e) (Val o) (Val eM) (Val oM)}
    {π₂ : Hybrid (Val σ₂) (Val eM) (Val oM) (Val eG) (Val oG)}
    (h₁ : HybridSized Or σ₁ e o eM oM a₁ sa₁ π₁) (h₂ : HybridSized Or σ₂ eM oM eG oG a₂ sa₂ π₂) :
    HybridSized Or (.prod σ₁ σ₂) e o eG oG (a₁ + a₂ + 17) (sa₁ + sa₂ + 87) (π₁.seq π₂) where
  fo := ⟨h₁.fo, h₂.fo⟩
  init := by
    obtain ⟨m₁, c₁, e₁, hc₁, hs₁⟩ := h₁.init
    obtain ⟨m₂, c₂, e₂, hc₂, hs₂⟩ := h₂.init
    refine ⟨.pair m₁ m₂, c₁ + c₂, ?_, by omega, by simp only [Tm.size]; omega⟩
    unfold Tm.EvalsTo at *
    change (m₁.eval Env.nil).bind (fun u => (m₂.eval Env.nil).bind fun v => CTree.ret (u, v)) = _
    rw [e₁, stepN_tick_bind, CTree.bind_ret, e₂, stepN_tick_bind, CTree.bind_ret, stepN_add]
    rfl
  pre := by
    have hσ₁ : σ₁.FO := h₁.fo
    have hσ₂ : σ₂.FO := h₂.fo
    have he : e.FO := h₁.pre.1.2
    have hm : eM.FO := h₁.pre.2.1.2
    have hg : eG.FO := h₂.pre.2.1.2
    have k0 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ₁ σ₂) e)
      (b := .prod (.prod σ₁ e) σ₂) ⟨⟨hσ₁, hσ₂⟩, he⟩ ⟨⟨hσ₁, he⟩, hσ₂⟩
      (.pair (.pair (.fst (.fst (.var .here))) (.snd (.var .here))) (.snd (.fst (.var .here)))) 0
      (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.1.1, x.2), x.1.2)) (fun _ => rfl)
    have k1 := sizedTimeAdm_first (c := σ₂) h₁.pre hσ₂
    have k2 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ₁ eM) σ₂)
      (b := .prod (.prod σ₂ eM) σ₁) ⟨⟨hσ₁, hm⟩, hσ₂⟩ ⟨⟨hσ₂, hm⟩, hσ₁⟩
      (.pair (.pair (.snd (.var .here)) (.snd (.fst (.var .here)))) (.fst (.fst (.var .here)))) 0
      (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.2, x.1.2), x.1.1)) (fun _ => rfl)
    have k3 := sizedTimeAdm_first (c := σ₁) h₂.pre hσ₁
    have k4 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ₂ eG) σ₁)
      (b := .prod (.prod σ₁ σ₂) eG) ⟨⟨hσ₂, hg⟩, hσ₁⟩ ⟨⟨hσ₁, hσ₂⟩, hg⟩
      (.pair (.pair (.snd (.var .here)) (.fst (.fst (.var .here)))) (.snd (.fst (.var .here)))) 0
      (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.2, x.1.1), x.1.2)) (fun _ => rfl)
    have k := (sizedTimeAdm_bind (sizedTimeAdm_bind (sizedTimeAdm_bind
      (sizedTimeAdm_bind k0 k1) k2) k3) k4).mono
      (m := a₁ + a₂ + 17) (s' := sa₁ + sa₂ + 87) (by omega) (by simp only [Tm.size]; omega)
    refine cast (congrArg _ (funext fun p => ?_)) k
    simp only [bind, Val, Hybrid.seq, SPComp.bind_assoc, SPComp.pure_bind]
  post := by
    have hσ₁ : σ₁.FO := h₁.fo
    have hσ₂ : σ₂.FO := h₂.fo
    have hg : oG.FO := h₂.post.1.2
    have hm : oM.FO := h₂.post.2.1.2
    have ho : o.FO := h₁.post.2.1.2
    have k0 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ₁ σ₂) oG)
      (b := .prod (.prod σ₂ oG) σ₁) ⟨⟨hσ₁, hσ₂⟩, hg⟩ ⟨⟨hσ₂, hg⟩, hσ₁⟩
      (.pair (.pair (.snd (.fst (.var .here))) (.snd (.var .here))) (.fst (.fst (.var .here)))) 0
      (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.1.2, x.2), x.1.1)) (fun _ => rfl)
    have k1 := sizedTimeAdm_first (c := σ₁) h₂.post hσ₁
    have k2 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ₂ oM) σ₁)
      (b := .prod (.prod σ₁ oM) σ₂) ⟨⟨hσ₂, hm⟩, hσ₁⟩ ⟨⟨hσ₁, hm⟩, hσ₂⟩
      (.pair (.pair (.snd (.var .here)) (.snd (.fst (.var .here)))) (.fst (.fst (.var .here)))) 0
      (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.2, x.1.2), x.1.1)) (fun _ => rfl)
    have k3 := sizedTimeAdm_first (c := σ₂) h₁.post hσ₂
    have k4 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ₁ o) σ₂)
      (b := .prod (.prod σ₁ σ₂) o) ⟨⟨hσ₁, ho⟩, hσ₂⟩ ⟨⟨hσ₁, hσ₂⟩, ho⟩
      (.pair (.pair (.fst (.fst (.var .here))) (.snd (.var .here))) (.snd (.fst (.var .here)))) 0
      (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.1.1, x.2), x.1.2)) (fun _ => rfl)
    have k := (sizedTimeAdm_bind (sizedTimeAdm_bind (sizedTimeAdm_bind
      (sizedTimeAdm_bind k0 k1) k2) k3) k4).mono
      (m := a₁ + a₂ + 17) (s' := sa₁ + sa₂ + 87) (by omega) (by simp only [Tm.size]; omega)
    refine cast (congrArg _ (funext fun p => ?_)) k
    simp only [bind, Val, Hybrid.seq, SPComp.bind_assoc, SPComp.pure_bind]

end SizedSeq

/-! ## 4. Realization behind a simulator of the class -/

section Realizes

variable (Or : CTree.Oracle)

/-- **Concrete realization behind a simulator bounded in D**: `R` realizes `S` running with `I`
with bound `bound`, and `S` is realized at time `a` and size `sa`. The simulator is a term of the
statement and the bound is a function of the environment, as in `UCEmulatesCSim`. -/
def RealizesSimD {τ υ : Type} {σ e o eG oG : Ty} (R : Sys τ (Val e) (Val o))
    (I : Sys υ (Val eG) (Val oG)) (S : Hybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG))
    (bound : (ζ : Type) → Env (Strat ζ (Val e) (Val o)) ζ → ℝ≥0∞) (a sa : ℕ) : Prop :=
  Realizes R (S.withSub I) bound ∧ HybridSized Or σ e o eG oG a sa S

/-- **Asymptotic realization behind a polynomial-time simulator**: the family `R` realizes the
family of `S k` running with `I k` against the polynomial-time environments of D
(`RealizesComp`), and `S k` is realized at time and size `p k` for a polynomially bounded `p`
(Canetti 2020, the definition of UC emulation with a polynomial-time simulator; Unruh 2010,
Definition 4). -/
structure RealizesSimComp {τ υ : ℕ → Type} {σ e o eG oG : ℕ → Ty}
    (R : ∀ k, Sys (τ k) (Val (e k)) (Val (o k))) (I : ∀ k, Sys (υ k) (Val (eG k)) (Val (oG k)))
    (S : ∀ k, Hybrid (Val (σ k)) (Val (e k)) (Val (o k)) (Val (eG k)) (Val (oG k)))
    (p : ℕ → ℕ) : Prop where
  /-- The bound of the simulators is polynomial. -/
  poly : IsPolyBound p
  /-- Each simulator is realized at time and size `p k`. -/
  sized : ∀ k, HybridSized Or (σ k) (e k) (o k) (eG k) (oG k) (p k) (p k) (S k)
  /-- The realization against polynomial-time environments. -/
  realizes : RealizesComp Or R fun k => (S k).withSub (I k)

variable {Or}

section Concrete

variable {τ υ υ' : Type} {σ σ₁ σ₂ z e o eM oM eG oG : Ty}

/-- **Composition, concrete** (Canetti 2020, the UC theorem in its transitivity form; Barbosa et
al. 2021, Lemma 6.1). The composite simulator is in the class at the sum of the bounds plus a
constant, and the bound is `b₁` plus `b₂` at the environment that runs `S₁`. -/
theorem RealizesSimD.comp {R : Sys τ (Val e) (Val o)} {J : Sys υ (Val eM) (Val oM)}
    {I : Sys υ' (Val eG) (Val oG)}
    {S₁ : Hybrid (Val σ₁) (Val e) (Val o) (Val eM) (Val oM)}
    {S₂ : Hybrid (Val σ₂) (Val eM) (Val oM) (Val eG) (Val oG)}
    {b₁ : (ζ : Type) → Env (Strat ζ (Val e) (Val o)) ζ → ℝ≥0∞}
    {b₂ : (ζ : Type) → Env (Strat ζ (Val eM) (Val oM)) ζ → ℝ≥0∞} {a₁ sa₁ a₂ sa₂ : ℕ}
    (h₁ : RealizesSimD Or R J S₁ b₁ a₁ sa₁) (h₂ : RealizesSimD Or J I S₂ b₂ a₂ sa₂) :
    RealizesSimD (σ := .prod σ₁ σ₂) Or R I (S₁.seq S₂)
      (fun ζ Z => b₁ ζ Z + b₂ (ζ × Val σ₁) (S₁.reduceEnv Z))
      (a₁ + a₂ + 17) (sa₁ + sa₂ + 87) := by
  refine ⟨?_, h₁.2.seq h₂.2⟩
  have h := Realizes.trans h₁.1 (S₁.realizes_compose J (S₂.withSub I) _ _ _
    (S₁.realizes_seq_withSub S₂ I) h₂.1)
  intro ζ Z
  exact (h ζ Z).trans (by simp)

/-- The environment at which `RealizesSimD.comp` evaluates `b₂` is in the class when `Z` is. -/
theorem RealizesSimD.reduceEnv_sized {R : Sys τ (Val e) (Val o)} {J : Sys υ (Val eM) (Val oM)}
    {S₁ : Hybrid (Val σ₁) (Val e) (Val o) (Val eM) (Val oM)}
    {b₁ : (ζ : Type) → Env (Strat ζ (Val e) (Val o)) ζ → ℝ≥0∞} {a₁ sa₁ t s q : ℕ}
    (h₁ : RealizesSimD Or R J S₁ b₁ a₁ sa₁)
    {Z : Env (Strat (Val z) (Val e) (Val o)) (Val z)} (hZ : EnvSized Or z e o t s q Z) :
    EnvSized Or (.prod z σ₁) eM oM (t + a₁ + 13) (s + sa₁ + 66) q (S₁.reduceEnv Z) :=
  h₁.2.reduceEnv hZ

end Concrete

section Asymptotic

variable {τ υ υ' : ℕ → Type} {σ σ₁ σ₂ e o eM oM eG oG : ℕ → Ty}

/-- **From concrete to asymptotic realization.** Concrete realizations behind simulators at
polynomial bounds, with a bound that is negligible on every polynomial family of environments of
the class, give asymptotic realization. -/
theorem RealizesSimD.toComp {R : ∀ k, Sys (τ k) (Val (e k)) (Val (o k))}
    {I : ∀ k, Sys (υ k) (Val (eG k)) (Val (oG k))}
    {S : ∀ k, Hybrid (Val (σ k)) (Val (e k)) (Val (o k)) (Val (eG k)) (Val (oG k))}
    {b : ∀ k, (ζ : Type) → Env (Strat ζ (Val (e k)) (Val (o k))) ζ → ℝ≥0∞} {p : ℕ → ℕ}
    (hp : IsPolyBound p) (h : ∀ k, RealizesSimD Or (R k) (I k) (S k) (b k) (p k) (p k))
    (hb : ∀ (z : ℕ → Ty) (q : ℕ → ℕ), IsPolyBound q →
      ∀ Z : ∀ k, Env (Strat (Val (z k)) (Val (e k)) (Val (o k))) (Val (z k)),
        (∀ k, EnvSized Or (z k) (e k) (o k) (q k) (q k) (q k) (Z k)) →
          IsNegligible fun k => b k (Val (z k)) (Z k)) :
    RealizesSimComp Or R I S p :=
  ⟨hp, fun k => (h k).2, fun z q hq Z hZ =>
    isNegligible_of_le_eventually (hb z q hq Z hZ) ⟨0, fun k _ => (h k).1 _ (Z k)⟩⟩

/-- **Composition, asymptotic** (Canetti 2020; Hofheinz, Unruh and Müller-Quade 2013: the
simulator is polynomial-time, so the environment that runs it is polynomial-time). -/
theorem RealizesSimComp.comp {R : ∀ k, Sys (τ k) (Val (e k)) (Val (o k))}
    {J : ∀ k, Sys (υ k) (Val (eM k)) (Val (oM k))}
    {I : ∀ k, Sys (υ' k) (Val (eG k)) (Val (oG k))}
    {S₁ : ∀ k, Hybrid (Val (σ₁ k)) (Val (e k)) (Val (o k)) (Val (eM k)) (Val (oM k))}
    {S₂ : ∀ k, Hybrid (Val (σ₂ k)) (Val (eM k)) (Val (oM k)) (Val (eG k)) (Val (oG k))}
    {p₁ p₂ : ℕ → ℕ} (h₁ : RealizesSimComp Or R J S₁ p₁) (h₂ : RealizesSimComp Or J I S₂ p₂) :
    RealizesSimComp (σ := fun k => .prod (σ₁ k) (σ₂ k)) Or R I (fun k => (S₁ k).seq (S₂ k))
      (fun k => p₁ k + p₂ k + 87) where
  poly := (h₁.poly.add h₂.poly).add (isPolyBound_const 87)
  sized k := ((h₁.sized k).seq (h₂.sized k)).mono (by omega) (by omega)
  realizes := by
    -- hop 1: the context `S₁` keeps the class of environments
    have hF : ∃ Q : ℕ → ℕ, IsPolyBound Q ∧ ∀ k t,
        ((h₁.sized k).sizedEnvReduction).time t ≤ Q (k + t) ∧
        ((h₁.sized k).sizedEnvReduction).size t ≤ Q (k + t) ∧
        ((h₁.sized k).sizedEnvReduction).rounds t ≤ Q (k + t) := by
      obtain ⟨c, d, hcd⟩ := h₁.poly
      refine ⟨fun n => c * (n + 1) ^ d + n + 66,
        (IsPolyBound.add ⟨c, d, fun _ => le_rfl⟩ isPolyBound_id).add (isPolyBound_const 66),
        fun k t => ?_⟩
      have h1 : p₁ k ≤ c * (k + t + 1) ^ d :=
        (hcd k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      change t + p₁ k + 13 ≤ _ ∧ t + p₁ k + 66 ≤ _ ∧ t ≤ _
      dsimp only
      omega
    have hmap := RealizesComp.map (fun k => (h₁.sized k).sizedEnvReduction) hF
      (fun _ => trivial) (fun _ => trivial) h₂.realizes
    -- hop 2: the composite simulator steps as the nested one
    have hseq : RealizesComp Or (fun k => (S₁ k).withSub ((S₂ k).withSub (I k)))
        (fun k => ((S₁ k).seq (S₂ k)).withSub (I k)) := fun z p hp Z hZ =>
      isNegligible_of_le_eventually isNegligible_zero
        ⟨0, fun k _ => ((S₁ k).realizes_seq_withSub (S₂ k) (I k)) _ (Z k)⟩
    exact RealizesComp.trans h₁.realizes (RealizesComp.trans hmap hseq)

end Asymptotic

end Realizes

/-! ## 5. Forwarding the honest port -/

section OnAdv

/-- A one-call simulator on the adversary port, with the honest port forwarded. -/
noncomputable def Hybrid.onAdv {σ EH OH EA OA EA' OA' : Type} (S : Hybrid σ EA OA EA' OA') :
    Hybrid σ (EH ⊕ EA) (OH ⊕ OA) (EH ⊕ EA') (OH ⊕ OA') where
  init := S.init
  pre s e := match e with
    | .inl h => SPComp.pure (s, Sum.inl h)
    | .inr x => SPComp.bind (S.pre s x) fun p => SPComp.pure (p.1, Sum.inr p.2)
  post s e := match e with
    | .inl h => SPComp.pure (s, Sum.inl h)
    | .inr y => SPComp.bind (S.post s y) fun p => SPComp.pure (p.1, Sum.inr p.2)
  pre_noFail s e := by
    rcases e with h | x
    · exact SPComp.pure_noFail _
    · exact Assumptions.SPComp.bind_noFail (S.pre_noFail s x) fun _ => SPComp.pure_noFail _
  post_noFail s e := by
    rcases e with h | y
    · exact SPComp.pure_noFail _
    · exact Assumptions.SPComp.bind_noFail (S.post_noFail s y) fun _ => SPComp.pure_noFail _

variable {Or : CTree.Oracle}

/-- A step that forwards the left summand of its message and runs `f` on the right summand is
realized at time `a + 20` and size `sa + 100` when `f` is realized at `(a, sa)`. Its D-term
distributes the state over the sum, maps the two summands and joins them. -/
theorem sizedTimeAdm_forwardLeft {σ eH eA eA' : Ty} (hH : eH.FO) {a sa : ℕ}
    {f : Val (.prod σ eA) → SPComp (Val (.prod σ eA'))} (hf : SizedTimeAdm Or a sa f)
    {g : Val (.prod σ (.sum eH eA)) → SPComp (Val (.prod σ (.sum eH eA')))}
    (hl : ∀ s h, g (s, Sum.inl h) = SPComp.pure (s, Sum.inl h))
    (hr : ∀ s x, g (s, Sum.inr x) =
      SPComp.bind (f (s, x)) fun p => SPComp.pure (p.1, Sum.inr p.2)) :
    SizedTimeAdm Or (a + 20) (sa + 100) g := by
  have hσ : σ.FO := hf.1.1
  have hA : eA.FO := hf.1.2
  have hA' : eA'.FO := hf.2.1.2
  have k0 := sizedTimeAdm_ofBody (O := Or) (a := .prod σ (.sum eH eA))
    (b := .sum (.prod σ eH) (.prod σ eA)) ⟨hσ, hH, hA⟩ ⟨⟨hσ, hH⟩, hσ, hA⟩
    (.case (.snd (.var .here)) (.inl (.pair (.fst (.var (.there .here))) (.var .here)))
      (.inr (.pair (.fst (.var (.there .here))) (.var .here)))) 1
    (fun v => by rcases v with ⟨_, _ | _⟩ <;> exact le_of_eq rfl)
    (fun x => SPComp.pure (match x.2 with
      | .inl h => (Sum.inl (x.1, h) : Val (.sum (.prod σ eH) (.prod σ eA)))
      | .inr y => Sum.inr (x.1, y)))
    (fun x => by rcases x with ⟨_, _ | _⟩ <;> rfl)
  have kl := sizedTimeAdm_ofBody (O := Or) (a := .prod σ eH) (b := .prod σ (.sum eH eA'))
    ⟨hσ, hH⟩ ⟨hσ, hH, hA'⟩ (.pair (.fst (.var .here)) (.inl (.snd (.var .here)))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure (x.1, Sum.inl x.2)) (fun _ => rfl)
  have kr := sizedTimeAdm_ofBody (O := Or) (a := .prod σ eA') (b := .prod σ (.sum eH eA'))
    ⟨hσ, hA'⟩ ⟨hσ, hH, hA'⟩ (.pair (.fst (.var .here)) (.inr (.snd (.var .here)))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure (x.1, Sum.inr x.2)) (fun _ => rfl)
  have k2 := sizedTimeAdm_ofBody (O := Or)
    (a := .sum (.prod σ (.sum eH eA')) (.prod σ (.sum eH eA')))
    (b := .prod σ (.sum eH eA')) ⟨⟨hσ, hH, hA'⟩, hσ, hH, hA'⟩ ⟨hσ, hH, hA'⟩
    (.case (.var .here) (.var .here) (.var .here)) 1
    (fun v => by rcases v with _ | _ <;> exact le_of_eq rfl)
    (fun x => SPComp.pure (Sum.elim id id x)) (fun x => by rcases x with _ | _ <;> rfl)
  have k := (sizedTimeAdm_bind (sizedTimeAdm_bind k0 (sizedTimeAdm_mapSum kl
    (sizedTimeAdm_bind hf kr))) k2).mono (m := a + 20) (s' := sa + 100) (by omega)
    (by simp only [Tm.size]; omega)
  refine cast (congrArg _ (funext fun p => ?_)) k
  simp only [bind, Val, SPComp.pure_bind]
  rcases p with ⟨s, h | x⟩
  · simp [hl, SPComp.map, SPComp.pure_bind]
  · simp [hr, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    rfl

variable (Or) in
/-- **The class is closed under forwarding the honest port**, at the additive constant `100`
(the dummy party of Canetti 2020; `UCRealizes` uses `(idSim EH OH).tensor S`). -/
theorem hybridSized_onAdv (σ eH oH eA oA eA' oA' : Ty) (hH : eH.FO) (hO : oH.FO) :
    ∃ c : ℕ, ∀ (a sa : ℕ) (S : Hybrid (Val σ) (Val eA) (Val oA) (Val eA') (Val oA')),
      HybridSized Or σ eA oA eA' oA' a sa S →
        HybridSized Or σ (.sum eH eA) (.sum oH oA) (.sum eH eA') (.sum oH oA') (a + c) (sa + c)
          (S.onAdv (EH := Val eH) (OH := Val oH)) :=
  ⟨100, fun a sa S h =>
    ⟨h.fo, h.init.imp fun _ ⟨c, hc⟩ => ⟨c, hc.1, by omega, by omega⟩,
      (sizedTimeAdm_forwardLeft hH h.pre (fun _ _ => rfl) (fun _ _ => rfl)).mono
        (by omega) le_rfl,
      (sizedTimeAdm_forwardLeft hO h.post (fun _ _ => rfl) (fun _ _ => rfl)).mono
        (by omega) le_rfl⟩⟩

end OnAdv

end CatCrypt.Crypto.UCTransparent

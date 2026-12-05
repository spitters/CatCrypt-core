/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.EventOver
public import CatCryptCore.GameLang.Pass.EventFel

/-!
# The failure event lemma for `insertEvent` over imports

CryptoVerif bounds the probability of an inserted event by a sum over the oracle instances of the
probability that the instance executes it (core `GameLang/Pass/EventFel.lean` for games). Over a
keyed game `K` of the imports the statement is the same, with the step of the system of the
protocol of the context over `K` in place of the call of the game: when every accepted step of
the instance `⟨o, i⟩`, from a configuration reached without the event `e`, logs `e` with
probability at most `εAt o i`, the probability that the run over `K` logs `e` is at most
`∑' (o, i), εAt o i` (`CvCtx.eventBound_of_instance_over`). Each instance is accepted at most
once, so the potential is the sum of `εAt` over the instances not yet used, as for games.

`insertEventFel_sound_over` composes it with `insertEvent_sound_over`. No condition on `K` is
needed: the event is logged by the package, and the bound per instance is stated over `K`.

## Main results

* `OProt.sys_step_rel` — a relation between the protocol states before and after a step of the
  system of a protocol over a keyed game.
* `CvCtx.sys_step_blocked`, `CvCtx.sys_step_used` — the configuration after a refused and after
  an accepted step.
* `CvCtx.eventBound_of_instance_over` — the event bound over a keyed game by the sum of the
  bounds per instance.
* `insertEventFel_sound_over` — the distance of `insertEvent` over every keyed game bounded by the
  sum over the instances.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-- A computation whose outcomes all fail a test returns a value passing it with probability
`0`. -/
theorem prTrue_bind_pure_eq_zero_of_isOutcome {α : Type} (X : SPComp α) (B : α → Bool)
    (h₀ : Heap) (hB : ∀ a, IsOutcome X a → B a = false) :
    prTrue (SPComp.bind X fun a => SPComp.pure (B a)) h₀ = 0 := by
  rw [prTrue_bind_eq_weighted]
  refine ENNReal.tsum_eq_zero.2 fun p => ?_
  rcases p with _ | ⟨a, h'⟩
  · simp
  · by_cases hX : X h₀ (some (a, h')) = 0
    · simp [hX]
    · simp [hB a ⟨h₀, h', hX⟩, prTrue_pure]

section Steps

variable {τ E O Q A : Type}

/-- **A relation along a step of the system of a protocol over a keyed game.** A relation that
holds between a protocol state and the protocol state of every outcome of its step program,
against the oracle of every key from every state of the keyed game, holds between the protocol
state before and after every outcome of a step of the system. -/
theorem OProt.sys_step_rel (P : OProt τ E O Q A) (K : KeyedGame Q A) (R : τ → τ → Prop)
    (x : Option K.Key × (τ × K.State)) (e : E)
    (h : ∀ k σ, ∀ y ∈ (OracleAdv.run (K.oracle k) (P.step x.2.1 e) σ).support, R x.2.1 y.1.1)
    (r : _ × O) (hr : IsOutcome ((P.sys K).step x e) r) : R x.2.1 r.1.2.1 := by
  have hsome : ∀ k (t : τ × K.State), (∀ k σ, ∀ y ∈ (OracleAdv.run (K.oracle k)
      (P.step t.1 e) σ).support, R t.1 y.1.1) → ∀ r,
      IsOutcome ((P.sys K).step (some k, t) e) r → R t.1 r.1.2.1 := by
    intro k t ht r hr
    rw [OProt.sys_step_some] at hr
    obtain ⟨p, hp, rfl⟩ := isOutcome_map_iff.1 hr
    obtain ⟨y, hy, rfl⟩ := isOutcome_map_iff.1 hp
    exact ht k t.2 y (mem_support_of_isOutcome_liftPMF hy)
  obtain ⟨_ | k, t⟩ := x
  · rw [OProt.sys_step_none] at hr
    obtain ⟨k, -, hk⟩ := isOutcome_bind hr
    exact hsome k t h r hk
  · exact hsome k t h r hr

end Steps

section Ctx

variable {I : CvIface} {Q A : Type}

/-- A refused step of the system of the protocol of a context over a keyed game keeps the
configuration. -/
theorem CvCtx.sys_step_blocked (C : CvCtx I Q A) (K : KeyedGame Q A)
    (x : Option K.Key × (CvConf C.skel × K.State)) (a : CvCall I)
    (hb : C.skel.blocked x.2.1 a = true) (r : _ × CvOut I)
    (hr : IsOutcome ((C.prot.sys K).step x a) r) : r.1.2.1 = x.2.1 := by
  refine (OProt.sys_step_rel C.prot K (fun c c' => c' = c) x a (fun k σ y hy => ?_) r hr)
  rw [CvCtx.prot_step_blocked C x.2.1 a hb, OracleAdv.run_ret, PMF.support_pure] at hy
  rw [hy]

/-- An accepted step of the system of the protocol of a context over a keyed game marks the
called instance used. -/
theorem CvCtx.sys_step_used (C : CvCtx I Q A) (K : KeyedGame Q A)
    (x : Option K.Key × (CvConf C.skel × K.State)) (a : CvCall I)
    (hb : C.skel.blocked x.2.1 a = false) (r : _ × CvOut I)
    (hr : IsOutcome ((C.prot.sys K).step x a) r) :
    r.1.2.1.used = Function.update x.2.1.used a.1 (Function.update (x.2.1.used a.1) a.2.1 true) := by
  refine (OProt.sys_step_rel C.prot K
    (fun c c' => c'.used = Function.update c.used a.1 (Function.update (c.used a.1) a.2.1 true))
    x a (fun k σ y hy => ?_) r hr)
  rw [CvCtx.run_prot_step_unblocked _ C x.2.1 a hb σ, PMF.support_map] at hy
  obtain ⟨y', -, rfl⟩ := hy
  rfl

/-- **Event bound over a keyed game by instances.** If every accepted step of the instance
`⟨o, i⟩` of the system of the protocol of a context over `K`, from a state reached through states
whose configuration has not logged the event `e`, logs `e` with probability at most `εAt o i`, then
the run of every environment logs `e` with probability at most `∑' (o, i), εAt o i`. -/
theorem CvCtx.eventBound_of_instance_over (C : CvCtx I Q A) (K : KeyedGame Q A) (e : I.Ev)
    (εAt : (o : I.Orc) → I.Idx o → ℝ≥0∞)
    (h : ∀ (n : ℕ) (x : Option K.Key × (CvConf C.skel × K.State)) (a : CvCall I) (hp : Heap),
      (C.prot.sys K).ReachAt (fun x => C.skel.evBad e x.2.1) n x →
      C.skel.evBad e x.2.1 = false → C.skel.blocked x.2.1 a = false →
      prTrue (SPComp.bind ((C.prot.sys K).step x a) fun p =>
        SPComp.pure (C.skel.evBad e p.1.2.1)) hp ≤ εAt a.1 a.2.1)
    {ζ : Type} (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ) :
    prBad (C.prot.sys K) (fun x => C.skel.evBad e x.2.1) Z ≤
      ∑' x : (o : I.Orc) × I.Idx o, εAt x.1 x.2 := by
  let Φ : ℕ → Option K.Key × (CvConf C.skel × K.State) → ℝ≥0∞ := fun _ x =>
    ∑' y : (o : I.Orc) × I.Idx o, if x.2.1.used y.1 y.2 then 0 else εAt y.1 y.2
  let ε : ℕ → Option K.Key × (CvConf C.skel × K.State) → CvCall I → ℝ≥0∞ := fun _ x a =>
    if C.skel.blocked x.2.1 a then 0 else εAt a.1 a.2.1
  have hb := prBad_le_of_step_potential (C.prot.sys K) (fun x => C.skel.evBad e x.2.1) Z
    ((C.prot.sys K).ReachAt fun x => C.skel.evBad e x.2.1) ε Φ .init
    (by simp [CvGame.evBad, CvCtx.prot, OProt.sys, OProt.keyed, KeyedSys.lazy, CvGame.sys])
    (fun _ _ _ _ _ hk ht hp _ => .step hk ht hp)
    (fun k x a hp _ hk hx => by
      by_cases hbl : C.skel.blocked x.2.1 a = true
      · simp only [ε, hbl, ite_true]
        refine le_of_eq (prTrue_bind_pure_eq_zero_of_isOutcome _ _ _ fun r hr => ?_)
        rw [CvCtx.sys_step_blocked C K x a hbl r hr]
        exact hx
      · simp only [Bool.not_eq_true] at hbl
        simp only [ε, hbl, Bool.false_eq_true, ite_false]
        exact h k x a hp hk hx hbl)
    (fun k x a _ _ _ => by
      by_cases hbl : C.skel.blocked x.2.1 a = true
      · simp [ε, hbl]
      · have hu : x.2.1.used a.1 a.2.1 = false := by
          simp only [CvGame.blocked, Bool.or_eq_true] at hbl
          simpa using fun h' => hbl (Or.inl (Or.inl (Or.inr h')))
        simp only [ε, Φ, Bool.not_eq_true] at hbl ⊢
        simp only [hbl, Bool.false_eq_true, ite_false]
        refine le_trans (le_of_eq ?_) (ENNReal.le_tsum ⟨a.1, a.2.1⟩)
        simp [hu])
    (fun k x a p _ _ _ hp _ => by
      by_cases hbl : C.skel.blocked x.2.1 a = true
      · simp only [ε, Φ, hbl, ite_true, zero_add, CvCtx.sys_step_blocked C K x a hbl p hp, le_rfl]
      · simp only [Bool.not_eq_true] at hbl
        have hu : x.2.1.used a.1 a.2.1 = false := by
          simp only [CvGame.blocked, Bool.or_eq_false_iff] at hbl
          exact hbl.1.1.2
        simp only [ε, Φ, hbl, Bool.false_eq_true, ite_false, CvCtx.sys_step_used C K x a hbl p hp,
          used_update_sigma]
        conv_rhs => rw [ENNReal.tsum_eq_add_tsum_ite (⟨a.1, a.2.1⟩ : (o : I.Orc) × I.Idx o)]
        simp only [hu, Bool.false_eq_true, ↓reduceIte]
        refine add_le_add le_rfl (le_of_eq (tsum_congr fun y => ?_))
        by_cases hy : y = ⟨a.1, a.2.1⟩ <;> simp [hy])
  refine hb.trans (le_of_eq ?_)
  simp [Φ, CvCtx.prot, OProt.sys, OProt.keyed, KeyedSys.lazy, CvGame.sys]

end Ctx

section Sound

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}
variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **`insertEvent` over imports with the failure event lemma.** If every accepted step of the
instance `⟨o, i⟩` of the package returned by `insertEvent e c s p q` over the keyed game `K`, from
a state reached without the event `e`, logs `e` with probability at most `εAt o i`, then the
package and the returned package realize each other over `K` with bound
`∑' (o, i), εAt o i`. -/
theorem insertEventFel_sound_over {P P' : Pkg S Imp I} (e : S.EvName) (c : Exp S)
    (s : Option Site) (p q : Path) (hins : insertEvent e c s p q P = some P')
    (K : KeyedGame Imp.Q Imp.A) (εAt : (o : I.Orc) → I.Idx o → ℝ≥0∞)
    (h : ∀ (n : ℕ) (x : Option K.Key × (CvConf (P'.den ρ enc).skel × K.State)) (a : CvCall I)
      (hp : Heap),
      ((P'.den ρ enc).prot.sys K).ReachAt
        (fun x => (P'.den ρ enc).skel.evBad (enc.ev e []) x.2.1) n x →
      (P'.den ρ enc).skel.evBad (enc.ev e []) x.2.1 = false →
      (P'.den ρ enc).skel.blocked x.2.1 a = false →
      prTrue (SPComp.bind (((P'.den ρ enc).prot.sys K).step x a) fun r =>
        SPComp.pure ((P'.den ρ enc).skel.evBad (enc.ev e []) r.1.2.1)) hp ≤ εAt a.1 a.2.1) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ =>
      ∑' x : (o : I.Orc) × I.Idx o, εAt x.1 x.2 := fun ζ =>
  (insertEvent_sound_over ρ enc e c s p q hins K ζ).mono fun Z =>
    CvCtx.eventBound_of_instance_over (P'.den ρ enc) K (enc.ev e []) εAt h Z

end Sound

end CatCrypt.GameLang

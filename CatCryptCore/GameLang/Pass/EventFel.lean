/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Event
public import CatCryptCore.Crypto.PrBadFel

/-!
# The failure event lemma for `insertEvent`, with a bound per instance

CryptoVerif bounds the probability of an inserted event by a sum over the oracle instances of the
probability that the instance executes it. `CvGame.eventBound_of_instance` states this for a
game: when every answered call of the instance `O[ĩ]`, from a reachable configuration in which
the event `e` has not run, executes `e` with probability at most `εAt O ĩ`, the event bound of
`e` is `∑' (O, ĩ), εAt O ĩ`. Each instance answers at most once, so the potential is the sum of
`εAt` over the instances not yet used (`prBad_le_of_step_potential`).

`insertEventFel_sound` composes it with `insertEvent_sound`: a game and the game `insertEvent`
returns are indistinguishable with bound the sum over the instances.

## Main results

* `CvGame.eventBound_of_instance` — the event bound by the sum of the bounds per instance.
* `insertEventFel_sound` — the distance of `insertEvent` bounded by the sum over the instances.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {I : CvIface}

/-- The instances used after an answered call at the instance `⟨o, i⟩`: those used before and
`⟨o, i⟩`. -/
theorem used_update_sigma (u : (o : I.Orc) → I.Idx o → Bool) (o : I.Orc) (i : I.Idx o)
    (x : (o : I.Orc) × I.Idx o) :
    Function.update u o (Function.update (u o) i true) x.1 x.2 =
      (u x.1 x.2 || decide (x = ⟨o, i⟩)) := by
  rcases x with ⟨o', i'⟩
  by_cases ho : o' = o
  · subst ho
    by_cases hi : i' = i
    · subst hi
      simp
    · simp [hi]
  · simp [ho]

/-- **Event bound by instances.** If every answered call of the instance `⟨o, i⟩` of `G`, from
a configuration reached through configurations without the event `e` and without `e` in its log,
executes `e` with probability at most `εAt o i`, then `e` is executed with probability at most
`∑' (o, i), εAt o i`. -/
theorem CvGame.eventBound_of_instance (G : CvGame I) (e : I.Ev)
    (εAt : (o : I.Orc) → I.Idx o → ℝ≥0∞)
    (h : ∀ (k : ℕ) (c : CvConf G) (a : CvCall I) (hp : Heap),
      G.sys.ReachAt (G.evBad e) k c → G.evBad e c = false → G.blocked c a = false →
      prTrue (SPComp.bind (G.call c.st a.1 a.2.1 a.2.2) fun r => SPComp.pure (decide (e ∈ r.2.2)))
        hp ≤ εAt a.1 a.2.1) :
    CvEventBound G e fun _ _ => ∑' x : (o : I.Orc) × I.Idx o, εAt x.1 x.2 := by
  intro ζ Z
  let Φ : ℕ → CvConf G → ℝ≥0∞ := fun _ c =>
    ∑' x : (o : I.Orc) × I.Idx o, if c.used x.1 x.2 then 0 else εAt x.1 x.2
  let ε : ℕ → CvConf G → CvCall I → ℝ≥0∞ := fun _ c a =>
    if G.blocked c a then 0 else εAt a.1 a.2.1
  have hb := prBad_le_of_step_potential G.sys (G.evBad e) Z (G.sys.ReachAt (G.evBad e)) ε Φ
    .init (by simp [CvGame.evBad, CvGame.sys])
    (fun _ _ _ _ _ hk ht hp _ => .step hk ht hp)
    (fun k c a hp _ hk hc => by
      by_cases hbl : G.blocked c a = true
      · simp [ε, hbl, CvGame.sys, CvGame.kernel, SPComp.map, SPComp.pure_bind, CvGame.next,
          hc, prTrue_pure]
      · simp only [Bool.not_eq_true] at hbl
        have hlog : e ∉ c.log := by simpa [CvGame.evBad] using hc
        simp only [ε, hbl, Bool.false_eq_true, ite_false]
        refine le_trans (le_of_eq ?_) (h k c a hp hk hc hbl)
        simp [CvGame.sys, CvGame.kernel, hbl, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind,
          CvGame.next, CvGame.evBad, hlog])
    (fun k c a _ _ _ => by
      by_cases hbl : G.blocked c a = true
      · simp [ε, hbl]
      · have hu : c.used a.1 a.2.1 = false := by
          simp only [CvGame.blocked, Bool.or_eq_true] at hbl
          simpa using fun h' => hbl (Or.inl (Or.inl (Or.inr h')))
        simp only [ε, Φ, Bool.not_eq_true] at hbl ⊢
        simp only [hbl, Bool.false_eq_true, ite_false]
        refine le_trans (le_of_eq ?_) (ENNReal.le_tsum ⟨a.1, a.2.1⟩)
        simp [hu])
    (fun k c a p _ _ _ hp _ => by
      simp only [CvGame.sys, isOutcome_map_iff] at hp
      obtain ⟨r, hr, rfl⟩ := hp
      by_cases hbl : G.blocked c a = true
      · rw [CvGame.kernel_blocked G c a hbl, isOutcome_pure_iff] at hr
        subst hr
        simp [ε, Φ, hbl, CvGame.next]
      · simp only [Bool.not_eq_true] at hbl
        simp only [CvGame.kernel, hbl, Bool.false_eq_true, ite_false, isOutcome_map_iff] at hr
        obtain ⟨r', -, rfl⟩ := hr
        have hu : c.used a.1 a.2.1 = false := by
          simp only [CvGame.blocked, Bool.or_eq_false_iff] at hbl
          exact hbl.1.1.2
        simp only [ε, Φ, hbl, Bool.false_eq_true, ite_false, CvGame.next, used_update_sigma]
        conv_rhs => rw [ENNReal.tsum_eq_add_tsum_ite (⟨a.1, a.2.1⟩ : (o : I.Orc) × I.Idx o)]
        simp only [hu, Bool.false_eq_true, ↓reduceIte]
        refine add_le_add le_rfl (le_of_eq (tsum_congr fun x => ?_))
        by_cases hx : x = ⟨a.1, a.2.1⟩ <;> simp [hx])
  refine hb.trans (le_of_eq ?_)
  simp [Φ, CvGame.sys]

end CatCrypt.Crypto.CryptoVerifLogic

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {S : CvSig} {I : CvIface}

/-- **`insertEvent` with the failure event lemma.** If every answered call of the instance
`⟨o, i⟩` of the game returned by `insertEvent e c s p q`, from a reachable configuration in which
`e` has not run, executes `e` with probability at most `εAt o i`, then the game and the returned
game are indistinguishable with bound `∑' (o, i), εAt o i`. -/
theorem insertEventFel_sound (ρ : ParamVal) (enc : ExportEnc S I) {G G' : Game S I}
    (e : S.EvName) (c : Exp S) (s : Option Site) (p q : Path)
    (hins : insertEvent e c s p q G = some G') (εAt : (o : I.Orc) → I.Idx o → ℝ≥0∞)
    (h : ∀ (k : ℕ) (cf : CvConf (G'.game ρ enc)) (a : CvCall I) (hp : Heap),
      (G'.game ρ enc).sys.ReachAt ((G'.game ρ enc).evBad (enc.ev e [])) k cf →
      (G'.game ρ enc).evBad (enc.ev e []) cf = false → (G'.game ρ enc).blocked cf a = false →
      prTrue (SPComp.bind ((G'.game ρ enc).call cf.st a.1 a.2.1 a.2.2) fun r =>
        SPComp.pure (decide (enc.ev e [] ∈ r.2.2))) hp ≤ εAt a.1 a.2.1) :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ =>
      ∑' x : (o : I.Orc) × I.Idx o, εAt x.1 x.2 := fun ζ =>
  (insertEvent_sound ρ enc e c s p q hins ζ).mono fun Z =>
    (G'.game ρ enc).eventBound_of_instance (enc.ev e []) εAt h ζ Z

end CatCrypt.GameLang

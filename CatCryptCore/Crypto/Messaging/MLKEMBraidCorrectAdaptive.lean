/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.MLKEMBraidCorrectUpTo
public import CatCryptCore.Crypto.OracleAdversary

/-!
# Adaptive correctness of a sparse continuous key agreement and of the ML-KEM Braid

The correctness game of ADJKS Definition 3.1 and Figure 1 as an adaptive oracle game: an
oracle adversary chooses each send and each delivery after seeing the outputs of the earlier
ones, and wins when an assertion of Figure 1 fails.

* `SCKAOut` — the answer of the game to a query: the outputs of a send (epoch and key, message,
  `t_snd`), the outputs of a receive (epoch and key, `t_rcv`), or a refusal.
* `SCKADef.advStep C ρ c a` — one query `a` on the configuration `c` with the epoch coins `ρ`: a
  send of `P` uses the coin `ρ[t_cur P]` and is refused when that epoch has no coin; a delivery
  `Receive-P(n)` delivers the `n`-th recorded message of the peer, in any order and with
  replay, and is refused when that message was not sent, so no message is injected.
* `SCKADef.adaptiveGame C n A`, `SCKADef.adaptiveAdv C n A` — the game draws the initial key
  and `n` epoch coins and runs `A` against `advStep`; the advantage is the probability that an
  assertion fails. The coin of epoch `t` is used only by the sends at epoch `t`, so drawing the
  coins at the start gives the same game as drawing each at the first send of its epoch.

## Main results

* `SCKADef.adaptiveAdv_le_of_inv` — an invariant of the configurations that holds initially,
  is kept by every query and implies the assertions, on a set `G` of epoch coins, bounds the
  advantage by the probability of the coins outside `G`.
* `SCKADef.adaptiveAdv_eq_zero_of_correct` — a perfectly correct SCKA has adaptive advantage
  `0` against every adversary.
* `mlkemBraid_adaptiveAdv_le` — under the split law and `δ`-correctness of the incremental KEM,
  the ML-KEM Braid has adaptive advantage at most `n · δ` over `n` epochs against every
  adversary. On epoch coins at which decapsulation is correct, every query keeps the invariant
  `BraidInvCo`, whatever the schedule; the union bound over the epoch coins bounds the rest.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Crypto
open scoped ENNReal

/-- The answer of the adaptive correctness game to a query. -/
inductive SCKAOut (Msg Key : Type)
  /-- The outputs of a send: epoch and key or `none`, the message, `t_snd`. -/
  | sent (o : Option (ℕ × Key)) (m : Msg) (tsnd : ℕ)
  /-- The outputs of a receive: epoch and key or `none`, `t_rcv`. -/
  | recvd (o : Option (ℕ × Key)) (trcv : ℕ)
  /-- A refused query: a send at an epoch without coin, or a delivery of a message not sent. -/
  | refused

namespace SCKADef

variable {IK St Msg Key Co : Type} [DecidableEq Key] (C : SCKADef IK St Msg Key Co)

/-- One query of the adaptive correctness game on the configuration `c` with the epoch coins
`ρ`: a send of `P` uses the coin `ρ[t_cur P]` and is refused when that epoch has no coin; a
delivery `Receive-P(n)` of the `n`-th recorded message of the peer is a step of Figure 1, which
leaves `c` unchanged when that message was not sent. -/
def advStep (ρ : List Co) (c : SCKAConf St Msg Key) :
    SCKAAct Unit → SCKAOut Msg Key × SCKAConf St Msg Key
  | .send P _ =>
    match ρ[c.tcur P]? with
    | none => (.refused, c)
    | some r =>
      let o := C.send P (c.st P) r
      (.sent o.1 o.2.1 o.2.2.1, C.step c (.send P r))
  | .recv P n =>
    let out : SCKAOut Msg Key :=
      match msgAt (c.msgs P.other) n with
      | none => .refused
      | some (m, _) =>
        let o := C.recv P (c.st P) m
        .recvd o.1 o.2.1
    (out, C.step c (.recv P n))

/-- The oracle of the adaptive correctness game with the epoch coins `ρ`. -/
noncomputable def advOracle (ρ : List Co) (c : SCKAConf St Msg Key) (a : SCKAAct Unit) :
    PMF (SCKAOut Msg Key × SCKAConf St Msg Key) :=
  PMF.pure (C.advStep ρ c a)

/-- **The adaptive correctness game** (ADJKS Definition 3.1): draw the initial key and `n`
epoch coins, run the adversary `A` against `advOracle`, and output whether every assertion of
Figure 1 has held. -/
noncomputable def adaptiveGame {α : Type} (n : ℕ)
    (A : OracleAdv (SCKAAct Unit) (SCKAOut Msg Key) α) : PMF Bool :=
  C.keyGen.bind fun ik => (C.epochCoins n).bind fun ρ =>
    (OracleAdv.run (C.advOracle ρ) A (C.initConf ik)).map fun x => x.2.ok

/-- The advantage of `A` in the adaptive correctness game over `n` epochs: the probability that
an assertion of Figure 1 fails. -/
noncomputable def adaptiveAdv {α : Type} (n : ℕ)
    (A : OracleAdv (SCKAAct Unit) (SCKAOut Msg Key) α) : ℝ≥0∞ :=
  C.adaptiveGame n A false

/-- **The adaptive advantage by an invariant**: if, for the epoch coins in `G`, an invariant of
the configurations holds initially, is kept by every query and implies the assertions, then
the adaptive advantage is at most the probability of the epoch coins outside `G`. -/
theorem adaptiveAdv_le_of_inv {α : Type} (n : ℕ)
    (A : OracleAdv (SCKAAct Unit) (SCKAOut Msg Key) α) (G : Set (List Co))
    (Inv : List Co → SCKAConf St Msg Key → Prop)
    (hinit : ∀ ρ ∈ G, ∀ ik, Inv ρ (C.initConf ik))
    (hstep : ∀ ρ ∈ G, ∀ c a, Inv ρ c → Inv ρ (C.advStep ρ c a).2)
    (hok : ∀ ρ ∈ G, ∀ c, Inv ρ c → c.ok = true) :
    C.adaptiveAdv n A ≤ (C.epochCoins n).toOuterMeasure Gᶜ := by
  have hin : ∀ ik, ((C.epochCoins n).bind fun ρ =>
      (OracleAdv.run (C.advOracle ρ) A (C.initConf ik)).map fun x => x.2.ok) false ≤
      (C.epochCoins n).toOuterMeasure Gᶜ := by
    intro ik
    rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
    refine ENNReal.tsum_le_tsum fun ρ => ?_
    by_cases hρ : ρ ∈ G
    · have hzero : ((OracleAdv.run (C.advOracle ρ) A (C.initConf ik)).map
          fun x => x.2.ok) false = 0 := by
        rw [PMF.apply_eq_zero_iff, PMF.support_map]
        rintro ⟨x, hx, hxf⟩
        have hinv := OracleAdv.run_support_inv (C.advOracle ρ) (Inv ρ)
          (fun c a y hc hy => by
            rw [advOracle, PMF.support_pure, Set.mem_singleton_iff] at hy
            subst hy
            exact hstep ρ hρ c a hc) A _ (hinit ρ hρ ik) x hx
        simp [hok ρ hρ _ hinv] at hxf
      simp [hzero]
    · simp only [Set.indicator, Set.mem_compl_iff, hρ, not_false_eq_true, ite_true]
      exact mul_le_of_le_one_right' (PMF.coe_le_one _ _)
  rw [adaptiveAdv, adaptiveGame, PMF.bind_apply]
  calc ∑' ik, C.keyGen ik * _ ≤ ∑' ik, C.keyGen ik * (C.epochCoins n).toOuterMeasure Gᶜ :=
        ENNReal.tsum_le_tsum fun ik => mul_le_mul_of_nonneg_left (hin ik) zero_le
    _ = (C.epochCoins n).toOuterMeasure Gᶜ := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Perfect correctness against adaptive adversaries**: a perfectly correct SCKA has adaptive
advantage `0` over any number of epochs against every adversary. -/
theorem adaptiveAdv_eq_zero_of_correct (h : C.Correct) {α : Type} (n : ℕ)
    (A : OracleAdv (SCKAAct Unit) (SCKAOut Msg Key) α) : C.adaptiveAdv n A = 0 := by
  refine le_antisymm (le_trans (C.adaptiveAdv_le_of_inv n A Set.univ
    (fun _ c => ∃ ik acts, c = C.run ik acts) ?_ ?_ ?_) (by simp)) zero_le
  · exact fun _ _ ik => ⟨ik, [], rfl⟩
  · rintro ρ - c a ⟨ik, acts, rfl⟩
    cases a with
    | send P u =>
      cases hr : ρ[(C.run ik acts).tcur P]? with
      | none => exact ⟨ik, acts, by simp [advStep, hr]⟩
      | some r => exact ⟨ik, acts ++ [.send P r], by
          simp only [run] at hr
          simp [advStep, hr, run]⟩
    | recv P m => exact ⟨ik, acts ++ [.recv P m], by simp [advStep, run]⟩
  · rintro ρ - c ⟨ik, acts, rfl⟩
    exact h ik acts

end SCKADef

variable {KC EC DK ES SS W Ch Key : Type}

/-- **Adaptive `δ`-correctness of the ML-KEM Braid**: under the split law and `δ`-correctness of
the incremental KEM, every adversary that chooses each send and delivery after seeing the
outputs of the earlier ones makes an assertion of Figure 1 fail with probability at most
`n · δ` over `n` epochs. On epoch coins at which decapsulation is correct every query keeps
`BraidInvCo`, and the union bound over the epoch coins bounds the rest. -/
theorem mlkemBraid_adaptiveAdv_le [Inhabited Key] [DecidableEq Key]
    {K : IncrKEM KC EC DK ES SS W} (E : ErasureCode W Ch) (kdf : SS → ℕ → Key)
    (hs : K.SplitLaw) {δ : ℝ≥0∞} (hc : K.CorrectUpTo δ) (n : ℕ) {α : Type}
    (A : OracleAdv (SCKAAct Unit) (SCKAOut (BraidMsg Ch) Key) α) :
    (mlkemBraid K E kdf).adaptiveAdv n A ≤ n * δ := by
  refine le_trans ((mlkemBraid K E kdf).adaptiveAdv_le_of_inv n A
    {ρ | ∀ x ∈ ρ, K.GoodCoins x} (fun ρ c => BraidInvCo K E kdf ρ c) ?_ ?_ ?_) ?_
  · exact fun ρ _ _ => braidInvCo_init ρ
  · intro ρ hρ c a hinv
    cases a with
    | send P u =>
      cases hr : ρ[c.tcur P]? with
      | none => simpa [SCKADef.advStep, hr] using hinv
      | some r =>
        simpa [SCKADef.advStep, hr] using
          braidInvCo_send hs hinv P hr (hρ r (List.mem_of_getElem? hr))
    | recv P m => simpa [SCKADef.advStep] using braidInvCo_recv hinv P m
  · intro ρ _ c hinv
    exact hinv.1.choose_spec.1
  · refine le_trans (MeasureTheory.measure_mono ?_)
      ((mlkemBraid K E kdf).epochCoins_exists_le {x | ¬ K.GoodCoins x} hc n)
    intro ρ hρ
    simpa using hρ

end CatCrypt.Crypto.Messaging

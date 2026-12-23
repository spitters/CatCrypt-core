/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SigGameStrat
public import CatCryptCore.Quantum.QSysIndep
public import CatCryptCore.Quantum.QROM.FSAbortsLazy

/-!
# Coins drawn before the run and lazy sampling for challengers of strategies

A classical challenger of the QROM interface with a trivial private register runs a strategy on
the environment register (`cloop`). This file has two facts about such challengers whose
fresh signing rounds draw coins.

The first is the one-call presample lemma `cloop_presample`: if a challenger draws coins at one
activation only (a *hit*), after which its state is *dead* and never hits again, the run is the
average over coins drawn before the run of the runs that answer the hit on those coins. Its
instance at the signers of `signerRound` is `viewAcc_ansSys_presample`, stated for the
challenger `ansSys` whose fresh round draws coins `ω` and answers `ans s y ω` at the state `s`
and the message `y`. The challenger `hybSys` with call-indexed answers (the call with `r` calls
left answers `out r`) is an instance; `viewAcc_hybSys_presample` draws the coins of the call
with `r₀` calls left before the run.

The second is the lazy-sampling lemma `viewAcc_coinSys_eq_avg_tabSys`: the challenger with fresh
coins `coinSys`, which draws the coins of a message at its first fresh round and answers a
repeated round from its record, has the acceptance probability of the challenger `tabSys` of a
uniform coin table, for every strategy. The proof draws the coins of the messages one at a time
before the run (`viewAcc_tabAns_insert`).

## Main definitions

* `ansStep`, `ansSys` — the challenger whose fresh round draws coins and answers `ans s y ω`
* `hybStep`, `hybSys` — the challenger with call-indexed answers
* `tabSys` — the challenger whose fresh round at `y` answers on the coins `R y` of a table

## Main results

* `viewAcc_le_one` — an acceptance probability is at most one
* `prTrue_sampleLaw_bind` — the readout after a classical law is the average of the readouts
* `cloop_presample` — the coins of the hit drawn before the run
* `viewAcc_ansSys_presample`, `viewAcc_hybSys_presample` — its instances at signers
* `viewAcc_coinSys_eq_avg_tabSys` — lazy sampling: fresh coins against a uniform coin table
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM
open _root_.Quantum

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## Readouts -/

section Readout

/-- An acceptance probability is at most one. -/
theorem viewAcc_le_one {H τ ζ E O : Type} [Fintype H] [DecidableEq H] {d : ℕ}
    (S : QSys H τ E O d) (G : QStratAcc ζ E O d) : viewAcc S G ≤ 1 :=
  prTrue_Q_le_one _ _

/-- The readout after a classical law is the average of the readouts of the continuations. -/
theorem prTrue_sampleLaw_bind {d : ℕ} {W : Type} [Fintype W] (μ : W → ℝ≥0) (hμ : ∑ w, μ w = 1)
    (f : W → CPComp d Bool) (ρ : DensityMatrix d) :
    (CPComp.qbind (sampleLaw μ hμ) f).prTrue ρ = ∑ w, (μ w : ℝ≥0∞) * (f w).prTrue ρ := by
  rw [← CPComp.bind_eq_qbind, CPComp.prTrue_bind, tsum_fintype]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h : ((CPComp.toQComp (sampleLaw μ hμ)).branch w) ρ.val =
      (((μ w : ℝ) : ℂ)) • ρ.val := sampleLaw_branch μ hμ w ρ.val
  rw [h, map_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  rfl

end Readout

/-! ## One draw before the run -/

section Presample

variable {τ ζ E O W : Type} [Fintype W] {d : ℕ}

omit [Fintype W] in
/-- From a dead state the run with the answers on pre-drawn coins is the run of the
challenger: dead states step alike and stay dead. -/
theorem cloop_dead (st : τ → E → CPComp d (τ × O)) (st' : W → τ → E → CPComp d (τ × O))
    (dead : τ → Prop)
    (hdead : ∀ t, dead t → ∀ e ω (K K' : τ × O → CPComp d (ζ × τ)),
      (∀ p, dead p.1 → K p = K' p) → CPComp.qbind (st' ω t e) K = CPComp.qbind (st t e) K')
    (Z : QStrat ζ E O d) :
    ∀ n z t, dead t → ∀ ω, cloop (st' ω) Z n (z, t) = cloop st Z n (z, t) := by
  intro n
  induction n with
  | zero => intro z t _ ω; rfl
  | succ n ih =>
    intro z t ht ω
    simp only [cloop]
    refine congrArg (CPComp.qbind _) (funext fun x => ?_)
    exact hdead t ht x.2 ω _ _ fun p hp =>
      congrArg (CPComp.qbind _) (funext fun z' => ih z' p.1 hp ω)

/-- **One draw before the run.** A challenger `st` whose step at a hit draws coins from `μ`,
and the challengers `st' ω` that answer the hit on the coin `ω`: if every step of `st` is the
average of the steps of `st' ω` with continuations given on pre-drawn coins (`hstep`), and
dead states step alike and stay dead (`hdead`), the run of `st` is the average of the runs of
`st' ω`. -/
theorem cloop_presample (μ : W → ℝ≥0) (hμ : ∑ w, μ w = 1) (st : τ → E → CPComp d (τ × O))
    (st' : W → τ → E → CPComp d (τ × O)) (dead : τ → Prop)
    (hdead : ∀ t, dead t → ∀ e ω (K K' : τ × O → CPComp d (ζ × τ)),
      (∀ p, dead p.1 → K p = K' p) → CPComp.qbind (st' ω t e) K = CPComp.qbind (st t e) K')
    (hstep : ∀ t e (K : τ × O → CPComp d (ζ × τ)) (K' : W → τ × O → CPComp d (ζ × τ)),
      (∀ p, K p = (sampleLaw μ hμ).bind fun ω => K' ω p) →
      (∀ p, dead p.1 → ∀ ω, K' ω p = K p) →
      CPComp.qbind (st t e) K = (sampleLaw μ hμ).bind fun ω => CPComp.qbind (st' ω t e) (K' ω))
    (Z : QStrat ζ E O d) :
    ∀ n z t, cloop st Z n (z, t) = (sampleLaw μ hμ).bind fun ω => cloop (st' ω) Z n (z, t) := by
  intro n
  induction n with
  | zero => intro z t; exact (sampleLaw_bind_const μ hμ _).symm
  | succ n ih =>
    intro z t
    have hc : ((sampleLaw μ hμ).bind fun ω => cloop (st' ω) Z (n + 1) (z, t)) =
        CPComp.qbind (Z.next z) fun x => (sampleLaw μ hμ).bind fun ω =>
          CPComp.qbind (st' ω t x.2) fun p => CPComp.qbind (Z.obs x.1 p.2) fun z' =>
            cloop (st' ω) Z n (z', p.1) := by
      simp only [cloop, CPComp.qbind]
      exact sampleLaw_bind_comm μ hμ _ _
    rw [hc, cloop]
    refine congrArg (CPComp.qbind _) (funext fun x => ?_)
    refine hstep t x.2 _ _ (fun p => ?_) (fun p hp ω => ?_)
    · simp only [ih]
      simp only [CPComp.qbind]
      exact (sampleLaw_bind_comm μ hμ _ _).symm
    · exact congrArg (CPComp.qbind _) (funext fun z' =>
        cloop_dead st st' dead hdead Z n z' p.1 hp ω)

end Presample

/-! ## Signers whose fresh rounds draw coins -/

section Ans

variable {m n w c a T : ℕ} [NeZero n] {Msg β Co ζ : Type} [Fintype Co] [Nonempty Co]

/-- One activation of the challenger at the oracle `H` and the state `s`: a query applies the
standard oracle of `H`; a fresh round with message `y` draws coins `ω` uniformly and answers
`ans s y ω`. -/
def ansStep (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option β ≃ Fin a)
    (ans : SignerState c a → Fin c → Co → Option β) (s : SignerState c a) :
    QROMEvent c → CPComp (m * n * w) (SignerState c a × QROMOut a)
  | .query => CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ => CPComp.qpure (s, .done)
  | .round y => signerRound eQ eA
      (fun _ f => (sampleLaw (cardLaw Co) (cardLaw_sum Co)).bind fun ω =>
        CPComp.qpure ((f (ans s y ω)).1, QROMOut.answer (f (ans s y ω)).2))
      (fun r => CPComp.qpure (r.1, QROMOut.answer r.2)) none s y

/-- **The challenger with state-dependent answers**: the record of the answered messages and the
number `k` of signing calls left as classical state, and the step `ansStep`. -/
def ansSys (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option β ≃ Fin a)
    (ans : SignerState c a → Fin c → Co → Option β) (k : ℕ) :
    QSys Unit (SignerState c a) (QROMEvent c) (QROMOut a) (m * n * w) where
  init := ((fun _ => none), k)
  initReg := ()
  step s e := relabel (Equiv.prodPUnit _).symm (ansStep (w := w) H eQ eA ans s e)

/-- A recorded round is answered from the record. -/
theorem ansStep_round_some (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option β ≃ Fin a) (ans : SignerState c a → Fin c → Co → Option β)
    (s : SignerState c a) (y : Fin c) (b : Fin a) (h : s.1 y = some b) :
    ansStep (w := w) H eQ eA ans s (.round y) = CPComp.qpure (s, .answer b) := by
  simp [ansStep, signerRound, h]

/-- A round after the last signing call is answered by `none`. -/
theorem ansStep_round_zero (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option β ≃ Fin a) (ans : SignerState c a → Fin c → Co → Option β)
    (s : SignerState c a) (y : Fin c) (h : s.1 y = none) (h0 : s.2 = 0) :
    ansStep (w := w) H eQ eA ans s (.round y) = CPComp.qpure (s, .answer (eA none)) := by
  simp [ansStep, signerRound, h, h0]

/-- A fresh round draws coins, records its answer and decrements the number of calls left. -/
theorem ansStep_round_fresh (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option β ≃ Fin a) (ans : SignerState c a → Fin c → Co → Option β)
    (s : SignerState c a) (y : Fin c) (h : s.1 y = none) (h0 : s.2 ≠ 0) :
    ansStep (w := w) H eQ eA ans s (.round y) =
      (sampleLaw (cardLaw Co) (cardLaw_sum Co)).bind fun ω =>
        CPComp.qpure (((Function.update s.1 y (some (eA (ans s y ω))), s.2 - 1),
          QROMOut.answer (eA (ans s y ω)))) := by
  simp [ansStep, signerRound, h, h0]

variable (hit : SignerState c a → Fin c → Prop) (dead : SignerState c a → Prop)

/-- Dead states step alike under the answers `ans' ω` and `ans`, and stay dead. -/
theorem ansStep_dead (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option β ≃ Fin a)
    (ans : SignerState c a → Fin c → Co → Option β)
    (ans' : Co → SignerState c a → Fin c → Co → Option β)
    (ha : ∀ s y, s.1 y = none → s.2 ≠ 0 → ¬ hit s y → ∀ ω ω', ans' ω s y ω' = ans s y ω')
    (hd : ∀ s y, dead s → s.1 y = none → s.2 ≠ 0 →
      ¬ hit s y ∧ ∀ b, dead (Function.update s.1 y (some b), s.2 - 1))
    {X : Type} (t : SignerState c a) (ht : dead t) (e : QROMEvent c) (ω : Co)
    (K K' : SignerState c a × QROMOut a → CPComp (m * n * w) X)
    (hK : ∀ p, dead p.1 → K p = K' p) :
    CPComp.qbind (ansStep (w := w) H eQ eA (ans' ω) t e) K =
      CPComp.qbind (ansStep (w := w) H eQ eA ans t e) K' := by
  cases e with
  | query =>
    simp only [ansStep, CPComp.qbind_assoc, CPComp.qpure_qbind, hK (t, QROMOut.done) ht]
  | round y =>
    rcases hy : t.1 y with _ | b
    · by_cases h0 : t.2 = 0
      · rw [ansStep_round_zero H eQ eA _ t y hy h0, ansStep_round_zero H eQ eA _ t y hy h0,
          CPComp.qpure_qbind, CPComp.qpure_qbind]
        exact hK _ ht
      · obtain ⟨hh, hdd⟩ := hd t y ht hy h0
        rw [ansStep_round_fresh H eQ eA _ t y hy h0, ansStep_round_fresh H eQ eA _ t y hy h0]
        simp only [ha t y hy h0 hh]
        simp only [CPComp.qbind, SubInstrument.bind_assoc]
        refine congrArg _ (funext fun a => ?_)
        exact (CPComp.qpure_qbind _ _).trans ((hK _ (hdd _)).trans (CPComp.qpure_qbind _ _).symm)
    · rw [ansStep_round_some H eQ eA _ t y b hy, ansStep_round_some H eQ eA _ t y b hy,
        CPComp.qpure_qbind, CPComp.qpure_qbind]
      exact hK _ ht

/-- At every state the step under `ans` is the average over pre-drawn coins `ω` of the step
under `ans' ω`: a hit draws its coins before the run and leaves a dead state. -/
theorem ansStep_hit (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option β ≃ Fin a)
    (ans : SignerState c a → Fin c → Co → Option β)
    (ans' : Co → SignerState c a → Fin c → Co → Option β)
    (ha : ∀ s y, s.1 y = none → s.2 ≠ 0 → ¬ hit s y → ∀ ω ω', ans' ω s y ω' = ans s y ω')
    (hb : ∀ s y, s.1 y = none → s.2 ≠ 0 → hit s y → ∀ ω ω', ans' ω s y ω' = ans s y ω)
    (hc : ∀ s y, s.1 y = none → s.2 ≠ 0 → hit s y →
      ∀ b, dead (Function.update s.1 y (some b), s.2 - 1))
    {X : Type} (t : SignerState c a) (e : QROMEvent c)
    (K : SignerState c a × QROMOut a → CPComp (m * n * w) X)
    (K' : Co → SignerState c a × QROMOut a → CPComp (m * n * w) X)
    (hK : ∀ p, K p = (sampleLaw (cardLaw Co) (cardLaw_sum Co)).bind fun ω => K' ω p)
    (hK' : ∀ p, dead p.1 → ∀ ω, K' ω p = K p) :
    CPComp.qbind (ansStep (w := w) H eQ eA ans t e) K =
      (sampleLaw (cardLaw Co) (cardLaw_sum Co)).bind fun ω =>
        CPComp.qbind (ansStep (w := w) H eQ eA (ans' ω) t e) (K' ω) := by
  cases e with
  | query =>
    simp only [ansStep, CPComp.qbind_assoc, CPComp.qpure_qbind, hK (t, QROMOut.done)]
    exact (sampleLaw_bind_comm _ _ _ _).symm
  | round y =>
    rcases hy : t.1 y with _ | b
    · by_cases h0 : t.2 = 0
      · simp only [ansStep_round_zero H eQ eA _ t y hy h0, CPComp.qpure_qbind]
        exact hK _
      · by_cases hh : hit t y
        · rw [ansStep_round_fresh H eQ eA _ t y hy h0]
          simp only [ansStep_round_fresh H eQ eA _ t y hy h0, hb t y hy h0 hh]
          simp only [CPComp.qbind, SubInstrument.bind_assoc, sampleLaw_bind_const]
          refine congrArg _ (funext fun ω => ?_)
          exact (CPComp.qpure_qbind _ _).trans
            ((hK' _ (hc t y hy h0 hh _) ω).symm.trans (CPComp.qpure_qbind _ _).symm)
        · rw [ansStep_round_fresh H eQ eA _ t y hy h0]
          simp only [ansStep_round_fresh H eQ eA _ t y hy h0, ha t y hy h0 hh]
          simp only [CPComp.qbind, SubInstrument.bind_assoc]
          have h1 : ∀ ω', SubInstrument.bind (CPComp.qpure ((Function.update t.1 y
              (some (eA (ans t y ω'))), t.2 - 1), QROMOut.answer (eA (ans t y ω')))) K =
              (sampleLaw (cardLaw Co) (cardLaw_sum Co)).bind fun ω =>
                SubInstrument.bind (CPComp.qpure ((Function.update t.1 y
                  (some (eA (ans t y ω'))), t.2 - 1), QROMOut.answer (eA (ans t y ω')))) (K' ω) :=
            fun ω' => (CPComp.qpure_qbind _ _).trans ((hK _).trans
              (congrArg _ (funext fun ω => (CPComp.qpure_qbind _ _).symm)))
          simp only [h1]
          exact sampleLaw_bind_comm (cardLaw Co) (cardLaw_sum Co) _ _
    · simp only [ansStep_round_some H eQ eA _ t y b hy, CPComp.qpure_qbind]
      exact hK _

/-- **Coins drawn before the run, at signers.** If the answers `ans' ω` agree with `ans` off
the hits, answer a hit on the pre-drawn coin `ω`, a fresh hit leaves a dead state, and dead
states never hit and stay dead, the acceptance probability against `ansSys ans` is the average
over `ω` of the acceptance probabilities against `ansSys (ans' ω)`. -/
theorem viewAcc_ansSys_presample (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option β ≃ Fin a) (ans : SignerState c a → Fin c → Co → Option β)
    (ans' : Co → SignerState c a → Fin c → Co → Option β)
    (ha : ∀ s y, s.1 y = none → s.2 ≠ 0 → ¬ hit s y → ∀ ω ω', ans' ω s y ω' = ans s y ω')
    (hb : ∀ s y, s.1 y = none → s.2 ≠ 0 → hit s y → ∀ ω ω', ans' ω s y ω' = ans s y ω)
    (hc : ∀ s y, s.1 y = none → s.2 ≠ 0 → hit s y →
      ∀ b, dead (Function.update s.1 y (some b), s.2 - 1))
    (hd : ∀ s y, dead s → s.1 y = none → s.2 ≠ 0 →
      ¬ hit s y ∧ ∀ b, dead (Function.update s.1 y (some b), s.2 - 1))
    (k : ℕ) (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    viewAcc (ansSys (w := w) H eQ eA ans k) G =
      ∑ ω, (cardLaw Co ω : ℝ≥0∞) * viewAcc (ansSys (w := w) H eQ eA (ans' ω) k) G := by
  have hloop := cloop_presample (cardLaw Co) (cardLaw_sum Co) (ansStep (w := w) H eQ eA ans)
    (fun ω => ansStep (w := w) H eQ eA (ans' ω)) dead
    (fun t ht e ω K K' hK => ansStep_dead hit dead H eQ eA ans ans' ha hd t ht e ω K K' hK)
    (fun t e K K' hK hK' => ansStep_hit hit dead H eQ eA ans ans' ha hb hc t e K K' hK hK')
    G.strat G.strat.rounds G.strat.init ((fun _ => none), k)
  have hq : ∀ s : SignerState c a → Fin c → Co → Option β,
      qview (ansSys (w := w) H eQ eA s k) G.strat =
        CPComp.qbind (cloop (ansStep (w := w) H eQ eA s) G.strat G.strat.rounds
          (G.strat.init, ((fun _ => none), k))) fun c => CPComp.qpure c.1 := fun s =>
    qview_eq_cloop (ansSys (w := w) H eQ eA s k) (ansStep (w := w) H eQ eA s) (fun _ _ => rfl)
      G.strat
  unfold viewAcc
  simp only [hq]
  rw [hloop, ← prTrue_sampleLaw_bind (cardLaw Co) (cardLaw_sum Co)]
  simp only [CPComp.qbind, SubInstrument.bind_assoc]

end Ans

/-! ## Call-indexed answers -/

section Hyb

variable {m n w c a T : ℕ} [NeZero n] {Msg β Co ζ : Type} [Fintype Co] [Nonempty Co]

/-- One activation of the challenger with call-indexed answers at the oracle `H` and the state
`s`: a query applies the standard oracle of `H`; a fresh round with `s.2` signing calls left
draws coins `ω` uniformly and answers `out s.2 μ ω`. -/
def hybStep (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option β ≃ Fin a)
    (out : ℕ → Msg → Co → Option β) (s : SignerState c a) :
    QROMEvent c → CPComp (m * n * w) (SignerState c a × QROMOut a) :=
  ansStep H eQ eA (fun s y ω => out s.2 (eQ.symm y).1 ω) s

/-- **The challenger with call-indexed answers**: the record of the answered messages and the
number `k` of signing calls left as classical state, and the step `hybStep`. -/
def hybSys (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option β ≃ Fin a)
    (out : ℕ → Msg → Co → Option β) (k : ℕ) :
    QSys Unit (SignerState c a) (QROMEvent c) (QROMOut a) (m * n * w) :=
  ansSys H eQ eA (fun s y ω => out s.2 (eQ.symm y).1 ω) k

/-- **Coins drawn before the run.** The acceptance probability against the challenger is the
average over coins `ω` of the acceptance probability against the challenger whose call with
`r₀` calls left answers `out r₀ μ ω` without drawing. The call with `r₀` calls left happens
at most once, since the number of calls left only decreases. -/
theorem viewAcc_hybSys_presample (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option β ≃ Fin a) (out : ℕ → Msg → Co → Option β) (k r₀ : ℕ)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    viewAcc (hybSys (w := w) H eQ eA out k) G =
      ∑ ω, (cardLaw Co ω : ℝ≥0∞) *
        viewAcc (hybSys (w := w) H eQ eA (Function.update out r₀ fun μ _ => out r₀ μ ω) k) G :=
  viewAcc_ansSys_presample (fun s _ => s.2 = r₀) (fun s => s.2 < r₀) H eQ eA _ _
    (fun s y _ _ hh ω ω' => by simp_all) (fun s y _ _ hh ω ω' => by grind)
    (fun s y _ h0 hh b => by grind) (fun s y hs _ h0 => ⟨by grind, fun b => by grind⟩) k G

end Hyb

/-! ## Lazy sampling of a coin table -/

section Lazy

variable {m n w c a T : ℕ} [NeZero n] {Msg β Co ζ : Type} [Fintype Co] [Nonempty Co]

/-- The answers with the coins of the messages of `S` taken from the table `R` and fresh coins
elsewhere. -/
def tabAns (eQ : Msg × Fin T ≃ Fin c) (out : Msg → Co → Option β) (S : Finset (Fin c))
    (R : Fin c → Co) : SignerState c a → Fin c → Co → Option β :=
  fun _ y ω => out (eQ.symm y).1 (if y ∈ S then R y else ω)

/-- **The challenger of a coin table**: a fresh round with message `y` answers `out μ (R y)`. -/
def tabSys (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option β ≃ Fin a)
    (out : Msg → Co → Option β) (R : Fin c → Co) (k : ℕ) :
    QSys Unit (SignerState c a) (QROMEvent c) (QROMOut a) (m * n * w) :=
  ansSys H eQ eA (fun _ y (_ : Co) => out (eQ.symm y).1 (R y)) k

/-- Taking the coins of one more message `y₀` from the table: the challenger with the coins of
`S` from `R` is the average over `ω` of the challenger with the coins of `insert y₀ S` from
`R` updated at `y₀` to `ω`. -/
theorem viewAcc_tabAns_insert (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option β ≃ Fin a) (out : Msg → Co → Option β) (S : Finset (Fin c)) (y₀ : Fin c)
    (hy₀ : y₀ ∉ S) (R : Fin c → Co) (k : ℕ)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    viewAcc (ansSys (w := w) H eQ eA (tabAns eQ out S R) k) G =
      ∑ ω, (cardLaw Co ω : ℝ≥0∞) *
        viewAcc (ansSys (w := w) H eQ eA (tabAns eQ out (insert y₀ S)
          (Function.update R y₀ ω)) k) G :=
  viewAcc_ansSys_presample (fun _ y => y = y₀) (fun s => s.1 y₀ ≠ none) H eQ eA _ _
    (fun s y _ _ hh ω ω' => by grind [tabAns]) (fun s y _ _ hh ω ω' => by grind [tabAns])
    (fun s y _ h0 hh b => by grind) (fun s y hs hy h0 => ⟨by grind, fun b => by grind⟩) k G

/-- Updating a uniform table at one entry to a uniform value keeps it uniform. -/
theorem sum_cardLaw_update (y₀ : Fin c) (F : (Fin c → Co) → ℝ≥0∞) :
    ∑ R, (cardLaw (Fin c → Co) R : ℝ≥0∞) *
        ∑ ω, (cardLaw Co ω : ℝ≥0∞) * F (Function.update R y₀ ω) =
      ∑ R, (cardLaw (Fin c → Co) R : ℝ≥0∞) * F R := by
  have hN : (Fintype.card Co : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hNt : (Fintype.card Co : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hc : ∀ ω : Co, (cardLaw Co ω : ℝ≥0∞) = (Fintype.card Co : ℝ≥0∞)⁻¹ := fun ω => by
    simp [cardLaw]
  have hc' : ∀ R : Fin c → Co, (cardLaw (Fin c → Co) R : ℝ≥0∞) =
      (Fintype.card (Fin c → Co) : ℝ≥0∞)⁻¹ := fun R => by
    simp [cardLaw]
  have key : ∑ R, ∑ ω, F (Function.update R y₀ ω) = (Fintype.card Co : ℝ≥0∞) * ∑ R, F R := by
    rw [← Fintype.sum_prod_type' (fun R ω => F (Function.update R y₀ ω))]
    let e : ((Fin c → Co) × Co) ≃ ((Fin c → Co) × Co) :=
      ⟨fun p => (Function.update p.1 y₀ p.2, p.1 y₀), fun p => (Function.update p.1 y₀ p.2, p.1 y₀),
        fun p => by simp, fun p => by simp⟩
    refine (Fintype.sum_equiv e _ (fun p => F p.1) (fun p => rfl)).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  simp only [hc, hc', ← Finset.mul_sum]
  rw [key, ← mul_assoc _ (Fintype.card Co : ℝ≥0∞), ENNReal.inv_mul_cancel hN hNt, one_mul]

/-- The average over tables of the challengers with the coins of `S` from the table is the
challenger with fresh coins. -/
theorem avg_viewAcc_tabAns (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option β ≃ Fin a) (out : Msg → Co → Option β) (k : ℕ)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (S : Finset (Fin c)) :
    ∑ R, (cardLaw (Fin c → Co) R : ℝ≥0∞) *
        viewAcc (ansSys (w := w) H eQ eA (tabAns eQ out S R) k) G =
      viewAcc (coinSys (w := w) H eQ eA out k) G := by
  induction S using Finset.induction_on with
  | empty =>
    have h : ∀ R : Fin c → Co, ansSys (w := w) H eQ eA (tabAns eQ out ∅ R) k =
        coinSys (w := w) H eQ eA out k := by
      intro R
      unfold ansSys coinSys
      congr
    have hs : ∑ R, (cardLaw (Fin c → Co) R : ℝ≥0∞) = 1 := by
      rw [← ENNReal.ofNNReal_finsetSum, cardLaw_sum, ENNReal.coe_one]
    simp only [h, ← Finset.sum_mul, hs, one_mul]
  | insert y₀ S hy₀ ih =>
    rw [← ih]
    simp only [viewAcc_tabAns_insert H eQ eA out S y₀ hy₀]
    exact (sum_cardLaw_update y₀ fun R =>
      viewAcc (ansSys (w := w) H eQ eA (tabAns eQ out (insert y₀ S) R) k) G).symm

/-- **Lazy sampling.** The challenger with fresh coins, which draws the coins of a message at its
first fresh round and answers a repeated round from its record, has the acceptance probability
of the challenger of a uniform coin table, averaged over the table, for every strategy. -/
theorem viewAcc_coinSys_eq_avg_tabSys (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option β ≃ Fin a) (out : Msg → Co → Option β) (k : ℕ)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    viewAcc (coinSys (w := w) H eQ eA out k) G =
      ∑ R, (cardLaw (Fin c → Co) R : ℝ≥0∞) * viewAcc (tabSys (w := w) H eQ eA out R k) G := by
  rw [← avg_viewAcc_tabAns H eQ eA out k G Finset.univ]
  refine Finset.sum_congr rfl fun R _ => ?_
  have h : tabAns (a := a) eQ out Finset.univ R = fun _ y _ => out (eQ.symm y).1 (R y) := by
    funext s y ω
    simp [tabAns]
  rw [h]
  rfl

end Lazy

end CatCrypt.Quantum.QROM

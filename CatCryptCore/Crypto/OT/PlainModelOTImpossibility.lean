/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OT.FOT
public import CatCryptCore.Crypto.Commitment.PlainModelImpossibility

/-!
# A plain-model oblivious transfer cannot be simulated (via commitment)

The plain-model converse of `CatCrypt.Crypto.OT.FOT.fot_uc_from_advantage`, for one-message
oblivious transfer with a deterministic receiver: the OT sender's transcript is a perfectly
binding commitment to the first message, so the commitment bound of
`CatCryptCore.Crypto.Commitment.PlainModelImpossibility` applies (Canetti–Fischlin, CRYPTO 2001).

## Route: reduction to the commitment bound

* A `PlainOT` is a plain-model (no CRS, no setup) OT with one sender message: the sender turns
  its two messages `(m₀, m₁)` and coins `s` into a transcript `senderMsg m₀ m₁ s`; the
  receiver `recover`s the chosen message deterministically from the transcript and its choice
  bit. `Correct` says that the honest receiver recovers `m₀` on choice `false` and `m₁` on
  choice `true`.
* `inducedCommitment` commits to `m₀` by running the OT sender with `(m₀, m₁)`, `m₁`
  auxiliary, and opens by decoding the transcript on the choice `false`. Its correctness is OT
  correctness (`induced_correct`); it is perfectly binding because the transcript determines
  `recover c false` (`induced_binding`).
* A `PlainOTSimulator` produces the sender transcript `scommit ω` from its coins without the
  sender's message and the opening `sopen ω m` afterwards; it is a commitment simulator
  (`inducedSim`).

The real and ideal OT experiments `realOT` and `idealOT` are the commitment experiments of
`inducedCommitment`, and `sdist_realOT_idealOT_ge` and `no_plain_model_uc_ot` give the
distance `1 - 1/|Msg|` against every such simulator. The statement concerns these two
experiments; it is not stated over a UC emulation judgment.

## Scope

* **Straight-line simulators with finite coins** (`PlainOTSimulator.Coins` finite).
* **One sender message and a deterministic receiver output** (`recover : Trans → Bool → Msg`).

`exampleOT` (both messages in the clear) is correct, so the hypotheses hold together; at
`Msg = Bool` the gap is `1/2`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.OT.PlainModelOTImpossibility

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Commitment.PlainModelImpossibility
open CatCrypt.Crypto.UCDSL
open scoped ENNReal

variable {Msg Trans Rand : Type}

/-! ## Plain-model OT schemes -/

/-- A 1-out-of-2 oblivious-transfer protocol in the **plain model**: no CRS, no
    setup. `senderMsg m₀ m₁ s` is the sender's transcript for messages `(m₀, m₁)`
    and coins `s`; `recover c σ` is the receiver's (deterministic) decoded
    message for transcript `c` and choice bit `σ`. -/
structure PlainOT (Msg Trans Rand : Type) where
  /-- Sender's transcript for messages `(m₀, m₁)` and coins `s`. -/
  senderMsg : Msg → Msg → Rand → Trans
  /-- Receiver's decoded message from transcript `c` and choice bit `σ`. -/
  recover : Trans → Bool → Msg

/-- Correctness: the honest receiver recovers `m₀` on choice `false` and `m₁` on
    choice `true`. -/
def PlainOT.Correct (ot : PlainOT Msg Trans Rand) : Prop :=
  ∀ m₀ m₁ s,
    ot.recover (ot.senderMsg m₀ m₁ s) false = m₀ ∧
    ot.recover (ot.senderMsg m₀ m₁ s) true = m₁

/-- A finite-randomness UC simulator for the OT sender flow. It samples coins
    `ω` once; `scommit ω` is the OT sender-transcript sent to the corrupt
    receiver (**a function of the coins, not of the honest sender's message**),
    and `sopen ω m` is produced once the message `m` is revealed. -/
structure PlainOTSimulator (Msg Trans Rand : Type) where
  /-- The simulator's coin space. -/
  Coins : Type
  /-- The coin space is finite. -/
  fin : Fintype Coins
  /-- The coin space is nonempty. -/
  ne : Nonempty Coins
  /-- Transcript output: independent of the honest sender's message. -/
  scommit : Coins → Trans
  /-- Opening output: a function of coins and the revealed message. -/
  sopen : Coins → Msg → (Msg × Rand)

/-! ## The reduction: OT induces a plain-model commitment -/

/-- The plain-model commitment induced by an OT scheme: commit to `m₀` by running
    the OT sender with `(m₀, m₁)` (auxiliary `m₁`, coins `s`) and sending the
    transcript; verify an opening by decoding the transcript on the receiver's
    fixed choice `false` and comparing. Randomness type `Msg × Rand` bundles the
    auxiliary message `m₁` and the sender coins `s`. -/
def inducedCommitment [DecidableEq Msg] (ot : PlainOT Msg Trans Rand) :
    PlainCommitment Msg Trans (Msg × Rand) where
  commit := fun m₀ mr => ot.senderMsg m₀ mr.1 mr.2
  openCheck := fun c m₀ _ => decide (ot.recover c false = m₀)

/-- The induced commitment is correct (from OT correctness). -/
theorem induced_correct [DecidableEq Msg] (ot : PlainOT Msg Trans Rand)
    (hcorr : ot.Correct) : (inducedCommitment ot).Correct := by
  intro m₀ mr
  simp only [inducedCommitment, (hcorr m₀ mr.1 mr.2).1, decide_eq_true_eq]

/-- The induced commitment is **perfectly binding** — automatic, because the
    transcript deterministically pins `recover c false`. -/
theorem induced_binding [DecidableEq Msg] (ot : PlainOT Msg Trans Rand) :
    (inducedCommitment ot).PerfectBinding := by
  intro c v₁ r₁ v₂ r₂ h₁ h₂
  simp only [inducedCommitment, decide_eq_true_eq] at h₁ h₂
  exact h₁.symm.trans h₂

/-- An OT sender-flow simulator is, structurally, a commitment simulator for the
    induced commitment. -/
def inducedSim (S : PlainOTSimulator Msg Trans Rand) :
    PlainSimulator Msg Trans (Msg × Rand) where
  Coins := S.Coins
  fin := S.fin
  ne := S.ne
  scommit := S.scommit
  sopen := S.sopen

/-! ## The real and ideal OT experiments -/

variable [Fintype Msg] [Nonempty Msg] [Fintype Rand] [Nonempty Rand]

/-- Real OT experiment: sample a uniform sender message, run the honest OT sender
    and receiver, check the receiver decoded correctly. Accepts with probability
    `1`. (By construction the commitment experiment of `inducedCommitment`.) -/
noncomputable def realOT [DecidableEq Msg] (ot : PlainOT Msg Trans Rand) :
    SPComp Bool :=
  realGame (inducedCommitment ot)

/-- Ideal OT experiment: the simulator must produce the OT sender-transcript with
    no access to the honest sender's message, then open against a message sampled
    afterwards. (By construction the commitment experiment of `inducedCommitment`
    with `inducedSim S`.) -/
noncomputable def idealOT [DecidableEq Msg] (ot : PlainOT Msg Trans Rand)
    (S : PlainOTSimulator Msg Trans Rand) : SPComp Bool :=
  idealGame (inducedCommitment ot) (inducedSim S)

/-! ## The impossibility -/

/-- The statistical distance between the real and ideal OT experiments is at
    least the guessing gap `1 - 1/|Msg|`, for **every** straight-line simulator.
    Read off the commitment lower bound through the reduction. -/
theorem sdist_realOT_idealOT_ge [DecidableEq Msg] (ot : PlainOT Msg Trans Rand)
    (hcorr : ot.Correct) (S : PlainOTSimulator Msg Trans Rand) :
    (1 : ℝ≥0∞) - (Fintype.card Msg : ℝ≥0∞)⁻¹ ≤
      sdist (fun _ : Unit => realOT ot) (fun _ : Unit => idealOT ot S) :=
  sdist_real_ideal_ge (inducedCommitment ot) (induced_correct ot hcorr)
    (induced_binding ot) (inducedSim S)

/-- **No plain-model UC oblivious transfer.** For a correct one-message plain-model OT scheme
    with deterministic receiver output and every `ε` below the guessing gap `1 - 1/|Msg|`, no
    straight-line simulator with finite coins brings the real and the ideal OT experiment within
    statistical distance `ε`. -/
theorem no_plain_model_uc_ot [DecidableEq Msg] (ot : PlainOT Msg Trans Rand)
    (hcorr : ot.Correct)
    (ε : ℝ≥0∞) (hε : ε < 1 - (Fintype.card Msg : ℝ≥0∞)⁻¹) :
    ¬ ∃ S : PlainOTSimulator Msg Trans Rand,
        sdist (fun _ : Unit => realOT ot) (fun _ : Unit => idealOT ot S) ≤ ε := by
  rintro ⟨S, hS⟩
  exact no_plain_model_uc_commitment (inducedCommitment ot) (induced_correct ot hcorr)
    (induced_binding ot) ε hε ⟨inducedSim S, hS⟩

/-! ## Non-vacuity witness -/

/-- A concrete correct plain-model OT over `Bool` messages: the sender sends both
    messages in the clear and the receiver selects. It witnesses that the
    hypotheses of `no_plain_model_uc_ot` are jointly satisfiable (and there the
    guessing gap is `1 - 1/2 = 1/2 > 0`, so the bound is non-vacuous). -/
def exampleOT : PlainOT Bool (Bool × Bool) Unit where
  senderMsg := fun m₀ m₁ _ => (m₀, m₁)
  recover := fun c σ => if σ then c.2 else c.1

theorem exampleOT_correct : exampleOT.Correct := by
  intro m₀ m₁ s
  exact ⟨rfl, rfl⟩

end CatCrypt.Crypto.OT.PlainModelOTImpossibility

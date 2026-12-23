/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SigGameV
public import CatCryptCore.Quantum.QROM.MRGenFinalHIter
public import CatCryptCore.Quantum.QROM.MRGenFinalQuery
public import CatCryptCore.Quantum.QROM.CompressedSys
public import CatCryptCore.Quantum.QROM.AdaptiveModel
public import CatCryptCore.Quantum.QROM.FSAbortsAdaptive

/-!
# The quantum EUF-CMA game of an environment with fresh signing coins

A forger is an environment `QStrat` of the QROM interface with classical control: its events are
quantum queries and classical rounds with a measured message, its state is any type, its initial
state is any density matrix, and its forgery is read by a measurement `forge` of the final state.
The game keeps the list of signed messages as a classical log (`loggedStrat`). The challenger
`freshSys` answers a query with the standard oracle of `H` and a round with the record and the
budget `k` of `signerRound`: a repeated message is answered from the record, a round after the
last signing call by `none`, and a fresh round by the signature at a uniform draw of the coins.
The forger wins when the verifier accepts the forgery and its message is not in the log
(`prForgeStrat`); `qEUFCMAStrat` averages over the key pair and the oracle.

A challenger whose private register is trivial runs a strategy on the environment register alone
(`cloop`, `qview_eq_cloop`). With `k = 0` the challenger answers every round by `none` and is the
fixed challenger of `H` and that answer (`viewAcc_coinSys_zero`, `prForgeStrat_zero`).

## Main definitions

* `loggedStrat` — an environment with the messages of its rounds kept in its state
* `coinSys`, `freshSys` — the classical challenger with fresh signing coins, a record and a budget
* `prForgeStrat`, `qEUFCMAStrat` — the EUF-CMA game of a strategy

## Main results

* `qview_eq_cloop` — the view against a challenger with a trivial register
* `cloop_add` — a run of `n₁ + n₂` activations is a run of `n₁` followed by a run of `n₂`
* `viewAcc_coinSys_zero`, `prForgeStrat_zero` — with no signing call the challenger is a fixed
  challenger
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## Challengers with a trivial private register -/

section Loop

variable {τ ζ E O : Type} {d : ℕ}

/-- The joint run of the environment `Z` and a challenger with a trivial private register and
step `st`, for `n` activations, on the environment register. -/
def cloop (st : τ → E → CPComp d (τ × O)) (Z : QStrat ζ E O d) : ℕ → ζ × τ → CPComp d (ζ × τ)
  | 0, c => CPComp.qpure c
  | n + 1, c => CPComp.qbind (Z.next c.1) fun a => CPComp.qbind (st c.2 a.2) fun p =>
      CPComp.qbind (Z.obs a.1 p.2) fun z => cloop st Z n (z, p.1)

/-- The joint run against a system with a trivial private register is the run `cloop` of its
step, placed beside the register. -/
theorem qloop_eq_relabel_cloop (S : QSys Unit τ E O d) (st : τ → E → CPComp d (τ × O))
    (hS : ∀ t e, S.step t e = relabel (Equiv.prodPUnit _).symm (st t e)) (Z : QStrat ζ E O d) :
    ∀ (n : ℕ) (c : ζ × τ), qloop S Z n c = relabel (Equiv.prodPUnit _).symm (cloop st Z n c) := by
  intro n
  induction n with
  | zero => intro c; exact (relabel_pure _ _).symm
  | succ n ih =>
    intro c
    simp only [qloop, cloop, hS, ih, frame_unit, CPComp.qbind, relabel_bind]

/-- **The view against a challenger with a trivial register** is the run `cloop` of its step
from the initial states, projected to the environment state. -/
theorem qview_eq_cloop (S : QSys Unit τ E O d) (st : τ → E → CPComp d (τ × O))
    (hS : ∀ t e, S.step t e = relabel (Equiv.prodPUnit _).symm (st t e)) (Z : QStrat ζ E O d) :
    qview S Z = CPComp.qbind (cloop st Z Z.rounds (Z.init, S.init)) fun c => CPComp.qpure c.1 := by
  unfold qview
  rw [qloop_eq_relabel_cloop S st hS, show S.initReg = () from rfl, appendBasis_unit_discard]
  rfl

/-- The run of `n₁ + n₂` activations is the run of `n₁` activations followed by `n₂`. -/
theorem cloop_add (st : τ → E → CPComp d (τ × O)) (Z : QStrat ζ E O d) :
    ∀ (n₁ n₂ : ℕ) (c : ζ × τ),
      cloop st Z (n₁ + n₂) c = CPComp.qbind (cloop st Z n₁ c) (cloop st Z n₂) := by
  intro n₁
  induction n₁ with
  | zero => intro n₂ c; simp only [Nat.zero_add, cloop, CPComp.qpure_qbind]
  | succ n₁ ih =>
    intro n₂ c
    rw [Nat.succ_add]
    simp only [cloop, ih, CPComp.qbind_assoc]

end Loop

/-! ## The log of signed messages -/

section Log

variable {ζ : Type} {c a d : ℕ}

/-- The log after the event `e`: a round with message `y` adds `y`, a query leaves the log. -/
def logEvent (l : List (Fin c)) : QROMEvent c → List (Fin c)
  | .query => l
  | .round y => y :: l

/-- The environment `Z` with the messages of its rounds kept in its classical state: the state
pairs the state of `Z` with the list of the messages of the rounds so far, rounds refused after
the last signing call included. -/
def loggedStrat (Z : QStrat ζ (QROMEvent c) (QROMOut a) d) :
    QStrat (ζ × List (Fin c)) (QROMEvent c) (QROMOut a) d where
  rounds := Z.rounds
  init := (Z.init, [])
  next s := CPComp.qbind (Z.next s.1) fun p => CPComp.qpure ((p.1, logEvent s.2 p.2), p.2)
  obs s o := CPComp.qbind (Z.obs s.1 o) fun z => CPComp.qpure (z, s.2)

end Log

/-! ## The challenger with fresh signing coins -/

section Fresh

variable {m n w c a T : ℕ} [NeZero n] {Msg β Co ζ : Type} [Fintype Co] [Nonempty Co]

/-- One activation of the challenger with fresh coins at the oracle `H` and the state `s`: a
query applies the standard oracle of `H`; a round runs `signerRound`, whose fresh rounds draw
coins `ω` uniformly and answer `out μ ω`. -/
def coinStep (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option β ≃ Fin a)
    (out : Msg → Co → Option β) (s : SignerState c a) :
    QROMEvent c → CPComp (m * n * w) (SignerState c a × QROMOut a)
  | .query => CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ => CPComp.qpure (s, .done)
  | .round y => signerRound eQ eA
      (fun μ f => (sampleLaw (cardLaw Co) (cardLaw_sum Co)).bind fun ω =>
        CPComp.qpure ((f (out μ ω)).1, QROMOut.answer (f (out μ ω)).2))
      (fun r => CPComp.qpure (r.1, QROMOut.answer r.2)) none s y

/-- **The challenger with fresh coins**: no private register, the record of the answered
messages and the number `k` of signing calls left as classical state, and the step
`coinStep`. -/
def coinSys (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option β ≃ Fin a)
    (out : Msg → Co → Option β) (k : ℕ) :
    QSys Unit (SignerState c a) (QROMEvent c) (QROMOut a) (m * n * w) where
  init := ((fun _ => none), k)
  initReg := ()
  step s e := relabel (Equiv.prodPUnit _).symm (coinStep (w := w) H eQ eA out s e)

/-- With no signing call left and nothing recorded, a step of the challenger with fresh coins
is the step of the fixed challenger at the answer `none`, with the state kept. -/
theorem coinStep_zero (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option β ≃ Fin a)
    (out : Msg → Co → Option β) (e : QROMEvent c) :
    coinStep (w := w) H eQ eA out ((fun _ => none), 0) e =
      CPComp.qbind (chalStep (w := w) (fun _ : Unit => H) (fun _ _ => eA none) (fun _ _ => ()) ()
        e) fun p => CPComp.qpure (((fun _ => none), 0), p.2) := by
  cases e <;> simp [coinStep, chalStep, signerRound, CPComp.qbind_assoc, CPComp.qpure_qbind]

/-- With no signing call the run against the challenger with fresh coins is the run against
the fixed challenger at the answer `none`. -/
theorem cloop_coinStep_zero (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option β ≃ Fin a) (out : Msg → Co → Option β)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ (n' : ℕ) (z : ζ),
      cloop (coinStep (w := w) H eQ eA out) Z n' (z, ((fun _ => none), 0)) =
        CPComp.qbind (cloop (chalStep (w := w) (fun _ : Unit => H) (fun _ _ => eA none)
          (fun _ _ => ())) Z n' (z, ())) fun c => CPComp.qpure (c.1, ((fun _ => none), 0)) := by
  intro n'
  induction n' with
  | zero => intro z; simp only [cloop, CPComp.qpure_qbind]
  | succ n' ih =>
    intro z
    simp only [cloop, coinStep_zero, ih, CPComp.qbind_assoc, CPComp.qpure_qbind]

/-- **With no signing call the challenger is a fixed challenger.** Every environment accepts
against the challenger with fresh coins and budget `0` with the probability with which it
accepts against the fixed challenger of `H` that answers every round by `none`. -/
theorem viewAcc_coinSys_zero (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (eA : Option β ≃ Fin a) (out : Msg → Co → Option β)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    viewAcc (coinSys (w := w) H eQ eA out 0) G = viewAcc (fixedSys H fun _ => eA none) G := by
  unfold viewAcc
  rw [qview_eq_cloop _ _ (fun _ _ => rfl), qview_eq_cloop _ _ (fun _ _ => rfl)]
  rw [show (coinSys (w := w) H eQ eA out 0).init = ((fun _ => none), 0) from rfl,
    cloop_coinStep_zero]
  simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]

end Fresh

/-! ## The EUF-CMA game of a strategy -/

section Game

variable {m n w c a T : ℕ} [NeZero n] {Msg PK SK Sig X Y ζ : Type}

/-- **The challenger of the scheme `S` with fresh coins** at the oracle `H` and the secret key
`sk`, with `k` signing calls: `coinSys` of the signer `S.sign` at the hash of `H`. -/
def freshSys (H : Fin m → Fin n) (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a) (sk : SK) (k : ℕ) :
    QSys Unit (SignerState c a) (QROMEvent c) (QROMOut a) (m * n * w) :=
  coinSys H eQ eA (S.sign (hashOf eX eY H) sk) k

/-- The winning test of a forgery `f` at the public key `pk` and the log `l`: the verifier
accepts under the hash of `H`, and the message of `f` is not the message of a logged round. -/
def forgeWins [DecidableEq Msg] (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (pk : PK) (H : Fin m → Fin n) (f : Msg × Sig)
    (l : List (Fin c)) : Bool :=
  S.verify (hashOf eX eY H) pk f.1 f.2 && decide (∀ y ∈ l, (eQ.symm y).1 ≠ f.1)

/-- The forger `Z` with the initial state `ρ` and the forgery measurement `forge` as an
environment with an acceptance measurement: the logged strategy, and the winning test of the
measured forgery against the log. -/
def forgeAcc [DecidableEq Msg] (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (ρ : DensityMatrix (m * n * w))
    (forge : ζ → CPComp (m * n * w) (Msg × Sig)) (pk : PK) (H : Fin m → Fin n) :
    QStratAcc (ζ × List (Fin c)) (QROMEvent c) (QROMOut a) (m * n * w) where
  strat := loggedStrat Z
  init := ρ
  post s := CPComp.qbind (forge s.1) fun f => CPComp.qpure (forgeWins S eX eY eQ pk H f s.2)

/-- **The winning probability of a strategy** at the key pair `ks` and the oracle `H`: the
acceptance probability of `forgeAcc` against the challenger with fresh coins and `k` signing
calls. -/
def prForgeStrat [DecidableEq Msg] (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (Z : PK → QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (ρ : PK → DensityMatrix (m * n * w)) (forge : PK → ζ → CPComp (m * n * w) (Msg × Sig))
    (k : ℕ) (ks : PK × SK) (H : Fin m → Fin n) : ℝ≥0∞ :=
  viewAcc (freshSys (w := w) H S eX eY eQ eA ks.2 k)
    (forgeAcc S eX eY eQ (Z ks.1) (ρ ks.1) (forge ks.1) ks.1 H)

/-- **The quantum EUF-CMA advantage of a strategy**: `prForgeStrat` averaged over the key pair
and a uniform oracle table. -/
def qEUFCMAStrat [DecidableEq Msg] (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (Z : PK → QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (ρ : PK → DensityMatrix (m * n * w)) (forge : PK → ζ → CPComp (m * n * w) (Msg × Sig))
    (k : ℕ) : ℝ≥0∞ :=
  ∑' ks, S.keygen ks * ∑ H : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
    prForgeStrat S eX eY eQ eA Z ρ forge k ks H

/-- With no signing call the winning probability of a strategy is its acceptance probability
against the fixed challenger of `H` that answers every round by `none`. -/
theorem prForgeStrat_zero [DecidableEq Msg] (S : QROMSigV Msg PK SK Sig X Y) (eX : X ≃ Fin m)
    (eY : Y ≃ Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option Sig ≃ Fin a)
    (Z : PK → QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (ρ : PK → DensityMatrix (m * n * w)) (forge : PK → ζ → CPComp (m * n * w) (Msg × Sig))
    (ks : PK × SK) (H : Fin m → Fin n) :
    prForgeStrat S eX eY eQ eA Z ρ forge 0 ks H =
      viewAcc (fixedSys H fun _ => eA none)
        (forgeAcc S eX eY eQ (Z ks.1) (ρ ks.1) (forge ks.1) ks.1 H) :=
  viewAcc_coinSys_zero _ _ _ _ _

end Game

end CatCrypt.Quantum.QROM

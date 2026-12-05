/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.ACD19.Session
public import CatCryptCore.Crypto.OracleStop

/-!
# The session privacy game with a ghost state, and its stop without challenges

The module is a proof step with no numbered counterpart in ACD19: it serves the privacy game of
§3.3 of Alwen, Coretti and Dodis (EUROCRYPT 2019) as stated in `ACD19.Session`.

A ghost session scheme has, beside the states of the two parties, a ghost value `Γ` that only
the game holds: its operations read and write the ghost and draw ghost coins `CG`, uniform at
each call, and `corr-P` returns the state `s_P` only, so that corruption never reveals the
ghost. The hybrids of the session privacy proof keep there the values they replace by uniform
ones (a lazily drawn table). The game `sessOracleG` is `sessOracle` on `SessState S × Γ`, with
the bookkeeping of `ACD19.Session`.

The stop of the game is an accepted `corr-R` of the receiver `R` of `t*` (`rcvOf`) with
`t_R < t* ≤ max(t_A, t_B)`. Two flags record a run: `u`, set by an answered challenge, and `z`,
set by the stop. The invariant `StopInv` of every reachable flagged state says that at the stop
no challenge has been answered and that none is answered after it, for every ghost scheme and
`0 < Δ_SM`. Hence the outcome may be replaced by a fair coin at the stop.

## Main definitions

* `SessionGhostScheme`: a session scheme whose operations read and write a ghost value
* `sessOracleG`, `sessWinsOfG`, `sessionPrivAdvantageG`: the oracles, the winning event and the
  advantage of the privacy game for a ghost scheme
* `SessionScheme.toGhost`: a session scheme as a ghost scheme with a trivial ghost
* `rcvOf`, `challAnswered`, `stopEvent`: the receiver of an epoch, an answered challenge and the
  stop
* `sessOracleF`: the oracles of the ghost game with the flags `u` and `z`
* `StopInv`: the invariant of the flagged game

## Main results

* `sessionPrivAdvantage_eq_toGhost`: the advantage of a session scheme is that of its ghost
  scheme
* `run_sessOracleF_map`: erasing the flags maps a run of `sessOracleF` to a run of `sessOracleG`
* `sessOracleF_z_sticky`, `sessOracleF_stopInv`, `sessOracleF_no_chall_after_stop`: the stop is
  sticky, the invariant `StopInv` is kept by every call (at the stop no challenge has been
  answered), and no call from a stopped state answers a challenge
* `bind_run_sessOracleF_eq_coin`, `sessWinsOfG_eq_coin_at_stop`: the winning event of the ghost
  game is unchanged when the outcome is replaced by a fair coin at the stop
  (`OracleAdv.bind_run_bind_eq_coin_of_flip`), for a ghost scheme whose `Send` succeeds or fails
  independently of the plaintext at a given length; otherwise a refused challenge reveals `b`
  without an answered challenge
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging.ACD19.Session

open CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.Messaging.ACD19
open scoped ENNReal

/-! ## Ghost schemes and their game -/

/-- **A session scheme with a ghost value** `Γ` and ghost coins `CG`: `initA`, `send` and `rcv`
read and write the ghost, which the game holds beside the states of the parties. -/
structure SessionGhostScheme (K CA CS CR S H Γ CG : Type) where
  /-- `Init-A(k; r)` with the ghost and the ghost coins, `none` on failure. -/
  initA : K → CA → Γ → CG → Option S × Γ
  /-- `Init-B(k)`, `none` on failure. -/
  initB : K → Option S
  /-- The ghost value before `Init-A`. -/
  initΓ : Γ
  /-- `Send(P, s, m; r)` with the ghost and the ghost coins. -/
  send : Party → S → Γ → Bytes → CS → CG → Option (S × Γ × Bytes)
  /-- `Rcv(P, s, c; r)` with the ghost and the ghost coins. -/
  rcv : Party → S → Γ → Bytes → CR → CG → Option (S × Γ × Bytes)
  /-- The header of a ciphertext. -/
  hdr : Bytes → Option H

/-- The variables of the game for a ghost scheme: those of the session game and the ghost. -/
abbrev GhostState (S Γ : Type) := SessState S × Γ

section Oracles

variable {K CA CS CR S H Γ CG : Type}

/-- `transmit-P` and `chall-P` after their `req` (`sendStep`) for a ghost scheme. -/
def sendStepG (SM : SessionGhostScheme K CA CS CR S H Γ CG) (ΔSM : ℕ) (P : Party)
    (flag : RecordFlag) (m : Bytes) (cs : CS) (cg : CG) (x : GhostState S Γ) :
    Option (SessAnswer S) × GhostState S Γ :=
  match SM.send P (x.1.s P) x.2 m cs cg with
  | none => (none, x)
  | some (s', γ', c) =>
    (some (.ciphertext c),
      ({ sendBook ΔSM P flag m c x.1 with s := Function.update x.1.s P s' }, γ'))

/-- `chall-P(m₀, m₁, r)` (`challStep`) for a ghost scheme. -/
def challStepG (SM : SessionGhostScheme K CA CS CR S H Γ CG) (ΔSM ptLen tStar : ℕ) (P : Party)
    (m₀ m₁ : Bytes) (cs : CS) (cg : CG) (x : GhostState S Γ) :
    Option (SessAnswer S) × GhostState S Γ :=
  let st₁ := epMgmt ΔSM P .good x.1
  if safeCh ΔSM st₁ P ∧ m₀.size = ptLen ∧ m₁.size = ptLen ∧ st₁.t P = tStar then
    sendStepG SM ΔSM P .chall (if x.1.b then m₁ else m₀) cs cg x
  else (none, x)

/-- `deliver-P(c)` (`deliverStep`) for a ghost scheme. -/
def deliverStepG (SM : SessionGhostScheme K CA CS CR S H Γ CG) (E : ℕ) (P : Party) (c : Bytes)
    (cr : CR) (cg : CG) (x : GhostState S Γ) : Option (SessAnswer S) × GhostState S Γ :=
  match x.1.trans.find? fun y => decide (y.P = P.other ∧ y.c = c) with
  | none => (none, x)
  | some y =>
    if held E P x.1 y then
      match SM.rcv P (x.1.s P) x.2 c cr cg with
      | none => (none, x)
      | some (s', γ', m') =>
        let isChall := x.1.chall.any fun z => decide (z.t = y.t ∧ z.i = y.i ∧ z.m = y.m)
        (some (.received y.t y.i (if isChall then none else some m')),
          ({ receiveBook P y x.1 with s := Function.update x.1.s P s' }, γ'))
    else (none, x)

/-- The reduced `inject-P(c)` (`injectStep`) for a ghost scheme. -/
def injectStepG [DecidableEq H] (SM : SessionGhostScheme K CA CS CR S H Γ CG) (ΔSM E : ℕ)
    (P : Party) (c : Bytes) (cr : CR) (cg : CG) (x : GhostState S Γ) :
    Option (SessAnswer S) × GhostState S Γ :=
  if injectReq ΔSM P c x.1 then
    match x.1.comp.find? (corresponds SM.hdr P c) with
    | none => (none, x)
    | some y =>
      if held E P x.1 y then
        match SM.rcv P (x.1.s P) x.2 c cr cg with
        | none => (none, x)
        | some (s', γ', m') =>
          (some (.received y.t y.i (some m')),
            ({ receiveBook P y x.1 with s := Function.update x.1.s P s' }, γ'))
      else (none, x)
  else (none, x)

/-- `corr-P` (`corrStep`) on the session variables; the ghost is kept and not returned. -/
def corrStepG (E : ℕ) (P : Party) (x : GhostState S Γ) :
    Option (SessAnswer S) × GhostState S Γ :=
  ((corrStep E P x.1).1, ((corrStep E P x.1).2, x.2))

/-- One oracle call of the ghost game at the coins `ω` of `Send`, `Rcv` and the ghost. -/
def sessStepG [DecidableEq H] (SM : SessionGhostScheme K CA CS CR S H Γ CG)
    (ΔSM E ptLen tStar : ℕ) (q : SessQuery CS) (ω : (CS × CR) × CG) (x : GhostState S Γ) :
    Option (SessAnswer S) × GhostState S Γ :=
  match q with
  | .transmit P m _ => sendStepG SM ΔSM P .norm m ω.1.1 ω.2 x
  | .chall P m₀ m₁ _ => challStepG SM ΔSM ptLen tStar P m₀ m₁ ω.1.1 ω.2 x
  | .deliver P c => deliverStepG SM E P c ω.1.2 ω.2 x
  | .inject P c => injectStepG SM ΔSM E P c ω.1.2 ω.2 x
  | .corr P => corrStepG E P x

/-- The loss on a leak (`loseIfLeak`) on the session variables; the ghost is kept. -/
def loseIfLeakG (tLStar : WithBot ℕ) (tStar : ℕ) (y : Option (SessAnswer S) × GhostState S Γ) :
    Option (SessAnswer S) × GhostState S Γ :=
  ((loseIfLeak tLStar tStar (y.1, y.2.1)).1, ((loseIfLeak tLStar tStar (y.1, y.2.1)).2, y.2.2))

/-- The coins of a call of the ghost game: those of `sessCoins` and uniform ghost coins. -/
noncomputable def sessCoinsG [Fintype CS] [Nonempty CS] [Fintype CR] [Nonempty CR]
    [Fintype CG] [Nonempty CG] (q : SessQuery CS) : PMF ((CS × CR) × CG) :=
  (sessCoins q).bind fun ω => (PMF.uniformFintype CG).map fun g => (ω, g)

variable [Fintype CS] [Nonempty CS] [Fintype CR] [Nonempty CR] [Fintype CG] [Nonempty CG]

/-- **The oracles of the privacy game for a ghost scheme**: `sessOracle` on the session
variables and the ghost. -/
noncomputable def sessOracleG [DecidableEq H] (SM : SessionGhostScheme K CA CS CR S H Γ CG)
    (ΔSM E ptLen : ℕ) (tLStar : WithBot ℕ) (tStar : ℕ) (x : GhostState S Γ)
    (q : SessQuery CS) : PMF (Option (SessAnswer S) × GhostState S Γ) :=
  whileRunning x.1.status x <|
    (sessCoinsG q).map fun ω => loseIfLeakG tLStar tStar (sessStepG SM ΔSM E ptLen tStar q ω x)

/-- `init` (`initOf`) for a ghost scheme at the ghost coin `cg`: `Init-A` from the ghost value
`initΓ`, and the ghost value after it. -/
def initOfG (SM : SessionGhostScheme K CA CS CR S H Γ CG) (k : K) (ca : CA) (cg : CG)
    (b : Bool) : Option (GhostState S Γ) :=
  (SM.initA k ca SM.initΓ cg).1.bind fun sA =>
    (SM.initB k).map fun sB => (initState sA sB b, (SM.initA k ca SM.initΓ cg).2)

/-- The event that the attacker `A` wins against the oracles `O` of a ghost game from the
initialisation `ini` (`sessWinsOf`), with a uniform ghost coin of the initialisation. -/
noncomputable def sessWinsOfG [Fintype K] [Nonempty K] [Fintype CA] [Nonempty CA]
    (ini : K → CA → CG → Bool → Option (GhostState S Γ))
    (O : GhostState S Γ → SessQuery CS → PMF (Option (SessAnswer S) × GhostState S Γ))
    (A : SessAdversary S CS) : PMF Bool :=
  (PMF.uniformFintype K).bind fun k => (PMF.uniformFintype CA).bind fun ca =>
    (PMF.uniformFintype CG).bind fun cg => (PMF.uniformFintype Bool).bind fun b =>
      match ini k ca cg b with
      | none => PMF.uniformFintype Bool
      | some x => (OracleAdv.run O A x).bind fun y => gameOutcome y.2.1.status y.2.1.b y.1

variable [Fintype K] [Nonempty K] [Fintype CA] [Nonempty CA]

/-- **The privacy advantage of a ghost scheme** at the announced pair `(t*_L, t*)`. -/
noncomputable def sessionPrivAdvantageG [DecidableEq H]
    (SM : SessionGhostScheme K CA CS CR S H Γ CG) (ΔSM E ptLen : ℕ) (tLStar : WithBot ℕ)
    (tStar : ℕ) (A : SessAdversary S CS) : ℝ≥0∞ :=
  indAdvantage (sessWinsOfG (initOfG SM) (sessOracleG SM ΔSM E ptLen tLStar tStar) A)

end Oracles

/-! ## A session scheme as a ghost scheme -/

section ToGhost

variable {K CA CS CR S H : Type}

/-- A session scheme as a ghost scheme with the ghost and the ghost coins `Unit`. -/
def SessionScheme.toGhost (SM : SessionScheme K CA CS CR S H) :
    SessionGhostScheme K CA CS CR S H Unit Unit where
  initA k ca _ _ := (SM.initA k ca, ())
  initB := SM.initB
  initΓ := ()
  send P s _ m cs _ := (SM.send P s m cs).map fun r => (r.1, (), r.2)
  rcv P s _ c cr _ := (SM.rcv P s c cr).map fun r => (r.1, (), r.2)
  hdr := SM.hdr

/-- One call of the ghost game of `SM.toGhost` is the call of the session game with the trivial
ghost. -/
theorem sessStepG_toGhost [DecidableEq H] (SM : SessionScheme K CA CS CR S H)
    (ΔSM E ptLen tStar : ℕ) (q : SessQuery CS) (ω : CS × CR) (st : SessState S) :
    sessStepG SM.toGhost ΔSM E ptLen tStar q (ω, ()) (st, ()) =
      ((sessStep SM ΔSM E ptLen tStar q ω st).1,
        ((sessStep SM ΔSM E ptLen tStar q ω st).2, ())) := by
  cases q with
  | transmit P m r =>
    simp only [sessStepG, sessStep, sendStepG, sendStep, SessionScheme.toGhost]
    cases SM.send P (st.s P) m ω.1 <;> rfl
  | chall P m₀ m₁ r =>
    simp only [sessStepG, sessStep, challStepG, challStep, sendStepG, sendStep,
      SessionScheme.toGhost]
    split_ifs <;> first | rfl | (cases SM.send P (st.s P) _ ω.1 <;> rfl)
  | deliver P c =>
    simp only [sessStepG, sessStep, deliverStepG, deliverStep, SessionScheme.toGhost]
    cases st.trans.find? (fun y => decide (y.P = P.other ∧ y.c = c)) with
    | none => rfl
    | some y =>
      dsimp only
      by_cases hh : held E P st y = true
      · simp only [hh, ite_true]
        cases SM.rcv P (st.s P) c ω.2 <;> rfl
      · simp only [hh]
        rfl
  | inject P c =>
    simp only [sessStepG, sessStep, injectStepG, injectStep, SessionScheme.toGhost]
    split_ifs
    · cases st.comp.find? (corresponds SM.hdr P c) with
      | none => rfl
      | some y =>
        dsimp only
        split_ifs
        · cases SM.rcv P (st.s P) c ω.2 <;> rfl
        · rfl
    · rfl
  | corr P => rfl

variable [Fintype CS] [Nonempty CS] [Fintype CR] [Nonempty CR]

/-- The oracles of the ghost game of `SM.toGhost` are those of the session game along
`st ↦ (st, ())`. -/
theorem sessOracle_map_toGhost [DecidableEq H] (SM : SessionScheme K CA CS CR S H)
    (ΔSM E ptLen : ℕ) (tLStar : WithBot ℕ) (tStar : ℕ) (st : SessState S) (q : SessQuery CS) :
    (sessOracle SM ΔSM E ptLen tLStar tStar st q).map (Prod.map id fun st => (st, ())) =
      sessOracleG SM.toGhost ΔSM E ptLen tLStar tStar (st, ()) q := by
  unfold sessOracle sessOracleG whileRunning
  split_ifs
  · have hU : PMF.uniformFintype Unit = PMF.pure () := PMF.ext fun u => by
      cases u
      simp [PMF.uniformFintype_apply]
    have hc : sessCoinsG (CG := Unit) q = (sessCoins q).map fun ω : CS × CR => (ω, ()) := by
      rw [sessCoinsG, hU, ← PMF.bind_pure_comp]
      simp only [PMF.pure_map]
      rfl
    rw [hc, PMF.map_comp, PMF.map_comp]
    congr 1
    funext ω
    simp only [Function.comp_apply, sessStepG_toGhost, loseIfLeakG, Prod.map, id]
  · simp [oracleExit, PMF.pure_map]

variable [Fintype K] [Nonempty K] [Fintype CA] [Nonempty CA]

/-- A bind over the uniform distribution on `Unit` is the continuation at `()`. -/
theorem uniformFintype_unit_bind {α : Type} (f : Unit → PMF α) :
    (PMF.uniformFintype Unit).bind f = f () := by
  have hU : PMF.uniformFintype Unit = PMF.pure () := PMF.ext fun u => by
    cases u
    simp [PMF.uniformFintype_apply]
  rw [hU, PMF.pure_bind]

/-- **The advantage of a session scheme is that of its ghost scheme.** -/
theorem sessionPrivAdvantage_eq_toGhost [DecidableEq H] (SM : SessionScheme K CA CS CR S H)
    (ΔSM E ptLen : ℕ) (tLStar : WithBot ℕ) (tStar : ℕ) (A : SessAdversary S CS) :
    sessionPrivAdvantage SM ΔSM E ptLen tLStar tStar A =
      sessionPrivAdvantageG SM.toGhost ΔSM E ptLen tLStar tStar A := by
  unfold sessionPrivAdvantage sessionPrivAdvantageG sessWinsOf sessWinsOfG
  congr 1
  refine congrArg _ (funext fun k => congrArg _ (funext fun ca => ?_))
  rw [uniformFintype_unit_bind]
  refine congrArg _ (funext fun b => ?_)
  have hini : initOfG SM.toGhost k ca () b = (initOf SM k ca b).map fun st => (st, ()) := by
    simp only [initOfG, initOf, SessionScheme.toGhost]
    cases SM.initA k ca <;> cases SM.initB k <;> rfl
  rw [hini]
  cases initOf SM k ca b with
  | none => rfl
  | some st =>
    dsimp only [Option.map_some]
    rw [← OracleAdv.run_map_state _ _ _ (sessOracle_map_toGhost SM ΔSM E ptLen tLStar tStar),
      PMF.bind_map]
    rfl

end ToGhost

/-! ## The bit flip -/

section Flip

variable {S M C : Type}

/-- The variables of the game with the secret bit negated. -/
def flipB (st : SMState S M C) : SMState S M C := { st with b := !st.b }

/-- Unfolding lemma of `flipB` at the scheme states. -/
@[simp] theorem flipB_s (st : SMState S M C) : (flipB st).s = st.s := rfl

/-- The bit flip is the relabelling of the bit by `not`. -/
theorem relabelState_id_not (st : SMState S M C) : relabelState id id not st = flipB st := by
  simp [relabelState, flipB, relabelRec_id]

/-- The bit flip is an involution. -/
theorem flipB_involutive : Function.Involutive (flipB : SMState S M C → SMState S M C) :=
  fun st => by simp [flipB]

/-- `ep-mgmt` commutes with the bit flip. -/
theorem epMgmt_flipB (ΔSM : ℕ) (P : Party) (flag : RandFlag) (st : SMState S M C) :
    epMgmt ΔSM P flag (flipB st) = flipB (epMgmt ΔSM P flag st) := by
  rw [← relabelState_id_not, ← relabelState_id_not]
  exact epMgmt_relabel id id not ΔSM P flag st

/-- Unfolding lemma of `flipB` at the epoch counters. -/
@[simp] theorem flipB_t (st : SMState S M C) : (flipB st).t = st.t := rfl

/-- Unfolding lemma of `flipB` at the challenge records. -/
@[simp] theorem flipB_chall (st : SMState S M C) : (flipB st).chall = st.chall := rfl

/-- Unfolding lemma of `flipB` at `safeCh`, which reads `t_P` and `t_L` only. -/
@[simp] theorem safeCh_flipB (ΔSM : ℕ) (st : SMState S M C) (P : Party) :
    safeCh ΔSM (flipB st) P = safeCh ΔSM st P := rfl

/-- Unfolding lemma of `flipB` at `held`, which reads the epoch counters only. -/
@[simp] theorem held_flipB (E : ℕ) (P : Party) (st : SMState S M C) (x : SMRecord M C) :
    held E P (flipB st) x = held E P st x := rfl

/-- The bookkeeping of `Send` commutes with the bit flip. -/
theorem sendBook_flipB (ΔSM : ℕ) (P : Party) (flag : RecordFlag) (m : M) (c : C)
    (st : SMState S M C) :
    sendBook ΔSM P flag m c (flipB st) = flipB (sendBook ΔSM P flag m c st) := by
  rw [← relabelState_id_not, ← relabelState_id_not]
  exact sendBook_relabel id id not ΔSM P flag m c st

/-- The bookkeeping of a receipt commutes with the bit flip. -/
theorem receiveBook_flipB (P : Party) (x : SMRecord M C) (st : SMState S M C) :
    receiveBook P x (flipB st) = flipB (receiveBook P x st) := by
  rw [← relabelState_id_not, ← relabelState_id_not]
  exact receiveBook_relabel id id not P x st

/-- The bookkeeping of a corruption commutes with the bit flip. -/
theorem corrBook_flipB (P : Party) (st : SMState S M C) :
    corrBook P (flipB st) = flipB (corrBook P st) := by
  rw [← relabelState_id_not, ← relabelState_id_not]
  exact corrBook_relabel id id not P st

end Flip

/-! ## The flags and the stop -/

section Flags

variable {K CA CS CR S H Γ CG : Type}

/-- The bit flip on the variables of a ghost game. -/
def flipG (x : GhostState S Γ) : GhostState S Γ := (flipB x.1, x.2)

/-- The receiver of the epoch `t`: `A` at the even epochs and `B` at the odd ones, the party
for which `t` is a receiving value (`Party.receivingValue`). -/
def rcvOf (t : ℕ) : Party := if t % 2 = 0 then .A else .B

/-- A call answered a challenge: a `chall-P` call whose step returned a ciphertext, before the
loss on a leak. -/
def challAnswered : SessQuery CS → Option (SessAnswer S) → Bool
  | .chall .., a => a.isSome
  | _, _ => false

/-- **The stop**: an accepted `corr-R` of the receiver `R` of `t*` with `t_R < t*` and
`t* ≤ max(t_A, t_B)`, read at the variables `st` before the call. -/
def stopEvent (tStar : ℕ) (st : SessState S) : SessQuery CS → Option (SessAnswer S) → Bool
  | .corr P, a => a.isSome && decide (P = rcvOf tStar) && decide (st.t P < tStar) &&
      decide (tStar ≤ max (st.t .A) (st.t .B))
  | _, _ => false

/-- The variables of the flagged game: those of the ghost game, the flag `u` of an answered
challenge and the flag `z` of the stop. -/
abbrev FlagState (S Γ : Type) := GhostState S Γ × Bool × Bool

/-- The bit flip on the variables of the flagged game. -/
def flipF (x : FlagState S Γ) : FlagState S Γ := (flipG x.1, x.2)

/-- One call of the flagged game at the coins `ω`: the call of the ghost game, with `u` set by
an answered challenge and `z` by the stop. -/
def flagStep [DecidableEq H] (SM : SessionGhostScheme K CA CS CR S H Γ CG)
    (ΔSM E ptLen : ℕ) (tLStar : WithBot ℕ) (tStar : ℕ) (q : SessQuery CS)
    (ω : (CS × CR) × CG) (x : FlagState S Γ) : Option (SessAnswer S) × FlagState S Γ :=
  ((loseIfLeakG tLStar tStar (sessStepG SM ΔSM E ptLen tStar q ω x.1)).1,
    ((loseIfLeakG tLStar tStar (sessStepG SM ΔSM E ptLen tStar q ω x.1)).2,
      x.2.1 || challAnswered q (sessStepG SM ΔSM E ptLen tStar q ω x.1).1,
      x.2.2 || stopEvent tStar x.1.1 q (sessStepG SM ΔSM E ptLen tStar q ω x.1).1))

variable [Fintype CS] [Nonempty CS] [Fintype CR] [Nonempty CR] [Fintype CG] [Nonempty CG]

/-- **The oracles of the flagged game**: `sessOracleG` with the flags `u` and `z`. -/
noncomputable def sessOracleF [DecidableEq H] (SM : SessionGhostScheme K CA CS CR S H Γ CG)
    (ΔSM E ptLen : ℕ) (tLStar : WithBot ℕ) (tStar : ℕ) (x : FlagState S Γ)
    (q : SessQuery CS) : PMF (Option (SessAnswer S) × FlagState S Γ) :=
  whileRunning x.1.1.status x <|
    (sessCoinsG q).map fun ω => flagStep SM ΔSM E ptLen tLStar tStar q ω x

/-- Erasing the flags maps a run of the flagged game to a run of the ghost game. -/
theorem run_sessOracleF_map [DecidableEq H] (SM : SessionGhostScheme K CA CS CR S H Γ CG)
    (ΔSM E ptLen : ℕ) (tLStar : WithBot ℕ) (tStar : ℕ) {α : Type}
    (A : OracleAdv (SessQuery CS) (Option (SessAnswer S)) α) (x : FlagState S Γ) :
    (OracleAdv.run (sessOracleF SM ΔSM E ptLen tLStar tStar) A x).map (Prod.map id Prod.fst) =
      OracleAdv.run (sessOracleG SM ΔSM E ptLen tLStar tStar) A x.1 :=
  OracleAdv.run_map_state _ _ _ (fun x q => by
    unfold sessOracleF sessOracleG whileRunning
    split_ifs
    · rw [PMF.map_comp]
      rfl
    · simp [oracleExit, PMF.pure_map]) A x

/-- The flag `z` is sticky: no call of the flagged game clears the stop. -/
theorem sessOracleF_z_sticky [DecidableEq H] (SM : SessionGhostScheme K CA CS CR S H Γ CG)
    (ΔSM E ptLen : ℕ) (tLStar : WithBot ℕ) (tStar : ℕ) (x : FlagState S Γ) (q : SessQuery CS)
    (hz : x.2.2 = true) :
    ∀ y ∈ (sessOracleF SM ΔSM E ptLen tLStar tStar x q).support, y.2.2.2 = true := by
  intro y hy
  unfold sessOracleF whileRunning at hy
  split_ifs at hy
  · rw [PMF.support_map] at hy
    obtain ⟨ω, -, rfl⟩ := hy
    simp [flagStep, hz]
  · simp only [oracleExit, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hz

/-- The flag `u` is sticky. -/
theorem sessOracleF_u_sticky [DecidableEq H] (SM : SessionGhostScheme K CA CS CR S H Γ CG)
    (ΔSM E ptLen : ℕ) (tLStar : WithBot ℕ) (tStar : ℕ) (x : FlagState S Γ) (q : SessQuery CS)
    (hu : x.2.1 = true) :
    ∀ y ∈ (sessOracleF SM ΔSM E ptLen tLStar tStar x q).support, y.2.2.1 = true := by
  intro y hy
  unfold sessOracleF whileRunning at hy
  split_ifs at hy
  · rw [PMF.support_map] at hy
    obtain ⟨ω, -, rfl⟩ := hy
    simp [flagStep, hu]
  · simp only [oracleExit, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hu

end Flags

/-! ## The calls commute with the bit flip before a challenge -/

section FlipStep

variable {K CA CS CR S H Γ CG : Type}

/-- Two images of a distribution agree at a point outside `P` when the two maps agree at every
point or both land in `P`. -/
private theorem map_apply_eq_of_eq_or {Ω X : Type} (p : PMF Ω) (f g : Ω → X) (P : X → Prop)
    (h : ∀ ω, f ω = g ω ∨ (P (f ω) ∧ P (g ω))) (y : X) (hy : ¬ P y) :
    p.map f y = p.map g y := by
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω => ?_
  rcases h ω with e | ⟨h1, h2⟩
  · rw [e]
  · have e1 : y ≠ f ω := fun e => hy (e ▸ h1)
    have e2 : y ≠ g ω := fun e => hy (e ▸ h2)
    simp [e1, e2]

/-- `sendStepG` commutes with the bit flip. -/
theorem sendStepG_flip (SM : SessionGhostScheme K CA CS CR S H Γ CG) (ΔSM : ℕ) (P : Party)
    (flag : RecordFlag) (m : Bytes) (cs : CS) (cg : CG) (x : GhostState S Γ) :
    sendStepG SM ΔSM P flag m cs cg (flipG x) =
      Prod.map id flipG (sendStepG SM ΔSM P flag m cs cg x) := by
  unfold sendStepG flipG
  simp only [flipB_s]
  cases SM.send P (x.1.s P) x.2 m cs cg with
  | none => rfl
  | some r =>
    obtain ⟨s', γ', c⟩ := r
    simp only [Prod.map, id, sendBook_flipB]
    rfl

/-- `sendStepG` answers exactly when `Send` succeeds. -/
theorem sendStepG_isSome (SM : SessionGhostScheme K CA CS CR S H Γ CG) (ΔSM : ℕ) (P : Party)
    (flag : RecordFlag) (m : Bytes) (cs : CS) (cg : CG) (x : GhostState S Γ) :
    (sendStepG SM ΔSM P flag m cs cg x).1.isSome = (SM.send P (x.1.s P) x.2 m cs cg).isSome := by
  unfold sendStepG
  cases SM.send P (x.1.s P) x.2 m cs cg <;> rfl

/-- A failed `Send` leaves the variables unchanged. -/
theorem sendStepG_of_isNone (SM : SessionGhostScheme K CA CS CR S H Γ CG) (ΔSM : ℕ) (P : Party)
    (flag : RecordFlag) (m : Bytes) (cs : CS) (cg : CG) (x : GhostState S Γ)
    (h : (SM.send P (x.1.s P) x.2 m cs cg).isSome = false) :
    sendStepG SM ΔSM P flag m cs cg x = (none, x) := by
  unfold sendStepG
  cases hs : SM.send P (x.1.s P) x.2 m cs cg with
  | none => rfl
  | some r => simp [hs] at h

/-- `deliverStepG` commutes with the bit flip. -/
theorem deliverStepG_flip (SM : SessionGhostScheme K CA CS CR S H Γ CG) (E : ℕ) (P : Party)
    (c : Bytes) (cr : CR) (cg : CG) (x : GhostState S Γ) :
    deliverStepG SM E P c cr cg (flipG x) = Prod.map id flipG (deliverStepG SM E P c cr cg x) := by
  unfold deliverStepG flipG
  simp only [flipB_s, held_flipB]
  change (match x.1.trans.find? (fun y => decide (y.P = P.other ∧ y.c = c)) with
    | none => _ | some y => _) = _
  cases x.1.trans.find? (fun y => decide (y.P = P.other ∧ y.c = c)) with
  | none => rfl
  | some y =>
    dsimp only
    by_cases hh : held E P x.1 y = true
    · simp only [hh, ite_true]
      cases SM.rcv P (x.1.s P) x.2 c cr cg with
      | none => rfl
      | some r =>
        obtain ⟨s', γ', m'⟩ := r
        simp only [Prod.map, id, receiveBook_flipB]
        rfl
    · simp only [hh]
      rfl

/-- `injectStepG` commutes with the bit flip. -/
theorem injectStepG_flip [DecidableEq H] (SM : SessionGhostScheme K CA CS CR S H Γ CG)
    (ΔSM E : ℕ) (P : Party)
    (c : Bytes) (cr : CR) (cg : CG) (x : GhostState S Γ) :
    injectStepG SM ΔSM E P c cr cg (flipG x) =
      Prod.map id flipG (injectStepG SM ΔSM E P c cr cg x) := by
  unfold injectStepG flipG
  simp only [flipB_s, held_flipB]
  change (if injectReq ΔSM P c x.1 = true then
    (match x.1.comp.find? (corresponds SM.hdr P c) with | none => _ | some y => _) else _) = _
  by_cases hr : injectReq ΔSM P c x.1 = true
  · simp only [hr, ite_true]
    cases x.1.comp.find? (corresponds SM.hdr P c) with
    | none => rfl
    | some y =>
      dsimp only
      by_cases hh : held E P x.1 y = true
      · simp only [hh, ite_true]
        cases SM.rcv P (x.1.s P) x.2 c cr cg with
        | none => rfl
        | some r =>
          obtain ⟨s', γ', m'⟩ := r
          simp only [Prod.map, id, receiveBook_flipB]
          rfl
      · simp only [hh]
        rfl
  · simp only [hr]
    rfl

/-- `corrStepG` commutes with the bit flip. -/
theorem corrStepG_flip (E : ℕ) (P : Party) (x : GhostState S Γ) :
    corrStepG E P (flipG x) = Prod.map id flipG (corrStepG E P x) := by
  have h : corrStep E P (flipB x.1) = Prod.map id flipB (corrStep E P x.1) := by
    unfold corrStep
    simp only [flipB_chall, held_flipB]
    split_ifs
    · grind
    · simp only [Prod.map, id, corrBook_flipB]
      simp_all
  unfold corrStepG flipG
  rw [h]
  rfl

/-- `challStepG` commutes with the bit flip, or answers at both bits, when the success of
`Send` does not depend on the plaintext at a given length. -/
theorem challStepG_flip (SM : SessionGhostScheme K CA CS CR S H Γ CG)
    (hsend : ∀ P s γ m m' cs cg, m.size = m'.size →
      (SM.send P s γ m cs cg).isSome = (SM.send P s γ m' cs cg).isSome)
    (ΔSM ptLen tStar : ℕ) (P : Party) (m₀ m₁ : Bytes) (cs : CS) (cg : CG) (x : GhostState S Γ) :
    challStepG SM ΔSM ptLen tStar P m₀ m₁ cs cg (flipG x) =
        Prod.map id flipG (challStepG SM ΔSM ptLen tStar P m₀ m₁ cs cg x) ∨
      ((challStepG SM ΔSM ptLen tStar P m₀ m₁ cs cg x).1.isSome = true ∧
        (challStepG SM ΔSM ptLen tStar P m₀ m₁ cs cg (flipG x)).1.isSome = true) := by
  unfold challStepG
  have hfx : (flipG x).1 = flipB x.1 := rfl
  simp only [hfx, epMgmt_flipB, safeCh_flipB, flipB_t]
  by_cases hc : safeCh ΔSM (epMgmt ΔSM P .good x.1) P = true ∧ m₀.size = ptLen ∧
      m₁.size = ptLen ∧ (epMgmt ΔSM P .good x.1).t P = tStar
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hm : (if (flipB x.1).b = true then m₁ else m₀).size =
        (if x.1.b = true then m₁ else m₀).size := by
      cases hb : x.1.b <;> simp [flipB, hb, hc.2.1, hc.2.2.1]
    by_cases hs : (SM.send P (x.1.s P) x.2 (if x.1.b = true then m₁ else m₀) cs cg).isSome
    · right
      refine ⟨by rw [sendStepG_isSome, hs], ?_⟩
      rw [sendStepG_isSome]
      change (SM.send P (x.1.s P) x.2 _ cs cg).isSome = true
      rw [hsend _ _ _ _ _ cs cg hm]
      exact hs
    · left
      have hs' : (SM.send P ((flipG x).1.s P) (flipG x).2
          (if (flipB x.1).b = true then m₁ else m₀) cs cg).isSome = false := by
        change (SM.send P (x.1.s P) x.2 _ cs cg).isSome = false
        rw [hsend _ _ _ _ _ cs cg hm]
        simpa using hs
      rw [sendStepG_of_isNone _ _ _ _ _ _ _ _ hs',
        sendStepG_of_isNone _ _ _ _ _ _ _ _ (by simpa using hs)]
      rfl
  · rw [ite_eq_right hc, ite_eq_right hc]
    left
    rfl

/-- One call of the ghost game commutes with the bit flip, or answers a challenge at both
bits. -/
theorem sessStepG_flip [DecidableEq H] (SM : SessionGhostScheme K CA CS CR S H Γ CG)
    (hsend : ∀ P s γ m m' cs cg, m.size = m'.size →
      (SM.send P s γ m cs cg).isSome = (SM.send P s γ m' cs cg).isSome)
    (ΔSM E ptLen tStar : ℕ) (q : SessQuery CS) (ω : (CS × CR) × CG) (x : GhostState S Γ) :
    sessStepG SM ΔSM E ptLen tStar q ω (flipG x) =
        Prod.map id flipG (sessStepG SM ΔSM E ptLen tStar q ω x) ∨
      (challAnswered q (sessStepG SM ΔSM E ptLen tStar q ω x).1 = true ∧
        challAnswered q (sessStepG SM ΔSM E ptLen tStar q ω (flipG x)).1 = true) := by
  cases q with
  | transmit P m r => exact Or.inl (sendStepG_flip SM ΔSM P .norm m ω.1.1 ω.2 x)
  | chall P m₀ m₁ r =>
    rcases challStepG_flip SM hsend ΔSM ptLen tStar P m₀ m₁ ω.1.1 ω.2 x with h | h
    · exact Or.inl h
    · exact Or.inr h
  | deliver P c => exact Or.inl (deliverStepG_flip SM E P c ω.1.2 ω.2 x)
  | inject P c => exact Or.inl (injectStepG_flip SM ΔSM E P c ω.1.2 ω.2 x)
  | corr P => exact Or.inl (corrStepG_flip E P x)

/-- The loss on a leak commutes with the bit flip. -/
theorem loseIfLeakG_flip (tLStar : WithBot ℕ) (tStar : ℕ)
    (r : Option (SessAnswer S) × GhostState S Γ) :
    loseIfLeakG tLStar tStar (Prod.map id flipG r) =
      Prod.map id flipG (loseIfLeakG tLStar tStar r) := by
  unfold loseIfLeakG loseIfLeak
  by_cases h : tLStar < r.2.1.tL ∧ r.2.1.tL < (tStar : WithBot ℕ)
  · have h' : tLStar < (flipB r.2.1).tL ∧ (flipB r.2.1).tL < (tStar : WithBot ℕ) := h
    simp only [Prod.map, id, flipG, h, h', and_self, ite_true]
    rfl
  · have h' : ¬ (tLStar < (flipB r.2.1).tL ∧ (flipB r.2.1).tL < (tStar : WithBot ℕ)) := h
    simp only [Prod.map, id, flipG, h, h', ite_false]

/-- One call of the flagged game commutes with the bit flip, or sets `u` at both bits. -/
theorem flagStep_flip [DecidableEq H] (SM : SessionGhostScheme K CA CS CR S H Γ CG)
    (hsend : ∀ P s γ m m' cs cg, m.size = m'.size →
      (SM.send P s γ m cs cg).isSome = (SM.send P s γ m' cs cg).isSome)
    (ΔSM E ptLen : ℕ) (tLStar : WithBot ℕ) (tStar : ℕ) (q : SessQuery CS)
    (ω : (CS × CR) × CG) (x : FlagState S Γ) :
    flagStep SM ΔSM E ptLen tLStar tStar q ω (flipF x) =
        Prod.map id flipF (flagStep SM ΔSM E ptLen tLStar tStar q ω x) ∨
      ((flagStep SM ΔSM E ptLen tLStar tStar q ω x).2.2.1 = true ∧
        (flagStep SM ΔSM E ptLen tLStar tStar q ω (flipF x)).2.2.1 = true) := by
  have hx : (flipF x).1 = flipG x.1 := rfl
  rcases sessStepG_flip SM hsend ΔSM E ptLen tStar q ω x.1 with h | ⟨h1, h2⟩
  · left
    unfold flagStep
    rw [hx, h, loseIfLeakG_flip]
    rfl
  · right
    unfold flagStep
    rw [hx]
    simp [h1, h2]

end FlipStep

/-! ## The bookkeeping read by the stop -/

section Book

variable {S M C : Type}

/-- A party does not receive in the epoch `t` exactly when it is the peer of the receiver of
`t`. -/
theorem receivingValue_eq_false_iff (P : Party) (t : ℕ) :
    P.receivingValue t = false ↔ P = (rcvOf t).other := by
  cases P <;> grind [Party.receivingValue, rcvOf, Party.other]

/-- After `ep-mgmt` the party is at an epoch it sends in. -/
theorem epMgmt_receivingValue (ΔSM : ℕ) (P : Party) (flag : RandFlag) (st : SMState S M C) :
    P.receivingValue ((epMgmt ΔSM P flag st).t P) = false := by
  unfold epMgmt
  by_cases h : P.receivingValue (st.t P) = true
  · rw [ite_eq_left h]
    simp only [Function.update_self]
    cases P <;> simp [Party.receivingValue] at h ⊢ <;> omega
  · rw [ite_eq_right h]
    simpa using h

/-- `ep-mgmt` does not decrease the epoch counters. -/
theorem epMgmt_t_le (ΔSM : ℕ) (P : Party) (flag : RandFlag) (st : SMState S M C) (Q : Party) :
    st.t Q ≤ (epMgmt ΔSM P flag st).t Q := by
  unfold epMgmt
  by_cases h : P.receivingValue (st.t P) = true
  · rw [ite_eq_left h]
    by_cases hQ : Q = P
    · subst hQ
      simp
    · simp [Function.update_of_ne hQ]
  · rw [ite_eq_right h]

/-- `ep-mgmt` with fresh coins keeps `t_L`. -/
@[simp] theorem epMgmt_good_tL (ΔSM : ℕ) (P : Party) (st : SMState S M C) :
    (epMgmt ΔSM P .good st).tL = st.tL := by
  unfold epMgmt
  split_ifs <;> simp_all

/-- `ep-mgmt` keeps the sets of records and the status. -/
@[simp] theorem epMgmt_lists (ΔSM : ℕ) (P : Party) (flag : RandFlag) (st : SMState S M C) :
    (epMgmt ΔSM P flag st).trans = st.trans ∧ (epMgmt ΔSM P flag st).comp = st.comp ∧
      (epMgmt ΔSM P flag st).chall = st.chall ∧ (epMgmt ΔSM P flag st).status = st.status := by
  unfold epMgmt
  split_ifs <;> simp

/-- **The invariant of the stop on the session variables**, for the flags `u` and `z`: every
record in transmission or compromised is at an epoch its sender sends in; at `z`, `u` is unset,
`t* ≤ t_L` and `t* ≤ max(t_A, t_B)`; at `u`, while the receiver of `t*` is below `t*`, a
challenge of epoch `t*` is held in `chall`. -/
def StopCore (tStar : ℕ) (st : SMState S M C) (u z : Bool) : Prop :=
  (∀ y ∈ st.trans ++ st.comp, y.P.receivingValue y.t = false) ∧
  (z = true → u = false ∧ ((tStar : ℕ) : WithBot ℕ) ≤ st.tL ∧
    tStar ≤ max (st.t .A) (st.t .B)) ∧
  (u = true → st.t (rcvOf tStar) < tStar →
    ∃ y ∈ st.chall, y.P = (rcvOf tStar).other ∧ y.t = tStar)

/-- At `t* ≤ t_L` and `0 < Δ_SM` no party at `t*` is safe to challenge. -/
theorem safeCh_false_of_le {ΔSM tStar : ℕ} (hΔ : 0 < ΔSM) (st : SMState S M C) (P : Party)
    (hle : ((tStar : ℕ) : WithBot ℕ) ≤ st.tL) (ht : st.t P = tStar) :
    safeCh ΔSM st P = false := by
  unfold safeCh
  rw [ht, decide_eq_false_iff_not]
  intro hc
  have h1 : ((tStar : ℕ) : WithBot ℕ) + (ΔSM : WithBot ℕ) ≤ ((tStar : ℕ) : WithBot ℕ) :=
    le_trans (add_le_add_left hle _) hc
  have h2 : tStar + ΔSM ≤ tStar := by exact_mod_cast h1
  omega

/-- The invariant is kept by a successful `Send`, whose step answers a challenge (`a`) only at
a party at `t*` safe to challenge. -/
theorem stopCore_send {ΔSM tStar : ℕ} (hΔ : 0 < ΔSM) (st : SMState S M C) (P : Party)
    (flag : RecordFlag) (m : M) (c : C) (s' : S) (u z a : Bool) (h : StopCore tStar st u z)
    (ha : a = true → flag = .chall ∧ safeCh ΔSM (epMgmt ΔSM P .good st) P = true ∧
      (epMgmt ΔSM P .good st).t P = tStar) :
    StopCore tStar { sendBook ΔSM P flag m c st with s := Function.update st.s P s' }
      (u || a) z := by
  obtain ⟨hrec, hz, hu⟩ := h
  have hl := epMgmt_lists ΔSM P .good st
  have hrv := epMgmt_receivingValue ΔSM P .good st
  have hmono := epMgmt_t_le ΔSM P .good st
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    simp only [sendBook, record] at hy
    grind
  · intro hz1
    obtain ⟨hu0, htL, hmax⟩ := hz hz1
    have ha0 : a = false := by
      cases ha' : a
      · rfl
      · obtain ⟨-, hs, ht⟩ := ha ha'
        rw [safeCh_false_of_le hΔ _ P (by simpa using htL) ht] at hs
        exact absurd hs (by simp)
    refine ⟨by simp [hu0, ha0], ?_, ?_⟩
    · simpa [sendBook, record] using htL
    · simp only [sendBook, record]
      have := hmono .A
      have := hmono .B
      omega
  · intro hu1 hlt
    simp only [sendBook, record] at hlt ⊢
    cases hu' : u
    · have ha1 : a = true := by simpa [hu'] using hu1
      obtain ⟨hf, -, ht⟩ := ha ha1
      refine ⟨⟨P, (epMgmt ΔSM P .good st).t P, (epMgmt ΔSM P .good st).i P + 1, m, c⟩,
        by simp [hf], ?_, ht⟩
      rw [ht] at hrv
      exact (receivingValue_eq_false_iff P tStar).1 hrv
    · obtain ⟨y, hy, hyP, hyt⟩ := hu hu' (lt_of_le_of_lt (hmono _) hlt)
      refine ⟨y, ?_, hyP, hyt⟩
      split_ifs <;> simp [hy]

/-- The invariant is kept by a successful receipt of a record in transmission or compromised. -/
theorem stopCore_receive {tStar : ℕ} (st : SMState S M C) (P : Party) (y : SMRecord M C) (s' : S)
    (u z : Bool) (hy : y ∈ st.trans ++ st.comp) (hyP : y.P = P.other)
    (h : StopCore tStar st u z) :
    StopCore tStar { receiveBook P y st with s := Function.update st.s P s' } u z := by
  obtain ⟨hrec, hz, hu⟩ := h
  have hmono : ∀ Q, st.t Q ≤ (receiveBook P y st).t Q := by
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      simp [receiveBook, delete]
    · simp [receiveBook, delete, Function.update_of_ne hQ]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [receiveBook, delete, List.mem_append, List.mem_filter] at hx
    exact hrec x (by grind)
  · intro hz1
    obtain ⟨hu0, htL, hmax⟩ := hz hz1
    refine ⟨hu0, by simpa [receiveBook, delete] using htL, ?_⟩
    have := hmono .A
    have := hmono .B
    change tStar ≤ max ((receiveBook P y st).t .A) ((receiveBook P y st).t .B)
    omega
  · intro hu1 hlt
    change (receiveBook P y st).t (rcvOf tStar) < tStar at hlt
    obtain ⟨x, hx, hxP, hxt⟩ := hu hu1 (lt_of_le_of_lt (hmono _) hlt)
    refine ⟨x, ?_, hxP, hxt⟩
    have hne : ¬ (x.t = y.t ∧ x.i = y.i) := by
      rintro ⟨hxy, -⟩
      have hrv := hrec y hy
      rw [← hxy, hxt, receivingValue_eq_false_iff, hyP] at hrv
      have hP : P = rcvOf tStar := by cases P <;> cases h' : rcvOf tStar <;> simp_all [Party.other]
      rw [← hP] at hlt
      have : y.t ≤ (receiveBook P y st).t P := by simp [receiveBook, delete]
      omega
    simp only [receiveBook, delete, List.mem_filter]
    exact ⟨hx, by grind⟩

/-- The invariant is kept by an accepted corruption; the stop (`e`) is set only by a corruption
of the receiver of `t*` below `t*`, with `t* ≤ max(t_A, t_B)`, that no held challenge refuses. -/
theorem stopCore_corr {tStar E : ℕ} (st : SMState S M C) (P : Party) (u z e : Bool)
    (h : StopCore tStar st u z)
    (he : e = true → P = rcvOf tStar ∧ st.t P < tStar ∧ tStar ≤ max (st.t .A) (st.t .B) ∧
      (st.chall.any fun y => decide (y.P = P.other) && held E P st y) = false) :
    StopCore tStar (corrBook P st) u (z || e) := by
  obtain ⟨hrec, hz, hu⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [corrBook, List.mem_append, List.mem_filter] at hx
    exact hrec x (by grind)
  · intro hz1
    have hmaxtL : tStar ≤ max (st.t .A) (st.t .B) →
        ((tStar : ℕ) : WithBot ℕ) ≤ (corrBook P st).tL := fun hm => by
      simp only [corrBook]
      exact_mod_cast hm
    cases hz' : z
    · have he1 : e = true := by simpa [hz'] using hz1
      obtain ⟨hP, hlt, hmax, hany⟩ := he he1
      refine ⟨?_, hmaxtL hmax, hmax⟩
      cases hu' : u
      · rfl
      · subst hP
        obtain ⟨y, hy, hyP, hyt⟩ := hu hu' hlt
        have : (st.chall.any fun y => decide (y.P = (rcvOf tStar).other) &&
            held E (rcvOf tStar) st y) = true := by
          rw [List.any_eq_true]
          exact ⟨y, hy, by simp [hyP, held, hyt]; omega⟩
        rw [hany] at this
        exact absurd this (by simp)
    · obtain ⟨hu0, -, hmax⟩ := hz hz'
      exact ⟨hu0, hmaxtL hmax, hmax⟩
  · intro hu1 hlt
    exact hu hu1 hlt

end Book

/-! ## The invariant of the stop in the flagged game -/

section Stop

variable {K CA CS CR S H Γ CG : Type} [DecidableEq H]

/-- **The invariant of the flagged game**: the game is not won (the session game has no `win`)
and `StopCore` holds for the flags. -/
def StopInv (tStar : ℕ) (x : FlagState S Γ) : Prop :=
  x.1.1.status ≠ .won ∧ StopCore tStar x.1.1 x.2.1 x.2.2

/-- **At the stop no challenge has been answered.** -/
theorem StopInv.u_eq_false {tStar : ℕ} {x : FlagState S Γ} (h : StopInv tStar x)
    (hz : x.2.2 = true) : x.2.1 = false :=
  (h.2.2.1 hz).1

/-- One call of the ghost game keeps the status and `StopCore`, with `u` set by an answered
challenge and `z` by the stop. -/
theorem sessStepG_stopCore {ΔSM : ℕ} (hΔ : 0 < ΔSM) (SM : SessionGhostScheme K CA CS CR S H Γ CG)
    (E ptLen tStar : ℕ) (q : SessQuery CS) (ω : (CS × CR) × CG) (x : GhostState S Γ)
    (u z : Bool) (h : StopCore tStar x.1 u z) :
    (sessStepG SM ΔSM E ptLen tStar q ω x).2.1.status = x.1.status ∧
      StopCore tStar (sessStepG SM ΔSM E ptLen tStar q ω x).2.1
        (u || challAnswered q (sessStepG SM ΔSM E ptLen tStar q ω x).1)
        (z || stopEvent tStar x.1 q (sessStepG SM ΔSM E ptLen tStar q ω x).1) := by
  have hsb : ∀ P flag m c, (sendBook ΔSM P flag m c x.1).status = x.1.status := by
    intro P flag m c
    simp [sendBook, record, epMgmt_lists]
  cases q with
  | transmit P m r =>
    simp only [sessStepG, challAnswered, stopEvent, Bool.or_false]
    unfold sendStepG
    cases SM.send P (x.1.s P) x.2 m ω.1.1 ω.2 with
    | none => exact ⟨rfl, h⟩
    | some w =>
      obtain ⟨s', γ', c⟩ := w
      refine ⟨hsb P .norm m c, ?_⟩
      simpa using stopCore_send hΔ x.1 P .norm m c s' u z false h (fun h => absurd h (by simp))
  | chall P m₀ m₁ r =>
    simp only [sessStepG, challAnswered, stopEvent, Bool.or_false, challStepG]
    by_cases hc : safeCh ΔSM (epMgmt ΔSM P .good x.1) P = true ∧ m₀.size = ptLen ∧
        m₁.size = ptLen ∧ (epMgmt ΔSM P .good x.1).t P = tStar
    · rw [ite_eq_left hc]
      unfold sendStepG
      cases SM.send P (x.1.s P) x.2 (if x.1.b = true then m₁ else m₀) ω.1.1 ω.2 with
      | none => simpa using h
      | some w =>
        obtain ⟨s', γ', c⟩ := w
        refine ⟨hsb P .chall (if x.1.b = true then m₁ else m₀) c, ?_⟩
        simpa using stopCore_send hΔ x.1 P .chall (if x.1.b = true then m₁ else m₀) c s' u z
          true h (fun _ => ⟨rfl, hc.1, hc.2.2.2⟩)
    · rw [ite_eq_right hc]
      simpa using h
  | deliver P c =>
    simp only [sessStepG, challAnswered, stopEvent, Bool.or_false]
    unfold deliverStepG
    cases hf : x.1.trans.find? (fun y => decide (y.P = P.other ∧ y.c = c)) with
    | none => exact ⟨rfl, h⟩
    | some y =>
      dsimp only
      by_cases hh : held E P x.1 y = true
      · simp only [hh, ite_true]
        cases SM.rcv P (x.1.s P) x.2 c ω.1.2 ω.2 with
        | none => exact ⟨rfl, h⟩
        | some w =>
          obtain ⟨s', γ', m'⟩ := w
          have hy := List.mem_of_find?_eq_some hf
          have hyP : y.P = P.other := by
            have := List.find?_some hf
            simp only [decide_eq_true_eq] at this
            exact this.1
          refine ⟨by simp [receiveBook, delete], ?_⟩
          exact stopCore_receive x.1 P y s' u z (List.mem_append_left _ hy) hyP h
      · simp only [hh]
        exact ⟨rfl, h⟩
  | inject P c =>
    simp only [sessStepG, challAnswered, stopEvent, Bool.or_false]
    unfold injectStepG
    by_cases hr : injectReq ΔSM P c x.1 = true
    · simp only [hr, ite_true]
      cases hf : x.1.comp.find? (corresponds SM.hdr P c) with
      | none => exact ⟨rfl, h⟩
      | some y =>
        dsimp only
        by_cases hh : held E P x.1 y = true
        · simp only [hh, ite_true]
          cases SM.rcv P (x.1.s P) x.2 c ω.1.2 ω.2 with
          | none => exact ⟨rfl, h⟩
          | some w =>
            obtain ⟨s', γ', m'⟩ := w
            have hy := List.mem_of_find?_eq_some hf
            have hyP : y.P = P.other := by
              have := List.find?_some hf
              simp only [corresponds, decide_eq_true_eq] at this
              exact this.1
            refine ⟨by simp [receiveBook, delete], ?_⟩
            exact stopCore_receive x.1 P y s' u z (List.mem_append_right _ hy) hyP h
        · simp only [hh]
          exact ⟨rfl, h⟩
    · simp only [hr]
      exact ⟨rfl, h⟩
  | corr P =>
    simp only [sessStepG, challAnswered, Bool.or_false, corrStepG, corrStep]
    by_cases hc : (x.1.chall.any fun y => decide (y.P = P.other) && held E P x.1 y) = true
    · rw [ite_eq_left hc]
      simpa [stopEvent] using h
    · rw [ite_eq_right hc]
      refine ⟨rfl, stopCore_corr (E := E) x.1 P u z _ h fun he => ?_⟩
      simp only [stopEvent, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq] at he
      exact ⟨he.1.1, he.1.2, he.2, by simpa using hc⟩

/-- One call of the flagged game keeps `StopInv`. -/
theorem flagStep_stopInv {ΔSM : ℕ} (hΔ : 0 < ΔSM) (SM : SessionGhostScheme K CA CS CR S H Γ CG)
    (E ptLen : ℕ) (tLStar : WithBot ℕ) (tStar : ℕ) (q : SessQuery CS) (ω : (CS × CR) × CG)
    (x : FlagState S Γ) (h : StopInv tStar x) :
    StopInv tStar (flagStep SM ΔSM E ptLen tLStar tStar q ω x).2 := by
  obtain ⟨hs, hc⟩ := h
  obtain ⟨hst, hcore⟩ := sessStepG_stopCore hΔ SM E ptLen tStar q ω x.1 x.2.1 x.2.2 hc
  unfold flagStep loseIfLeakG loseIfLeak
  split_ifs
  · exact ⟨by simp, hcore⟩
  · exact ⟨hst ▸ hs, hcore⟩

variable [Fintype CS] [Nonempty CS] [Fintype CR] [Nonempty CR] [Fintype CG] [Nonempty CG]

/-- **Every call of the flagged game keeps `StopInv`**, for `0 < Δ_SM`. -/
theorem sessOracleF_stopInv {ΔSM : ℕ} (hΔ : 0 < ΔSM)
    (SM : SessionGhostScheme K CA CS CR S H Γ CG) (E ptLen : ℕ) (tLStar : WithBot ℕ)
    (tStar : ℕ) (x : FlagState S Γ) (q : SessQuery CS) (h : StopInv tStar x) :
    ∀ y ∈ (sessOracleF SM ΔSM E ptLen tLStar tStar x q).support, StopInv tStar y.2 := by
  intro y hy
  unfold sessOracleF whileRunning at hy
  split_ifs at hy
  · rw [PMF.support_map] at hy
    obtain ⟨ω, -, rfl⟩ := hy
    exact flagStep_stopInv hΔ SM E ptLen tLStar tStar q ω x h
  · simp only [oracleExit, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact h

/-- **No challenge is answered after the stop**: a call from a stopped state of the invariant
leaves `u` unset. -/
theorem sessOracleF_no_chall_after_stop {ΔSM : ℕ} (hΔ : 0 < ΔSM)
    (SM : SessionGhostScheme K CA CS CR S H Γ CG) (E ptLen : ℕ) (tLStar : WithBot ℕ)
    (tStar : ℕ) (x : FlagState S Γ) (q : SessQuery CS) (h : StopInv tStar x)
    (hz : x.2.2 = true) :
    ∀ y ∈ (sessOracleF SM ΔSM E ptLen tLStar tStar x q).support, y.2.2.1 = false := fun y hy =>
  (sessOracleF_stopInv hΔ SM E ptLen tLStar tStar x q h y hy).u_eq_false
    (sessOracleF_z_sticky SM ΔSM E ptLen tLStar tStar x q hz y hy)

/-- One call of the flagged game commutes with the bit flip at every outcome without an
answered challenge. -/
theorem sessOracleF_flip_apply (SM : SessionGhostScheme K CA CS CR S H Γ CG)
    (hsend : ∀ P s γ m m' cs cg, m.size = m'.size →
      (SM.send P s γ m cs cg).isSome = (SM.send P s γ m' cs cg).isSome)
    (ΔSM E ptLen : ℕ) (tLStar : WithBot ℕ) (tStar : ℕ) (x : FlagState S Γ) (q : SessQuery CS)
    (y : Option (SessAnswer S) × FlagState S Γ) (hy : ¬ y.2.2.1 = true) :
    (sessOracleF SM ΔSM E ptLen tLStar tStar x q).map (Prod.map id flipF) y =
      sessOracleF SM ΔSM E ptLen tLStar tStar (flipF x) q y := by
  unfold sessOracleF whileRunning
  have hst : (flipF x).1.1.status = x.1.1.status := rfl
  rw [hst]
  split_ifs
  · rw [PMF.map_comp]
    refine map_apply_eq_of_eq_or _ _ _ (fun y => y.2.2.1 = true) (fun ω => ?_) y hy
    rcases flagStep_flip SM hsend ΔSM E ptLen tLStar tStar q ω x with e | e
    · exact Or.inl e.symm
    · exact Or.inr e
  · simp only [oracleExit, PMF.pure_map]
    rfl

end Stop

/-! ## The coin at the stop -/

section Coin

variable {K CA CS CR S H Γ CG : Type} [DecidableEq H]

/-- The outcome of a game that is not won, at the negated bit, is the negated outcome. -/
theorem gameOutcome_not (status : Status) (hs : status ≠ .won) (b a : Bool) :
    gameOutcome status (!b) a = (gameOutcome status b a).map not := by
  cases status with
  | running => cases a <;> cases b <;> simp [gameOutcome, PMF.pure_map]
  | won => exact absurd rfl hs
  | lost =>
    refine PMF.ext fun v => ?_
    simp only [gameOutcome]
    rw [PMF.map_apply_of_involutive _ _ (fun b => Bool.not_not b)]
    simp [PMF.uniformFintype_apply]
  | ended => cases a <;> cases b <;> simp [gameOutcome, PMF.pure_map]

/-- The bit flip of the flagged game is an involution. -/
theorem flipF_involutive : Function.Involutive (flipF : FlagState S Γ → FlagState S Γ) := by
  rintro ⟨⟨st, γ⟩, u, z⟩
  change ((flipB (flipB st), γ), u, z) = _
  rw [flipB_involutive st]

variable [Fintype CS] [Nonempty CS] [Fintype CR] [Nonempty CR] [Fintype CG] [Nonempty CG]

/-- **A1a at the session game.** From the initial states `s_A`, `s_B`, the ghost `γ` and a uniform bit, the
outcome distribution of the flagged game is unchanged when the outcome is replaced by a fair
coin at the stop, for `0 < Δ_SM` and a ghost scheme whose `Send` succeeds or fails independently
of the plaintext at a given length. -/
theorem bind_run_sessOracleF_eq_coin {ΔSM : ℕ} (hΔ : 0 < ΔSM)
    (SM : SessionGhostScheme K CA CS CR S H Γ CG)
    (hsend : ∀ P s γ m m' cs cg, m.size = m'.size →
      (SM.send P s γ m cs cg).isSome = (SM.send P s γ m' cs cg).isSome)
    (E ptLen : ℕ) (tLStar : WithBot ℕ) (tStar : ℕ) (sA sB : S) (γ : Γ)
    (A : SessAdversary S CS) :
    ((PMF.uniformFintype Bool).bind fun b =>
      (OracleAdv.run (sessOracleF SM ΔSM E ptLen tLStar tStar) A
        ((initState sA sB b, γ), false, false)).bind fun y =>
          gameOutcome y.2.1.1.status y.2.1.1.b y.1) =
    (PMF.uniformFintype Bool).bind fun b =>
      (OracleAdv.run (sessOracleF SM ΔSM E ptLen tLStar tStar) A
        ((initState sA sB b, γ), false, false)).bind fun y =>
          if y.2.2.2 = true then PMF.uniformFintype Bool
          else gameOutcome y.2.1.1.status y.2.1.1.b y.1 := by
  classical
  set O := sessOracleF SM ΔSM E ptLen tLStar tStar with hO
  let start : Bool → FlagState S Γ := fun b => ((initState sA sB b, γ), false, false)
  set μ := (PMF.uniformFintype Bool).map start with hμdef
  have hL : ∀ g : Bool × FlagState S Γ → PMF Bool,
      ((PMF.uniformFintype Bool).bind fun b => (OracleAdv.run O A (start b)).bind g) =
        (μ.bind fun s => OracleAdv.run O A s).bind g := by
    intro g
    rw [hμdef, PMF.bind_map, PMF.bind_bind]
    rfl
  have h0 : ∀ s ∈ μ.support, StopInv tStar s := by
    intro s hs
    rw [hμdef, PMF.support_map] at hs
    obtain ⟨b, -, rfl⟩ := hs
    refine ⟨by simp [start, initState], ?_, ?_, ?_⟩
    · simp [start, initState]
    · simp [start]
    · simp [start]
  have hinv : ∀ y ∈ (μ.bind fun s => OracleAdv.run O A s).support, StopInv tStar y.2 := by
    intro y hy
    rw [PMF.mem_support_bind_iff] at hy
    obtain ⟨s, hs, hy⟩ := hy
    exact OracleAdv.run_support_inv O (StopInv tStar)
      (fun t d x ht hx => sessOracleF_stopInv hΔ SM E ptLen tLStar tStar t d ht x hx) A s
      (h0 s hs) y hy
  have hunot : (PMF.uniformFintype Bool).map not = PMF.uniformFintype Bool := by
    refine PMF.ext fun v => ?_
    rw [PMF.map_apply_of_involutive _ _ (fun b => Bool.not_not b)]
    simp [PMF.uniformFintype_apply]
  have hmap : μ.map flipF = μ := by
    rw [hμdef, PMF.map_comp]
    have : flipF ∘ start = start ∘ not := funext fun b => rfl
    rw [this, ← PMF.map_comp, hunot]
  have hμ : ∀ s, μ (flipF s) = μ s := fun s => by
    rw [← PMF.map_apply_of_involutive μ flipF flipF_involutive s, hmap]
  have key := OracleAdv.bind_run_bind_eq_coin_of_flip O μ flipF (fun s => s.2.1 = true)
    (fun s => s.2.2 = true ∧ StopInv tStar s)
    (fun y => gameOutcome y.2.1.1.status y.2.1.1.b y.1) flipF_involutive
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) hμ
    (fun s d hs y hy => sessOracleF_u_sticky SM ΔSM E ptLen tLStar tStar s d hs y hy)
    (fun s _ hz hu => by simp [hz.2.u_eq_false hz.1] at hu)
    (fun _ _ _ y _ hz hu => by simp [hz.2.u_eq_false hz.1] at hu)
    (fun s d _ y hy => sessOracleF_flip_apply SM hsend ΔSM E ptLen tLStar tStar s d y hy)
    (fun a s hz => gameOutcome_not _ hz.2.1 s.1.1.b a) A
  change ((PMF.uniformFintype Bool).bind fun b => (OracleAdv.run O A (start b)).bind _) =
    (PMF.uniformFintype Bool).bind fun b => (OracleAdv.run O A (start b)).bind _
  rw [hL, hL, key]
  refine PMF.bind_congr_support _ _ _ fun y hy => ?_
  have hi := hinv y hy
  by_cases hz : y.2.2.2 = true <;> simp [hz, hi]

variable [Fintype K] [Nonempty K] [Fintype CA] [Nonempty CA]

/-- **The coin at the stop in the ghost game.** The winning event of the privacy game of a
ghost scheme is that of the flagged game with the outcome replaced by a fair coin at the stop,
for `0 < Δ_SM` and a ghost scheme whose `Send` succeeds or fails independently of the plaintext
at a given length. -/
theorem sessWinsOfG_eq_coin_at_stop {ΔSM : ℕ} (hΔ : 0 < ΔSM)
    (SM : SessionGhostScheme K CA CS CR S H Γ CG)
    (hsend : ∀ P s γ m m' cs cg, m.size = m'.size →
      (SM.send P s γ m cs cg).isSome = (SM.send P s γ m' cs cg).isSome)
    (E ptLen : ℕ) (tLStar : WithBot ℕ) (tStar : ℕ) (A : SessAdversary S CS) :
    sessWinsOfG (initOfG SM) (sessOracleG SM ΔSM E ptLen tLStar tStar) A =
      (PMF.uniformFintype K).bind fun k => (PMF.uniformFintype CA).bind fun ca =>
        (PMF.uniformFintype CG).bind fun cg => (PMF.uniformFintype Bool).bind fun b =>
          match initOfG SM k ca cg b with
          | none => PMF.uniformFintype Bool
          | some x =>
            (OracleAdv.run (sessOracleF SM ΔSM E ptLen tLStar tStar) A (x, false, false)).bind
              fun y => if y.2.2.2 = true then PMF.uniformFintype Bool
                else gameOutcome y.2.1.1.status y.2.1.1.b y.1 := by
  have herase : ∀ x : GhostState S Γ,
      (OracleAdv.run (sessOracleG SM ΔSM E ptLen tLStar tStar) A x).bind
          (fun y => gameOutcome y.2.1.status y.2.1.b y.1) =
        (OracleAdv.run (sessOracleF SM ΔSM E ptLen tLStar tStar) A (x, false, false)).bind
          fun y => gameOutcome y.2.1.1.status y.2.1.1.b y.1 := fun x => by
    rw [← run_sessOracleF_map SM ΔSM E ptLen tLStar tStar A (x, false, false), PMF.bind_map]
    rfl
  unfold sessWinsOfG
  refine congrArg _ (funext fun k => congrArg _ (funext fun ca =>
    congrArg _ (funext fun cg => ?_)))
  rcases hA : SM.initA k ca SM.initΓ cg with ⟨_ | sA, γ⟩
  · simp [initOfG, hA]
  · cases hB : SM.initB k with
    | none => simp [initOfG, hA, hB]
    | some sB =>
      simp only [initOfG, hA, hB, Option.bind_some, Option.map_some, herase]
      exact bind_run_sessOracleF_eq_coin hΔ SM hsend E ptLen tLStar tStar sA sB γ A

end Coin

end CatCrypt.Crypto.Messaging.ACD19.Session

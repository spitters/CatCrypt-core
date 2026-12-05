/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Assumptions.AEAD
public import CatCryptCore.Crypto.OracleAdversary

/-!
# The definitions of Alwen, Coretti and Dodis for secure messaging

The secure-messaging game of Alwen, Coretti and Dodis, its privacy variant, and the games of the
primitives named by their Theorem 12. Of the repairs R1 to R12 below, R1 to R9 are in this
module and R10 to R12 are in the constructions of `ACD19.Construction`. The numbering is that of
the authors' copy of 27 March 2019.

Conventions of §2.1 of the paper:

* `req`: an oracle whose condition fails answers `none` and leaves the state as it was before
  the call, so that all actions of the oracle are undone;
* `win` sets the status `won` and the game stops, as in the proof of Lemma 16 ("the game ends
  upon `win`"): the instructions after `win` are not executed and later calls answer `none`;
* `end` sets the status `ended`: the call returns its values and later calls answer `none`;
* the secret bit `b` is a Boolean, `false` for `0` and `true` for `1`;
* the sets `trans`, `chall` and `comp` are lists that are read through membership. Where the
  paper selects a record "for some" values of its components, the earliest record is selected;
* the advantage of an indistinguishability game is `2 * |P[A wins] - 1/2|`.

Where a definition chooses a reading of an ambiguous clause, corrects a misprint or repairs a
printed clause, its docstring says so under "Reading", "Misprint" or "Repair" with the name of
the change. A statement over these definitions is a statement with the repairs R1 to R9; over
the constructions of `ACD19.Construction` it is one with the repairs R1 to R12.

The running time `t` of an attacker is not a parameter of these definitions.

## Repairs

In this module:

* R1 (Figure 7, `corr`; `ppOracle`): the oracle sets `corr ← true`.
* R2 (Figure 7, `process`; `ppOracle`): the PRF challenges are the last phase: `process` requires
  `¬prf`.
* R3 (Figure 7, `chall-prf`; `ppOracle`): for `b = 1` the outputs are those of a random function
  of `I`.
* R4 (Figure 5, `inject`; `fsAEADOracle`): after a corruption of the sender, an accepted
  injection at an index that is not yet sent is answered as a rejection and changes nothing.
* R5 (Figure 5, `inject`; `fsAEADOracle`): a rejection does no bookkeeping.
* R6 (Figure 2 and §3.3, `inject` and `deliver`; `injectFinish`, `deliver`): a rejection does no
  bookkeeping.
* R7 (Figure 2, `inject`; `unsentUnsafe`, `inject`): an accepted injection at an index that was
  not sent is answered as a rejection and changes nothing in the epoch `t_L + 1`, while it is
  not safe and the receiver can still have its chain open.
* R8 (Figure 1, `decrypt`; `otCCAOracle`): the associated data is compared together with the
  ciphertext.
* R9 (Figure 1, `encrypt`; `uniformOfLength`, `otCCAOracle`): the random ciphertext has the
  length of the real one.

In the module `ACD19.Construction`:

* R10 (Figure 6, `skip`; `chainSkip`): a skipped key is stored at its own index.
* R11 (Figure 6, `FS-Rcv`; `chainKeyAt`): a used index has no key.
* R12 (§4.2.1, `FS-Max`; `chainRcv`, `chainFS`): after `FS-Max(v, ℓ)` the indices above `ℓ` are
  rejected and their stored keys are removed.

## Misprints

* M1 (Figure 2, `chall-A`): the state argument of `Send`.
* M2 (Definition 11): `priv` for `auth`.
* M3 (Figure 3): the party of `γ`.
* M4 (Figure 5): the parties of the oracles.
* M5 (Figure 5): the state and the records of the receiving oracles.
* M6 (Figure 5, `transmit-A`): the returned ciphertext.

## Main definitions

* `SMScheme`, `smOracle`, `smAdvantage`, `IsSMAttacker`: Definition 6, Figure 2, Definition 8
* `privOracle`, `SMPrivAdversary`, `smPrivAdvantage`, `IsSMPrivAttacker`: the privacy game of
  §3.3 and Definition 11
* `otCCAOracle`, `otCCAAdvantage`: Figure 1 and Definition 2
* `CKAScheme`, `ckaOracle`, `ckaRorAdvantage`: Definition 12, Figure 3, Definition 13
* `FSAEADScheme`, `fsAEADOracle`, `fsAEADAdvantage`: Definition 14, Figure 5, Definition 15
* `PRFPRNGScheme`, `ppOracle`, `ppAdvantage`: Definition 16, Figure 7, Definition 17

## Main results

The module has definitions only.

## References

* J. Alwen, S. Coretti, Y. Dodis, *The Double Ratchet: Security Notions, Proofs, and
  Modularization for the Signal Protocol*, EUROCRYPT 2019; authors' copy of 27 March 2019,
  <https://cims.nyu.edu/~dodis/ps/signal.pdf>
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging.ACD19

open CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open scoped ENNReal

/-! ## Games (§2.1) -/

/-- The parties `A` and `B`. -/
inductive Party
  /-- Party `A`, the sender of the odd epochs. -/
  | A
  /-- Party `B`, the sender of the even epochs. -/
  | B
  deriving DecidableEq

/-- The other party. -/
def Party.other : Party → Party
  | .A => .B
  | .B => .A

/-- The epoch counter `t` has a receiving value for the party: "`P = A` and `t` even or
`P = B` and `t` odd" (Figure 2, `ep-mgmt`). -/
def Party.receivingValue : Party → ℕ → Bool
  | .A, t => decide (t % 2 = 0)
  | .B, t => decide (t % 2 = 1)

/-- The status of a game under the keywords `win` and `end` of §2.1 and the clause "the attacker
loses the game immediately" of §3.3. -/
inductive Status
  /-- The oracles answer. -/
  | running
  /-- `win` was executed. -/
  | won
  /-- The attacker lost the game. -/
  | lost
  /-- `end` was executed. -/
  | ended
  deriving DecidableEq

/-- An exited oracle: no answer, and the state `s` before the call (`req`, §2.1). -/
noncomputable def oracleExit {Ans σ : Type} (s : σ) : PMF (Option Ans × σ) :=
  PMF.pure (none, s)

/-- An oracle step that is executed only while the game runs (§2.1, `win` and `end`). -/
noncomputable def whileRunning {Ans σ : Type} (status : Status) (s : σ)
    (step : PMF (Option Ans × σ)) : PMF (Option Ans × σ) :=
  if status = .running then step else oracleExit s

/-- The event "the attacker wins" of an indistinguishability game (§2.1): `win` was executed, or
the guess `b'` equals `b`. A lost game has as outcome a uniformly random bit (§3.3). -/
noncomputable def gameOutcome (status : Status) (b b' : Bool) : PMF Bool :=
  match status with
  | .won => PMF.pure true
  | .lost => PMF.uniformFintype Bool
  | .running | .ended => PMF.pure (b' == b)

/-- The advantage `2 * |P[A wins] - 1/2|` in an indistinguishability game (§2.1), for the
distribution `wins` of the event that the attacker wins: twice the `Advantage` against a fair
coin. -/
noncomputable def indAdvantage (wins : PMF Bool) : ℝ≥0∞ :=
  2 * Advantage (liftPMF wins) (SPComp.sample Bool)

/-- The argument `flag` that `sam-if-nec` of Figure 2 returns. -/
inductive RandFlag
  /-- The randomness is fresh. -/
  | good
  /-- The randomness is chosen by the attacker. -/
  | bad
  deriving DecidableEq

/-- **`sam-if-nec(r)`** of Figure 2: `r = ⊥` is replaced by a uniform element of `R` with the
flag `good`, any other `r` is returned with the flag `bad`. -/
noncomputable def samIfNec {R : Type} [Fintype R] [Nonempty R] :
    Option R → PMF (R × RandFlag)
  | none => (PMF.uniformFintype R).map fun r => (r, .good)
  | some r => PMF.pure (r, .bad)

/-! ## Secure messaging (Definition 6, Figure 2, Definition 8) -/

/-- **Definition 6**: a secure-messaging scheme `SM = (Init-A, Init-B, Send, Rcv)` with keys
`K`, states `S`, messages `M`, ciphertexts `C` and coins `R` of `Send`. The four algorithms are
probabilistic. The coins of `Send` are explicit, as Figure 2 uses them, and the coins of the
other three are internal. The message `⊥` is `none`. -/
structure SMScheme (K S M C R : Type) where
  /-- `Init-A(k)`: the state `s_A`. -/
  initA : K → PMF S
  /-- `Init-B(k)`: the state `s_B`. -/
  initB : K → PMF S
  /-- `Send(s, m; r)`: the new state and the ciphertext. -/
  send : S → M → R → S × C
  /-- `Rcv(s, c)`: the new state, the epoch number, the index and the message. -/
  rcv : S → C → PMF (S × ℕ × ℕ × Option M)

/-- **Definition 7 (B)**: the values `(t, i)` output by `Rcv` are the function `ti` of the
ciphertext. The reduced inject oracles of §3.3 use this function (footnote 6). -/
def SMScheme.CorrespondsTo {K S M C R : Type} (SM : SMScheme K S M C R) (ti : C → ℕ × ℕ) :
    Prop :=
  ∀ s c, ∀ x ∈ (SM.rcv s c).support, (x.2.1, x.2.2.1) = ti c

/-- A record `(P, t_P, i_P, m, c)` of Figure 2. -/
structure SMRecord (M C : Type) where
  /-- The sender. -/
  P : Party
  /-- The epoch in which the message was sent. -/
  t : ℕ
  /-- The index within the epoch. -/
  i : ℕ
  /-- The message. -/
  m : M
  /-- The ciphertext. -/
  c : C

/-- The argument `flag` of `record` in Figure 2. -/
inductive RecordFlag
  /-- A normal transmission. -/
  | norm
  /-- A challenge transmission. -/
  | chall
  deriving DecidableEq

/-- The variables of the game of Figure 2. The paper's `s_P`, `t_P` and `i_P` are `s P`, `t P`
and `i P`. -/
structure SMState (S M C : Type) where
  /-- The states `s_A` and `s_B`. -/
  s : Party → S
  /-- The epoch counters `t_A` and `t_B`. -/
  t : Party → ℕ
  /-- The message counters `i_A` and `i_B`. -/
  i : Party → ℕ
  /-- The time `t_L` of the last leak, `⊥` for `-∞`. -/
  tL : WithBot ℕ
  /-- The ciphertexts in transmission. -/
  trans : List (SMRecord M C)
  /-- The challenge ciphertexts. -/
  chall : List (SMRecord M C)
  /-- The compromised ciphertexts. -/
  comp : List (SMRecord M C)
  /-- The number of messages sent in each epoch, the last value of the counter of its sender
  (Repair R7). -/
  sent : ℕ → ℕ
  /-- The secret bit. -/
  b : Bool
  /-- The status of the game. -/
  status : Status

/-- The oracle calls of Figure 2, each for both parties. The coins `none` are `r = ⊥`. -/
inductive SMQuery (M C R : Type)
  /-- `transmit-P(m, r)`. -/
  | transmit (P : Party) (m : M) (r : Option R)
  /-- `chall-P(m₀, m₁, r)`. -/
  | chall (P : Party) (m₀ m₁ : M) (r : Option R)
  /-- `deliver-P(c)`. -/
  | deliver (P : Party) (c : C)
  /-- `inject-P(c)`. -/
  | inject (P : Party) (c : C)
  /-- `corr-P`. -/
  | corr (P : Party)

/-- The values returned by the oracles of Figure 2. -/
inductive SMAnswer (S M C : Type)
  /-- The ciphertext `c` returned by `transmit-P` and `chall-P`. -/
  | ciphertext (c : C)
  /-- The triple `(t', i', m')` returned by `deliver-P` and `inject-P`. -/
  | received (t' i' : ℕ) (m' : Option M)
  /-- The state `s_P` returned by `corr-P`. -/
  | state (s : S)

/-- An attacker of the game of Figure 2: adaptive oracle calls, then the guess `b'`. -/
abbrev SMAdversary (S M C R : Type) :=
  OracleAdv (SMQuery M C R) (Option (SMAnswer S M C)) Bool

section SM

variable {K S M C R : Type}

/-- **`safe-ch_P`** of Figure 2: `t_P ≥ t_L + Δ_SM`. -/
def safeCh (ΔSM : ℕ) (st : SMState S M C) (P : Party) : Bool :=
  decide (st.tL + (ΔSM : WithBot ℕ) ≤ (st.t P : WithBot ℕ))

/-- **`safe-inj`** of Figure 2: `min(t_A, t_B) ≥ t_L + Δ_SM`. -/
def safeInj (ΔSM : ℕ) (st : SMState S M C) : Bool :=
  decide (st.tL + (ΔSM : WithBot ℕ) ≤ (min (st.t .A) (st.t .B) : ℕ))

/-- **`ep-mgmt(P, flag)`** of Figure 2: if `t_P` has a receiving value, then `t_L ← t_P + 1`
if `flag = bad` and not `safe-ch_P`, after which `t_P` is incremented and `i_P ← 0`. -/
def epMgmt (ΔSM : ℕ) (P : Party) (flag : RandFlag) (st : SMState S M C) : SMState S M C :=
  if P.receivingValue (st.t P) then
    { st with
      tL := if flag = .bad ∧ safeCh ΔSM st P = false then ((st.t P + 1 : ℕ) : WithBot ℕ)
        else st.tL
      t := Function.update st.t P (st.t P + 1)
      i := Function.update st.i P 0 }
  else st

/-- **`record(P, flag, m, c)`** of Figure 2: the record `(P, t_P, i_P, m, c)` is added to
`trans`, to `comp` if not `safe-ch_P`, and to `chall` if `flag = chall`. The count `sent` of
the epoch `t_P` becomes `i_P` (Repair R7). -/
def record (ΔSM : ℕ) (P : Party) (flag : RecordFlag) (m : M) (c : C) (st : SMState S M C) :
    SMState S M C :=
  let recd : SMRecord M C := ⟨P, st.t P, st.i P, m, c⟩
  { st with
    sent := Function.update st.sent (st.t P) (st.i P)
    trans := st.trans ++ [recd]
    comp := if safeCh ΔSM st P then st.comp else st.comp ++ [recd]
    chall := if flag = .chall then st.chall ++ [recd] else st.chall }

/-- **`delete(t, i)`** of Figure 2: the record `(P, t, i, m, c)`, for some `P`, `m`, `c`, is
removed from `trans`, `chall` and `comp`.

Reading: every record with the epoch `t` and the index `i` is removed, as the figure does not
say in which set the one record is looked up. -/
def delete (t i : ℕ) (st : SMState S M C) : SMState S M C :=
  let keep : SMRecord M C → Bool := fun x => !decide (x.t = t ∧ x.i = i)
  { st with
    trans := st.trans.filter keep
    chall := st.chall.filter keep
    comp := st.comp.filter keep }

/-- The lines `i_P++`, `(s_P, c) ← Send(s_P, m; r)`, `record(P, flag, m, c)`, `return c` that
`transmit-P` and `chall-P` of Figure 2 share.

Misprint M1: `chall-A` prints `Send(m_b; r)`; the state argument `s_A` is supplied. -/
def sendAndRecord (SM : SMScheme K S M C R) (ΔSM : ℕ) (P : Party) (flag : RecordFlag) (m : M)
    (r : R) (st : SMState S M C) : Option (SMAnswer S M C) × SMState S M C :=
  let out := SM.send (st.s P) m r
  (some (.ciphertext out.2),
    record ΔSM P flag m out.2
      { st with
        i := Function.update st.i P (st.i P + 1)
        s := Function.update st.s P out.1 })

/-- **`transmit-P(m, r)`** of Figure 2. -/
noncomputable def transmit [Fintype R] [Nonempty R] (SM : SMScheme K S M C R) (ΔSM : ℕ)
    (P : Party) (m : M) (r : Option R) (st : SMState S M C) :
    PMF (Option (SMAnswer S M C) × SMState S M C) :=
  (samIfNec r).map fun x =>
    sendAndRecord SM ΔSM P .norm m x.1 (epMgmt ΔSM P x.2 st)

/-- **`chall-P(m₀, m₁, r)`** of Figure 2. The function `len` is the message length `|m|`, and
`reqEpoch` is a further condition on `t_P` in the `req` statement: none in Figure 2, `t_P = t*`
in the privacy game of §3.3. The `req` statement is evaluated after `ep-mgmt`, and its failure
also undoes `ep-mgmt`. -/
noncomputable def challenge [Fintype R] [Nonempty R] (SM : SMScheme K S M C R) (ΔSM : ℕ)
    (len : M → ℕ) (reqEpoch : ℕ → Bool) (P : Party) (m₀ m₁ : M) (r : Option R)
    (st : SMState S M C) : PMF (Option (SMAnswer S M C) × SMState S M C) :=
  (samIfNec r).map fun x =>
    let st' := epMgmt ΔSM P x.2 st
    if safeCh ΔSM st' P ∧ len m₀ = len m₁ ∧ reqEpoch (st'.t P) then
      sendAndRecord SM ΔSM P .chall (if st.b then m₁ else m₀) x.1 st'
    else (none, st)

/-- **`deliver-P(c)`** of Figure 2. With `winClause = false` the if-clause with the `win`
instruction is removed, as in the privacy game of §3.3.

Reading: the test `(t, i, m) ∈ chall` names no sender and holds for a record of either party
with these three components.

Repair R6: the printed lines `t_A ← max(t_A, t)` and `delete(t, i)` follow also for `m' = ⊥`,
which is reached without the if-clause. They would delete the record of a challenge whose
decryption failed and allow the receiver, whose state still has its key, to be corrupted. They
are executed only for `m' ≠ ⊥`. -/
noncomputable def deliver [DecidableEq M] [DecidableEq C] (SM : SMScheme K S M C R)
    (winClause : Bool) (P : Party) (c : C) (st : SMState S M C) :
    PMF (Option (SMAnswer S M C) × SMState S M C) :=
  match st.trans.find? fun x => decide (x.P = P.other ∧ x.c = c) with
  | none => oracleExit st
  | some x =>
    (SM.rcv (st.s P) c).map fun (s', t', i', m') =>
      let st' := { st with s := Function.update st.s P s' }
      if winClause ∧ (t', i', m') ≠ (x.t, x.i, some x.m) then
        (none, { st' with status := .won })
      else
        match m' with
        | none => (some (.received t' i' none), st')
        | some m' =>
          let isChall := st.chall.any fun y => decide (y.t = x.t ∧ y.i = x.i ∧ y.m = x.m)
          (some (.received t' i' (if isChall then none else some m')),
            delete x.t x.i { st' with t := Function.update st.t P (max (st.t P) x.t) })

/-- The condition `(B, c) ∉ trans and safe-inj` of `inject-A` in Figure 2, for the party `P`. -/
def injectReq [DecidableEq C] (ΔSM : ℕ) (P : Party) (c : C) (st : SMState S M C) : Bool :=
  !(st.trans.any fun x => decide (x.P = P.other ∧ x.c = c)) && safeInj ΔSM st

/-- The last lines of `inject-P` in Figure 2, after `(s_P, t', i', m') ← Rcv(s_P, c)`:
`t_P ← max(t_P, t')`, `delete(t', i')`, `return (t', i', m')`.

Repair R6: as printed, the first two lines are executed also for `m' = ⊥`. A rejected
ciphertext would then delete the challenge at its `(t', i')`, after which the receiver may be
corrupted, and would move `t_P` away from the epoch of the scheme, after which an honest
delivery executes `win`. For `m' = ⊥` only the state of `Rcv` and its output are passed on. -/
def injectFinish (P : Party) (out : S × ℕ × ℕ × Option M) (st : SMState S M C) :
    Option (SMAnswer S M C) × SMState S M C :=
  let (s', t', i', m') := out
  let st' := { st with s := Function.update st.s P s' }
  (some (.received t' i' m'),
    if m'.isSome then delete t' i' { st' with t := Function.update st.t P (max (st.t P) t') }
    else st')

/-- The pairs `(t', i')` of Repair R7 at which an injection to the receiver `P` cannot count as
a forgery: `t_L < t' < t_L + Δ_SM`, the epoch `t'` is the first one after the last leak,
`t' = t_L + 1`, the receiver can still have its chain open, `t_P ≤ t' + 1`, and the index `i'`
was not sent in `t'`. Every message that is sent in this epoch is in `comp` by `record`. -/
def unsentUnsafe (ΔSM : ℕ) (P : Party) (st : SMState S M C) (t' i' : ℕ) : Bool :=
  decide (st.tL < (t' : WithBot ℕ) ∧ (t' : WithBot ℕ) < st.tL + (ΔSM : WithBot ℕ) ∧
    (t' : WithBot ℕ) = st.tL + 1 ∧ st.t P ≤ t' + 1 ∧ st.sent t' < i')

/-- **`inject-P(c)`** of Figure 2: `win` if `m' ≠ ⊥` and `(P', t', i') ∉ comp`, for the other
party `P'`, unless Repair R7 applies.

Repair R7: the printed condition of `win` takes `comp` as the set of all forgeable pairs, and
`comp` has only pairs that were sent. After `corr-B` at `t_L` the attacker knows the chain of
the epoch `t_L + 1`. For `Δ_SM = 2` both parties can have reached `t_L + 2`, so that `safe-inj`
holds, while `B` still receives in that epoch, as the number of its messages comes with epoch
`t_L + 3`. A forgery at the next index then wins against the scheme of Figure 8. At the pairs of
`unsentUnsafe` the oracle returns `(t', i', ⊥)` and changes nothing, as the reduced inject
oracle of §3.3 does outside `comp`.

The exemption ends when the receiver reaches `t' + 2`, whose header has the number of messages
of `t'`: a forgery into a chain that the receiver must have closed executes `win`. A forgery
into an epoch from `t_L + 2` on, where the CKA has healed, also does. For `Δ_SM ≥ 3` no pair is
exempt when `safe-inj` holds, as then `t_P ≥ t_L + 3`. -/
noncomputable def inject [DecidableEq C] (SM : SMScheme K S M C R) (ΔSM : ℕ) (P : Party) (c : C)
    (st : SMState S M C) : PMF (Option (SMAnswer S M C) × SMState S M C) :=
  if injectReq ΔSM P c st then
    (SM.rcv (st.s P) c).map fun out =>
      let (s', t', i', m') := out
      if m'.isSome ∧
          ¬ (st.comp.any fun x => decide (x.P = P.other ∧ x.t = t' ∧ x.i = i')) then
        if unsentUnsafe ΔSM P st t' i' then (some (.received t' i' none), st)
        else (none, { st with s := Function.update st.s P s', status := .won })
      else injectFinish P out st
  else oracleExit st

/-- **`corr-P`** of Figure 2: `req P' ∉ chall` for the other party `P'`, then the records of
`trans(P')` are added to `comp`, `t_L ← max(t_A, t_B)`, and `s_P` is returned. -/
noncomputable def corrupt (P : Party) (st : SMState S M C) :
    PMF (Option (SMAnswer S M C) × SMState S M C) :=
  if st.chall.any fun x => decide (x.P = P.other) then oracleExit st
  else PMF.pure (some (.state (st.s P)),
    { st with
      comp := st.comp ++ st.trans.filter fun x => decide (x.P = P.other)
      tL := ((max (st.t .A) (st.t .B) : ℕ) : WithBot ℕ) })

/-- **The oracles of Figure 2** for both parties. -/
noncomputable def smOracle [Fintype R] [Nonempty R] [DecidableEq M] [DecidableEq C]
    (SM : SMScheme K S M C R) (ΔSM : ℕ) (len : M → ℕ) (st : SMState S M C) (q : SMQuery M C R) :
    PMF (Option (SMAnswer S M C) × SMState S M C) :=
  whileRunning st.status st <|
    match q with
    | .transmit P m r => transmit SM ΔSM P m r st
    | .chall P m₀ m₁ r => challenge SM ΔSM len (fun _ => true) P m₀ m₁ r st
    | .deliver P c => deliver SM true P c st
    | .inject P c => inject SM ΔSM P c st
    | .corr P => corrupt P st

/-- **`init`** of Figure 2. -/
noncomputable def smInit [Fintype K] [Nonempty K] (SM : SMScheme K S M C R) :
    PMF (SMState S M C) :=
  (PMF.uniformFintype K).bind fun k =>
    (SM.initA k).bind fun sA =>
      (SM.initB k).bind fun sB =>
        (PMF.uniformFintype Bool).map fun b =>
          { s := fun | .A => sA | .B => sB
            t := fun _ => 0
            i := fun _ => 0
            tL := ⊥
            trans := []
            chall := []
            comp := []
            sent := fun _ => 0
            b := b
            status := .running }

variable [Fintype K] [Nonempty K] [Fintype R] [Nonempty R] [DecidableEq M] [DecidableEq C]

/-- The guess and the final variables of a run of the game of Figure 2. -/
noncomputable def smExec (SM : SMScheme K S M C R) (ΔSM : ℕ) (len : M → ℕ)
    (A : SMAdversary S M C R) : PMF (Bool × SMState S M C) :=
  (smInit SM).bind (OracleAdv.run (smOracle SM ΔSM len) A)

/-- The advantage `Adv^SM_{sm,Δ_SM}(A)` in the game of Figure 2, the quantity that
**Definition 8** bounds for the attackers of `IsSMAttacker`. -/
noncomputable def smAdvantage (SM : SMScheme K S M C R) (ΔSM : ℕ) (len : M → ℕ)
    (A : SMAdversary S M C R) : ℝ≥0∞ :=
  indAdvantage ((smExec SM ΔSM len A).bind fun x => gameOutcome x.2.status x.2.b x.1)

/-- The `(q, q_ep)`-attackers of **Definition 8**: at most `q` queries in total, and every run
has at most `q_ep` epochs.

Reading: a run whose larger epoch counter ends at `T` has the `T + 1` epochs `0, ..., T`, so the
condition is `max(t_A, t_B) < q_ep`. The paper says "the maximum number of epochs `q_ep` it
runs for"; its Appendix A numbers the attacked epochs `1, ..., q_ep`. -/
def IsSMAttacker (SM : SMScheme K S M C R) (ΔSM : ℕ) (len : M → ℕ) (q qep : ℕ)
    (A : SMAdversary S M C R) : Prop :=
  A.IsQueryBound q ∧
    ∀ x ∈ (smExec SM ΔSM len A).support, max (x.2.t .A) (x.2.t .B) < qep

end SM

/-! ## Privacy (§3.3, Definition 11) -/

/-- An attacker of the privacy game of §3.3: it calls `init` with two arguments `(t*_L, t*)`
with `t* ≥ t*_L + Δ_SM`, then uses the oracles and outputs its guess.

Reading: `t*_L` ranges over the values of `t_L`, hence over `ℕ` and `-∞`; the paper calls it
"the last corruption event before the attempt" and gives no range. -/
structure SMPrivAdversary (ΔSM : ℕ) (S M C R : Type) where
  /-- The arguments `(t*_L, t*)` of `init`. -/
  initArgs : PMF (WithBot ℕ × ℕ)
  /-- The requirement `t* ≥ t*_L + Δ_SM` on the arguments. -/
  initArgs_le : ∀ a ∈ initArgs.support, a.1 + (ΔSM : WithBot ℕ) ≤ (a.2 : WithBot ℕ)
  /-- The oracle calls and the guess, given `(t*_L, t*)`. -/
  play : WithBot ℕ → ℕ → SMAdversary S M C R

section Privacy

variable {K S M C R : Type}

/-- **The reduced `inject-P(c)`** of §3.3: if `c` does not correspond to `(t', i') ∈ comp`, the
oracle immediately returns `(t', i', ⊥)`; the if-clause of `inject-P` is removed completely.
The pair `(t', i') = ti c` is deduced from the ciphertext (footnote 6).

Readings: the `req` statement of Figure 2 stays first, since §3.3 does not remove it;
`(t', i') ∈ comp` names no sender, as printed, and holds for a record of either party.

Repair R6 applies through `injectFinish`. Repair R7 needs no change here: outside `comp` the
oracle already returns `(t', i', ⊥)` and changes nothing. -/
noncomputable def injectReduced [DecidableEq C] (SM : SMScheme K S M C R) (ΔSM : ℕ)
    (ti : C → ℕ × ℕ) (P : Party) (c : C) (st : SMState S M C) :
    PMF (Option (SMAnswer S M C) × SMState S M C) :=
  if injectReq ΔSM P c st then
    if st.comp.any fun x => decide ((x.t, x.i) = ti c) then
      (SM.rcv (st.s P) c).map fun out => injectFinish P out st
    else PMF.pure (some (.received (ti c).1 (ti c).2 none), st)
  else oracleExit st

/-- The clause "if at any point `t_L ∈ {t*_L + 1, ..., t* - 1}`, the attacker loses the game
immediately" of §3.3, applied to the result of an oracle call: the call then returns nothing. -/
def loseIfLeak (tLStar : WithBot ℕ) (tStar : ℕ)
    (x : Option (SMAnswer S M C) × SMState S M C) :
    Option (SMAnswer S M C) × SMState S M C :=
  if tLStar < x.2.tL ∧ x.2.tL < (tStar : WithBot ℕ) then
    (none, { x.2 with status := .lost })
  else x

/-- **The oracles of the privacy game** of §3.3: Figure 2 with the reduced inject oracles, no
if-clause with `win` in `deliver-P`, the further condition `t_P = t*` in the `req` statement of
`chall-P`, and the loss on `t_L ∈ {t*_L + 1, ..., t* - 1}`.

The text after these rules says "`chall-A` if `t*` is even; `chall-B` if `t*` is odd", the
opposite of the parity convention of §3.2.1. The condition `t_P = t*` is used as printed. -/
noncomputable def privOracle [Fintype R] [Nonempty R] [DecidableEq M] [DecidableEq C]
    (SM : SMScheme K S M C R) (ΔSM : ℕ) (len : M → ℕ) (ti : C → ℕ × ℕ)
    (tLStar : WithBot ℕ) (tStar : ℕ) (st : SMState S M C) (q : SMQuery M C R) :
    PMF (Option (SMAnswer S M C) × SMState S M C) :=
  whileRunning st.status st <|
    PMF.map (loseIfLeak tLStar tStar) <|
      match q with
      | .transmit P m r => transmit SM ΔSM P m r st
      | .chall P m₀ m₁ r => challenge SM ΔSM len (fun t => decide (t = tStar)) P m₀ m₁ r st
      | .deliver P c => deliver SM false P c st
      | .inject P c => injectReduced SM ΔSM ti P c st
      | .corr P => corrupt P st

variable [Fintype K] [Nonempty K] [Fintype R] [Nonempty R] [DecidableEq M] [DecidableEq C]

/-- The guess and the final variables of a run of the privacy game of §3.3. -/
noncomputable def smPrivExec (SM : SMScheme K S M C R) {ΔSM : ℕ} (len : M → ℕ)
    (ti : C → ℕ × ℕ) (A : SMPrivAdversary ΔSM S M C R) : PMF (Bool × SMState S M C) :=
  A.initArgs.bind fun a =>
    (smInit SM).bind (OracleAdv.run (privOracle SM ΔSM len ti a.1 a.2) (A.play a.1 a.2))

/-- The advantage `Adv^SM_{priv,Δ_SM}(A)` in the privacy game, the quantity that
**Definition 11** bounds for the attackers of `IsSMPrivAttacker`.

Misprint M2: the display of Definition 11 prints `Adv^SM_{auth,Δ_SM}(A)`; the preceding paragraph
names the advantage of the privacy game `Adv^SM_{priv,Δ_SM}(A)`, which is used here. -/
noncomputable def smPrivAdvantage (SM : SMScheme K S M C R) {ΔSM : ℕ} (len : M → ℕ)
    (ti : C → ℕ × ℕ) (A : SMPrivAdversary ΔSM S M C R) : ℝ≥0∞ :=
  indAdvantage ((smPrivExec SM len ti A).bind fun x => gameOutcome x.2.status x.2.b x.1)

/-- The `(q, q_ep)`-attackers of **Definition 11**, with the reading of `q_ep` of
`IsSMAttacker`. -/
def IsSMPrivAttacker (SM : SMScheme K S M C R) {ΔSM : ℕ} (len : M → ℕ) (ti : C → ℕ × ℕ)
    (q qep : ℕ) (A : SMPrivAdversary ΔSM S M C R) : Prop :=
  (∀ a ∈ A.initArgs.support, (A.play a.1 a.2).IsQueryBound q) ∧
    ∀ x ∈ (smPrivExec SM len ti A).support, max (x.2.t .A) (x.2.t .B) < qep

end Privacy

/-! ## One-time CCA security of AEAD (Figure 1, Definition 2) -/

/-- The variables of the game of Figure 1. -/
structure OTCCAState (Kt C AD : Type) where
  /-- The key `K`. -/
  key : Kt
  /-- The associated data and the challenge ciphertext `(a*, e*)`, `none` for `λ` (Repair R8). -/
  eStar : Option (AD × C)
  /-- The secret bit. -/
  b : Bool

/-- The oracle calls of Figure 1. -/
inductive OTCCAQuery (W C AD : Type)
  /-- `encrypt(a, m)`. -/
  | encrypt (a : AD) (m : W)
  /-- `decrypt(a, e)`. -/
  | decrypt (a : AD) (e : C)

/-- The values returned by the oracles of Figure 1. -/
inductive OTCCAAnswer (W C : Type)
  /-- The ciphertext `e*` returned by `encrypt`. -/
  | ciphertext (e : C)
  /-- The message or `⊥` returned by `decrypt`. -/
  | message (m : Option W)

/-- An attacker of the game of Figure 1. -/
abbrev OTCCAAdversary (W C AD : Type) :=
  OracleAdv (OTCCAQuery W C AD) (Option (OTCCAAnswer W C)) Bool

section OTCCA

variable {W C AD Kt : Type} [SampleableType W] [Fintype C] [DecidableEq C] [DecidableEq AD]

/-- A uniform ciphertext of the length of `e`, for the length function `clen` (Repair R9). -/
noncomputable def uniformOfLength (clen : C → ℕ) (e : C) : PMF C :=
  haveI : Nonempty {e' : C // clen e' = clen e} := ⟨⟨e, rfl⟩⟩
  (PMF.uniformFintype {e' : C // clen e' = clen e}).map Subtype.val

/-- **The oracles of Figure 1** for an AEAD scheme of Definition 1, given as an `AEADDef`
(whose message space is finite), with the ciphertext length `clen`. `encrypt` is a one-time
oracle: a call after the first is exited.

Repair R8: `decrypt` prints `e = e*`, which refuses every query at the challenge ciphertext. A
scheme that does not authenticate `a` then meets the definition, and Figure 6 over it accepts
`(a', e)` for a sent `(a, e)`, which wins the game of Figure 5 against Theorem 5. The pair
`(a, e)` is compared with `(a*, e*)`.

Repair R9: `encrypt` prints `e* ← C`. With one space `C` for all lengths no scheme that reveals
the length meets the definition. The sample is uniform among the ciphertexts of the length of
the real one; at a constant `clen` this is the printed clause. -/
noncomputable def otCCAOracle (AE : AEADDef W C AD Kt) (clen : C → ℕ)
    (st : OTCCAState Kt C AD) :
    OTCCAQuery W C AD → PMF (Option (OTCCAAnswer W C) × OTCCAState Kt C AD)
  | .encrypt a m =>
    if st.eStar.isSome then oracleExit st
    else
      let real := AE.encrypt st.key m a
      (if st.b then uniformOfLength clen real else PMF.pure real).map fun e =>
        (some (.ciphertext e), { st with eStar := some (a, e) })
  | .decrypt a e =>
    PMF.pure (some (.message
      (if st.eStar = some (a, e) ∨ st.b then none else AE.decrypt st.key e a)), st)

/-- The advantage `Adv^AE_{ot-cca}(A)`, the quantity that **Definition 2** bounds. -/
noncomputable def otCCAAdvantage [Fintype Kt] [Nonempty Kt] (AE : AEADDef W C AD Kt)
    (clen : C → ℕ) (A : OTCCAAdversary W C AD) : ℝ≥0∞ :=
  indAdvantage <|
    (PMF.uniformFintype Kt).bind fun key =>
      (PMF.uniformFintype Bool).bind fun b =>
        (OracleAdv.run (otCCAOracle AE clen) A ⟨key, none, b⟩).map fun x => x.1 == b

end OTCCA

/-! ## Continuous key agreement (Definition 12, Figure 3, Definition 13) -/

/-- **Definition 12**: a continuous-key-agreement scheme
`CKA = (CKA-Init-A, CKA-Init-B, CKA-S, CKA-R)` with initialization keys `K`, states `St`,
messages `Msg`, keys `Key` (the space `I` of the paper) and coins `R` of `CKA-S`. -/
structure CKAScheme (K St Msg Key R : Type) where
  /-- `CKA-Init-A(k)`: the state `γ^A`. -/
  ckaInitA : K → St
  /-- `CKA-Init-B(k)`: the state `γ^B`. -/
  ckaInitB : K → St
  /-- `CKA-S(γ; r)`: the new state, the message and the key. -/
  ckaS : St → R → St × Msg × Key
  /-- `CKA-R(γ, T)`: the new state and the key. -/
  ckaR : St → Msg → St × Key

/-- The variables of the game of Figure 3, with the revelations after the challenge phase that
the rule "the game ends once both states are revealed after the challenge phase" needs. -/
structure CKAState (St Msg Key : Type) where
  /-- The states `γ^A` and `γ^B`. -/
  γ : Party → St
  /-- The epoch counters `t_A` and `t_B`. -/
  t : Party → ℕ
  /-- The messages `T_t`. -/
  T : ℕ → Option Msg
  /-- The keys `I_t`. -/
  I : ℕ → Option Key
  /-- The secret bit. -/
  b : Bool
  /-- The states revealed after the challenge phase. -/
  revealed : Party → Bool
  /-- The status of the game. -/
  status : Status

/-- The oracle calls of Figure 3, each for both parties. -/
inductive CKAQuery (R : Type)
  /-- `send-P`. -/
  | send (P : Party)
  /-- `send-P'(r)`. -/
  | send' (P : Party) (r : R)
  /-- `receive-P`. -/
  | receive (P : Party)
  /-- `chall-P`. -/
  | chall (P : Party)
  /-- `corr-P`. -/
  | corr (P : Party)

/-- The values returned by the oracles of Figure 3. -/
inductive CKAAnswer (St Msg Key : Type)
  /-- The pair returned by `send-P`, `send-P'` and `chall-P`. -/
  | sent (T : Msg) (I : Key)
  /-- `receive-P` was executed; it returns no value. -/
  | received
  /-- The state `γ^P` returned by `corr-P`. -/
  | state (γ : St)

/-- An attacker of the game of Figure 3: the argument `t*` of `init`, then the oracle calls and
the guess. -/
structure CKAAdversary (St Msg Key R : Type) where
  /-- The argument `t*` of `init`. -/
  tStar : PMF ℕ
  /-- The oracle calls and the guess, given `t*`. -/
  play : ℕ → OracleAdv (CKAQuery R) (Option (CKAAnswer St Msg Key)) Bool

section CKA

variable {K St Msg Key R : Type}

/-- **`allow-corr_P`** of Figure 3: `max(t_A, t_B) ≤ t* - 2`, over the integers. -/
def allowCorr (tStar : ℕ) (st : CKAState St Msg Key) : Bool :=
  decide (max (st.t .A) (st.t .B) + 2 ≤ tStar)

/-- **`finished_P`** of Figure 3: `t_P ≥ t* + Δ_CKA`. -/
def finished (ΔCKA tStar : ℕ) (st : CKAState St Msg Key) (P : Party) : Bool :=
  decide (tStar + ΔCKA ≤ st.t P)

/-- The "ping-pong" order of §4.1.1 for a send call (`send-P`, `send-P'`, `chall-P`): both
parties are in the same epoch and `P` sends in the next one. The text states this order as a
restriction on the calls; here a call out of order is exited. -/
def sendTurn (st : CKAState St Msg Key) (P : Party) : Bool :=
  decide (st.t P = st.t P.other) && P.receivingValue (st.t P)

/-- The "ping-pong" order of §4.1.1 for `receive-P`: the other party has sent in the next
epoch. -/
def receiveTurn (st : CKAState St Msg Key) (P : Party) : Bool :=
  decide (st.t P + 1 = st.t P.other)

/-- The line `t_P++` of Figure 3. -/
def ckaIncr (P : Party) (st : CKAState St Msg Key) : CKAState St Msg Key :=
  { st with t := Function.update st.t P (st.t P + 1) }

/-- The line `(γ^P, T_{t_P}, I_{t_P}) ← CKA-S(γ^P; r)` of Figure 3, with the values `T_{t_P}`
and `I_{t_P}`.

Misprint M3: the figure prints `γ` without the party; it is `γ^P`. -/
def ckaSend (CKA : CKAScheme K St Msg Key R) (P : Party) (r : R) (st : CKAState St Msg Key) :
    (Msg × Key) × CKAState St Msg Key :=
  let out := CKA.ckaS (st.γ P) r
  (out.2,
    { st with
      γ := Function.update st.γ P out.1
      T := Function.update st.T (st.t P) (some out.2.1)
      I := Function.update st.I (st.t P) (some out.2.2) })

/-- **The oracles of Figure 3** for both parties. In `send-P'` and `chall-P` the `req`
statement follows `t_P++`.

Reading: "the game ends (not made explicit) once both states are revealed after the challenge
phase" is `end` after `corr-P` has answered under `finished_P` for both parties. -/
noncomputable def ckaOracle [Fintype R] [Nonempty R] [Fintype Key] [Nonempty Key]
    (CKA : CKAScheme K St Msg Key R) (ΔCKA tStar : ℕ) (st : CKAState St Msg Key)
    (q : CKAQuery R) : PMF (Option (CKAAnswer St Msg Key) × CKAState St Msg Key) :=
  whileRunning st.status st <|
    match q with
    | .send P =>
      if sendTurn st P then
        (PMF.uniformFintype R).map fun r =>
          let out := ckaSend CKA P r (ckaIncr P st)
          (some (.sent out.1.1 out.1.2), out.2)
      else oracleExit st
    | .send' P r =>
      let st' := ckaIncr P st
      if sendTurn st P ∧ allowCorr tStar st' then
        let out := ckaSend CKA P r st'
        PMF.pure (some (.sent out.1.1 out.1.2), out.2)
      else oracleExit st
    | .receive P =>
      let st' := ckaIncr P st
      if receiveTurn st P then
        match st'.T (st'.t P) with
        | none => oracleExit st
        | some T =>
          PMF.pure (some .received,
            { st' with γ := Function.update st'.γ P (CKA.ckaR (st'.γ P) T).1 })
      else oracleExit st
    | .chall P =>
      let st' := ckaIncr P st
      if sendTurn st P ∧ st'.t P = tStar then
        (PMF.uniformFintype R).bind fun r =>
          let out := ckaSend CKA P r st'
          (if st.b then PMF.uniformFintype Key else PMF.pure out.1.2).map fun I =>
            (some (.sent out.1.1 I), out.2)
      else oracleExit st
    | .corr P =>
      let fin := finished ΔCKA tStar st P
      if allowCorr tStar st || fin then
        let revealed := Function.update st.revealed P (st.revealed P || fin)
        PMF.pure (some (.state (st.γ P)),
          { st with
            revealed := revealed
            status := if revealed .A && revealed .B then .ended else st.status })
      else oracleExit st

/-- **`init(t*)`** of Figure 3, apart from its argument, which the oracles take. -/
noncomputable def ckaInit [Fintype K] [Nonempty K] (CKA : CKAScheme K St Msg Key R) :
    PMF (CKAState St Msg Key) :=
  (PMF.uniformFintype K).bind fun k =>
    (PMF.uniformFintype Bool).map fun b =>
      { γ := fun | .A => CKA.ckaInitA k | .B => CKA.ckaInitB k
        t := fun _ => 0
        T := fun _ => none
        I := fun _ => none
        b := b
        revealed := fun _ => false
        status := .running }

/-- The advantage `Adv^CKA_{ror,Δ}(A)` in the game of Figure 3, the quantity that
**Definition 13** bounds. -/
noncomputable def ckaRorAdvantage [Fintype K] [Nonempty K] [Fintype R] [Nonempty R]
    [Fintype Key] [Nonempty Key] (CKA : CKAScheme K St Msg Key R) (ΔCKA : ℕ)
    (A : CKAAdversary St Msg Key R) : ℝ≥0∞ :=
  indAdvantage <|
    A.tStar.bind fun tStar =>
      (ckaInit CKA).bind fun st =>
        (OracleAdv.run (ckaOracle CKA ΔCKA tStar) (A.play tStar) st).bind fun x =>
          gameOutcome x.2.status x.2.b x.1

end CKA

/-! ## Forward-secure AEAD (Definition 14, Figure 5, Definition 15) -/

/-- **Definition 14**: a scheme `FS-AEAD = (FS-Init-S, FS-Init-R, FS-Send, FS-Rcv)` of
deterministic algorithms, with keys `K`, states `V`, associated data `AD`, messages `M` and
ciphertexts `E`. The functions `FS-Stop` and `FS-Max` that §4.2.1 adds to this syntax occur in
no game; they are the fields of `FSAEADMemScheme` in the module `ACD19.Construction`. -/
structure FSAEADScheme (K V AD M E : Type) where
  /-- `FS-Init-S(k)`: the state of the sender. -/
  fsInitS : K → V
  /-- `FS-Init-R(k)`: the state of the receiver. -/
  fsInitR : K → V
  /-- `FS-Send(v, a, m)`: the new state and the ciphertext. -/
  fsSend : V → AD → M → V × E
  /-- `FS-Rcv(v, a, e)`: the new state, the index and the message. -/
  fsRcv : V → AD → E → V × ℕ × Option M

/-- A record `(i, a, m, e)` of Figure 5. -/
structure FSRecord (AD M E : Type) where
  /-- The index. -/
  i : ℕ
  /-- The associated data. -/
  a : AD
  /-- The message. -/
  m : M
  /-- The ciphertext. -/
  e : E

/-- The argument `flag` of `record` in Figure 5, which is compared with `bad` and `chall` and
is `good` in `transmit-A`. No oracle of the figure passes `bad`. -/
inductive FSFlag
  /-- The flag of `transmit-A`. -/
  | good
  /-- The flag tested by `record`. -/
  | bad
  /-- The flag of `chall-A`. -/
  | chall
  deriving DecidableEq

/-- The variables of the game of Figure 5. -/
structure FSState (V AD M E : Type) where
  /-- The state of the sender `A`. -/
  vA : V
  /-- The state of the receiver `B`. -/
  vB : V
  /-- The message counter. -/
  iA : ℕ
  /-- The sender is corrupted. -/
  corrA : Bool
  /-- The ciphertexts in transmission. -/
  trans : List (FSRecord AD M E)
  /-- The challenge ciphertexts. -/
  chall : List (FSRecord AD M E)
  /-- The compromised ciphertexts. -/
  comp : List (FSRecord AD M E)
  /-- The secret bit. -/
  b : Bool
  /-- The status of the game. -/
  status : Status

/-- The oracle calls of Figure 5.

Misprint M4: the figure heads the receiving oracles `deliver-A` and `inject-A`, and its caption
says that the oracles for `B` are analogous. The game has one sender `A` and one receiver `B`
(§4.2.1), and the figure initializes a counter and a corruption flag for `A` only. Hence the
sending oracles exist for `A` alone and the receiving oracles act for `B`. -/
inductive FSQuery (AD M E : Type)
  /-- `transmit-A(a, m)`. -/
  | transmit (a : AD) (m : M)
  /-- `chall-A(a, m₀, m₁)`. -/
  | chall (a : AD) (m₀ m₁ : M)
  /-- The oracle printed as `deliver-A(a, e)`. -/
  | deliver (a : AD) (e : E)
  /-- The oracle printed as `inject-A(a, e)`. -/
  | inject (a : AD) (e : E)
  /-- `corr-A`. -/
  | corrA
  /-- `corr-B`. -/
  | corrB

/-- The values returned by the oracles of Figure 5. -/
inductive FSAnswer (V M E : Type)
  /-- The ciphertext returned by `transmit-A` and `chall-A`. -/
  | ciphertext (e : E)
  /-- The pair `(i', m')` returned by the receiving oracles. -/
  | received (i' : ℕ) (m' : Option M)
  /-- The state `v_A` returned by `corr-A`. -/
  | state (vA : V)
  /-- The states `(v_A, v_B)` returned by `end` in `corr-B`. -/
  | states (vA vB : V)

/-- An attacker of the game of Figure 5. -/
abbrev FSAdversary (V AD M E : Type) :=
  OracleAdv (FSQuery AD M E) (Option (FSAnswer V M E)) Bool

section FSAEAD

variable {K V AD M E : Type}

/-- **`record(flag, a, m, e)`** of Figure 5: the record `(i_A, a, m, e)` is added to `trans`,
to `comp` if `flag = bad` or `corr_A`, and to `chall` if `flag = chall`. -/
def fsRecord (flag : FSFlag) (a : AD) (m : M) (e : E) (st : FSState V AD M E) :
    FSState V AD M E :=
  let recd : FSRecord AD M E := ⟨st.iA, a, m, e⟩
  { st with
    trans := st.trans ++ [recd]
    comp := if flag = .bad ∨ st.corrA then st.comp ++ [recd] else st.comp
    chall := if flag = .chall then st.chall ++ [recd] else st.chall }

/-- **`delete(i)`** of Figure 5: the record `(i, a, m, e)` of `trans`, for some `a`, `m`, `e`,
is removed from `trans`, `chall` and `comp`.

Reading: every record with the index `i` is removed from the three sets. -/
def fsDelete (i : ℕ) (st : FSState V AD M E) : FSState V AD M E :=
  let keep : FSRecord AD M E → Bool := fun x => !decide (x.i = i)
  { st with
    trans := st.trans.filter keep
    chall := st.chall.filter keep
    comp := st.comp.filter keep }

/-- The lines `i_A++`, `(v_A, e) ← FS-Send(v_A, a, m)`, `record(flag, a, m, e)`, `return e`
that `transmit-A` and `chall-A` of Figure 5 share.

Misprint M6: `transmit-A` prints `return c`; the ciphertext of this oracle is `e`. -/
def fsSendAndRecord (FS : FSAEADScheme K V AD M E) (flag : FSFlag) (a : AD) (m : M)
    (st : FSState V AD M E) : Option (FSAnswer V M E) × FSState V AD M E :=
  let out := FS.fsSend st.vA a m
  (some (.ciphertext out.2),
    fsRecord flag a m out.2 { st with iA := st.iA + 1, vA := out.1 })

/-- **The oracles of Figure 5**.

Misprint M5: the receiving oracles read and write `v_B` where the figure prints `v_A`, by M4;
`(B, i') ∈ comp` is `i' ∈ comp`, as the records of Figure 5 have no component for a party.

Repair R4: `inject` prints `win` for every accepted index outside `comp`. After `corr-A` the
attacker runs `FS-Send` on `v_A` and injects at the next index, which is outside `comp` as it was
not sent, and wins against every correct scheme. If `corr_A` and `i' > i_A`, the oracle returns
`(i', ⊥)` and changes nothing. An index that was sent before the corruption is not exempted.

Repair R5: the printed line `delete(i')` follows also for `m' = ⊥`. A rejected ciphertext would
then delete the challenge at its index and allow `corr-B`, whose state decrypts the challenge.
The line is executed only for `m' ≠ ⊥`. In `deliver` a rejection executes `win`. -/
noncomputable def fsAEADOracle [DecidableEq AD] [DecidableEq M] [DecidableEq E]
    (FS : FSAEADScheme K V AD M E) (len : M → ℕ) (st : FSState V AD M E) (q : FSQuery AD M E) :
    PMF (Option (FSAnswer V M E) × FSState V AD M E) :=
  whileRunning st.status st <|
    match q with
    | .transmit a m => PMF.pure (fsSendAndRecord FS .good a m st)
    | .chall a m₀ m₁ =>
      if st.corrA = false ∧ len m₀ = len m₁ then
        PMF.pure (fsSendAndRecord FS .chall a (if st.b then m₁ else m₀) st)
      else oracleExit st
    | .deliver a e =>
      match st.trans.find? fun x => decide (x.a = a ∧ x.e = e) with
      | none => oracleExit st
      | some x =>
        let (v', i', m') := FS.fsRcv st.vB a e
        let st' := { st with vB := v' }
        if (i', m') ≠ (x.i, some x.m) then PMF.pure (none, { st' with status := .won })
        else
          let isChall := st.chall.any fun y => decide (y.i = x.i ∧ y.m = x.m)
          PMF.pure (some (.received i' (if isChall then none else m')), fsDelete x.i st')
    | .inject a e =>
      if st.trans.any fun x => decide (x.a = a ∧ x.e = e) then oracleExit st
      else
        let (v', i', m') := FS.fsRcv st.vB a e
        let st' := { st with vB := v' }
        match m' with
        | none => PMF.pure (some (.received i' none), st')
        | some m' =>
          if st.comp.any fun x => decide (x.i = i') then
            PMF.pure (some (.received i' (some m')), fsDelete i' st')
          else if st.corrA ∧ st.iA < i' then PMF.pure (some (.received i' none), st)
          else PMF.pure (none, { st' with status := .won })
    | .corrA => PMF.pure (some (.state st.vA), { st with corrA := true })
    | .corrB =>
      if st.chall.isEmpty then
        PMF.pure (some (.states st.vA st.vB), { st with status := .ended })
      else oracleExit st

/-- **`init`** of Figure 5. -/
noncomputable def fsInit [Fintype K] [Nonempty K] (FS : FSAEADScheme K V AD M E) :
    PMF (FSState V AD M E) :=
  (PMF.uniformFintype K).bind fun k =>
    (PMF.uniformFintype Bool).map fun b =>
      { vA := FS.fsInitS k
        vB := FS.fsInitR k
        iA := 0
        corrA := false
        trans := []
        chall := []
        comp := []
        b := b
        status := .running }

/-- The advantage `Adv^FS-AEAD_{fs-aead}(A)` in the game of Figure 5, the quantity that
**Definition 15** bounds for the attackers with `A.IsQueryBound q`. -/
noncomputable def fsAEADAdvantage [Fintype K] [Nonempty K] [DecidableEq AD] [DecidableEq M]
    [DecidableEq E] (FS : FSAEADScheme K V AD M E) (len : M → ℕ)
    (A : FSAdversary V AD M E) : ℝ≥0∞ :=
  indAdvantage <|
    (fsInit FS).bind fun st =>
      (OracleAdv.run (fsAEADOracle FS len) A st).bind fun x =>
        gameOutcome x.2.status x.2.b x.1

end FSAEAD

/-! ## PRF-PRNGs (Definition 16, Figure 7, Definition 17) -/

/-- **Definition 16**: a PRF-PRNG `P = (P-Init, P-Up)` with keys `K`, states `Sig`, inputs
`Inp` and outputs `Out` (the space `R` of the paper). -/
structure PRFPRNGScheme (K Sig Inp Out : Type) where
  /-- `P-Init(k)`: the state `σ`. -/
  pInit : K → Sig
  /-- `P-Up(σ, I)`: the new state and the output. -/
  pUp : Sig → Inp → Sig × Out

/-- The variables of the game of Figure 7. -/
structure PPState (Sig Inp Out : Type) where
  /-- The state `σ`. -/
  σ : Sig
  /-- The flag `corr`. -/
  corr : Bool
  /-- The flag `prng`. -/
  prng : Bool
  /-- The flag `prf`. -/
  prf : Bool
  /-- The values that `chall-prf` has returned (Repair R3). -/
  table : Inp → Option Out
  /-- The secret bit. -/
  b : Bool

/-- The oracle calls of Figure 7. The input `none` is `I = ⊥`. -/
inductive PPQuery (Inp : Type)
  /-- `process(I)`. -/
  | process (I : Option Inp)
  /-- `chall-prf(I)`, which has no call to `sam-if-nec`. -/
  | challPRF (I : Inp)
  /-- `chall-prng(I)`. -/
  | challPRNG (I : Option Inp)
  /-- `corr`. -/
  | corr

/-- The values returned by the oracles of Figure 7. -/
inductive PPAnswer (Sig Out : Type)
  /-- The output `R` returned by `process` and `chall-prng`. -/
  | output (R : Out)
  /-- The pair `(σ', R)` returned by `chall-prf`. -/
  | pair (σ' : Sig) (R : Out)
  /-- The state `σ` returned by `corr`. -/
  | state (σ : Sig)

/-- An attacker of the game of Figure 7. -/
abbrev PPAdversary (Sig Inp Out : Type) :=
  OracleAdv (PPQuery Inp) (Option (PPAnswer Sig Out)) Bool

section PRFPRNG

variable {K Sig Inp Out : Type}

/-- **`sam-if-nec(I)`** of Figure 7: `I = ⊥` is replaced by a uniform input and
`corr ← false`. -/
noncomputable def ppSamIfNec [Fintype Inp] [Nonempty Inp] (st : PPState Sig Inp Out) :
    Option Inp → PMF (Inp × PPState Sig Inp Out)
  | none => (PMF.uniformFintype Inp).map fun I => (I, { st with corr := false })
  | some I => PMF.pure (I, st)

/-- **The oracles of Figure 7**. The oracle `chall-prf` replaces `R` alone by a random value if
`b = 1` and returns the computed `σ'`.

Repair R1: the printed oracle `corr` returns `σ` and assigns no flag, so that `req ¬corr` holds
in every run and the attacker recomputes the challenge from `σ`. The oracle sets
`corr ← true`; `sam-if-nec` resets the flag as printed.

Repair R2: the printed `process` has no requirement. After `chall-prf(I)` the call `process(I)`
returns the real output, which identifies `b`, and leaves the state `σ'`, which the attacker
knows, with `corr = false`. It requires `¬prf`, as `corr` and `chall-prng` do, so that
`chall-prf` is the only oracle that answers after a PRF challenge. The PRF challenges stay
repeatable, as Lemma 10 needs them at several inputs on one state.

Repair R3: the printed `chall-prf` samples afresh for `b = 1`, so that two calls at one input
differ, and for `b = 0` they are equal. The value of the first call at an input is kept and
returned again, so that the outputs for `b = 1` are those of a random function of `I`. -/
noncomputable def ppOracle [DecidableEq Inp] [Fintype Inp] [Nonempty Inp] [Fintype Out]
    [Nonempty Out] (P : PRFPRNGScheme K Sig Inp Out) (st : PPState Sig Inp Out) :
    PPQuery Inp → PMF (Option (PPAnswer Sig Out) × PPState Sig Inp Out)
  | .process I =>
    if st.prf then oracleExit st
    else
      (ppSamIfNec st I).map fun (I', st') =>
        let out := P.pUp st'.σ I'
        (some (.output out.2), { st' with σ := out.1 })
  | .challPRF I =>
    if st.corr = false ∧ st.prng = false then
      let out := P.pUp st.σ I
      match st.table I with
      | some R => PMF.pure (some (.pair out.1 R), st)
      | none =>
        (if st.b then PMF.uniformFintype Out else PMF.pure out.2).map fun R =>
          (some (.pair out.1 R),
            { st with prf := true, table := Function.update st.table I (some R) })
    else oracleExit st
  | .challPRNG I =>
    (ppSamIfNec st I).bind fun (I', st') =>
      if st'.corr = false ∧ st'.prf = false then
        let out := P.pUp st'.σ I'
        (if st.b then PMF.uniformFintype Out else PMF.pure out.2).map fun R =>
          (some (.output R), { st' with prng := true, σ := out.1 })
      else oracleExit st
  | .corr =>
    if st.prf then oracleExit st else PMF.pure (some (.state st.σ), { st with corr := true })

/-- The advantage `Adv^P_PP(A)` in the game of Figure 7, the quantity that **Definition 17**
bounds. -/
noncomputable def ppAdvantage [Fintype K] [Nonempty K] [DecidableEq Inp] [Fintype Inp]
    [Nonempty Inp] [Fintype Out] [Nonempty Out] (P : PRFPRNGScheme K Sig Inp Out)
    (A : PPAdversary Sig Inp Out) : ℝ≥0∞ :=
  indAdvantage <|
    (PMF.uniformFintype K).bind fun k =>
      (PMF.uniformFintype Bool).bind fun b =>
        let st : PPState Sig Inp Out := ⟨P.pInit k, false, false, false, fun _ => none, b⟩
        (OracleAdv.run (ppOracle P) A st).map fun x => x.1 == b

end PRFPRNG

end CatCrypt.Crypto.Messaging.ACD19

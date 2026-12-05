/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.MLKEMBraidMLKEM
public import CatCryptCore.ForMathlib.PMFSupport

/-!
# `δ`-correctness of a sparse continuous key agreement and of the ML-KEM Braid

Probabilistic correctness of an SCKA, for schemes such as the ML-KEM Braid over ML-KEM whose
KEM decapsulates correctly only with probability `1 - δ`.

* `SCKADef.epochCoins C n` — `n` coins of `C.coins`, drawn independently, one per epoch.
* `SCKADef.runEpochs C ρ ik sched` — the run of Figure 1 on the schedule `sched` of sends and
  deliveries, in which a send of a party at current epoch `t_cur` uses the coin `ρ[t_cur]`;
  the run stops at the first send whose epoch has no coin, so it covers at most `n` epochs
  when `ρ` has length `n`.
* `SCKADef.CorrectUpTo C δ n` — for every initial key and every schedule, fixed before the
  coins are drawn, some assertion of the run on `n` epoch coins fails with probability at
  most `n · δ`.

## Main results

* `SCKADef.epochCoins_exists_le` — the union bound over the epoch coins.
* `SCKADef.correctUpTo_of_correct` — perfect correctness gives `δ`-correctness at `0`.
* `mlkemBraid_correctUpTo` — under the split law and `δ`-correctness of the incremental KEM,
  the Braid is `δ`-correct over `n` epochs with bound `n · δ`.
* `mlkemBraid_correctUpTo_zero` — under perfect correctness of the incremental KEM, the
  assertions of the Braid fail with probability `0`.

The proof of `mlkemBraid_correctUpTo` extends the invariant `BraidInv` by two facts: a party
not in `noHeaderReceived` has `t_cur + 1` equal to the epoch of its state, and the keys of a
`keysSampled` state of epoch `e` are the key generation on the coin `ρ[e - 1]`. On the event
that decapsulation is correct at every epoch coin, every send keeps the extended invariant.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open scoped ENNReal

/-! ## Epoch coins and `δ`-correctness of an SCKA -/

namespace SCKAConf

variable {St Msg Key : Type} [DecidableEq Key]

/-- Recording a key output keeps the states. -/
theorem record_st (c : SCKAConf St Msg Key) (P : SCKAParty) (o : Option (ℕ × Key)) :
    (c.record P o).st = c.st := by
  rcases o with _ | ⟨t, I⟩ <;> rfl

/-- Recording a key output keeps the current epochs. -/
theorem record_tcur (c : SCKAConf St Msg Key) (P : SCKAParty) (o : Option (ℕ × Key)) :
    (c.record P o).tcur = c.tcur := by
  rcases o with _ | ⟨t, I⟩ <;> rfl

end SCKAConf

namespace SCKADef

section Coins

variable {IK St Msg Key Co : Type} (C : SCKADef IK St Msg Key Co)

/-- `n` coins of `C.coins`, drawn independently: the coin of epoch `t` is at position `t`. -/
noncomputable def epochCoins : ℕ → PMF (List Co)
  | 0 => PMF.pure []
  | n + 1 => C.coins.bind fun r => (epochCoins n).map (r :: ·)

/-- **The union bound over the epoch coins**: if a coin lies in `B` with probability at most
`δ`, some of `n` epoch coins lies in `B` with probability at most `n · δ`. -/
theorem epochCoins_exists_le (B : Set Co) {δ : ℝ≥0∞} (hB : C.coins.toOuterMeasure B ≤ δ)
    (n : ℕ) : (C.epochCoins n).toOuterMeasure {l | ∃ x ∈ l, x ∈ B} ≤ n * δ := by
  induction n with
  | zero => simp [epochCoins, PMF.toOuterMeasure_pure_apply]
  | succ n ih =>
    rw [epochCoins]
    refine (PMF.toOuterMeasure_bind_le_add _ _ B _ (n * δ) fun r hr => ?_).trans ?_
    · rw [PMF.toOuterMeasure_map_apply]
      refine le_trans (le_of_eq ?_) ih
      congr 1
      ext l
      simp [hr]
    · push_cast
      rw [add_mul, one_mul, add_comm]
      gcongr

end Coins

variable {IK St Msg Key Co : Type} [DecidableEq Key] (C : SCKADef IK St Msg Key Co)

/-- The run of Figure 1 from `c` on a schedule of sends and deliveries, with the epoch coins
`ρ`: a send of `P` uses the coin `ρ[t_cur P]`, and the run stops at the first send whose
epoch has no coin. -/
def runEpochsFrom (ρ : List Co) :
    SCKAConf St Msg Key → List (SCKAAct Unit) → SCKAConf St Msg Key
  | c, [] => c
  | c, .recv P m :: s => runEpochsFrom ρ (C.step c (.recv P m)) s
  | c, .send P _ :: s =>
    match ρ[c.tcur P]? with
    | none => c
    | some r => runEpochsFrom ρ (C.step c (.send P r)) s

/-- The run on the schedule `sched` with the epoch coins `ρ` from the initial key `ik`. -/
def runEpochs (ρ : List Co) (ik : IK) (sched : List (SCKAAct Unit)) : SCKAConf St Msg Key :=
  C.runEpochsFrom ρ (C.initConf ik) sched

/-- **`δ`-correctness over `n` epochs**: for every initial key and every schedule of sends
and deliveries, fixed before the coins are drawn, the run on `n` independent epoch coins
violates some assertion of Figure 1 with probability at most `n · δ`. -/
def CorrectUpTo (δ : ℝ≥0∞) (n : ℕ) : Prop :=
  ∀ (ik : IK) (sched : List (SCKAAct Unit)),
    (C.epochCoins n).toOuterMeasure {ρ | (C.runEpochs ρ ik sched).ok = false} ≤ n * δ

/-- A send step updates the state of the sender by the send. -/
theorem step_send_st (c : SCKAConf St Msg Key) (P : SCKAParty) (r : Co) :
    (C.step c (.send P r)).st = Function.update c.st P (C.send P (c.st P) r).2.2.2 := by
  simp [step, SCKAConf.record_st]

/-- A send step sets the current epoch of the sender to `t_snd`. -/
theorem step_send_tcur (c : SCKAConf St Msg Key) (P : SCKAParty) (r : Co) :
    (C.step c (.send P r)).tcur = Function.update c.tcur P (C.send P (c.st P) r).2.2.1 := by
  simp [step, SCKAConf.record_tcur]

/-- A delivery of a sent message updates the state and the current epoch of the receiver. -/
theorem step_recv_some {c : SCKAConf St Msg Key} {P : SCKAParty} {n : ℕ} {m : Msg} {ts : ℕ}
    (hm : msgAt (c.msgs P.other) n = some (m, ts)) :
    (C.step c (.recv P n)).st = Function.update c.st P (C.recv P (c.st P) m).2.2 ∧
      (C.step c (.recv P n)).tcur =
        Function.update c.tcur P (max (c.tcur P) (C.recv P (c.st P) m).2.1) := by
  simp [step, hm, SCKAConf.record_st, SCKAConf.record_tcur]

/-- A delivery of a message that was not sent leaves the configuration unchanged. -/
theorem step_recv_none {c : SCKAConf St Msg Key} {P : SCKAParty} {n : ℕ}
    (hm : msgAt (c.msgs P.other) n = none) : C.step c (.recv P n) = c := by
  simp [step, hm]

/-- A run on epoch coins is a run of `step` on actions with coins. -/
theorem runEpochsFrom_eq_foldl (ρ : List Co) (s : List (SCKAAct Unit)) :
    ∀ c : SCKAConf St Msg Key, ∃ acts : List (SCKAAct Co),
      C.runEpochsFrom ρ c s = acts.foldl C.step c := by
  induction s with
  | nil => exact fun c => ⟨[], rfl⟩
  | cons a s ih =>
    intro c
    cases a with
    | recv P m =>
      obtain ⟨acts, h⟩ := ih (C.step c (.recv P m))
      exact ⟨.recv P m :: acts, by simp [runEpochsFrom, h]⟩
    | send P u =>
      cases hr : ρ[c.tcur P]? with
      | none => exact ⟨[], by simp [runEpochsFrom, hr]⟩
      | some r =>
        obtain ⟨acts, h⟩ := ih (C.step c (.send P r))
        exact ⟨.send P r :: acts, by simp [runEpochsFrom, hr, h]⟩

/-- Perfect correctness gives `δ`-correctness at `δ = 0` over any number of epochs. -/
theorem correctUpTo_of_correct (h : C.Correct) (n : ℕ) : C.CorrectUpTo 0 n := by
  intro ik sched
  have hempty : {ρ | (C.runEpochs ρ ik sched).ok = false} = ∅ := by
    ext ρ
    obtain ⟨acts, hacts⟩ := C.runEpochsFrom_eq_foldl ρ sched (C.initConf ik)
    have hok := h ik acts
    simp only [SCKADef.run] at hok
    simp [runEpochs, hacts, hok]
  simp [hempty]

end SCKADef

/-! ## The ML-KEM Braid -/

namespace IncrKEM

variable {KC EC DK ES SS W : Type} (K : IncrKEM KC EC DK ES SS W)

/-- Decapsulation is correct on the key-generation and encapsulation coins `x`. -/
def GoodCoins (x : KC × EC) : Prop :=
  K.decaps (K.keyGen x.1).1 (K.encaps (K.keyGen x.1).2.1 (K.keyGen x.1).2.2 x.2).1
      (K.encaps (K.keyGen x.1).2.1 (K.keyGen x.1).2.2 x.2).2.1 =
    (K.encaps (K.keyGen x.1).2.1 (K.keyGen x.1).2.2 x.2).2.2

end IncrKEM

variable {KC EC DK ES SS W Ch Key : Type}

namespace BraidState

/-- The state `noHeaderReceived`. -/
def IsNoHeader : BraidState DK ES W Ch → Prop
  | .noHeaderReceived .. => True
  | _ => False

end BraidState

open BraidState

section Invariant

variable (K : IncrKEM KC EC DK ES SS W) (E : ErasureCode W Ch) (kdf : SS → ℕ → Key)

/-- The invariant of the Braid runs on the epoch coins `ρ`: `BraidInv`; a party not in
`noHeaderReceived` is at `t_cur = e - 1` for the epoch `e` of its state; and a `keysSampled`
state of epoch `e` holds the key generation on the coin `ρ[e - 1]`. -/
def BraidInvCo (ρ : List (KC × EC)) (c : SCKAConf (BraidState DK ES W Ch) (BraidMsg Ch) Key) :
    Prop :=
  BraidInv K E kdf c ∧ (∀ P, IsNoHeader (c.st P) ∨ c.tcur P + 1 = ep (c.st P)) ∧
    ∀ P e dk h ekv k, c.st P = .keysSampled e dk h ekv k →
      ∃ r, ρ[e - 1]? = some r ∧ K.keyGen r.1 = (dk, h, ekv)

end Invariant

section Lemmas

variable {K : IncrKEM KC EC DK ES SS W} {E : ErasureCode W Ch} {kdf : SS → ℕ → Key}

/-- A receive leads to `noHeaderReceived`, or keeps the epoch of a state other than
`noHeaderReceived`, or leads to an epoch at most that of the message. -/
theorem braidRecvAt_shape (s : BraidState DK ES W Ch) (e' : ℕ) (b : BraidBody Ch) :
    IsNoHeader (braidRecvAt K E kdf s e' b).2 ∨
      (ep (braidRecvAt K E kdf s e' b).2 = ep s ∧ ¬ IsNoHeader s) ∨
      ep (braidRecvAt K E kdf s e' b).2 ≤ e' := by
  cases s <;> rcases b with _ | ⟨k, i, c⟩ <;> (try cases k) <;>
    simp only [braidRecvAt, ct1Step, ct2Step, hdrStep, ekStep, ackStep] <;> (try split_ifs) <;>
    simp_all [ep, IsNoHeader]

/-- A receive leads to `keysSampled` only from the same `keysSampled` state. -/
theorem braidRecvAt_keysSampled {s : BraidState DK ES W Ch} {e' : ℕ} {b : BraidBody Ch}
    {e : ℕ} {dk : DK} {h ekv : W} {k : ℕ}
    (hs : (braidRecvAt K E kdf s e' b).2 = .keysSampled e dk h ekv k) :
    s = .keysSampled e dk h ekv k := by
  cases s <;> rcases b with _ | ⟨kd, i, c⟩ <;> (try cases kd) <;>
    simp only [braidRecvAt, ct1Step, ct2Step, hdrStep, ekStep, ackStep] at hs <;>
    (try split_ifs at hs) <;> simp_all

/-- A send leads to `keysSampled` from `keysUnsampled` by key generation on its coin, or from
`keysSampled` with the same keys. -/
theorem braidSend_keysSampled {s : BraidState DK ES W Ch} {r : KC × EC} {e : ℕ} {dk : DK}
    {h ekv : W} {k : ℕ} (hs : (braidSend K E kdf s r).2.2.2 = .keysSampled e dk h ekv k) :
    (s = .keysUnsampled e ∧ K.keyGen r.1 = (dk, h, ekv)) ∨
      ∃ k', s = .keysSampled e dk h ekv k' := by
  cases s <;> simp only [braidSend, BraidState.keysSampled.injEq, reduceCtorEq] at hs
  · obtain ⟨rfl, h1, h2, h3, -⟩ := hs
    exact Or.inl ⟨rfl, Prod.ext h1 (Prod.ext h2 h3)⟩
  · obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hs
    exact Or.inr ⟨_, rfl⟩

/-- The extended invariant holds at the initial configuration. -/
theorem braidInvCo_init [Inhabited Key] (ρ : List (KC × EC)) :
    BraidInvCo K E kdf ρ ((mlkemBraid K E kdf).initConf ()) := by
  refine ⟨braidInv_init, fun P => ?_, fun P e dk h ekv k hP => ?_⟩
  · cases P <;> simp [SCKADef.initConf, mlkemBraid, ep, IsNoHeader]
  · cases P <;> simp [SCKADef.initConf, mlkemBraid] at hP

/-- A delivery keeps the extended invariant. -/
theorem braidInvCo_recv [DecidableEq Key] {ρ : List (KC × EC)}
    {c : SCKAConf (BraidState DK ES W Ch) (BraidMsg Ch) Key} (hinv : BraidInvCo K E kdf ρ c)
    (P : SCKAParty) (n : ℕ) :
    BraidInvCo K E kdf ρ ((mlkemBraid K E kdf).step c (.recv P n)) := by
  obtain ⟨hinv, htc, hco⟩ := hinv
  have hinv' := braidInv_recv hinv P n
  refine ⟨hinv', ?_⟩
  rcases hm : msgAt (c.msgs P.other) n with _ | ⟨m, ts⟩
  · rw [(mlkemBraid K E kdf).step_recv_none hm]
    exact ⟨htc, hco⟩
  · obtain ⟨hst, htcur⟩ := (mlkemBraid K E kdf).step_recv_some hm
    obtain ⟨κ, -, -, hlt, -⟩ := hinv'
    rw [hst, htcur] at hlt
    rw [hst, htcur]
    refine ⟨fun Q => ?_, fun Q e dk h ekv k hQ => ?_⟩
    · rcases eq_or_ne Q P with rfl | hQ
      · have hl := hlt Q
        have hsh := braidRecvAt_shape (K := K) (E := E) (kdf := kdf) (c.st Q) m.epoch m.body
        have ho := htc Q
        simp only [Function.update_self, mlkemBraid, braidRecv] at hl ⊢
        rcases hsh with h1 | ⟨h2, h3⟩ | h4
        · exact Or.inl h1
        · right
          rcases ho with ho | ho
          · exact absurd ho h3
          · omega
        · right
          omega
      · simpa [Function.update_of_ne hQ] using htc Q
    · rcases eq_or_ne Q P with rfl | hQP
      · simp only [Function.update_self, mlkemBraid, braidRecv] at hQ
        exact hco Q e dk h ekv k (braidRecvAt_keysSampled hQ)
      · simp only [Function.update_of_ne hQP] at hQ
        exact hco Q e dk h ekv k hQ

/-- A send on the coin of its epoch keeps the extended invariant when decapsulation is
correct on that coin. -/
theorem braidInvCo_send [DecidableEq Key] (hs : K.SplitLaw) {ρ : List (KC × EC)}
    {c : SCKAConf (BraidState DK ES W Ch) (BraidMsg Ch) Key} (hinv : BraidInvCo K E kdf ρ c)
    (P : SCKAParty) {r : KC × EC} (hr : ρ[c.tcur P]? = some r) (hg : K.GoodCoins r) :
    BraidInvCo K E kdf ρ ((mlkemBraid K E kdf).step c (.send P r)) := by
  obtain ⟨hinv, htc, hco⟩ := hinv
  have hpos : 0 < ep (c.st P) := by
    obtain ⟨κ, -, hp, -⟩ := hinv
    exact hp P
  refine ⟨braidInv_send_local hinv P r fun e hd dk ekv k ha hb => ?_, ?_, ?_⟩
  · have ht : c.tcur P + 1 = e := by
      rcases htc P with h1 | h1
      · simp [ha, IsNoHeader] at h1
      · simpa [ha, ep] using h1
    obtain ⟨r', hr', hk⟩ := hco _ e dk hd ekv k hb
    have hrr : r' = r := by
      rw [show e - 1 = c.tcur P by omega, hr] at hr'
      exact (Option.some.inj hr').symm
    subst hrr
    have hg' := hg
    simp only [IncrKEM.GoodCoins, hk] at hg'
    rw [hs] at hg'
    exact hg'
  · rw [SCKADef.step_send_st, SCKADef.step_send_tcur]
    intro Q
    rcases eq_or_ne Q P with rfl | hQ
    · right
      simp only [Function.update_self, mlkemBraid]
      rw [braidSend_tsnd, braidSend_ep]
      omega
    · simpa [Function.update_of_ne hQ] using htc Q
  · rw [SCKADef.step_send_st]
    intro Q e dk h ekv k hQ
    rcases eq_or_ne Q P with rfl | hQP
    · simp only [Function.update_self, mlkemBraid] at hQ
      rcases braidSend_keysSampled hQ with ⟨hu, hk⟩ | ⟨k', hk'⟩
      · have ht : c.tcur Q + 1 = e := by
          rcases htc Q with h1 | h1
          · simp [hu, IsNoHeader] at h1
          · simpa [hu, ep] using h1
        exact ⟨r, by rw [show e - 1 = c.tcur Q by omega, hr], hk⟩
      · exact hco Q e dk h ekv k' hk'
    · simp only [Function.update_of_ne hQP] at hQ
      exact hco Q e dk h ekv k hQ

/-- On epoch coins on which decapsulation is correct, every run keeps the extended
invariant. -/
theorem braidInvCo_runEpochsFrom [DecidableEq Key] (hs : K.SplitLaw) {ρ : List (KC × EC)}
    (hg : ∀ x ∈ ρ, K.GoodCoins x) (sched : List (SCKAAct Unit)) :
    ∀ c, BraidInvCo K E kdf ρ c →
      BraidInvCo K E kdf ρ ((mlkemBraid K E kdf).runEpochsFrom ρ c sched) := by
  induction sched with
  | nil => exact fun _ h => h
  | cons a s ih =>
    intro c hc
    cases a with
    | recv P m => exact ih _ (braidInvCo_recv hc P m)
    | send P u =>
      cases hr : ρ[c.tcur P]? with
      | none => simpa [SCKADef.runEpochsFrom, hr] using hc
      | some r =>
        simp only [SCKADef.runEpochsFrom, hr]
        exact ih _ (braidInvCo_send hs hc P hr (hg r (List.mem_of_getElem? hr)))

end Lemmas

/-- **`δ`-correctness of the ML-KEM Braid**: under the split law and `δ`-correctness of the
incremental KEM, for every schedule of sends and deliveries fixed before the coins are drawn,
the run on `n` independent epoch coins violates an assertion of the SCKA runs with
probability at most `n · δ`. The event that decapsulation is correct at every epoch coin
keeps the invariant of `mlkemBraid_correct`, and the union bound over the epochs bounds its
complement. -/
theorem mlkemBraid_correctUpTo [Inhabited Key] [DecidableEq Key] {K : IncrKEM KC EC DK ES SS W}
    (E : ErasureCode W Ch) (kdf : SS → ℕ → Key) (hs : K.SplitLaw) {δ : ℝ≥0∞}
    (hc : K.CorrectUpTo δ) (n : ℕ) : (mlkemBraid K E kdf).CorrectUpTo δ n := by
  intro ik sched
  refine le_trans (MeasureTheory.measure_mono ?_)
    ((mlkemBraid K E kdf).epochCoins_exists_le {x | ¬ K.GoodCoins x} hc n)
  intro ρ hρ
  by_contra hne
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at hne hρ
  obtain ⟨⟨κ, hok, -⟩, -⟩ :=
    braidInvCo_runEpochsFrom (E := E) (kdf := kdf) hs hne sched _ (braidInvCo_init ρ)
  simp_all [SCKADef.runEpochs]

/-- **Perfect correctness of the Braid as `δ`-correctness at `0`**: under the split law and
perfect correctness of the incremental KEM, the assertions of the runs on epoch coins fail with
probability `0`; this is `mlkemBraid_correct` read through `SCKADef.correctUpTo_of_correct`. -/
theorem mlkemBraid_correctUpTo_zero [Inhabited Key] [DecidableEq Key]
    {K : IncrKEM KC EC DK ES SS W} (E : ErasureCode W Ch) (kdf : SS → ℕ → Key)
    (hs : K.SplitLaw) (hc : K.Correct) (n : ℕ) : (mlkemBraid K E kdf).CorrectUpTo 0 n :=
  (mlkemBraid K E kdf).correctUpTo_of_correct (mlkemBraid_correct E kdf hs hc) n

end CatCrypt.Crypto.Messaging

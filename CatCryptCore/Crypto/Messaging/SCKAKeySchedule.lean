/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SCKA
public import CatCryptCore.Crypto.Messaging.FSPRG
public import CatCryptCore.Crypto.SPCompPMF

/-!
# The SPQR key schedule over a sparse continuous key agreement

The symmetric ratchet of the Signal post-quantum ratchet SPQR (Signal Double Ratchet
specification, revision 4, §5; Auerbach, Dodis, Jost, Katsumata and Schmidt, USENIX Security
2025 (ADJKS), Figure 3 without the AEAD). On a new key `(t, k)` of the SCKA `S`, with
`t = epoch + 1`, the root step `RK, CK_{A→B}, CK_{B→A} = KDF_SCKA_RK(RK, k)` starts the two
chains of epoch `t`; each message key is a step `CK, pq_mk = KDF_SCKA_CK(CK)` of the chain of
its direction. The chains of the last two epochs are kept (`ClearOldEpochs`), and the keys of
messages skipped on a receiving chain are stored until they are used or their epoch is pruned.

* `SPQRKSSt`, `ksAddEpoch`, `ksSendKey`, `ksRecvKey` — the state of the key schedule of a
  party and its three steps: a new epoch (with two-epoch pruning), the key of the next sent
  message, and the key of a received message `(t, n)` (from the stored skipped keys, or by
  advancing the receiving chain of epoch `t`, storing the keys it skips).
* `SPQRKeySchedule`, `spqrKeySchedule` — the party algorithms of SPQR over the SCKA `S`: a send
  runs the SCKA send, starts an epoch when the SCKA outputs a key, and draws the key of the
  message; a receive does the same with the SCKA receive.

## Key indistinguishability

The key-indistinguishability game `ks_real`/`ks_ideal` runs the SCKA without adversary on the
schedule `acts` (`sckaRunKeys`), reads the keys of the epochs `1, …, n`, and runs the key
schedule over them from a uniform root key, with `ns` the numbers of messages of each epoch
in each direction. The flags `bs` mark the exposed epochs: the epochs whose SCKA key the
adversary learns, the union of the vulnerable sets of the exposed SCKA states. The vulnerable
message set (ADJKS Definition 3.2) is the set of messages of the exposed epochs. The adversary
receives the SCKA transcript, the initial root key, and for every epoch the root key after it
(every root key is exposed), the SCKA key of an exposed epoch, and the message keys of both
directions. In the ideal game the message keys outside the vulnerable message set are uniform,
and so is the root key after a non-exposed epoch.

The SCKA term is the advantage of the passive SCKA key game `scka_ki_real`/`scka_ki_ideal`,
which outputs the transcript and the keys of the epochs, uniform at the non-exposed epochs in
the ideal game. The root step at a non-exposed epoch is a PRNG of its input under an
adversarial root key (the `prf` direction of the PRF-PRNG of Alwen, Coretti and Dodis, one
query), stated as the family advantage of `rootPRNG R`; each chain is a forward-secure PRG
(`FSPRG.lean`) and contributes the PRG terms of `fsprg_advantage_le`.

## Main results

* `ksFold_advantage_le` — the hybrid over the epochs of a fold with a root state: the gap
  between two step functions is at most the sum over the epochs of the family advantages of
  the two steps at the reductions `ksFoldRed`.
* `ksFold_sckaChallKeys_bind` — the fold over the keys of the passive SCKA ideal game is the fold
  that draws a uniform key at each non-exposed epoch.
* `ksSafe_advantage_le` — at a non-exposed epoch, the real step against the uniform step is at
  most the root PRNG term and the forward-security terms of the two chains.
* `ks_advantage_le` — **key indistinguishability of the SPQR key schedule**: the advantage is
  at most the passive SCKA advantage at `ksSCKARed`, and for each non-exposed epoch
  (`ksEpochBound`) the root PRNG term at `ksRootRed` and the forward-security terms of the two
  chains at `ksChainRedA` and `ksChainRedB`, all at the reduction `ksStepRed` of the epoch;
  `fsprg_advantage_le` bounds each forward-security term by PRG terms of `G`.

The reductions run the adversary once, straight-line, without rewinding. The exposed epochs of
the SCKA term are fixed in advance.

## References

* D. Auerbach, Y. Dodis, D. Jost, S. Katsumata, R. Schmidt, *How to Compare Bandwidth
  Constrained Two-Party Secure Messaging Protocols*, USENIX Security 2025, ePrint 2025/2267.
* J. Alwen, S. Coretti, Y. Dodis, *The Double Ratchet: Security Notions, Proofs, and
  Modularization for the Signal Protocol*, EUROCRYPT 2019.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.HybridArgument
open scoped ENNReal

/-! ## The key schedule -/

section Schedule

variable {RK Key CK MK : Type}

/-- The chains of one epoch: the epoch, the sending chain and the receiving chain, each a chain
key with the index of its next message. -/
structure SPQRChain (CK : Type) where
  /-- The epoch of the chains. -/
  epoch : ℕ
  /-- The sending chain key and the index of the next sent message. -/
  send : CK × ℕ
  /-- The receiving chain key and the index of the next received message. -/
  recv : CK × ℕ

/-- The state of the key schedule of a party: the root key, the current epoch, the chains of
the last two epochs, and the stored keys of skipped messages `((t, n), mk)`. -/
structure SPQRKSSt (RK CK MK : Type) where
  /-- The root key. -/
  rk : RK
  /-- The current epoch. -/
  epoch : ℕ
  /-- The chains of the kept epochs. -/
  chains : List (SPQRChain CK)
  /-- The keys of skipped messages. -/
  skipped : List ((ℕ × ℕ) × MK)

/-- The initial state of the key schedule from the initial root key. -/
def ksInit (rk : RK) : SPQRKSSt RK CK MK := ⟨rk, 0, [], []⟩

/-- A new epoch `(t, k)` of party `P` (`KDF_SCKA_RK`): when `t` is the next epoch, the root
step `R (rk, k) = (rk', ck_{A→B}, ck_{B→A})` gives the next root key and the chains of epoch
`t`, the sending one in the direction of `P`; the chains and skipped keys of the epochs before
`t - 1` are dropped. Any other epoch leaves the state unchanged. -/
def ksAddEpoch (R : PRGDef (RK × Key) (RK × (CK × CK))) (P : SCKAParty)
    (s : SPQRKSSt RK CK MK) (tk : ℕ × Key) : SPQRKSSt RK CK MK :=
  if tk.1 = s.epoch + 1 then
    let y := R.stretch (s.rk, tk.2)
    let cs := match P with
      | .A => y.2.1
      | .B => y.2.2
    let cr := match P with
      | .A => y.2.2
      | .B => y.2.1
    { rk := y.1, epoch := tk.1,
      chains := ⟨tk.1, (cs, 0), (cr, 0)⟩ :: s.chains.filter (fun c => tk.1 ≤ c.epoch + 1),
      skipped := s.skipped.filter (fun e => tk.1 ≤ e.1.1 + 1) }
  else s

/-- The key of the next sent message (`KDF_SCKA_CK` on the sending chain of the current
epoch): the epoch and index of the message with its key, and the next state; `none` when the
current epoch has no chain. -/
def ksSendKey (G : PRGDef CK (MK × CK)) (s : SPQRKSSt RK CK MK) :
    Option ((ℕ × ℕ) × MK) × SPQRKSSt RK CK MK :=
  match s.chains.find? (fun c => c.epoch == s.epoch) with
  | none => (none, s)
  | some c =>
    let y := G.stretch c.send.1
    (some ((s.epoch, c.send.2), y.1),
      { s with chains := s.chains.map fun c' =>
          if c'.epoch = s.epoch then { c' with send := (y.2, c.send.2 + 1) } else c' })

/-- The key of the received message `(t, n)`: a stored skipped key, removed from the store;
otherwise, when the receiving chain of epoch `t` is at index `i ≤ n` with `n - i ≤ maxSkip`,
the chain advances `n - i + 1` steps, the key of index `n` is returned and the keys of the
indices `i, …, n - 1` are stored. Otherwise `none`. -/
def ksRecvKey (G : PRGDef CK (MK × CK)) (maxSkip : ℕ) (s : SPQRKSSt RK CK MK) (tn : ℕ × ℕ) :
    Option MK × SPQRKSSt RK CK MK :=
  match s.skipped.lookup tn with
  | some mk => (some mk, { s with skipped := s.skipped.filter (fun e => e.1 != tn) })
  | none =>
    match s.chains.find? (fun c => c.epoch == tn.1) with
    | none => (none, s)
    | some c =>
      if c.recv.2 ≤ tn.2 ∧ tn.2 - c.recv.2 ≤ maxSkip then
        let r := fsprgRun G (tn.2 - c.recv.2 + 1) c.recv.1
        let skipped := (List.range (tn.2 - c.recv.2)).zip r.1 |>.map
          fun e => ((tn.1, c.recv.2 + e.1), e.2)
        (r.1.getLast?,
          { s with
            chains := s.chains.map fun c' =>
              if c'.epoch = tn.1 then { c' with recv := (r.2, tn.2 + 1) } else c',
            skipped := s.skipped ++ skipped })
      else (none, s)

end Schedule

/-- The party algorithms of SPQR over an SCKA with states `St`, messages `Msg` and send coins
`Co`: the initial state of a party from the SCKA initial key and the initial root key, a send
on its coins (the SCKA message with its `t_snd`, the epoch, index and key of the message), and
a receive of an SCKA message and the epoch and index of a message (its key). -/
structure SPQRKeySchedule (IK St Msg Co RK CK MK : Type) where
  /-- The initial state of a party. -/
  init : SCKAParty → IK → RK → St × SPQRKSSt RK CK MK
  /-- A send of a party on its coins. -/
  send : SCKAParty → St × SPQRKSSt RK CK MK → Co →
    (Msg × ℕ) × Option ((ℕ × ℕ) × MK) × (St × SPQRKSSt RK CK MK)
  /-- A receive of a party. -/
  recv : SCKAParty → St × SPQRKSSt RK CK MK → Msg → ℕ × ℕ →
    Option MK × (St × SPQRKSSt RK CK MK)

/-- **The SPQR key schedule** over the SCKA `S`, with the root KDF `R` (`KDF_SCKA_RK`), the
chain KDF `G` (`KDF_SCKA_CK`) and the bound `maxSkip` on skipped messages: the SCKA output key,
when there is one, starts an epoch (`ksAddEpoch`) before the message key is derived. -/
def spqrKeySchedule {IK St Msg Key Co RK CK MK : Type} (S : SCKADef IK St Msg Key Co)
    (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK)) (maxSkip : ℕ) :
    SPQRKeySchedule IK St Msg Co RK CK MK where
  init P ik rk := (S.init P ik, ksInit rk)
  send P st r :=
    let o := S.send P st.1 r
    let ks := match o.1 with
      | some tk => ksAddEpoch R P st.2 tk
      | none => st.2
    let m := ksSendKey G ks
    ((o.2.1, o.2.2.1), m.1, (o.2.2.2, m.2))
  recv P st ρ tn :=
    let o := S.recv P st.1 ρ
    let ks := match o.1 with
      | some tk => ksAddEpoch R P st.2 tk
      | none => st.2
    let m := ksRecvKey G maxSkip ks tn
    (m.1, (o.2.2, m.2))

/-! ## A fold over the epochs with a root state -/

section Fold

variable {D Key RK O : Type} [Inhabited Key]

/-- The fold over the epoch descriptors `ds` with the keys `ks` from the root state `rk`: the
step `st d k rk` of each epoch gives its output and the next root state. -/
noncomputable def ksFold (st : D → Key → RK → SPComp (O × RK)) :
    List D → List Key → RK → SPComp (List O)
  | [], _, _ => SPComp.pure []
  | d :: ds, ks, rk =>
    SPComp.bind (st d (ks.headD default) rk) fun p =>
      SPComp.bind (ksFold st ds ks.tail p.2) fun os => SPComp.pure (p.1 :: os)

/-- The hybrid fold at epoch `j`: the first `j` epochs run the step `sg`, epoch `j` the step
`c`, the remaining epochs the step `st`. -/
noncomputable def ksHyb (st sg c : D → Key → RK → SPComp (O × RK)) :
    ℕ → List D → List Key → RK → SPComp (List O)
  | _, [], _, _ => SPComp.pure []
  | 0, d :: ds, ks, rk =>
    SPComp.bind (c d (ks.headD default) rk) fun p =>
      SPComp.bind (ksFold st ds ks.tail p.2) fun os => SPComp.pure (p.1 :: os)
  | j + 1, d :: ds, ks, rk =>
    SPComp.bind (sg d (ks.headD default) rk) fun p =>
      SPComp.bind (ksHyb st sg c j ds ks.tail p.2) fun os => SPComp.pure (p.1 :: os)

/-- The first `j` epochs with the step `sg`: their outputs and the root state after them. -/
noncomputable def ksPre (sg : D → Key → RK → SPComp (O × RK)) :
    ℕ → List D → List Key → RK → SPComp (List O × RK)
  | 0, _, _, rk => SPComp.pure ([], rk)
  | _ + 1, [], _, rk => SPComp.pure ([], rk)
  | j + 1, d :: ds, ks, rk =>
    SPComp.bind (sg d (ks.headD default) rk) fun p =>
      SPComp.bind (ksPre sg j ds ks.tail p.2) fun q => SPComp.pure (p.1 :: q.1, q.2)

omit [Inhabited Key] in
/-- The triangle inequality of family advantages. -/
theorem familyAdvantage_triangle {σ α β : Type} (f g h : α → SPComp β)
    (B : FamilyDistinguisher σ α β) :
    familyAdvantage f h B ≤ familyAdvantage f g B + familyAdvantage g h B := by
  unfold familyAdvantage AdvantageA
  exact advantage_triangle _ _ _

variable (st sg : D → Key → RK → SPComp (O × RK))

/-- The hybrid fold at `0` with the step `st` at epoch `0` is the fold with `st`. -/
theorem ksHyb_zero (ds : List D) (ks : List Key) (rk : RK) :
    ksHyb st sg st 0 ds ks rk = ksFold st ds ks rk := by
  cases ds <;> rfl

/-- The hybrid fold at `j` with the step `sg` at epoch `j` is the hybrid fold at `j + 1`. -/
theorem ksHyb_succ (j : ℕ) (ds : List D) (ks : List Key) (rk : RK) :
    ksHyb st sg sg j ds ks rk = ksHyb st sg st (j + 1) ds ks rk := by
  induction j generalizing ds ks rk with
  | zero =>
    cases ds with
    | nil => rfl
    | cons d ds => simp only [ksHyb, ksHyb_zero]
  | succ j ih =>
    cases ds with
    | nil => rfl
    | cons d ds => simp only [ksHyb, ih]

/-- The hybrid fold at an index past the last epoch is the fold with `sg`. -/
theorem ksHyb_of_le (ds : List D) (j : ℕ) (ks : List Key) (rk : RK) (hj : ds.length ≤ j) :
    ksHyb st sg st j ds ks rk = ksFold sg ds ks rk := by
  induction ds generalizing j ks rk with
  | nil => cases j <;> rfl
  | cons d ds ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by simp at hj; omega⟩
    have ih' : ∀ ks' rk', ksHyb st sg st j ds ks' rk' = ksFold sg ds ks' rk' :=
      fun ks' rk' => ih j ks' rk' (by simp at hj; omega)
    simp only [ksHyb, ksFold, ih']

/-- The hybrid fold at an epoch `i` of the descriptors is the prefix of `i` epochs with `sg`,
epoch `i` with `c`, and the remaining epochs with `st`. -/
theorem ksHyb_bind [Inhabited D] (c : D → Key → RK → SPComp (O × RK)) {β : Type} (i : ℕ)
    (ds : List D) (ks : List Key) (rk : RK) (K : List O → SPComp β) (hi : i < ds.length) :
    SPComp.bind (ksHyb st sg c i ds ks rk) K =
      SPComp.bind (ksPre sg i ds ks rk) fun q =>
        SPComp.bind (c (ds.getD i default) (ks.getD i default) q.2) fun p =>
        SPComp.bind (ksFold st (ds.drop (i + 1)) (ks.drop (i + 1)) p.2) fun os =>
        K (q.1 ++ p.1 :: os) := by
  induction i generalizing ds ks rk K with
  | zero =>
    cases ds with
    | nil => simp at hi
    | cons d ds =>
      cases ks <;>
        simp only [ksHyb, ksPre, SPComp.bind_assoc, SPComp.pure_bind, List.nil_append,
          List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, List.headD_cons,
          List.headD_nil, List.tail_cons, List.tail_nil, List.getD_nil, List.drop_nil]
  | succ i ih =>
    cases ds with
    | nil => simp at hi
    | cons d ds =>
      have hi' : i < ds.length := by simpa using hi
      cases ks <;>
        simp only [ksHyb, ksPre, SPComp.bind_assoc, SPComp.pure_bind, ih _ _ _ _ hi',
          List.cons_append, List.getD_cons_succ, List.drop_succ_cons, List.headD_cons,
          List.headD_nil, List.tail_cons, List.tail_nil, List.getD_nil, List.drop_nil]

variable {V : Type} [Fintype RK] [Nonempty RK]

/-- The game of the fold with the step `st`: the context `ctx` draws a view and the keys, the
initial root state is uniform, and the view, the initial root state and the outputs of the
fold are returned. -/
noncomputable def ksFoldGame (ctx : SPComp (V × List Key)) (ds : List D)
    (st : D → Key → RK → SPComp (O × RK)) : SPComp (V × RK × List O) :=
  SPComp.bind ctx fun c => SPComp.bind (SPComp.sample RK) fun rk =>
    SPComp.bind (ksFold st ds c.2 rk) fun os => SPComp.pure (c.1, rk, os)

/-- The reduction of hop `i` of the fold hybrid: it draws the context and the initial root
state, runs the first `i` epochs with `sg`, queries the family at the key of epoch `i` and the
root state after the prefix, runs the remaining epochs with `st` from the answer, and calls
`A`. -/
noncomputable def ksFoldRed [Inhabited D] (ctx : SPComp (V × List Key)) (ds : List D) (i : ℕ)
    (A : V × RK × List O → SPComp Bool) :
    FamilyDistinguisher ((V × List Key × RK) × List O) (Key × RK) (O × RK) where
  pre := SPComp.bind ctx fun c => SPComp.bind (SPComp.sample RK) fun rk =>
    SPComp.bind (ksPre sg i ds c.2 rk) fun q =>
      SPComp.pure (((c.1, c.2, rk), q.1), (c.2.getD i default, q.2))
  guess σ p := SPComp.bind (ksFold st (ds.drop (i + 1)) (σ.1.2.1.drop (i + 1)) p.2) fun os =>
    A (σ.1.1, σ.1.2.2, σ.2 ++ p.1 :: os)

/-- **The fold hybrid.** The gap between the fold games with the steps `st` and `sg` is at
most the sum over the epochs `i` of the family advantages of the two steps at epoch `i`
against `ksFoldRed`. -/
theorem ksFold_advantage_le [Inhabited D] (ctx : SPComp (V × List Key)) (ds : List D)
    (A : V × RK × List O → SPComp Bool) :
    AdvantageA (ksFoldGame ctx ds st) (ksFoldGame ctx ds sg) A ≤
      ∑ i ∈ Finset.range ds.length,
        familyAdvantage (fun x => st (ds.getD i default) x.1 x.2)
          (fun x => sg (ds.getD i default) x.1 x.2) (ksFoldRed st sg ctx ds i A) := by
  let H : ℕ → SPComp (V × RK × List O) := fun j =>
    SPComp.bind ctx fun c => SPComp.bind (SPComp.sample RK) fun rk =>
      SPComp.bind (ksHyb st sg st j ds c.2 rk) fun os => SPComp.pure (c.1, rk, os)
  have h0 : H 0 = ksFoldGame ctx ds st := by
    simp only [H, ksFoldGame, ksHyb_zero]
  have hn : H ds.length = ksFoldGame ctx ds sg := by
    simp only [H, ksFoldGame, ksHyb_of_le st sg ds ds.length _ _ le_rfl]
  rw [← h0, ← hn]
  refine (advantage_hybrid_dep H A ds.length).trans (Finset.sum_le_sum fun i hi => le_of_eq ?_)
  have hi' : i < ds.length := Finset.mem_range.mp hi
  have e : ∀ c : D → Key → RK → SPComp (O × RK),
      SPComp.bind (SPComp.bind ctx fun x => SPComp.bind (SPComp.sample RK) fun rk =>
        SPComp.bind (ksHyb st sg c i ds x.2 rk) fun os => SPComp.pure (x.1, rk, os)) A =
      SPComp.bind (familyGame (fun x => c (ds.getD i default) x.1 x.2)
          (ksFoldRed st sg ctx ds i A).pre)
        fun q => (ksFoldRed st sg ctx ds i A).guess q.1 q.2 := by
    intro c
    rw [familyGame_bind_guess]
    simp only [ksFoldRed, SPComp.bind_assoc, SPComp.pure_bind]
    congr 1; funext x; congr 1; funext rk
    rw [ksHyb_bind st sg c i ds x.2 rk _ hi']
  unfold familyAdvantage AdvantageA
  simp only [H]
  simp only [← ksHyb_succ]
  rw [e st, e sg]

end Fold

/-! ## The passive SCKA key game -/

section SCKAGame

variable {IK St Msg Key Co : Type} [DecidableEq Key] [Inhabited Key]

/-- A run of the SCKA `S` without adversary from the configuration `c` on the actions `acts`:
each send draws its coins from `S.coins` (the coins of the action are ignored). -/
noncomputable def sckaRunP (S : SCKADef IK St Msg Key Co) :
    SCKAConf St Msg Key → List (SCKAAct Unit) → SPComp (SCKAConf St Msg Key)
  | c, [] => SPComp.pure c
  | c, .send P _ :: acts =>
    SPComp.bind (liftPMF S.coins) fun r => sckaRunP S (S.step c (.send P r)) acts
  | c, .recv P n :: acts => sckaRunP S (S.step c (.recv P n)) acts

/-- The key of epoch `t` recorded in the configuration `c`, by `A` or else by `B`. -/
def sckaEpochKey (c : SCKAConf St Msg Key) (t : ℕ) : Key :=
  (((c.keys .A).lookup t).orElse fun _ => (c.keys .B).lookup t).getD default

/-- The transcript of a run: the messages of `A` and of `B` with their epochs `t_snd`. -/
abbrev SCKATranscript (Msg : Type) := List (Msg × ℕ) × List (Msg × ℕ)

/-- The passive SCKA run on the schedule `acts`: the transcript and the keys of the epochs
`1, …, n`. -/
noncomputable def sckaRunKeys (S : SCKADef IK St Msg Key Co) (acts : List (SCKAAct Unit))
    (n : ℕ) : SPComp (SCKATranscript Msg × List Key) :=
  SPComp.bind (liftPMF S.keyGen) fun ik =>
    SPComp.bind (sckaRunP S (S.initConf ik) acts) fun c =>
      SPComp.pure ((c.msgs .A, c.msgs .B), (List.range n).map fun t => sckaEpochKey c (t + 1))

variable [Fintype Key] [Nonempty Key]

/-- The keys `ks` with the key of each non-exposed epoch (flag `false` in `bs`) replaced by a
uniform key; the list has one key per flag. -/
noncomputable def sckaChallKeys : List Bool → List Key → SPComp (List Key)
  | [], _ => SPComp.pure []
  | b :: bs, ks =>
    SPComp.bind (if b then SPComp.pure (ks.headD default) else SPComp.sample Key) fun k =>
      SPComp.bind (sckaChallKeys bs ks.tail) fun r => SPComp.pure (k :: r)

/-- The real passive SCKA key game: the transcript and the keys of the epochs `1, …, n` of a
run, `n` the number of flags of `bs`. -/
noncomputable def scka_ki_real (S : SCKADef IK St Msg Key Co) (acts : List (SCKAAct Unit))
    (bs : List Bool) : SPComp (SCKATranscript Msg × List Key) :=
  sckaRunKeys S acts bs.length

/-- The ideal passive SCKA key game: the transcript of a run, and its keys with the keys of the
non-exposed epochs replaced by uniform keys. -/
noncomputable def scka_ki_ideal (S : SCKADef IK St Msg Key Co) (acts : List (SCKAAct Unit))
    (bs : List Bool) : SPComp (SCKATranscript Msg × List Key) :=
  SPComp.bind (sckaRunKeys S acts bs.length) fun x =>
    SPComp.bind (sckaChallKeys bs x.2) fun ks => SPComp.pure (x.1, ks)

/-- **Passive SCKA key advantage** of `D` on the schedule `acts` with the exposed epochs `bs`:
the corruption-free case of the SCKA game of ADJKS Figure 1 with a challenge at every
non-exposed epoch. -/
noncomputable def SCKA_KI_Advantage (S : SCKADef IK St Msg Key Co) (acts : List (SCKAAct Unit))
    (bs : List Bool) (D : SCKATranscript Msg × List Key → SPComp Bool) : ℝ≥0∞ :=
  AdvantageA (scka_ki_real S acts bs) (scka_ki_ideal S acts bs) D

end SCKAGame

/-! ## Key indistinguishability of the key schedule -/

section KI

variable {Key RK CK MK : Type} [Inhabited Key]

/-- The view of one epoch: the root key after it, the SCKA key of an exposed epoch, and the
message keys of the directions `A → B` and `B → A`. -/
abbrev KSOut (RK Key MK : Type) := RK × Option Key × List MK × List MK

/-- An epoch with the descriptor `d = (exposed, (a, b))` from the root key `rk` on the SCKA key
`k`: the root step, and `a` and `b` steps of the two chains. -/
def ksEpoch (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK))
    (d : Bool × (ℕ × ℕ)) (rk : RK) (k : Key) : KSOut RK Key MK × RK :=
  let y := R.stretch (rk, k)
  ((y.1, if d.1 then some k else none, (fsprgRun G d.2.1 y.2.1).1,
    (fsprgRun G d.2.2 y.2.2).1), y.1)

/-- The epochs of the key schedule over the descriptors `ds` and the SCKA keys `ks` from the
root key `rk`. -/
def ksDet (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK)) :
    List (Bool × (ℕ × ℕ)) → List Key → RK → List (KSOut RK Key MK)
  | [], _, _ => []
  | d :: ds, ks, rk =>
    let p := ksEpoch R G d rk (ks.headD default)
    p.1 :: ksDet R G ds ks.tail p.2

variable [Fintype Key] [Nonempty Key] [Fintype RK] [Nonempty RK] [Fintype CK] [Nonempty CK]
  [Fintype MK] [Nonempty MK]

/-- The real step of a non-exposed epoch with `ab` messages: a uniform SCKA key. -/
noncomputable def ksSafeReal (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK))
    (ab : ℕ × ℕ) (rk : RK) : SPComp (KSOut RK Key MK × RK) :=
  SPComp.bind (SPComp.sample Key) fun k => SPComp.pure (ksEpoch R G (false, ab) rk k)

/-- The ideal step of a non-exposed epoch with `ab` messages: a uniform next root key and
uniform message keys. -/
noncomputable def ksSafeIdeal (ab : ℕ × ℕ) : SPComp (KSOut RK Key MK × RK) :=
  SPComp.bind (SPComp.sample RK) fun rk' =>
  SPComp.bind (SPComp.sample (Fin ab.1 → MK)) fun va =>
  SPComp.bind (SPComp.sample (Fin ab.2 → MK)) fun vb =>
    SPComp.pure ((rk', none, List.ofFn va, List.ofFn vb), rk')

/-- The step of the fold after the SCKA hop: an exposed epoch on its SCKA key, a non-exposed
one on a uniform key. -/
noncomputable def ksStReal (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK))
    (d : Bool × (ℕ × ℕ)) (k : Key) (rk : RK) : SPComp (KSOut RK Key MK × RK) :=
  if d.1 then SPComp.pure (ksEpoch R G d rk k) else ksSafeReal R G d.2 rk

/-- The step of the ideal game: an exposed epoch on its SCKA key, a non-exposed one ideal. -/
noncomputable def ksStIdeal (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK))
    (d : Bool × (ℕ × ℕ)) (k : Key) (rk : RK) : SPComp (KSOut RK Key MK × RK) :=
  if d.1 then SPComp.pure (ksEpoch R G d rk k) else ksSafeIdeal d.2

variable {IK St Msg Co : Type} [DecidableEq Key]

/-- The real key-indistinguishability game of the SPQR key schedule over the SCKA `S` on the
schedule `acts`, with the epoch descriptors `ds` (exposed, numbers of messages): the
transcript, a uniform initial root key, and the epochs over the SCKA keys. -/
noncomputable def ks_real (S : SCKADef IK St Msg Key Co) (R : PRGDef (RK × Key) (RK × (CK × CK)))
    (G : PRGDef CK (MK × CK)) (acts : List (SCKAAct Unit)) (ds : List (Bool × (ℕ × ℕ))) :
    SPComp (SCKATranscript Msg × RK × List (KSOut RK Key MK)) :=
  SPComp.bind (scka_ki_real S acts (ds.map Prod.fst)) fun x =>
    SPComp.bind (SPComp.sample RK) fun rk => SPComp.pure (x.1, rk, ksDet R G ds x.2 rk)

/-- The ideal key-indistinguishability game: the message keys of the non-exposed epochs (the
messages outside the vulnerable message set) and the root keys after them are uniform. -/
noncomputable def ks_ideal (S : SCKADef IK St Msg Key Co)
    (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK))
    (acts : List (SCKAAct Unit)) (ds : List (Bool × (ℕ × ℕ))) :
    SPComp (SCKATranscript Msg × RK × List (KSOut RK Key MK)) :=
  ksFoldGame (scka_ki_real S acts (ds.map Prod.fst)) ds (ksStIdeal R G)

/-- **Key-indistinguishability advantage** of the SPQR key schedule against `A`. -/
noncomputable def KS_Advantage (S : SCKADef IK St Msg Key Co)
    (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK))
    (acts : List (SCKAAct Unit)) (ds : List (Bool × (ℕ × ℕ)))
    (A : SCKATranscript Msg × RK × List (KSOut RK Key MK) → SPComp Bool) : ℝ≥0∞ :=
  AdvantageA (ks_real S R G acts ds) (ks_ideal S R G acts ds) A

/-- The reduction to the passive SCKA key game: a uniform initial root key, the epochs over
the challenge keys, and `A`. -/
noncomputable def ksSCKARed (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK))
    (ds : List (Bool × (ℕ × ℕ)))
    (A : SCKATranscript Msg × RK × List (KSOut RK Key MK) → SPComp Bool)
    (x : SCKATranscript Msg × List Key) : SPComp Bool :=
  SPComp.bind (SPComp.sample RK) fun rk => A (x.1, rk, ksDet R G ds x.2 rk)

omit [Fintype RK] [Nonempty RK] [Fintype CK] [Nonempty CK] [Fintype MK] [Nonempty MK]
  [DecidableEq Key] in
/-- The epochs over the keys of the passive SCKA ideal game are the fold that draws a uniform
key at each non-exposed epoch. -/
theorem ksFold_sckaChallKeys_bind (R : PRGDef (RK × Key) (RK × (CK × CK)))
    (G : PRGDef CK (MK × CK)) (ds : List (Bool × (ℕ × ℕ))) (ks : List Key) (rk : RK) :
    SPComp.bind (sckaChallKeys (ds.map Prod.fst) ks)
        (fun ks' => SPComp.pure (ksDet R G ds ks' rk)) =
      ksFold (ksStReal R G) ds ks rk := by
  induction ds generalizing ks rk with
  | nil => simp only [List.map_nil, sckaChallKeys, ksFold, ksDet, SPComp.pure_bind]
  | cons d ds ih =>
    obtain ⟨b, ab⟩ := d
    cases b <;>
      simp only [List.map_cons, sckaChallKeys, ksFold, ksStReal, ksSafeReal, ksDet, ← ih,
        SPComp.bind_assoc, SPComp.pure_bind, List.headD_cons, List.tail_cons,
        Bool.false_eq_true, ite_false, ite_true]

/-- The root step as a PRNG of a uniform SCKA key under the root key `rk`. -/
noncomputable def rootPRNG (R : PRGDef (RK × Key) (RK × (CK × CK))) (rk : RK) :
    SPComp (RK × (CK × CK)) :=
  SPComp.bind (SPComp.sample Key) fun k => SPComp.pure (R.stretch (rk, k))

/-- The view of a non-exposed epoch from the root output `y`. -/
noncomputable def ksSafePost (G : PRGDef CK (MK × CK)) (ab : ℕ × ℕ) (y : RK × (CK × CK)) :
    SPComp (KSOut RK Key MK × RK) :=
  SPComp.pure ((y.1, none, (fsprgRun G ab.1 y.2.1).1, (fsprgRun G ab.2 y.2.2).1), y.1)

/-- The reduction of the root hop of a non-exposed epoch: the epoch view from the challenge. -/
noncomputable def ksRootRed {σ : Type} (G : PRGDef CK (MK × CK)) (ab : ℕ × ℕ)
    (B : FamilyDistinguisher σ RK (KSOut RK Key MK × RK)) :
    FamilyDistinguisher σ RK (RK × (CK × CK)) where
  pre := B.pre
  guess s y := SPComp.bind (ksSafePost G ab y) (B.guess s)

/-- The reduction of the hop of the chain `A → B` of a non-exposed epoch: it runs the first
stage of `B`, draws the next root key and the chain `B → A`, and places the challenge outputs
as the keys `A → B`. -/
noncomputable def ksChainRedA {σ : Type} (G : PRGDef CK (MK × CK)) (ab : ℕ × ℕ)
    (B : FamilyDistinguisher σ RK (KSOut RK Key MK × RK)) (y : List MK × CK) : SPComp Bool :=
  SPComp.bind B.pre fun p => SPComp.bind (SPComp.sample RK) fun rk' =>
    SPComp.bind (SPComp.sample CK) fun cb =>
      B.guess p.1 ((rk', none, y.1, (fsprgRun G ab.2 cb).1), rk')

/-- The reduction of the hop of the chain `B → A` of a non-exposed epoch: it runs the first
stage of `B`, draws the next root key and uniform keys `A → B`, and places the challenge
outputs as the keys `B → A`. -/
noncomputable def ksChainRedB {σ : Type} (ab : ℕ × ℕ)
    (B : FamilyDistinguisher σ RK (KSOut RK Key MK × RK)) (y : List MK × CK) : SPComp Bool :=
  SPComp.bind B.pre fun p => SPComp.bind (SPComp.sample RK) fun rk' =>
    SPComp.bind (SPComp.sample (Fin ab.1 → MK)) fun va =>
      B.guess p.1 ((rk', none, List.ofFn va, y.1), rk')

/-- The first intermediate step of a non-exposed epoch: a uniform root output. -/
noncomputable def ksSafeMid1 (G : PRGDef CK (MK × CK)) (ab : ℕ × ℕ) (_ : RK) :
    SPComp (KSOut RK Key MK × RK) :=
  SPComp.bind (SPComp.sample (RK × (CK × CK))) (ksSafePost G ab)

/-- The second intermediate step of a non-exposed epoch: uniform keys `A → B`. -/
noncomputable def ksSafeMid2 (G : PRGDef CK (MK × CK)) (ab : ℕ × ℕ) (_ : RK) :
    SPComp (KSOut RK Key MK × RK) :=
  SPComp.bind (SPComp.sample RK) fun rk' =>
  SPComp.bind (SPComp.sample (Fin ab.1 → MK)) fun va =>
  SPComp.bind (SPComp.sample CK) fun cb =>
    SPComp.pure ((rk', none, List.ofFn va, (fsprgRun G ab.2 cb).1), rk')

omit [Inhabited Key] [Fintype Key] [Nonempty Key] [DecidableEq Key] in
/-- The hop of the chain `A → B` of a non-exposed epoch is the forward-security game of `G`
at `ksChainRedA`. -/
theorem ksSafeMid_chainA_eq {σ : Type} (G : PRGDef CK (MK × CK)) (ab : ℕ × ℕ)
    (B : FamilyDistinguisher σ RK (KSOut RK Key MK × RK)) :
    familyAdvantage (ksSafeMid1 G ab) (ksSafeMid2 G ab) B =
      FSPRG_Advantage G ab.1 (ksChainRedA G ab B) := by
  unfold familyAdvantage FSPRG_Advantage AdvantageA
  congr 1
  · simp only [familyGame, ksSafeMid1, fsprg_real, ksChainRedA, ksSafePost,
      SPComp.monad_bind_eq, SPComp.bind_assoc, SPComp.pure_bind, SPComp.sample_prod_eq]
    bind_swap_nf
  · simp only [familyGame, ksSafeMid2, fsprg_ideal, ksChainRedA, SPComp.monad_bind_eq,
      SPComp.bind_assoc, SPComp.pure_bind]
    bind_swap_nf

omit [Inhabited Key] [Fintype Key] [Nonempty Key] [DecidableEq Key] in
/-- The hop of the chain `B → A` of a non-exposed epoch is the forward-security game of `G`
at `ksChainRedB`. -/
theorem ksSafeMid_chainB_eq {σ : Type} (G : PRGDef CK (MK × CK)) (ab : ℕ × ℕ)
    (B : FamilyDistinguisher σ RK (KSOut RK Key MK × RK)) :
    familyAdvantage (ksSafeMid2 G ab) (fun _ => ksSafeIdeal ab) B =
      FSPRG_Advantage G ab.2 (ksChainRedB ab B) := by
  unfold familyAdvantage FSPRG_Advantage AdvantageA
  congr 1
  · simp only [familyGame, ksSafeMid2, fsprg_real, ksChainRedB, SPComp.monad_bind_eq,
      SPComp.bind_assoc, SPComp.pure_bind]
    bind_swap_nf
  · simp only [familyGame, ksSafeIdeal, fsprg_ideal, ksChainRedB, SPComp.monad_bind_eq,
      SPComp.bind_assoc, SPComp.pure_bind]
    bind_swap_nf

omit [Inhabited Key] [DecidableEq Key] in
/-- **A non-exposed epoch.** The real step against the ideal step is at most the root PRNG
term at `ksRootRed` and the forward-security terms of the two chains at `ksChainRedA` and
`ksChainRedB`. -/
theorem ksSafe_advantage_le {σ : Type} (R : PRGDef (RK × Key) (RK × (CK × CK)))
    (G : PRGDef CK (MK × CK)) (ab : ℕ × ℕ)
    (B : FamilyDistinguisher σ RK (KSOut RK Key MK × RK)) :
    familyAdvantage (ksSafeReal R G ab) (fun _ => ksSafeIdeal ab) B ≤
      familyAdvantage (rootPRNG R) (fun _ => SPComp.sample (RK × (CK × CK)))
          (ksRootRed G ab B) +
        FSPRG_Advantage G ab.1 (ksChainRedA G ab B) +
        FSPRG_Advantage G ab.2 (ksChainRedB ab B) := by
  have h2 := ksSafeMid_chainA_eq (Key := Key) G ab B
  have h3 := ksSafeMid_chainB_eq (Key := Key) G ab B
  have e1 : ∀ f : RK → SPComp (RK × (CK × CK)),
      SPComp.bind (familyGame (fun rk => SPComp.bind (f rk) (ksSafePost G ab)) B.pre)
        (fun q => B.guess q.1 q.2) =
      SPComp.bind (familyGame f (ksRootRed G ab B).pre)
        (fun q => (ksRootRed G ab B).guess q.1 q.2) := by
    intro f
    simp only [familyGame, ksRootRed, SPComp.bind_assoc, SPComp.pure_bind]
  have hr : ksSafeReal R G ab = fun rk => SPComp.bind (rootPRNG R rk) (ksSafePost G ab) := by
    funext rk
    simp only [ksSafeReal, rootPRNG, ksSafePost, ksEpoch, SPComp.bind_assoc, SPComp.pure_bind,
      Bool.false_eq_true, ite_false]
  have h1 : familyAdvantage (ksSafeReal R G ab) (ksSafeMid1 G ab) B =
      familyAdvantage (rootPRNG R) (fun _ => SPComp.sample (RK × (CK × CK)))
        (ksRootRed G ab B) := by
    unfold familyAdvantage AdvantageA ksSafeMid1
    rw [hr, e1, e1]
  have t1 := familyAdvantage_triangle (ksSafeReal R G ab) (ksSafeMid1 G ab)
    (fun _ => ksSafeIdeal ab) B
  have t2 := familyAdvantage_triangle (ksSafeMid1 G ab) (ksSafeMid2 (Key := Key) G ab)
    (fun _ => ksSafeIdeal ab) B
  rw [h1, h2, h3] at *
  rw [add_assoc]
  exact t1.trans (add_le_add le_rfl t2)

omit [Inhabited Key] [Fintype Key] [Nonempty Key] in
/-- A family against itself has advantage zero. -/
theorem familyAdvantage_self {σ α β : Type} (f : α → SPComp β)
    (B : FamilyDistinguisher σ α β) : familyAdvantage f f B = 0 := by
  simp only [familyAdvantage, AdvantageA, Advantage, tsub_self, max_self]

/-- The reduction of the step of epoch `i`: `ksFoldRed` with its input read as the root key. -/
noncomputable def ksStepRed (S : SCKADef IK St Msg Key Co)
    (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK))
    (acts : List (SCKAAct Unit)) (ds : List (Bool × (ℕ × ℕ))) (i : ℕ)
    (A : SCKATranscript Msg × RK × List (KSOut RK Key MK) → SPComp Bool) :
    FamilyDistinguisher ((SCKATranscript Msg × List Key × RK) × List (KSOut RK Key MK)) RK
      (KSOut RK Key MK × RK) :=
  (ksFoldRed (ksStReal R G) (ksStIdeal R G) (scka_ki_real S acts (ds.map Prod.fst)) ds i
    A).mapInput Prod.snd

/-- The bound of epoch `i`: zero for an exposed epoch; for a non-exposed epoch with `ab`
messages, the root PRNG term at `ksRootRed` and the forward-security terms of the two chains,
all at the reduction `ksStepRed` of the epoch. -/
noncomputable def ksEpochBound (S : SCKADef IK St Msg Key Co)
    (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK))
    (acts : List (SCKAAct Unit)) (ds : List (Bool × (ℕ × ℕ))) (i : ℕ)
    (A : SCKATranscript Msg × RK × List (KSOut RK Key MK) → SPComp Bool) : ℝ≥0∞ :=
  let d := ds.getD i (false, (0, 0))
  if d.1 then 0 else
    familyAdvantage (rootPRNG R) (fun _ => SPComp.sample (RK × (CK × CK)))
        (ksRootRed G d.2 (ksStepRed S R G acts ds i A)) +
      FSPRG_Advantage G d.2.1 (ksChainRedA G d.2 (ksStepRed S R G acts ds i A)) +
      FSPRG_Advantage G d.2.2 (ksChainRedB d.2 (ksStepRed S R G acts ds i A))

/-- **Key indistinguishability of the SPQR key schedule.** For every adversary `A`, the
advantage is at most the passive SCKA key advantage at `ksSCKARed` and, for each non-exposed
epoch, the root PRNG term and the forward-security terms of the two chains (`ksEpochBound`). -/
theorem ks_advantage_le (S : SCKADef IK St Msg Key Co)
    (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK))
    (acts : List (SCKAAct Unit)) (ds : List (Bool × (ℕ × ℕ)))
    (A : SCKATranscript Msg × RK × List (KSOut RK Key MK) → SPComp Bool) :
    KS_Advantage S R G acts ds A ≤
      SCKA_KI_Advantage S acts (ds.map Prod.fst) (ksSCKARed R G ds A) +
        ∑ i ∈ Finset.range ds.length, ksEpochBound S R G acts ds i A := by
  let ctx := scka_ki_real S acts (ds.map Prod.fst)
  have e1 : SPComp.bind (ks_real S R G acts ds) A = SPComp.bind ctx (ksSCKARed R G ds A) := by
    simp only [ks_real, ctx, SPComp.bind_assoc, SPComp.pure_bind]
    rfl
  have e2 : SPComp.bind (scka_ki_ideal S acts (ds.map Prod.fst)) (ksSCKARed R G ds A) =
      SPComp.bind (ksFoldGame ctx ds (ksStReal R G)) A := by
    simp only [scka_ki_ideal, scka_ki_real, ksFoldGame, ksSCKARed, ctx, ← ksFold_sckaChallKeys_bind,
      SPComp.bind_assoc, SPComp.pure_bind, List.length_map]
    bind_swap_nf
  have hF := ksFold_advantage_le (ksStReal R G) (ksStIdeal R G) ctx ds A
  have hstep : ∀ i ∈ Finset.range ds.length,
      familyAdvantage (fun x => ksStReal R G (ds.getD i default) x.1 x.2)
          (fun x => ksStIdeal R G (ds.getD i default) x.1 x.2)
          (ksFoldRed (ksStReal R G) (ksStIdeal R G) ctx ds i A) ≤
        ksEpochBound S R G acts ds i A := by
    intro i _
    have hd : (default : Bool × (ℕ × ℕ)) = (false, (0, 0)) := rfl
    unfold ksEpochBound
    rw [← hd]
    rcases ds.getD i default with ⟨b, ab⟩
    cases b
    · have h := familyAdvantage_comp_input (ksSafeReal R G ab) (fun _ => ksSafeIdeal ab)
        Prod.snd (ksFoldRed (ksStReal R G) (ksStIdeal R G) ctx ds i A)
      simp only [ksStReal, ksStIdeal, Bool.false_eq_true, ite_false]
      rw [h]
      exact ksSafe_advantage_le R G ab _
    · simp only [ksStReal, ksStIdeal, ite_true, familyAdvantage_self, le_refl]
  unfold KS_Advantage AdvantageA
  refine (advantage_triangle _ (SPComp.bind (ksFoldGame ctx ds (ksStReal R G)) A) _).trans
    (add_le_add (le_of_eq ?_) ((hF.trans (Finset.sum_le_sum hstep))))
  unfold SCKA_KI_Advantage AdvantageA
  rw [e1, ← e2]

end KI

end CatCrypt.Crypto.Messaging

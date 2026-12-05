/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.WF
public import CatCryptCore.ForMathlib.PMFUniformDefs

/-!
# Sparse continuous key agreement

Sparse continuous key agreement (SCKA) of Auerbach, Dodis, Jost, Katsumata and Schmidt
("How to Compare Bandwidth Constrained Two-Party Secure Messaging Protocols", USENIX Security
2025; ADJKS), Definition 3.1 and Figure 1. SCKA is the asymmetric ratchet of the Signal
post-quantum ratchet SPQR: a send outputs a key only when one is ready, together with the
epoch `t_snd` of the latest key the peer is guaranteed to know, and a receive outputs the
epoch `t_rcv = t_snd` of the sender.

* `SCKADef` — an SCKA: initial key generation, the initialisation of each party, the
  randomised send `(st; r) ↦ ((t_I, I) | ⊥, ρ, t_snd, st')`, the deterministic receive
  `(st, ρ) ↦ ((t_I, I) | ⊥, t_rcv, st')`, and the vulnerable epoch set `st.vuln` of a state.
* `SCKAConf`, `SCKADef.run`, `SCKADef.Correct` — the runs of Figure 1 without adversary, in
  which every assertion of the figure is a Boolean conjunct: consistent keys, unique epochs,
  known prefix, monotone `t_snd`, matching epoch. `SCKADef.Correct` states that no schedule of
  sends (with any coins) and deliveries (in any order) violates them.
* `SCKADef.FSBound`, `SCKADef.PCSBound`, `SCKADef.deltaFS`, `SCKADef.deltaPCS` — the readout of
  forward secrecy and post-compromise security from the vulnerable sets: every epoch `t` of
  the vulnerable set of a reachable state of a party at the current epoch `t_cur` satisfies
  `t_cur < t + ΔFS` (no exposed epoch lies `ΔFS` or more epochs in the past; with `ΔFS = 0`
  the current epoch is not exposed) and `t < t_cur + ΔPCS`; `deltaFS` and `deltaPCS` are the
  least such numbers, `⊤` when there is none.
* `sckaSig`, `sckaIface`, `sckaEnc`, `sckaPkg` — the SCKA game of Figure 1 as a game of the game
  language. Its cells hold the two states, the epochs `t_cur`, the recorded keys `Key[P, ·]`
  and messages `Msg[P, ·]` of each party (as lists, read by the function symbols `kRecOk`,
  `kPfx`, `kHas`, `kGet`, `mHas`, `mMsg`, `mTs`, which are the checks of the runs), and the sets
  `Exposed` and `Challenged`. A first call `init` draws the initial key
  and initialises both parties; then `send P (rleak)`, `recv P (n)`, `chall (t)` and `corr P`
  are available, each replicated `q` times. The real game (`ideal = false`) answers a
  challenge with the recorded key, the ideal one (`ideal = true`) with a uniform key.
* `SCKA_Advantage` — the distinguishing advantage of an environment between the real and the
  ideal game.
* `sckaPkg_trivial_wfB` — at the scheme `sckaTrivial` with two instances per oracle, both games
  pass the well-formedness check of the game language.

Each `req` of Figure 1 is a test whose failure ends the call by `yield` before any cell or
table is written; each `assert` (a correctness violation) is the abort `violation`, which is
the same in the real and the ideal game. The bit `b` of Figure 1 is the choice between the two
games. The epochs of keys start at `1`, and the known-prefix assertions range over the epochs
`1, …, t`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete
open scoped ENNReal

/-! ## The scheme -/

/-- The two parties of an SCKA. -/
inductive SCKAParty
  /-- Party `A`. -/
  | A
  /-- Party `B`. -/
  | B
  deriving DecidableEq

/-- The peer of a party. -/
def SCKAParty.other : SCKAParty → SCKAParty
  | .A => .B
  | .B => .A

/-- A sparse continuous key agreement (ADJKS Definition 3.1) with initial keys `IK`, states
`St`, messages `Msg`, keys `Key` and send coins `Co`. A send outputs an epoch and a key when a
key is ready, the message, the epoch `t_snd` and the next state; a receive outputs an epoch and
a key when one is ready, the epoch `t_rcv` and the next state. Every state has its vulnerable
epoch set: the epochs whose keys its exposure reveals. -/
structure SCKADef (IK St Msg Key Co : Type) where
  /-- `CKA-Init-KeyGen`: the distribution of the initial key. -/
  keyGen : PMF IK
  /-- `CKA-Init-P`: the initial state of a party. -/
  init : SCKAParty → IK → St
  /-- The distribution of the coins of a send. -/
  coins : PMF Co
  /-- `CKA-Send-P` on its coins: epoch and key or `none`, message, `t_snd`, next state. -/
  send : SCKAParty → St → Co → Option (ℕ × Key) × Msg × ℕ × St
  /-- `CKA-Rec-P`: epoch and key or `none`, `t_rcv`, next state. -/
  recv : SCKAParty → St → Msg → Option (ℕ × Key) × ℕ × St
  /-- The vulnerable epoch set `st.vuln` of a state. -/
  vuln : St → Finset ℕ

/-! ## Runs and correctness -/

section Runs

variable {IK St Msg Key Co : Type}

/-- A configuration of the runs of Figure 1: the states and current epochs of the parties, the
recorded keys `(t, I)` of each party, the recorded messages `(ρ, t_snd)` of each party in the
order of their counter, and whether every assertion has held. -/
structure SCKAConf (St Msg Key : Type) where
  /-- The state of each party. -/
  st : SCKAParty → St
  /-- The current epoch `t_cur` of each party. -/
  tcur : SCKAParty → ℕ
  /-- The keys recorded by each party, `Key[P, t] = I`. -/
  keys : SCKAParty → List (ℕ × Key)
  /-- The messages sent by each party, `Msg[P, n]` at position `n - 1`. -/
  msgs : SCKAParty → List (Msg × ℕ)
  /-- Whether every assertion has held. -/
  ok : Bool

/-- An action of a run: a send of a party on its coins, or the delivery to a party of the
`n`-th message of its peer. -/
inductive SCKAAct (Co : Type)
  /-- `Send-P` with the coins `r`. -/
  | send (P : SCKAParty) (r : Co)
  /-- `Receive-P(n)`. -/
  | recv (P : SCKAParty) (n : ℕ)

/-- Whether a party whose recorded keys are `own` may record the key `I` at epoch `t`, its peer
having recorded `peer`: unique epochs (`Key[P, t] = ⊥`) and consistent keys
(`Key[P̄, t] ∈ {I, ⊥}`). -/
def keysRecordOk [DecidableEq Key] (own peer : List (ℕ × Key)) (t : ℕ) (I : Key) : Bool :=
  own.lookup t == none && (peer.lookup t).all (· == I)

/-- Known prefix: the recorded keys `ks` hold a key for every epoch `1, …, n`. -/
def keysPrefix (ks : List (ℕ × Key)) (n : ℕ) : Bool :=
  (List.range' 1 n).all fun t => (ks.lookup t).isSome

/-- The message `Msg[P, n]` of the recorded messages `ms` of `P`: messages are numbered from
`1`. -/
def msgAt (ms : List (Msg × ℕ)) : ℕ → Option (Msg × ℕ)
  | 0 => none
  | n + 1 => ms[n]?

namespace SCKAConf

variable [DecidableEq Key]

/-- Recording the output of a send or receive of party `P`, with its assertions. -/
def record (c : SCKAConf St Msg Key) (P : SCKAParty) : Option (ℕ × Key) → SCKAConf St Msg Key
  | none => c
  | some (t, I) =>
    { c with keys := Function.update c.keys P (c.keys P ++ [(t, I)]),
             ok := c.ok && keysRecordOk (c.keys P) (c.keys P.other) t I }

end SCKAConf

namespace SCKADef

variable [DecidableEq Key] (C : SCKADef IK St Msg Key Co)

/-- The initial configuration at the initial key `ik`. -/
def initConf (ik : IK) : SCKAConf St Msg Key where
  st P := C.init P ik
  tcur _ := 0
  keys _ := []
  msgs _ := []
  ok := true

/-- A step of Figure 1 without adversary. `Send-P`: monotone `t_snd`, record the key, known
prefix up to `t_snd`, record the message. `Receive-P(n)`: a delivery of a message that was not
sent is refused; otherwise matching epoch, `t_cur ← max(t_cur, t_rcv)`, record the key, known
prefix up to `t_cur`. -/
def step (c : SCKAConf St Msg Key) : SCKAAct Co → SCKAConf St Msg Key
  | .send P r =>
    let o := C.send P (c.st P) r
    let c₁ : SCKAConf St Msg Key :=
      { c with st := Function.update c.st P o.2.2.2,
               tcur := Function.update c.tcur P o.2.2.1,
               ok := c.ok && decide (c.tcur P ≤ o.2.2.1) }
    let c₂ := c₁.record P o.1
    { c₂ with msgs := Function.update c₂.msgs P (c₂.msgs P ++ [(o.2.1, o.2.2.1)]),
              ok := c₂.ok && keysPrefix (c₂.keys P) o.2.2.1 }
  | .recv P n =>
    match msgAt (c.msgs P.other) n with
    | none => c
    | some (ρ, ts) =>
      let o := C.recv P (c.st P) ρ
      let c₁ : SCKAConf St Msg Key :=
        { c with st := Function.update c.st P o.2.2,
                 tcur := Function.update c.tcur P (max (c.tcur P) o.2.1),
                 ok := c.ok && o.2.1 == ts }
      let c₂ := c₁.record P o.1
      { c₂ with ok := c₂.ok && keysPrefix (c₂.keys P) (c₂.tcur P) }

/-- The configuration after the actions `acts` from the initial key `ik`. -/
def run (ik : IK) (acts : List (SCKAAct Co)) : SCKAConf St Msg Key :=
  acts.foldl C.step (C.initConf ik)

/-- **Correctness** (ADJKS Figure 1): for every initial key and every schedule of sends, with
any coins, and of deliveries, in any order and with repetitions, every assertion holds:
consistent keys, unique epochs, known prefix, monotone `t_snd` and matching epoch. -/
def Correct : Prop :=
  ∀ (ik : IK) (acts : List (SCKAAct Co)), (C.run ik acts).ok = true

/-- Forward secrecy at delay `d`: the vulnerable set of every reachable state of a party holds
no epoch `t` with `t + d ≤ t_cur`. -/
def FSBound (d : ℕ) : Prop :=
  ∀ (ik : IK) (acts : List (SCKAAct Co)) (P : SCKAParty),
    ∀ t ∈ C.vuln ((C.run ik acts).st P), (C.run ik acts).tcur P < t + d

/-- Post-compromise security at delay `d`: the vulnerable set of every reachable state of a
party holds no epoch `t` with `t_cur + d ≤ t`. -/
def PCSBound (d : ℕ) : Prop :=
  ∀ (ik : IK) (acts : List (SCKAAct Co)) (P : SCKAParty),
    ∀ t ∈ C.vuln ((C.run ik acts).st P), t < (C.run ik acts).tcur P + d

/-- `ΔFS`: the least forward-secrecy delay, `⊤` when there is none. -/
noncomputable def deltaFS : ℕ∞ := sInf ((fun d : ℕ => (d : ℕ∞)) '' {d | C.FSBound d})

/-- `ΔPCS`: the least post-compromise delay, `⊤` when there is none. -/
noncomputable def deltaPCS : ℕ∞ := sInf ((fun d : ℕ => (d : ℕ∞)) '' {d | C.PCSBound d})

/-- A forward-secrecy delay bounds `ΔFS`. -/
theorem deltaFS_le {d : ℕ} (h : C.FSBound d) : C.deltaFS ≤ d :=
  sInf_le ⟨d, h, rfl⟩

/-- A post-compromise delay bounds `ΔPCS`. -/
theorem deltaPCS_le {d : ℕ} (h : C.PCSBound d) : C.deltaPCS ≤ d :=
  sInf_le ⟨d, h, rfl⟩

end SCKADef

end Runs

/-! ## The SCKA game in the game language -/

/-- Type codes of the SCKA game. -/
inductive SckaTy
  /-- Initial keys. -/
  | ikey
  /-- States. -/
  | st
  /-- Messages. -/
  | msg
  /-- Keys. -/
  | key
  /-- Coins of a send. -/
  | coins
  /-- Epochs and counters. -/
  | nat
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  /-- Sets of epochs. -/
  | eset
  /-- Outputs of a send. -/
  | sout
  /-- Outputs of a receive. -/
  | rout
  /-- Recorded keys `Key[P, ·]` of a party, as epoch-key pairs. -/
  | keys
  /-- Recorded messages `Msg[P, ·]` of a party, as message-epoch pairs in the order of `n_P`. -/
  | msgs
  deriving DecidableEq

variable (IK St Msg Key Co : Type) in
/-- Carriers of the SCKA game. -/
def sckaCar : SckaTy → Type
  | .ikey => IK
  | .st => St
  | .msg => Msg
  | .key => Key
  | .coins => Co
  | .nat => ℕ
  | .bool => Bool
  | .idx => ℕ
  | .eset => Finset ℕ
  | .sout => Option (ℕ × Key) × Msg × ℕ × St
  | .rout => Option (ℕ × Key) × ℕ × St
  | .keys => List (ℕ × Key)
  | .msgs => List (Msg × ℕ)

variable (IK St Msg Key Co : Type) in
/-- Values of the SCKA game. -/
abbrev SckaVal := (t : SckaTy) × sckaCar IK St Msg Key Co t

/-- Function symbols of the SCKA game. -/
inductive SckaFn
  /-- The default value of a type. -/
  | dflt (t : SckaTy)
  /-- The Boolean `true`. -/
  | tt
  /-- `CKA-Init-P`. -/
  | init (P : SCKAParty)
  /-- `CKA-Send-P` on a state and coins. -/
  | send (P : SCKAParty)
  /-- `CKA-Rec-P` on a state and a message. -/
  | recv (P : SCKAParty)
  /-- The next state of a send output. -/
  | soSt
  /-- The message of a send output. -/
  | soMsg
  /-- The epoch `t_snd` of a send output. -/
  | soTsnd
  /-- Whether a send output has a key. -/
  | soHas
  /-- The key epoch of a send output, `0` without key. -/
  | soEp
  /-- The key of a send output, the default without key. -/
  | soKey
  /-- The next state of a receive output. -/
  | roSt
  /-- The epoch `t_rcv` of a receive output. -/
  | roTrcv
  /-- Whether a receive output has a key. -/
  | roHas
  /-- The key epoch of a receive output, `0` without key. -/
  | roEp
  /-- The key of a receive output, the default without key. -/
  | roKey
  /-- The vulnerable epoch set of a state. -/
  | vuln
  /-- Union of epoch sets. -/
  | union
  /-- Difference of epoch sets. -/
  | diff
  /-- Whether two epoch sets are disjoint. -/
  | disj
  /-- Membership of an epoch. -/
  | mem
  /-- Insertion of an epoch. -/
  | ins
  /-- `≤` on epochs. -/
  | le
  /-- Equality of epochs. -/
  | eqNat
  /-- Maximum of epochs. -/
  | max
  /-- Negation. -/
  | not
  /-- Disjunction. -/
  | or
  /-- `keysRecordOk`: whether a party may record a key at an epoch, from the epoch, the key,
  its recorded keys and those of its peer. -/
  | kRecOk
  /-- Appending an epoch-key pair to recorded keys. -/
  | kAdd
  /-- `keysPrefix`: whether recorded keys hold a key for every epoch `1, …, n`. -/
  | kPfx
  /-- Whether recorded keys hold a key at an epoch. -/
  | kHas
  /-- The recorded key at an epoch, the default when there is none. -/
  | kGet
  /-- Whether recorded messages hold the `n`-th message. -/
  | mHas
  /-- The `n`-th recorded message, the default when there is none. -/
  | mMsg
  /-- The epoch `t_snd` of the `n`-th recorded message, `0` when there is none. -/
  | mTs
  /-- Appending a message and its epoch to recorded messages. -/
  | mAdd
  deriving DecidableEq

/-- Argument types of the function symbols. -/
def sckaDom : SckaFn → List SckaTy
  | .dflt _ | .tt => []
  | .init _ => [.ikey]
  | .send _ => [.st, .coins]
  | .recv _ => [.st, .msg]
  | .soSt | .soMsg | .soTsnd | .soHas | .soEp | .soKey => [.sout]
  | .roSt | .roTrcv | .roHas | .roEp | .roKey => [.rout]
  | .vuln => [.st]
  | .union | .diff | .disj => [.eset, .eset]
  | .mem | .ins => [.nat, .eset]
  | .le | .eqNat | .max => [.nat, .nat]
  | .not => [.bool]
  | .or => [.bool, .bool]
  | .kRecOk => [.nat, .key, .keys, .keys]
  | .kAdd => [.nat, .key, .keys]
  | .kPfx | .kHas | .kGet => [.nat, .keys]
  | .mHas | .mMsg | .mTs => [.nat, .msgs]
  | .mAdd => [.msg, .nat, .msgs]

/-- Result types of the function symbols. -/
def sckaCod : SckaFn → SckaTy
  | .dflt t => t
  | .tt | .soHas | .roHas | .disj | .mem | .le | .eqNat | .not | .or | .kRecOk | .kPfx | .kHas
  | .mHas => .bool
  | .init _ | .soSt | .roSt => .st
  | .send _ => .sout
  | .recv _ => .rout
  | .soMsg | .mMsg => .msg
  | .soTsnd | .soEp | .roTrcv | .roEp | .max | .mTs => .nat
  | .soKey | .roKey | .kGet => .key
  | .vuln | .union | .diff | .ins => .eset
  | .kAdd => .keys
  | .mAdd => .msgs

/-- Event names of the SCKA game: the violation of an assertion of Figure 1. -/
inductive SckaEv
  /-- An assertion of Figure 1 failed. -/
  | violation
  deriving DecidableEq

/-- Oracles of the SCKA game. -/
inductive SckaOrc
  /-- Initialisation: draws the initial key and initialises both parties. -/
  | init
  /-- `Send-P(rleak)`. -/
  | send (P : SCKAParty)
  /-- `Receive-P(n)`. -/
  | recv (P : SCKAParty)
  /-- `Chall(t)`. -/
  | chall
  /-- `Corr-P()`. -/
  | corr (P : SCKAParty)
  deriving DecidableEq

/-- Instances of the oracles: one initialisation, `q` instances of each other oracle. -/
def sckaIdx (q : ℕ) : SckaOrc → Type
  | .init => Unit
  | _ => Fin q

/-- Arguments of the oracles: the leakage flag of a send, the message number of a receive, the
epoch of a challenge. -/
def sckaArg : SckaOrc → Type
  | .send _ => Bool
  | .recv _ | .chall => ℕ
  | .init | .corr _ => Unit

section Game

variable {IK St Msg Key Co : Type}
  [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]

instance (t : SckaTy) : DecidableEq (sckaCar IK St Msg Key Co t) := by
  cases t <;> unfold sckaCar <;> infer_instance

instance (t : SckaTy) : Inhabited (sckaCar IK St Msg Key Co t) := by
  cases t <;> unfold sckaCar <;> infer_instance

/-- A value read at the type `t`: its element when it has type `t`, the default otherwise. -/
def sckaGet (t : SckaTy) : SckaVal IK St Msg Key Co → sckaCar IK St Msg Key Co t
  | ⟨u, x⟩ => if h : u = t then h ▸ x else default

/-- The `i`-th argument of a list of values, read at the type `t`. -/
def sckaArgAt (args : List (SckaVal IK St Msg Key Co)) (i : ℕ) (t : SckaTy) :
    sckaCar IK St Msg Key Co t :=
  sckaGet t (args.getD i ⟨.bool, (false : Bool)⟩)

/-- The `i`-th argument read as an epoch. -/
def sckaNat (args : List (SckaVal IK St Msg Key Co)) (i : ℕ) : ℕ := sckaArgAt args i .nat

/-- The `i`-th argument read as a set of epochs. -/
def sckaSet (args : List (SckaVal IK St Msg Key Co)) (i : ℕ) : Finset ℕ :=
  sckaArgAt args i .eset

/-- The `i`-th argument read as a Boolean. -/
def sckaBool (args : List (SckaVal IK St Msg Key Co)) (i : ℕ) : Bool := sckaArgAt args i .bool

/-- The `i`-th argument read as a key. -/
def sckaKey (args : List (SckaVal IK St Msg Key Co)) (i : ℕ) : Key := sckaArgAt args i .key

/-- The `i`-th argument read as recorded keys. -/
def sckaKeys (args : List (SckaVal IK St Msg Key Co)) (i : ℕ) : List (ℕ × Key) :=
  sckaArgAt args i .keys

/-- The `i`-th argument read as a message. -/
def sckaMsg (args : List (SckaVal IK St Msg Key Co)) (i : ℕ) : Msg := sckaArgAt args i .msg

/-- The `i`-th argument read as recorded messages. -/
def sckaMsgs (args : List (SckaVal IK St Msg Key Co)) (i : ℕ) : List (Msg × ℕ) :=
  sckaArgAt args i .msgs

/-- Interpretation of the function symbols, with the algorithms of the scheme `C`. -/
def sckaInterp (C : SCKADef IK St Msg Key Co) (f : SckaFn)
    (args : List (SckaVal IK St Msg Key Co)) : SckaVal IK St Msg Key Co :=
  let a := sckaArgAt args
  match f with
  | .dflt t => ⟨t, default⟩
  | .tt => ⟨.bool, (true : Bool)⟩
  | .init P => ⟨.st, C.init P (a 0 .ikey)⟩
  | .send P => ⟨.sout, C.send P (a 0 .st) (a 1 .coins)⟩
  | .recv P => ⟨.rout, C.recv P (a 0 .st) (a 1 .msg)⟩
  | .soSt => ⟨.st, (a 0 .sout).2.2.2⟩
  | .soMsg => ⟨.msg, (a 0 .sout).2.1⟩
  | .soTsnd => ⟨.nat, (a 0 .sout).2.2.1⟩
  | .soHas => ⟨.bool, (a 0 .sout).1.isSome⟩
  | .soEp => ⟨.nat, ((a 0 .sout).1.map Prod.fst).getD 0⟩
  | .soKey => ⟨.key, ((a 0 .sout).1.map Prod.snd).getD default⟩
  | .roSt => ⟨.st, (a 0 .rout).2.2⟩
  | .roTrcv => ⟨.nat, (a 0 .rout).2.1⟩
  | .roHas => ⟨.bool, (a 0 .rout).1.isSome⟩
  | .roEp => ⟨.nat, ((a 0 .rout).1.map Prod.fst).getD 0⟩
  | .roKey => ⟨.key, ((a 0 .rout).1.map Prod.snd).getD default⟩
  | .vuln => ⟨.eset, C.vuln (a 0 .st)⟩
  | .union => ⟨.eset, (sckaSet args 0 ∪ sckaSet args 1 : Finset ℕ)⟩
  | .diff => ⟨.eset, (sckaSet args 0 \ sckaSet args 1 : Finset ℕ)⟩
  | .disj => ⟨.bool, decide (sckaSet args 0 ∩ sckaSet args 1 = ∅)⟩
  | .mem => ⟨.bool, decide (sckaNat args 0 ∈ sckaSet args 1)⟩
  | .ins => ⟨.eset, (insert (sckaNat args 0) (sckaSet args 1) : Finset ℕ)⟩
  | .le => ⟨.bool, decide (sckaNat args 0 ≤ sckaNat args 1)⟩
  | .eqNat => ⟨.bool, decide (sckaNat args 0 = sckaNat args 1)⟩
  | .max => ⟨.nat, (max (sckaNat args 0) (sckaNat args 1) : ℕ)⟩
  | .not => ⟨.bool, !sckaBool args 0⟩
  | .or => ⟨.bool, sckaBool args 0 || sckaBool args 1⟩
  | .kRecOk => ⟨.bool, keysRecordOk (a 2 .keys) (a 3 .keys) (sckaNat args 0) (a 1 .key)⟩
  | .kAdd => ⟨.keys, (sckaKeys args 2 ++ [(sckaNat args 0, sckaKey args 1)] : List (ℕ × Key))⟩
  | .kPfx => ⟨.bool, keysPrefix (a 1 .keys) (sckaNat args 0)⟩
  | .kHas => ⟨.bool, ((a 1 .keys : List (ℕ × Key)).lookup (sckaNat args 0)).isSome⟩
  | .kGet => ⟨.key, ((a 1 .keys : List (ℕ × Key)).lookup (sckaNat args 0)).getD default⟩
  | .mHas => ⟨.bool, (msgAt (a 1 .msgs : List (Msg × ℕ)) (sckaNat args 0)).isSome⟩
  | .mMsg =>
    ⟨.msg, ((msgAt (a 1 .msgs : List (Msg × ℕ)) (sckaNat args 0)).map Prod.fst).getD default⟩
  | .mTs => ⟨.nat, ((msgAt (a 1 .msgs : List (Msg × ℕ)) (sckaNat args 0)).map Prod.snd).getD 0⟩
  | .mAdd =>
    ⟨.msgs, (sckaMsgs args 2 ++ [(sckaMsg args 0, sckaNat args 1)] : List (Msg × ℕ))⟩

/-- The default distributions: the initial key from `CKA-Init-KeyGen`, the coins of a send, and
uniform keys, the keys of the ideal challenge. -/
noncomputable def sckaDist [Fintype Key] [Nonempty Key] (C : SCKADef IK St Msg Key Co) :
    (t : SckaTy) → PMF (sckaCar IK St Msg Key Co t)
  | .ikey => C.keyGen
  | .coins => C.coins
  | .key => PMF.uniformFintype Key
  | t => PMF.pure (default : sckaCar IK St Msg Key Co t)

variable [Fintype Key] [Nonempty Key]

/-- The signature of the SCKA game of the scheme `C`. -/
noncomputable def sckaSig (C : SCKADef IK St Msg Key Co) : CvSig where
  Ty := SckaTy
  Car := sckaCar IK St Msg Key Co
  dist := sckaDist C
  Fn := SckaFn
  dom := sckaDom
  cod := sckaCod
  interp := sckaInterp C
  boolTy := .bool
  ofBool := fun b => (b : Bool)
  idxTy := .idx
  ofIdx := fun n => (n : ℕ)
  toIdx := fun n => (n : ℕ)
  toIdx_ofIdx := fun _ => rfl
  EvName := SckaEv
  TblName := Empty
  tblTy := Empty.elim

variable (IK St Msg Key Co) in
/-- The interface of the SCKA game with `q` instances of each oracle; results are lists of
values. -/
def sckaIface (q : ℕ) : CvIface where
  Orc := SckaOrc
  Idx := sckaIdx q
  fin o := by cases o <;> unfold sckaIdx <;> infer_instance
  decOrc := inferInstance
  decIdx o := by cases o <;> unfold sckaIdx <;> infer_instance
  Arg := sckaArg
  Res := fun _ => List (SckaVal IK St Msg Key Co)
  Ev := Unit
  decEv := inferInstance

/-- The encodings of the SCKA game: an instance is its number, the arguments are a Boolean or
an epoch, the results are the returned values. -/
def sckaEnc (C : SCKADef IK St Msg Key Co) (q : ℕ) :
    ExportEnc (sckaSig C) (sckaIface IK St Msg Key Co q) where
  idx
    | .init, _ => []
    | .send _, i | .recv _, i | .chall, i | .corr _, i => [Fin.val (n := q) i]
  arg
    | .send _, b => [⟨SckaTy.bool, (b : Bool)⟩]
    | .recv _, n | .chall, n => [⟨SckaTy.nat, (n : ℕ)⟩]
    | .init, _ | .corr _, _ => []
  res _ vs := vs
  ev _ _ := ()

variable (C : SCKADef IK St Msg Key Co)

/-- Bodies of the SCKA game. -/
abbrev SckaBody := Body (sckaSig C) (ImpSig.empty (sckaSig C))

/-- A function symbol applied to terms. -/
def sckaAp (f : SckaFn) (ms : List (Exp (sckaSig C))) : Exp (sckaSig C) := .app f ms

/-- The read `x[i]` of a variable defined under the replication index `i`. -/
def sckaLv (x : Var) (i : RepIdx) : Exp (sckaSig C) := .var x [.idx i]

/-- The abort on a failed assertion. -/
def sckaViol : SckaBody C := .abort SckaEv.violation

/-- The cell of the state of a party. -/
def cSt : SCKAParty → CellId
  | .A => 0
  | .B => 1

/-- The cell of the current epoch `t_cur` of a party. -/
def cTcur : SCKAParty → CellId
  | .A => 2
  | .B => 3

/-- The cell of the recorded keys `Key[P, ·]` of a party. -/
def cKeys : SCKAParty → CellId
  | .A => 4
  | .B => 5

/-- The cell of the recorded messages `Msg[P, ·]` of a party; the counter `n_P` is its
length. -/
def cMsgs : SCKAParty → CellId
  | .A => 6
  | .B => 7

/-- The cell of the set `Exposed`. -/
def cExposed : CellId := 8

/-- The cell of the set `Challenged`. -/
def cChal : CellId := 9

/-- Recording the key `key` at the epoch `ep` by party `P`, then `rest`: the assertions
`Key[P, ep] = ⊥` and `Key[P̄, ep] ∈ {key, ⊥}`, then `Key[P, ep] ← key`. -/
def sckaRecord (P : SCKAParty) (ep key : Exp (sckaSig C)) (rest : SckaBody C) : SckaBody C :=
  .ite (sckaAp C .kRecOk [ep, key, .cell (cKeys P), .cell (cKeys P.other)])
    (.setCell (cKeys P) (sckaAp C .kAdd [ep, key, .cell (cKeys P)]) rest)
    (sckaViol C)

/-- `Send-P` after the send output is the variable `b + 3`, from line 11 of Figure 1: monotone
`t_snd`, the new `t_cur` and state, the recorded key, known prefix up to `t_snd`, the recorded
message; it returns `t_snd`, whether a key was output, its epoch and the message, and with
`leak` the coins `b + 1`. -/
def sckaSendTail (P : SCKAParty) (i : RepIdx) (b : Var) (s : Site) (leak : Bool) :
    SckaBody C :=
  let so := sckaLv C (b + 3) i
  let rest : SckaBody C :=
    .ite (sckaAp C .kPfx [sckaAp C .soTsnd [so], .cell (cKeys P)])
      (.setCell (cMsgs P)
        (sckaAp C .mAdd [sckaAp C .soMsg [so], sckaAp C .soTsnd [so], .cell (cMsgs P)]) <|
       .ret ([sckaAp C .soTsnd [so], sckaAp C .soHas [so], sckaAp C .soEp [so],
          sckaAp C .soMsg [so]] ++ if leak then [sckaLv C (b + 1) i] else []) s)
      (sckaViol C)
  .ite (sckaAp C .le [.cell (cTcur P), sckaAp C .soTsnd [so]])
    (.setCell (cTcur P) (sckaAp C .soTsnd [so]) <|
     .setCell (cSt P) (sckaAp C .soSt [so]) <|
     .ite (sckaAp C .soHas [so])
       (sckaRecord C P (sckaAp C .soEp [so]) (sckaAp C .soKey [so]) rest)
       rest)
    (sckaViol C)

/-- `Send-P(rleak)` (Figure 1) under the replication index `i`, with the variables from `b`
and the return site `s`. With leakage, the newly vulnerable epochs must avoid `Challenged`
and join `Exposed`, and the coins are returned. -/
def sckaSendBody (P : SCKAParty) (i : RepIdx) (b : Var) (s : Site) : SckaBody C :=
  .ite (sckaLv C b i)
    (.sample (b + 1) SckaTy.coins <|
     .assign (b + 2) (sckaAp C .vuln [.cell (cSt P)]) <|
     .assign (b + 3) (sckaAp C (.send P) [.cell (cSt P), sckaLv C (b + 1) i]) <|
     .assign (b + 4)
       (sckaAp C .diff [sckaAp C .vuln [sckaAp C .soSt [sckaLv C (b + 3) i]], sckaLv C (b + 2) i])
       <|
     .ite (sckaAp C .disj [sckaLv C (b + 4) i, .cell cChal])
       (.setCell cExposed (sckaAp C .union [.cell cExposed, sckaLv C (b + 4) i])
         (sckaSendTail C P i b s true))
       .yield)
    (.sample (b + 1) SckaTy.coins <|
     .assign (b + 3) (sckaAp C (.send P) [.cell (cSt P), sckaLv C (b + 1) i])
       (sckaSendTail C P i b s false))

/-- `Receive-P(n)` (Figure 1) under the replication index `i`, with the variables from `b`
(the argument `n` is `b`) and the return site `s`: the message `Msg[P̄, n]` must be recorded;
then the receive, matching epoch, `t_cur ← max(t_cur, t_rcv)`, the recorded key and known
prefix up to `t_cur`; it returns `t_rcv`, whether a key was output, and its epoch. -/
def sckaRecvBody (P : SCKAParty) (i : RepIdx) (b : Var) (s : Site) : SckaBody C :=
  let ro := sckaLv C (b + 3) i
  let n := sckaLv C b i
  let peer : Exp (sckaSig C) := .cell (cMsgs P.other)
  let rest : SckaBody C :=
    .ite (sckaAp C .kPfx [.cell (cTcur P), .cell (cKeys P)])
      (.ret [sckaAp C .roTrcv [ro], sckaAp C .roHas [ro], sckaAp C .roEp [ro]] s)
      (sckaViol C)
  .ite (sckaAp C .mHas [n, peer])
    (.assign (b + 3) (sckaAp C (.recv P) [.cell (cSt P), sckaAp C .mMsg [n, peer]]) <|
     .setCell (cSt P) (sckaAp C .roSt [ro]) <|
     .ite (sckaAp C .eqNat [sckaAp C .roTrcv [ro], sckaAp C .mTs [n, peer]])
       (.setCell (cTcur P) (sckaAp C .max [.cell (cTcur P), sckaAp C .roTrcv [ro]]) <|
        .ite (sckaAp C .roHas [ro])
          (sckaRecord C P (sckaAp C .roEp [ro]) (sckaAp C .roKey [ro]) rest)
          rest)
       (sckaViol C))
    .yield

/-- The answer of a challenge with the recorded key `K`, under the replication index `i` with the
epoch in the variable `t`: the real game returns `K`, the ideal one a uniform key (the variable
`u`); the epoch joins `Challenged`. -/
def sckaChallOut (ideal : Bool) (i : RepIdx) (t u : Var) (K : Exp (sckaSig C)) (s : Site) :
    SckaBody C :=
  let mark : SckaBody C → SckaBody C :=
    .setCell cChal (sckaAp C .ins [sckaLv C t i, .cell cChal])
  if ideal then .sample u SckaTy.key (mark (.ret [sckaLv C u i] s))
  else mark (.ret [K] s)

/-- `Chall(t)` (Figure 1) under the replication index `i`, with the argument `t` the variable
`b` and the return site `s`: the epoch must be neither exposed nor challenged and must have a
recorded key, `Key[A, t]` first. -/
def sckaChallBody (ideal : Bool) (i : RepIdx) (b : Var) (s : Site) : SckaBody C :=
  let t := sckaLv C b i
  .ite (sckaAp C .or [sckaAp C .mem [t, .cell cExposed], sckaAp C .mem [t, .cell cChal]])
    .yield <|
  .ite (sckaAp C .kHas [t, .cell (cKeys .A)])
    (sckaChallOut C ideal i b (b + 3) (sckaAp C .kGet [t, .cell (cKeys .A)]) s) <|
  .ite (sckaAp C .kHas [t, .cell (cKeys .B)])
    (sckaChallOut C ideal i b (b + 3) (sckaAp C .kGet [t, .cell (cKeys .B)]) s) .yield

/-- `Corr-P()` (Figure 1) with the return site `s`: the vulnerable set of the state must avoid
`Challenged`; it joins `Exposed` and the state is returned. -/
def sckaCorrBody (P : SCKAParty) (s : Site) : SckaBody C :=
  .ite (sckaAp C .disj [sckaAp C .vuln [.cell (cSt P)], .cell cChal])
    (.setCell cExposed (sckaAp C .union [.cell cExposed, sckaAp C .vuln [.cell (cSt P)]]) <|
     .ret [.cell (cSt P)] s)
    .yield

/-- The initialisation: draw the initial key (variable `0`) and initialise both parties; the
return makes the oracles of site `1` available. -/
def sckaInitBody : SckaBody C :=
  .sample 0 SckaTy.ikey <|
  .setCell (cSt .A) (sckaAp C (.init .A) [.var 0 []]) <|
  .setCell (cSt .B) (sckaAp C (.init .B) [.var 0 []]) <|
  .ret [] 1

/-- A cell of type `t` with the default value. -/
def sckaCell (c : CellId) (t : SckaTy) : CellId × (sckaSig C).Ty × Exp (sckaSig C) :=
  (c, t, sckaAp C (.dflt t) [])

/-- **The SCKA game** of ADJKS Figure 1, real (`ideal = false`) or ideal (`ideal = true`).
Replication indices `0, …, 6` and variables from `10, 30, 50, 70, 90` belong to `send A`,
`send B`, `recv A`, `recv B`, `chall`, `corr A`, `corr B`; every oracle has the bound of
parameter `0`. -/
def sckaPkg (q : ℕ) (ideal : Bool) : Game (sckaSig C) (sckaIface IK St Msg Key Co q) where
  init := []
  cells := [sckaCell C (cSt .A) .st, sckaCell C (cSt .B) .st, sckaCell C (cTcur .A) .nat,
    sckaCell C (cTcur .B) .nat, sckaCell C (cKeys .A) .keys, sckaCell C (cKeys .B) .keys,
    sckaCell C (cMsgs .A) .msgs, sckaCell C (cMsgs .B) .msgs, sckaCell C cExposed .eset,
    sckaCell C cChal .eset]
  oracles := .decl SckaOrc.init [] (sckaInitBody C)
  sites := [(1,
    .par (.repl 0 0 (.decl (SckaOrc.send .A) [(10, SckaTy.bool)] (sckaSendBody C .A 0 10 11))) <|
    .par (.repl 1 0 (.decl (SckaOrc.send .B) [(30, SckaTy.bool)] (sckaSendBody C .B 1 30 12))) <|
    .par (.repl 2 0 (.decl (SckaOrc.recv .A) [(50, SckaTy.nat)] (sckaRecvBody C .A 2 50 13))) <|
    .par (.repl 3 0 (.decl (SckaOrc.recv .B) [(70, SckaTy.nat)] (sckaRecvBody C .B 3 70 14))) <|
    .par (.repl 4 0 (.decl SckaOrc.chall [(90, SckaTy.nat)] (sckaChallBody C ideal 4 90 15))) <|
    .par (.repl 5 0 (.decl (SckaOrc.corr .A) [] (sckaCorrBody C .A 16)))
      (.repl 6 0 (.decl (SckaOrc.corr .B) [] (sckaCorrBody C .B 17))))]

/-- **SCKA advantage**: the distinguishing advantage of the environment `Z` between the real and
the ideal SCKA game of `C` with `q` instances of each oracle. -/
noncomputable def SCKA_Advantage (q : ℕ) {ζ : Type}
    (Z : Env (Strat ζ (CvCall (sckaIface IK St Msg Key Co q))
      (CvOut (sckaIface IK St Msg Key Co q))) ζ) : ℝ≥0∞ :=
  adv ((sckaPkg C q false).game (fun _ => q) (sckaEnc C q)).sys
    ((sckaPkg C q true).game (fun _ => q) (sckaEnc C q)).sys Z

end Game

/-- The SCKA whose states, messages, initial keys and coins are trivial and whose keys are
Booleans: no send or receive outputs a key. -/
noncomputable def sckaTrivial : SCKADef Unit Unit Unit Bool Unit where
  keyGen := PMF.pure ()
  init _ _ := ()
  coins := PMF.pure ()
  send _ _ _ := (none, (), 0, ())
  recv _ _ _ := (none, 0, ())
  vuln _ := ∅

/-- The real and the ideal SCKA games of `sckaTrivial` pass the well-formedness check of the
game language. -/
theorem sckaPkg_trivial_wfB (ideal : Bool) :
    (sckaPkg sckaTrivial 2 ideal).wfB = true := by
  cases ideal <;> decide +kernel


end CatCrypt.Crypto.Messaging

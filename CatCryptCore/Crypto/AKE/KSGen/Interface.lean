/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.Early
public import CatCryptCore.Crypto.AKE.FAKESys
public import CatCryptCore.Crypto.Signatures.EUFCMAPMF

/-!
# Generic key-schedule square: the interface of a chained-HKDF key schedule

An authenticated key exchange whose keys come from a chain of HKDF-Extract and HKDF-Expand steps
(TLS 1.3, Noise, WireGuard, EDHOC) is described by a **stage list**: each stage extracts a
pseudorandom key `prk` from a salt (the chaining key of the previous stage, or a constant) and one
input (a value of a Diffie–Hellman source, a pre-shared key, or a constant), and expands it at a
list of names with their labels. Each name has a use: a session key, a MAC key, a chaining key, a
published value, or internal.

* `StageIn`, `Stage`, `Use`, `KSSpec`: the stage list and the use of each name.
* `KSSpec.kind`, `KSSpec.lab`, `KSSpec.graph`: the key-derivation graph of the stage list
  (`KDGraph` of BDEFKK Def. 4.1), with the session-key names as output names.
* `KSSpec.keyNames`: the session-key names, the names of the split copy of the simulator.
* `KSSpec.WF`: the well-formedness of a stage list: distinct extracted names, distinct expanded
  names, every expanded name in one stage only, distinct sibling labels, and the session-key names
  derived leaves. `KSSpec.WF` is decidable at a finite type of names.
* `KSSpec.toInst`: a key-schedule instance with the graph of the stage list.
* `KSSpec.derived_of_key`, `KSSpec.out_of_key`, `KSSpec.leaf_of_key`: at a well-formed list, the
  premises of the generic early sampling (`ovTop_on`) hold at every session-key name;
  `ovTop_on_spec` is `ovTop_on` with them discharged.
* `GProg`, `GProg.bind`, `GAlg`, `GProg.toAdv`: activation programs over an arbitrary oracle with
  nodes for key generation, signing and a MAC under a key read at a handle, the generic form of
  `TLSSquareKS.HProg`.
* `askHdlG`, `askKeyG`, `xpdAll`, `getAll`, `stageProg`: the queries of one stage generated from the
  stage: the extract, one expand per output name at its argument, and the reads of the outputs.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCTransparent.FAKE (PartyId)
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (HsSource)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.GameLang

/-! ## Stages -/

/-- **The input key material of a stage**: a value of the source `src` (the source evaluates the
extract at the salt), a key registered at the base name `base` (a pre-shared key; the extract is
keyed by it), or the constant `c` (the extract is keyed by the salt). -/
inductive StageIn (N : Type) where
  /-- A value of the Diffie–Hellman source `src`. -/
  | dh (src : N)
  /-- A pre-shared key registered at the base name `base`. -/
  | psk (base : N)
  /-- The constant `c`. -/
  | cnst (c : N)
  deriving DecidableEq

namespace StageIn

variable {N : Type}

/-- The name of the input. -/
def name : StageIn N → N
  | .dh n | .psk n | .cnst n => n

/-- The parent that keys the extract of a stage with this input. -/
def xkey : StageIn N → XKey
  | .dh _ => .src
  | .psk _ => .ikm
  | .cnst _ => .salt

end StageIn

/-- **A stage of a key schedule**: `prk = Extract(salt, inp)`, and `n = Expand(prk, l, arg)` for
every `(n, l)` of `outs`. -/
structure Stage (N L : Type) where
  /-- The extracted name. -/
  prk : N
  /-- The salt: the chaining key of the previous stage, or a constant or base name. -/
  salt : N
  /-- The input key material. -/
  inp : StageIn N
  /-- The expanded names with their labels. -/
  outs : List (N × L)

/-- **The use of a name** in the protocol. -/
inductive Use where
  /-- A part of the session key. -/
  | key
  /-- A key of a message authentication code or of an authenticated encryption over a transcript. -/
  | mac
  /-- A salt of a later stage. -/
  | chain
  /-- A value that the protocol publishes. -/
  | pub
  /-- Any other name (extracted names, sources, constants). -/
  | internal
  deriving DecidableEq

/-- **A chained-HKDF key schedule**: the stages, the source names, the base names, the names with
the zero key, and the use of each name. -/
structure KSSpec (N L : Type) where
  /-- The stages, in the order of the protocol. -/
  stages : List (Stage N L)
  /-- The source names. -/
  srcs : List N
  /-- The base names (pre-shared keys; public salts registered as dishonest keys). -/
  bases : List N
  /-- The names with the zero key at their constant handle. -/
  consts : List N
  /-- The names computed as a code under a parent (the binder of TLS), with the parent. -/
  macs : List (N × N)
  /-- The use of a name. -/
  use : N → Use

namespace KSSpec

variable {N L : Type} [DecidableEq N] (S : KSSpec N L)

/-- The expanded names of all stages with their labels. -/
def outs : List (N × L) := S.stages.flatMap Stage.outs

/-- The extracted names. -/
def prks : List N := S.stages.map Stage.prk

/-- **The kind of a name**: the extract of its stage, the expand under the `prk` of the stage that
lists it, a source, a base name, or a constant. -/
def kind (n : N) : NodeKind N :=
  match S.stages.find? (fun s => decide (s.prk = n)) with
  | some s => .xtr s.salt s.inp.name s.inp.xkey
  | none =>
    match S.stages.find? (fun s => s.outs.any fun o => decide (o.1 = n)) with
    | some s => .xpd s.prk
    | none =>
      match S.macs.lookup n with
      | some p => .mac p
      | none => if n ∈ S.srcs then .source else if n ∈ S.bases then .base else .const

/-- The label of an expanded name. -/
def lab (n : N) : Option L := S.outs.lookup n

/-- **The key-derivation graph of the stage list**: the output names (the names whose keys the
protocol reads) are the session-key names and the MAC-key names. -/
def graph : KDGraph N L where
  kind := S.kind
  lab := S.lab
  out n := decide (S.use n = .key) || decide (S.use n = .mac)
  zeroH n := decide (n ∈ S.consts)

/-- **The session-key names**, in the order of the stages. -/
def keyNames : List N := (S.outs.map Prod.fst).filter fun n => decide (S.use n = .key)

/-- **Well-formedness of a stage list.** -/
structure WF : Prop where
  /-- The extracted names are distinct. -/
  prks_nodup : S.prks.Nodup
  /-- The expanded names are distinct. -/
  outs_nodup : (S.outs.map Prod.fst).Nodup
  /-- No name is both extracted and expanded. -/
  disj : ∀ n ∈ S.prks, n ∉ S.outs.map Prod.fst
  /-- Sibling labels are distinct. -/
  lab_nodup : ∀ s ∈ S.stages, (s.outs.map Prod.snd).Nodup
  /-- Every session-key name is an expanded name whose stage is found for it. -/
  key_xpd : ∀ n ∈ S.keyNames, ∃ p, S.kind n = .xpd p
  /-- No session-key name keys a derivation (session keys are leaves). -/
  key_leaf : ∀ n p, S.graph.keyName n = some p → p ∉ S.keyNames

/-- At a well-formed stage list a session-key name is derived. -/
theorem derived_of_key {S : KSSpec N L} (hS : S.WF) {m : N} (hm : m ∈ S.keyNames) :
    S.graph.derived m = true := by
  obtain ⟨p, hp⟩ := hS.key_xpd m hm
  simp [KDGraph.derived, graph, hp]

/-- A session-key name is an output name. -/
theorem out_of_key {S : KSSpec N L} {m : N} (hm : m ∈ S.keyNames) : S.graph.out m = true := by
  simp only [keyNames, List.mem_filter, decide_eq_true_eq] at hm
  simp [graph, hm.2]

/-- At a well-formed stage list no session-key name keys a derivation. -/
theorem leaf_of_key {S : KSSpec N L} (hS : S.WF) {m n : N} (hm : m ∈ S.keyNames) :
    S.graph.keyName n ≠ some m := fun h => hS.key_leaf n m h hm

/-- **A key-schedule instance with the graph of the stage list.** -/
def toInst {SH SQ SA W A Hs Sec : Type} (u : PMF Sec) (f : N → Sec → DIn L W Hs → Sec)
    (th : A → Hs) (zero : Sec) (a0 : A) (chk : N → GH N SH A → A → Bool)
    (src : N → HsSource SH SQ SA W Sec) (order : List N) : KDInst N L SH SQ SA W A Hs Sec where
  G := S.graph
  u := u
  f := f
  th := th
  zero := zero
  a0 := a0
  chk := chk
  src := src
  srcs := S.srcs
  order := order

end KSSpec

section SpecEarly

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]

/-- **Early sampling at a stage list**: for an instance with the graph of a well-formed stage list
and its session-key names split, the table value of every session-key name may be drawn first at
its extract and expand steps (`ovTop_on` with the side condition discharged by `KSSpec.WF`). -/
theorem ovTop_on_spec (S : KSSpec N L) (hS : S.WF) (I : KDInst N L SH SQ SA W A Hs Sec)
    (hG : I.G = S.graph) (p : N → Option Sec) (m : N) (hp : p m = none) (hm : m ∈ S.keyNames)
    (s : (gksSplit I S.keyNames).State) (q : HQ N L SH SQ W A Hs Sec) (hq : nuL m q = true) :
    I.u.bind (fun v => ovTop I S.keyNames (Function.update p m (some v)) s q) =
      ovTop I S.keyNames p s q :=
  ovTop_on I S.keyNames p m hp hm (hG ▸ KSSpec.derived_of_key hS hm) s q hq

omit [Fintype N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] in
/-- The session-key names of a well-formed stage list are distinct. -/
theorem KSSpec.keyNames_nodup {S : KSSpec N L} (hS : S.WF) : S.keyNames.Nodup :=
  hS.outs_nodup.filter _

/-- **Every session-key name drawn first, at a stage list**: `run_split_early` at the session-key
names of a well-formed stage list, with distinctness and derivedness discharged by `KSSpec.WF`.
The remaining premise is the use-once property of the program, an obligation of the protocol. -/
theorem run_split_early_spec {β : Type} (S : KSSpec N L) (hS : S.WF)
    (I : KDInst N L SH SQ SA W A Hs Sec) (hG : I.G = S.graph)
    (P : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) β)
    (hP : ∀ m ∈ S.keyNames, UsesOnce (nuL m) false P) (s : (gksSplit I S.keyNames).State) :
    OracleAdv.run ((gksSplit I S.keyNames).oracle ()) P s =
      (patchDist I.u (fun _ => none) S.keyNames).bind fun p' =>
        OracleAdv.run (ovTop I S.keyNames p') P s :=
  run_split_early I S.keyNames (KSSpec.keyNames_nodup hS)
    (fun _ hm => hG ▸ KSSpec.derived_of_key hS hm) P hP s

end SpecEarly

/-! ## Activation programs -/

/-- **A program of one activation** over an oracle with queries `Q` and answers `R`: return a
value, ask a query, generate the signing key pair of a party, sign a transcript, or compute a
code at the transcript `t` under the key `key` read at the handle `h` with honesty `hon` (a
Finished value of TLS, a tag of the authenticated encryption of Noise, `MAC_2` and `MAC_3` of
EDHOC). -/
inductive GProg (Q R H T VK SK Sig Sec : Type) (α : Type) : Type where
  /-- Return the value. -/
  | ret (a : α)
  /-- Ask the query `q`. -/
  | ask (q : Q) (k : R → GProg Q R H T VK SK Sig Sec α)
  /-- Generate the signing key pair of the party `pid`. -/
  | keygen (pid : PartyId) (k : VK × SK → GProg Q R H T VK SK Sig Sec α)
  /-- Sign the transcript `t` under `sk` for the party `pid`. -/
  | sign (pid : PartyId) (sk : SK) (t : T) (k : Sig → GProg Q R H T VK SK Sig Sec α)
  /-- The code at `t` under the key `key`, read at `h` with honesty `hon`. -/
  | mac (h : H) (key : Sec) (hon : Bool) (t : T) (k : Sec → GProg Q R H T VK SK Sig Sec α)

namespace GProg

variable {Q R H T VK SK Sig Sec α β : Type}

/-- Sequencing of activation programs. -/
def bind : GProg Q R H T VK SK Sig Sec α → (α → GProg Q R H T VK SK Sig Sec β) →
    GProg Q R H T VK SK Sig Sec β
  | .ret a, f => f a
  | .ask q k, f => .ask q fun a => (k a).bind f
  | .keygen pid k, f => .keygen pid fun l => (k l).bind f
  | .sign pid sk t k, f => .sign pid sk t fun s => (k s).bind f
  | .mac h key hon t k, f => .mac h key hon t fun v => (k v).bind f

end GProg

/-- **The algorithms of an activation program**: a signature scheme and the code function. -/
structure GAlg (T VK SK Sig Sec : Type) where
  /-- The signature scheme. -/
  sig : PSigScheme T VK SK Sig
  /-- The code at a transcript under a key. -/
  mac : Sec → T → Sec

namespace GProg

variable {Q R H T VK SK Sig Sec α : Type}

/-- **An activation program as an oracle program**: key generation and signing sample from the
scheme, a code is the code function of the key. -/
noncomputable def toAdv (A : GAlg T VK SK Sig Sec) :
    GProg Q R H T VK SK Sig Sec α → OracleAdv Q R α
  | .ret a => .ret a
  | .ask q k => .query q fun a => (k a).toAdv A
  | .keygen _ k => .rand A.sig.keyDist fun l => (k l).toAdv A
  | .sign _ sk t k => .rand (A.sig.sign sk t) fun s => (k s).toAdv A
  | .mac _ key _ t k => (k (A.mac key t)).toAdv A

/-- The oracle program of a bind is the bind of the oracle programs. -/
theorem toAdv_bind {β : Type} (A : GAlg T VK SK Sig Sec) (p : GProg Q R H T VK SK Sig Sec α)
    (f : α → GProg Q R H T VK SK Sig Sec β) :
    (p.bind f).toAdv A = (p.toAdv A).bind fun a => (f a).toAdv A := by
  induction p with
  | ret a => rfl
  | ask q k ih => exact congrArg _ (funext ih)
  | keygen pid k ih => exact congrArg _ (funext ih)
  | sign pid sk t k ih => exact congrArg _ (funext ih)
  | mac h key hon t k ih => exact ih _

end GProg

/-! ## The queries of one stage -/

section StageProg

variable {N L SH SQ SA W A Hs Sec T VK SK Sig α : Type}

/-- Programs over the key-schedule game of an instance. -/
abbrev KProg (N L SH SQ SA W A Hs Sec T VK SK Sig α : Type) : Type :=
  GProg (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (GH N SH A) T VK SK Sig Sec α

/-- Continue with the handle that the key schedule answers to `q`; any other answer ends with
`fail`. -/
def askHdlG (q : HQ N L SH SQ W A Hs Sec) (fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α)
    (k : GH N SH A → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α) :
    KProg N L SH SQ SA W A Hs Sec T VK SK Sig α :=
  .ask q fun a =>
    match a.2 with
    | .hdl h => k h
    | _ => fail

/-- Continue with the key and its honesty that the key schedule answers to `q`; any other answer
ends with `fail`. -/
def askKeyG (q : HQ N L SH SQ W A Hs Sec) (fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α)
    (k : Sec → Bool → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α) :
    KProg N L SH SQ SA W A Hs Sec T VK SK Sig α :=
  .ask q fun a =>
    match a.2 with
    | .key v hon => k v hon
    | _ => fail

/-- **The expand steps of the names `ns`** under the handle `hp`, the name `n` at the argument
`arg n`, in order; the continuation receives the handles. -/
def xpdAll (hp : GH N SH A) (arg : N → A) (fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α) :
    List N → (List (GH N SH A) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α) →
      KProg N L SH SQ SA W A Hs Sec T VK SK Sig α
  | [], k => k []
  | n :: ns, k => askHdlG ⟨.key n, .xpd hp (arg n)⟩ fail fun h =>
      xpdAll hp arg fail ns fun hs => k (h :: hs)

/-- **The reads of the keys at the handles `hs`**, in order. -/
def getAll (fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α) :
    List (GH N SH A) → (List (Sec × Bool) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α) →
      KProg N L SH SQ SA W A Hs Sec T VK SK Sig α
  | [], k => k []
  | h :: hs, k => askKeyG ⟨.key h.name, .get h⟩ fail fun v hon =>
      getAll fail hs fun vs => k ((v, hon) :: vs)

/-- **The queries of one stage**: the extract of `prk` from the salt at `hs` and the input at
`hi`, then the expand steps of its output names at their arguments. The continuation receives the
handle of `prk` and the handles of the outputs. -/
def stageProg (st : Stage N L) (hs hi : GH N SH A) (arg : N → A)
    (fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α)
    (k : GH N SH A → List (GH N SH A) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α) :
    KProg N L SH SQ SA W A Hs Sec T VK SK Sig α :=
  askHdlG ⟨.key st.prk, .xtr hs hi⟩ fail fun hp =>
    xpdAll hp arg fail (st.outs.map Prod.fst) fun hs' => k hp hs'

end StageProg

end CatCrypt.Crypto.AKE.KSGen

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.LinkLatch
public import CatCryptCore.Crypto.KeySchedule.Source
public import CatCryptCore.Crypto.KeySchedule.Stop
public import CatCryptCore.GameLang.Pass.LinkOver
public import CatCryptCore.GameLang.Pass.CollOverTimed

/-!
# Key-derivation graphs and the hub of their key-schedule game

A key schedule in the sense of Brzuska, Delignat-Lavaud, Egger, Fournet, Kohbrok, Kohlweiss,
"Key-schedule Security for the TLS 1.3 Standard", IACR ePrint 2021/467 ("BDEFKK"), Def. 4.1: a
type of names, each derived from parent names by an extract or an expand step at a label. The
hub of the game of a schedule is generated from its graph: the hash package, one key package per
name and one package per source of fresh secrets form an indexed sum (`KeyedGame.isum`) over the
index type `Ix`, and the end of the game (an abort or a win) is a latch over that sum,
`hub = latch (isum comp)`.

A key package evaluates the derivation function of its name under its keys, at the inputs that
the graph uses under that name (`KDGraph.dom`); an evaluation at any other input is refused. The
pseudorandomness and collision terms of the schedule are therefore stated over the used inputs.

## Main definitions

* `NodeKind`, `KDGraph`, `GH`, `DIn`, `Ix` — the graph (BDEFKK Def. 4.1, `(N, Label, PrntN)`),
  the handles it generates, the inputs of a derivation and the index of a component.
* `KDGraph.inK`, `KDGraph.dom` — the inputs of the derivation of a name, and the inputs used
  under a key of a name.
* `keyPkg`, `hashPkg`, `srcComp`, `comp`, `hub` — the components and the hub.
* `Cfg`, `KDInst` — a configuration of the game and an instance.

## Main results

* `comp_evl`, `comp_srcI` — idealising the evaluations of a name, or a source, replaces one
  component.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.TLS.KeySchedule (Pat patAct HsSource)
open scoped ENNReal

/-! ## The graph, handles and derivation inputs -/

/-- The parent that keys an extract step: the salt, the input key material, or a source that
evaluates the step itself. -/
inductive XKey where
  /-- Keyed by the salt. -/
  | salt
  /-- Keyed by the input key material. -/
  | ikm
  /-- Evaluated by the source of the input key material, at the value of the salt. -/
  | src
  deriving DecidableEq

/-- **The kind of a name** (BDEFKK Def. 4.1, `PrntN`): how its keys arise. -/
inductive NodeKind (N : Type) where
  /-- Registered by the adversary. -/
  | base
  /-- A constant. -/
  | const
  /-- The values of a source of fresh secrets. -/
  | source
  /-- Extracted from a salt and an input key material. -/
  | xtr (salt ikm : N) (key : XKey)
  /-- Expanded from a parent at a label. -/
  | xpd (parent : N)
  /-- A message authentication code under a parent (the expand step without a label). -/
  | mac (parent : N)
  deriving DecidableEq

/-- **A key-derivation graph** (BDEFKK Def. 4.1): the kind and parents of each name, the label
of an expanded name, the output names, and the names with a constant handle holding the zero
key. -/
structure KDGraph (N L : Type) where
  /-- The kind of a name. -/
  kind : N → NodeKind N
  /-- The label of an expanded name. -/
  lab : N → Option L
  /-- The output names. -/
  out : N → Bool
  /-- The names with a constant handle. -/
  zeroH : N → Bool

variable {N L SH SQ SA W A Hs Sec : Type}

/-- The parent whose key package evaluates the derivation of `n`. -/
def KDGraph.keyParent (G : KDGraph N L) (n : N) : Option N :=
  match G.kind n with
  | .xtr s _ .salt => some s
  | .xtr _ i .ikm => some i
  | .xpd p => some p
  | .mac p => some p
  | _ => none

/-- The name whose key is the key of the derivation of `n`: the keying parent, or the salt of a
name extracted by a source. -/
def KDGraph.keyName (G : KDGraph N L) (n : N) : Option N :=
  match G.kind n with
  | .xtr s _ .salt => some s
  | .xtr _ i .ikm => some i
  | .xtr s _ .src => some s
  | .xpd p => some p
  | .mac p => some p
  | _ => none

/-- `p` is a parent of `n`. -/
def KDGraph.prnt (G : KDGraph N L) (n p : N) : Prop :=
  match G.kind n with
  | .xtr s i _ => p = s ∨ p = i
  | .xpd q => p = q
  | .mac q => p = q
  | _ => False

/-- The names derived under a key of `p` by an evaluation of its key package. -/
def KDGraph.chld [DecidableEq N] (G : KDGraph N L) (p n : N) : Bool :=
  decide (G.keyParent n = some p)

/-- A name derived by an extract or expand step. -/
def KDGraph.derived (G : KDGraph N L) (n : N) : Bool :=
  match G.kind n with
  | .base | .const | .source => false
  | _ => true

/-- An extracted name. -/
def KDGraph.isXtr (G : KDGraph N L) (n : N) : Bool :=
  match G.kind n with
  | .xtr _ _ _ => true
  | _ => false

/-- An expanded name. -/
def KDGraph.isXpd (G : KDGraph N L) (n : N) : Bool :=
  match G.kind n with
  | .xpd _ | .mac _ => true
  | _ => false

/-- A name extracted by a source. -/
def KDGraph.srcKeyed (G : KDGraph N L) (n : N) : Bool :=
  match G.kind n with
  | .xtr _ _ .src => true
  | _ => false

/-- The single name `m`. -/
def isN [DecidableEq N] (m n : N) : Bool := decide (n = m)

/-- Every name. -/
def allN : N → Bool := fun _ => true

/-- No name. -/
def noN : N → Bool := fun _ => false

/-- **The input of a derivation** under a key: an extract, an expand at a label and a digest, a
message authentication code at a digest, or an extract at a value of a source. -/
inductive DIn (L W Hs : Type) where
  /-- The extract step at the constant other parent. -/
  | xtr
  /-- The expand step at the label `l` and the digest `d`. -/
  | xpd (l : L) (d : Hs)
  /-- The code of the digest `d`. -/
  | mac (d : Hs)
  /-- The extract step at the value `w` of a source. -/
  | dh (w : W)
  deriving DecidableEq

/-- **The inputs of the derivation of the name `n`**: the shape of the input is that of the kind
of `n`, and an expand input carries the label of `n`. -/
def KDGraph.inK [DecidableEq L] (G : KDGraph N L) (n : N) : DIn L W Hs → Bool
  | .xtr =>
    match G.kind n with
    | .xtr _ _ .salt => true
    | .xtr _ _ .ikm => true
    | _ => false
  | .xpd l _ =>
    match G.kind n with
    | .xpd _ => decide (G.lab n = some l)
    | _ => false
  | .mac _ =>
    match G.kind n with
    | .mac _ => true
    | _ => false
  | .dh _ =>
    match G.kind n with
    | .xtr _ _ .src => true
    | _ => false

/-- **The inputs used under a key of `p`**: the inputs of the derivations of the names keyed by
`p`. -/
def KDGraph.dom [Fintype N] [DecidableEq N] [DecidableEq L] (G : KDGraph N L) (p : N)
    (x : DIn L W Hs) : Bool :=
  decide (∃ n, G.keyName n = some p ∧ G.inK n x = true)

/-- The inputs used under a key, as a type. -/
abbrev DomIn (dom : DIn L W Hs → Bool) : Type := {x : DIn L W Hs // dom x = true}

/-- **Handles** generated by a graph (BDEFKK §4.2): the constant handle of a name, a registered
key of a base name, a handle of a source, and the handles of an extract and an expand step. -/
inductive GH (N SH A : Type) where
  /-- The constant handle of `n`. -/
  | const (n : N)
  /-- The key `i` registered at the base name `n`. -/
  | base (n : N) (i : ℕ)
  /-- The handle `s` of the source `n`. -/
  | src (n : N) (s : SH)
  /-- The key `n` extracted from the keys at `h₁` (salt) and `h₂`. -/
  | xtr (n : N) (h₁ h₂ : GH N SH A)
  /-- The key `n` expanded from the key at `h` at the arguments `a`. -/
  | xpd (n : N) (h : GH N SH A) (a : A)
  deriving DecidableEq

/-- The name of a handle. -/
def GH.name : GH N SH A → N
  | .const n => n
  | .base n _ => n
  | .src n _ => n
  | .xtr n _ _ => n
  | .xpd n _ _ => n

/-- **The index of a component of the hub**: the hash, the key package of a name, or the source
of a source name. -/
inductive Ix (N : Type) where
  /-- The hash package. -/
  | hash
  /-- The key package of `n`. -/
  | key (n : N)
  /-- The source of `n`. -/
  | src (n : N)
  deriving DecidableEq

/-! ## Queries and answers of a component -/

/-- **Queries of a component of the hub**: `SET`, `GET`, the presence test and the evaluation
of a key package, the extract and expand steps (answered by the layer), the hash, and the
queries of a source. -/
inductive CQ (N L SH SQ W A Hs Sec : Type) where
  /-- Register the key `k` with honesty `hon` at `h`. -/
  | set (h : GH N SH A) (hon : Bool) (k : Sec)
  /-- Read the key and its honesty at `h`. -/
  | get (h : GH N SH A)
  /-- Whether a key is registered at `h`. -/
  | has (h : GH N SH A)
  /-- Evaluate the derivation function under the key at `h` at the input `x`. -/
  | eval (h : GH N SH A) (x : DIn L W Hs)
  /-- Extract from the keys at `h₁` and `h₂`. -/
  | xtr (h₁ h₂ : GH N SH A)
  /-- Expand from the key at `h` at the arguments `a`. -/
  | xpd (h : GH N SH A) (a : A)
  /-- Hash the arguments `a`. -/
  | hash (a : A)
  /-- A query of the source's own. -/
  | srcOwn (q : SQ)
  /-- The extract of the source at the handle `s` and the salt. -/
  | srcXtr (s : SH) (salt : Sec)

/-- **Answers of a component of the hub.** -/
inductive CA (N SH SA A Hs Sec : Type) where
  /-- The handle of a registered key. -/
  | hdl (h : GH N SH A)
  /-- A key and its honesty. -/
  | key (k : Sec) (hon : Bool)
  /-- A digest. -/
  | dig (d : Hs)
  /-- An answer of the source to a query of its own. -/
  | srcA (a : SA)
  /-- The extract of the source: the representative, the secret and its honesty. -/
  | srcX (r : Option (SH × Sec × Bool))
  /-- A failed assertion. -/
  | refuse
  /-- `throw abort`. -/
  | abort
  /-- `throw win`. -/
  | win

/-- Queries of the hub: a component and a query of it. -/
abbrev HQ (N L SH SQ W A Hs Sec : Type) : Type := Σ _ : Ix N, CQ N L SH SQ W A Hs Sec

/-- Answers of the hub. -/
abbrev HA (N SH SA A Hs Sec : Type) : Type := Σ _ : Ix N, CA N SH SA A Hs Sec

/-! ## The components: key packages, the hash and the sources -/

/-- The state of a key package: the key table, the log of registered keys, and the table of the
random function of its evaluations. -/
structure KPSt (N L SH W A Hs Sec : Type) where
  /-- The key and honesty at each handle. -/
  tab : GH N SH A → Option (Sec × Bool)
  /-- The registered handles with their keys and honesty, in order. -/
  log : List (GH N SH A × Sec × Bool)
  /-- The sampled evaluations under honest keys. -/
  rf : GH N SH A × DIn L W Hs → Option Sec

variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec]

/-- The honesty of a logged key with the value `k` (the existential of `UNQ`, BDEFKK
Fig. 22): `some false` when a dishonest one is logged, `some true` when only honest ones are. -/
def logHonP (log : List (GH N SH A × Sec × Bool)) (k : Sec) : Option Bool :=
  if log.any (fun e => decide (e.2.1 = k) && !e.2.2) then some false
  else if log.any (fun e => decide (e.2.1 = k)) then some true
  else none

/-- **Registration of a key** in a key package at the pattern `pat`: at a collision with a
logged key the pattern acts and the state is kept; otherwise the key is stored and logged. -/
def regK (pat : Pat) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool) (k : Sec) :
    CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec :=
  let put : KPSt N L SH W A Hs Sec :=
    { σ with tab := Function.update σ.tab h (some (k, hon)), log := σ.log ++ [(h, k, hon)] }
  match logHonP σ.log k with
  | none => (.hdl h, put)
  | some hon' =>
    match patAct pat hon hon' with
    | none => (.hdl h, put)
    | some w => (if w then .win else .abort, σ)

/-- **One query of a key package** (BDEFKK Fig. 22, `Key_n` with `Log_n`). An honest key is
sampled from `u` at registration when `ideal`. An evaluation at an input outside `dom` is
refused. An evaluation under an honest key is a lazily sampled random function of the handle and
the input when `evl`, and `f` of the key otherwise; under a dishonest key it is `f` of the
key. -/
noncomputable def keyStep (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (pat : Pat) (σ : KPSt N L SH W A Hs Sec) :
    CQ N L SH SQ W A Hs Sec → PMF (CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
  | .set h hon k =>
    match σ.tab h with
    | some _ => PMF.pure (.hdl h, σ)
    | none => (if ideal && hon then u else PMF.pure k).map fun k' => regK pat σ h hon k'
  | .get h =>
    match σ.tab h with
    | some x => PMF.pure (.key x.1 x.2, σ)
    | none => PMF.pure (.refuse, σ)
  | .has h =>
    match σ.tab h with
    | some _ => PMF.pure (.hdl h, σ)
    | none => PMF.pure (.refuse, σ)
  | .eval h x =>
    match σ.tab h with
    | none => PMF.pure (.refuse, σ)
    | some y =>
      if dom x then
        if evl && y.2 then
          match σ.rf (h, x) with
          | some v => PMF.pure (.key v true, σ)
          | none => u.map fun v =>
              (.key v true, { σ with rf := Function.update σ.rf (h, x) (some v) })
        else PMF.pure (.key (f y.1 x) y.2, σ)
      else PMF.pure (.refuse, σ)
  | _ => PMF.pure (.refuse, σ)

/-- The initial state of a key package: the dishonest key `z.2` at the handle `z.1`, logged. -/
def kpInit (z : Option (GH N SH A × Sec)) : KPSt N L SH W A Hs Sec where
  tab h := z.bind fun x => if h = x.1 then some (x.2, false) else none
  log := z.elim [] fun x => [(x.1, x.2, false)]
  rf _ := none

/-- **The key package of one name** as a keyed game. -/
noncomputable def keyPkg (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (z : Option (GH N SH A × Sec)) (ideal evl : Bool) (pat : Pat) :
    KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) where
  Key := Unit
  State := KPSt N L SH W A Hs Sec
  keyDist := PMF.pure ()
  oracle _ σ q := keyStep u f dom ideal evl pat σ q
  init := kpInit z

/-- **The hash package** (BDEFKK Fig. 22, `Hash`): it answers the digest and, when `c`, aborts
at a collision of two hashed arguments. -/
noncomputable def hashPkg (th : A → Hs) (c : Bool) :
    KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) where
  Key := Unit
  State := List A
  keyDist := PMF.pure ()
  oracle _ l q :=
    match q with
    | .hash a =>
      if c && l.any (fun a' => decide (a' ≠ a) && decide (th a' = th a)) then
        PMF.pure (.abort, l)
      else PMF.pure (.dig (th a), a :: l)
    | _ => PMF.pure (.refuse, l)
  init := []

/-- The queries of a component read as queries of a source. -/
def srcAdapt :
    OProt Unit (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) (SQ ⊕ SH × Sec)
      (SA ⊕ Option (SH × Sec × Bool)) where
  init := ()
  step _ q :=
    match q with
    | .srcOwn sq => .query (.inl sq) fun a =>
        match a with
        | .inl a' => .ret ((), .srcA a')
        | .inr _ => .ret ((), .srcX none)
    | .srcXtr s salt => .query (.inr (s, salt)) fun a =>
        match a with
        | .inr r => .ret ((), .srcX r)
        | .inl _ => .ret ((), .srcX none)
    | _ => .ret ((), .refuse)

/-- **A source as a component**: its game under `srcAdapt`. -/
noncomputable def srcComp (G : KeyedGame (SQ ⊕ SH × Sec) (SA ⊕ Option (SH × Sec × Bool))) :
    KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) :=
  G.over srcAdapt

/-! ## Configurations and instances -/

/-- **A configuration of the game**: the names whose honest keys are sampled, the names whose
evaluations are a random function, the pattern of the log of each name, whether the hash is
collision-free, and the sources that are ideal. -/
structure Cfg (N : Type) where
  /-- The idealised names. -/
  I : N → Bool
  /-- The names with idealised evaluations. -/
  E : N → Bool
  /-- The log pattern of each name. -/
  P : N → Pat
  /-- The hash aborts at a collision. -/
  c : Bool
  /-- The ideal sources. -/
  s : N → Bool

/-- The configuration with the names of `S` idealised as well. -/
def Cfg.idl (g : Cfg N) (S : N → Bool) : Cfg N := { g with I := fun n => g.I n || S n }

/-- The configuration with the evaluations of `p` idealised. -/
def Cfg.evl (g : Cfg N) (p : N) : Cfg N := { g with E := fun n => g.E n || decide (n = p) }

/-- The configuration with the pattern `p` at the names of `S`. -/
def Cfg.pat (g : Cfg N) (S : N → Bool) (p : Pat) : Cfg N :=
  { g with P := fun n => if S n then p else g.P n }

/-- The configuration with the source `n` ideal. -/
def Cfg.srcI (g : Cfg N) (n : N) : Cfg N := { g with s := fun m => g.s m || decide (m = n) }

/-- The configuration with every source real. -/
def Cfg.srcR (g : Cfg N) : Cfg N := { g with s := fun _ => false }

/-- **An instance of the key-schedule game**: the graph, the sampler of honest keys, the
derivation function under a key of each name, the hash of the expand arguments, the zero key,
default arguments, the check on an expand step, the source of each source name, and the order of
the proof: the source names and the keying names in topological order. -/
structure KDInst (N L SH SQ SA W A Hs Sec : Type) where
  /-- The graph. -/
  G : KDGraph N L
  /-- The distribution of honest keys. -/
  u : PMF Sec
  /-- The derivation function under a key of each name. -/
  f : N → Sec → DIn L W Hs → Sec
  /-- The hash of the expand arguments. -/
  th : A → Hs
  /-- The zero key. -/
  zero : Sec
  /-- Default arguments: the output of the collision finder of the hash without a collision. -/
  a0 : A
  /-- The check on the name, the parent handle and the arguments of an expand step. -/
  chk : N → GH N SH A → A → Bool
  /-- The source of a source name. -/
  src : N → HsSource SH SQ SA W Sec
  /-- The source names. -/
  srcs : List N
  /-- The keying names in topological order. -/
  order : List N

/-- The initial key of a name: the zero key at its constant handle. -/
def KDInst.zeroOf (I : KDInst N L SH SQ SA W A Hs Sec) (n : N) : Option (GH N SH A × Sec) :=
  if I.G.zeroH n then some (.const n, I.zero) else none

/-- The derivation function of the name `n`: the function under a key of its keying name. -/
def KDInst.fC (I : KDInst N L SH SQ SA W A Hs Sec) (n : N) (k : Sec) (x : DIn L W Hs) : Sec :=
  match I.G.keyName n with
  | some p => I.f p k x
  | none => k

variable [Fintype N]

/-- **The components of the hub** at a configuration: the hash, the key package of each name
with the inputs used under it, and the game of the source of each name. -/
noncomputable def comp (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) :
    Ix N → KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec)
  | .hash => hashPkg I.th g.c
  | .key n => keyPkg I.u (I.f n) (I.G.dom n) (I.zeroOf n) (g.I n) (g.E n) (g.P n)
  | .src n => srcComp ((I.src n).game (g.s n))

/-- The end of the game after an answer. -/
def endA (a : HA N SH SA A Hs Sec) : Option Bool :=
  match a.2 with
  | .abort => some false
  | .win => some true
  | _ => none

/-- The answer after the end of the game. -/
def deadA (b : Bool) : HA N SH SA A Hs Sec := ⟨.hash, if b then .win else .abort⟩

/-- **The hub**: the latch over the indexed sum of the components. -/
noncomputable def hub (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) :
    KeyedGame (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) :=
  latch (KeyedGame.isum (comp I g)) endA deadA

/-- **Idealising the evaluations of `p` replaces the component `p`.** -/
theorem comp_evl (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (p : N) :
    comp I (g.evl p) =
      Function.update (comp I g) (.key p)
        (keyPkg I.u (I.f p) (I.G.dom p) (I.zeroOf p) (g.I p) true (g.P p)) := by
  funext i
  by_cases h : i = .key p
  · subst h
    simp [comp, Cfg.evl]
  · rw [Function.update_of_ne h]
    rcases i with _ | n | n
    · rfl
    · have hn : n ≠ p := fun e => h (e ▸ rfl)
      simp [comp, Cfg.evl, hn]
    · rfl

/-- **Idealising the source `n` replaces the component of the source `n`.** -/
theorem comp_srcI (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (n : N) :
    comp I (g.srcI n) =
      Function.update (comp I g) (.src n) (srcComp ((I.src n).game true)) := by
  funext i
  by_cases h : i = .src n
  · subst h
    simp [comp, Cfg.srcI]
  · rw [Function.update_of_ne h]
    rcases i with _ | m | m
    · rfl
    · rfl
    · have hm : m ≠ n := fun e => h (e ▸ rfl)
      simp [comp, Cfg.srcI, hm]

end CatCrypt.Crypto.KeySchedule

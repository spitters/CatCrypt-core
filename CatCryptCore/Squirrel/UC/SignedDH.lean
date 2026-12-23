/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.UC.DHExchange
public import CatCryptCore.Squirrel.EUFSig

/-!
# The signed Diffie-Hellman exchange realizes the ideal authenticated key exchange

The signed Diffie-Hellman exchange `sdReal` of Canetti and Krawczyk (EUROCRYPT 2002): party `A`
(index `false`) sends `g^a` with its signature of `⟨g^a, B⟩`, party `B` (index `true`) sends
`g^b` with its signature of `⟨g^b, A⟩`, and each party, on an input `⟨Y, τ⟩` whose signature
`τ` of `⟨Y, self⟩` verifies under the public key of its peer, outputs the key `Y^x` of its own
exponent `x`. With the keys on the honest port and every other output on the adversary port it
realizes core's authenticated ideal key exchange `F_AKE` with uniform keys behind the simulator
`sdSim`.

The proof is a chain of Squirrel steps.

1. Authentication (`euf_sig_rule`): a party accepts only the share its peer signed, so its
   condition agrees with the condition that also tests the share for the peer's honest share
   (`sdReal_condAgree`, `SqProto.indist_rewrite_cond`).
2. With the honest share tested, the key of each party is the Diffie-Hellman value `g^(ab)`
   (`sdChecked_view_eq`).
3. `ddh_rule` replaces `g^(ab)` by a fresh group element (`sdHonest_ddh`).
4. The protocol with the fresh key has the views of the simulator running with `F_AKE`
   (`sdIdeal_view`).

**Simulator.** `sdSimH` draws two exponents and two signing keys at its first activation, opens
the session `0` of both parties with `F_AKE` and has their keys delivered; the second delivery
gives the key of the partner. It answers the public keys, the signed shares and the conditions
of the parties from its own values, and keeps the history of the executed instances. On a key
action, when enabled, it reads the key of the party's session from `F_AKE` and outputs the key
action of the ideal protocol with that key on the honest port. Its state and its adversary
outputs do not depend on the keys (`sdSimH_opaque`).

## Main results

* `SqProto.relog_stepK_of_condVal` — recomputing the outputs commutes with a step at two
  valuations at which the conditions agree.
* `sdReal`, `sdChecked`, `sdHonest`, `sdIdealP` — the exchange, the exchange with the honest
  share tested, with the key `g^(ab)`, and with a fresh key.
* `sdReal_condAgree`, `sdReal_equiv_ideal` — authentication by `euf_sig_rule`, and the chain to
  the protocol with a fresh key.
* `sdSimH`, `sdSimH_opaque`, `sdSim` — the simulator.
* `sdIdeal_view` — the protocol with the fresh key has the views of `sdSim` running with
  `F_AKE`.
* `sdReal_realizesSim_FAKE` — the signed exchange realizes `F_AKE` behind `sdSim`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform CatCrypt.Relational
open CatCrypt.Crypto.Signatures EUFCheck
open CatCrypt.Crypto.Assumptions (DDH_Advantage)
open scoped ENNReal

/-! ## A structural fact -/

namespace SqProto

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-- Recomputing the outputs at `ν` commutes with a step at `ν'` when the conditions have the
same values at `ν` and `ν'`. -/
theorem relog_stepK_of_condVal (P : SqProto N F A) (ν ν' : NameVal N)
    (hc : ∀ a i inp, P.condVal ν' a i inp = P.condVal ν a i inp) (h : SqHist F A)
    (e : SqEv F A) : P.relog ν (P.stepK ν' h e).1 = (P.stepK ν (P.relog ν h) e).1 := by
  by_cases he : P.Enabled h e.act e.ix
  · have he' := (enabled_relog_iff P ν h e.act e.ix).mpr he
    simp only [stepK, he, he', ite_true, histExec_relog]
    simp [relog, hc]
  · simp [stepK, he, enabled_relog_iff]

end SqProto

namespace Examples.SignedDH

/-! ## Names, function symbols and actions -/

/-- Name symbols: the two exponents, the group element that replaces the key, the signing
keys. -/
inductive SDSym
  | a
  | b
  | c
  | k
  deriving DecidableEq

/-- The four name symbols. -/
instance SDSym.fintype : Fintype SDSym :=
  ⟨{.a, .b, .c, .k}, fun x => by cases x <;> simp⟩

/-- Index types: one exponent of each party, one key element, the signing keys of the two
parties (`false` for `A`, `true` for `B`). -/
abbrev sdIdx : SDSym → Type
  | .a => Unit
  | .b => Unit
  | .c => Unit
  | .k => Bool

/-- The index types are finite. -/
instance sdIdx.fintype (s : SDSym) : Fintype (sdIdx s) := by
  cases s <;> infer_instance

/-- The index types have decidable equality. -/
instance sdIdx.decEq (s : SDSym) : DecidableEq (sdIdx s) := by
  cases s <;> infer_instance

/-- Value types: exponents in `X`, the key element in `W`, signing keys in `SK`. -/
abbrev sdVal (X W SK : Type) : SDSym → Type
  | .a => X
  | .b => X
  | .c => W
  | .k => SK

variable {X W SK S : Type} [Fintype X] [Nonempty X] [SampleableType W] [Fintype SK]
  [Nonempty SK]

/-- The value types are finite. -/
instance sdVal.fintype (s : SDSym) : Fintype (sdVal X W SK s) := by
  cases s <;> infer_instance

/-- The value types are nonempty. -/
instance sdVal.nonempty (s : SDSym) : Nonempty (sdVal X W SK s) := by
  cases s <;> infer_instance

variable (X W SK) in
/-- The names of the signed exchange. -/
noncomputable abbrev sdNames : NameSig where
  Sym := SDSym
  Idx := sdIdx
  Val := sdVal X W SK

/-- Messages of the signed exchange: data are group elements (left) and public keys and
signatures (right). -/
abbrev SDMsg (X W SK S : Type) [Fintype X] [Nonempty X] [SampleableType W] [Fintype SK]
    [Nonempty SK] : Type :=
  Msg (sdNames X W SK) (W ⊕ S)

/-- The primitives of the signed exchange: the exponent map `priv`, the public share `pub`, the
shared value `ecdh`, and a deterministic signature scheme over messages with public keys and
signatures in `S`. -/
structure SDPrims (X W SK S : Type) [Fintype X] [Nonempty X] [SampleableType W] [Fintype SK]
    [Nonempty SK] where
  /-- The secret scalar of an exponent. -/
  priv : X → W
  /-- The public share `g^x` of an exponent. -/
  pub : X → W
  /-- The shared value of a secret scalar and a share. -/
  ecdh : W → W → W
  /-- The public key of a signing key. -/
  pk : SK → S
  /-- The signature of a message. -/
  sign : SK → SDMsg X W SK S → S
  /-- Verification of a signature `s` of a message under a public key. -/
  ver : S → SDMsg X W SK S → S → Bool

/-- Function symbols: exponentiation of the generator, the public key, verification. -/
inductive SDFn
  | gexp
  | pk
  | ver
  deriving DecidableEq

/-- Hash symbols: the shared value and the signature. -/
inductive SDHs
  | dh
  | sig
  deriving DecidableEq

/-- The function signature of the signed exchange. `gexp` maps `a[x]`, `b[x]` to `pub x` and
`c[w]` to `w`; `pk` maps `k[v]` to the public key; `ver` maps `⟨s, ⟨m, p⟩⟩` to the verification
of `s`; `dh` maps `(a[x], b[y])` to `ecdh (priv x) (pub y)` and `(w, x)` for a group element `w`
and an exponent `x` to `ecdh (priv x) w`; `sig` maps `(m, k[v])` to the signature of `m`. -/
abbrev sdFun (G : SDPrims X W SK S) : FunSig (sdNames X W SK) where
  D := W ⊕ S
  Fn := SDFn
  Hs := SDHs
  fn f m := match f, m with
    | .gexp, .name SDSym.a x => .dat (.inl (G.pub x))
    | .gexp, .name SDSym.b y => .dat (.inl (G.pub y))
    | .gexp, .name SDSym.c w => .dat (.inl w)
    | .pk, .name SDSym.k v => .dat (.inr (G.pk v))
    | .ver, .pair (.dat (.inr s)) (.pair m (.dat (.inr p))) => .bool (G.ver p m s)
    | _, _ => .empty
  hash h m k := match h, m, k with
    | .dh, .name SDSym.a x, .name SDSym.b y => .dat (.inl (G.ecdh (G.priv x) (G.pub y)))
    | .dh, .dat (.inl w), .name SDSym.a x => .dat (.inl (G.ecdh (G.priv x) w))
    | .dh, .dat (.inl w), .name SDSym.b y => .dat (.inl (G.ecdh (G.priv y) w))
    | .sig, m, .name SDSym.k v => .dat (.inr (G.sign v m))
    | _, _, _ => .empty

/-- Actions: the publication of the public keys, the signed share of a party, the key of a
party. -/
inductive SDAct
  | pub
  | send
  | key
  deriving DecidableEq

/-- The three actions. -/
instance SDAct.fintype : Fintype SDAct :=
  ⟨{.pub, .send, .key}, fun x => by cases x <;> simp⟩

/-- Index types of the actions: the parties `false` (`A`) and `true` (`B`). -/
abbrev sdIx : SDAct → Type
  | .pub => Unit
  | .send => Bool
  | .key => Bool

/-- The index types of the actions are finite. -/
instance sdIx.fintype (a : SDAct) : Fintype (sdIx a) := by
  cases a <;> infer_instance

/-- The index types of the actions have decidable equality. -/
instance sdIx.decEq (a : SDAct) : DecidableEq (sdIx a) := by
  cases a <;> infer_instance

/-- The actions of the signed exchange. -/
abbrev sdActs : ActSig where
  Act := SDAct
  Ix := sdIx

/-! ## The protocols -/

section Protocols

variable (G : SDPrims X W SK S)

/-- The term of the signed exchange. -/
abbrev SDTm (G : SDPrims X W SK S) : Type := STm (sdNames X W SK) (sdFun G) Empty

/-- The share of a party: `g^a` of `A`, `g^b` of `B`. -/
def sdShare : Bool → SDTm G
  | false => .fn SDFn.gexp (.name SDSym.a ())
  | true => .fn SDFn.gexp (.name SDSym.b ())

/-- The public key of the party `i`. -/
def sdPk (i : Bool) : SDTm G := .fn SDFn.pk (.name SDSym.k i)

/-- The output of the party `i`: its share with its signature of the share and the identity of
its peer, `⟨g^x, sign(⟨g^x, !i⟩, k[i])⟩`. -/
def sdSendOut (i : Bool) : SDTm G :=
  .pair (sdShare G i) (.hash SDHs.sig (.pair (sdShare G i) (.bool !i)) (.name SDSym.k i))

/-- The condition of the key of the party `i` on the input `⟨Y, τ⟩`: `τ` verifies as a
signature of `⟨Y, i⟩` under the public key of the peer. -/
def sdVer (i : Bool) : SDTm G :=
  .fn SDFn.ver (.pair (.snd .input) (.pair (.pair (.fst .input) (.bool i)) (sdPk G !i)))

/-- The key of the party `i` on the input `⟨Y, τ⟩`: `Y` to its exponent. -/
def sdKeyReal : Bool → SDTm G
  | false => .hash SDHs.dh (.fst .input) (.name SDSym.a ())
  | true => .hash SDHs.dh (.fst .input) (.name SDSym.b ())

/-- The condition of the key with the share also tested for the peer's honest share. -/
def sdVerChk (i : Bool) : SDTm G :=
  .ite (sdVer G i) (.eq (.fst .input) (sdShare G !i)) (.bool false)

/-- The Diffie-Hellman value `g^(ab)`. -/
def sdGab : SDTm G := .hash SDHs.dh (.name SDSym.a ()) (.name SDSym.b ())

/-- The dependencies: the key of a party follows its share. -/
def sdDep : (a : SDAct) → sdIx a → (b : SDAct) → sdIx b → Bool
  | .key, i, .send, j => i == j
  | _, _, _, _ => false

/-- **The signed Diffie-Hellman exchange.** The action `pub` outputs the two public keys; the
party `i` outputs its signed share; the key of the party `i`, after its share, accepts an input
`⟨Y, τ⟩` whose signature verifies under the public key of the peer and outputs `Y^x`. -/
def sdReal : SqProto (sdNames X W SK) (sdFun G) sdActs where
  cond a i := match a, i with
    | .key, i => sdVer G i
    | _, _ => .bool true
  out a i := match a, i with
    | .pub, _ => .pair (sdPk G false) (sdPk G true)
    | .send, i => sdSendOut G i
    | .key, i => sdKeyReal G i
  dep := sdDep

/-- The exchange with the condition of the keys also testing the peer's honest share. -/
def sdChecked : SqProto (sdNames X W SK) (sdFun G) sdActs where
  cond a i := match a, i with
    | .key, i => sdVerChk G i
    | _, _ => .bool true
  out := (sdReal G).out
  dep := sdDep

/-- The exchange with the honest share tested and the key `g^(ab)`. -/
def sdHonest : SqProto (sdNames X W SK) (sdFun G) sdActs where
  cond := (sdChecked G).cond
  out a i := match a, i with
    | .pub, _ => .pair (sdPk G false) (sdPk G true)
    | .send, i => sdSendOut G i
    | .key, _ => sdGab G
  dep := sdDep

/-- The signature spot of the exchange. -/
def sdSig : SigSpot (sdNames X W SK) (sdFun G) := ⟨SDSym.k, SDFn.pk, SDHs.sig, SDFn.ver⟩

/-- The Diffie-Hellman spot of the exchange. -/
def sdDH : DHSpot (sdNames X W SK) (sdFun G) := ⟨SDFn.gexp, SDHs.dh, SDSym.a, (), SDSym.b, ()⟩

/-- The exchange with the key replaced by the fresh group element `c[()]`. -/
noncomputable abbrev sdIdealP : SqProto (sdNames X W SK) (sdFun G) sdActs :=
  (sdHonest G).ddhIdeal (sdDH G) SDFn.gexp SDSym.c ()

end Protocols

/-! ## Authentication -/

section Auth

variable (G : SDPrims X W SK S)

/-- The signing keys occur in the exchange only as keys of signatures and arguments of the
public key. -/
theorem sdReal_sigPos : (sdReal G).SigPos (sdSig G) := by
  intro a i
  cases a <;> cases i <;>
    simp [sdReal, sdSig, sdPk, sdSendOut, sdShare, sdVer, sdKeyReal, STm.SigPos, STm.keyIdx]

set_option linter.flexible false in
open Classical in
/-- The messages signed under the key of the party `i₀` are `⟨g^x, !i₀⟩` of its share. -/
theorem sdReal_mem_recOf (i₀ : Bool) (ν : NameVal (sdNames X W SK)) (msg : SDMsg X W SK S) :
    ∀ pre : SqHist (sdFun G) sdActs, msg ∈ ((sdReal G).recOf (sdSig G) i₀ ν pre).1 →
      msg = .pair ((sdShare G i₀).eval ν .empty Empty.elim) (.bool !i₀) := by
  intro pre
  induction pre with
  | nil => simp [SqProto.recOf]
  | cons y pre ih =>
    intro hm
    simp only [SqProto.recOf] at hm
    generalize (sdReal G).recOf (sdSig G) i₀ ν pre = r at hm ih
    obtain ⟨act, ix, inp, ex, out⟩ := y
    cases act <;> cases ex <;> cases i₀ <;> cases ix
    all_goals
      simp [SqProto.entS, sdReal, sdSig, sdPk, sdSendOut, sdShare, sdVer, sdKeyReal,
        STm.evalS, STm.keyIdx, runDet_bind, runDet, SigSpot.ostep, SigCheck.step, Rec.reveal,
        SigSpot.hide] at hm
      (try split_ifs at hm) <;>
        simp [runDet, SigCheck.step, Rec.check, sdShare, STm.eval] at hm ih ⊢ <;> grind

open Classical in
/-- The formula of the signature rule gives the agreement of the conditions of `sdReal` and
`sdChecked`. -/
theorem sdReal_condAgree_of_sigFml (ν : NameVal (sdNames X W SK))
    (pre : SqHist (sdFun G) sdActs) (x : Entry sdActs (SDMsg X W SK S))
    (hx : (sdReal G).sigFml (sdSig G) ν pre x = true) :
    condAgree (sdReal G) (sdChecked G) ν x = true := by
  obtain ⟨act, ix, inp, ex, out⟩ := x
  cases act
  · simp [condAgree, sdReal, sdChecked, SqProto.condVal]
  · simp [condAgree, sdReal, sdChecked, SqProto.condVal]
  · have h0 : (sdReal G).sigFmlAt (sdSig G) (!ix) ν pre ⟨SDAct.key, ix, inp, ex, out⟩ = true :=
      of_decide_eq_true hx (!ix)
    have hrec := sdReal_mem_recOf G (!ix) ν (.pair inp.fst (.bool ix)) pre
    simp only [SqProto.sigFmlAt] at h0
    generalize (sdReal G).recOf (sdSig G) (!ix) ν pre = r at h0 hrec
    cases ix
    all_goals
      simp [SqProto.entS, sdReal, sdSig, sdPk, sdVer, sdKeyReal, STm.evalS, STm.keyIdx,
        runDet_bind, runDet, SigSpot.ostep, SigSpot.hide, SigSpot.pk, Msg.fst.eq_1,
        Msg.snd.eq_1] at h0
      simp [SigCheck.step, Rec.check, SigSpot.ver, sdShare, STm.eval] at h0 hrec ⊢
      simp [condAgree, sdReal, sdChecked, sdVer, sdVerChk, sdPk, sdShare, SqProto.condVal,
        STm.eval]
      split_ifs <;> simp_all [Msg.isTrue]

open Classical in
/-- **Authentication** (`euf_sig_rule`): the conditions of `sdReal` and `sdChecked` agree at
every executed instance, except with probability at most the sum over the two signing keys of
the EUF-CMA advantage of `eufSigRed`. -/
theorem sdReal_condAgree :
    SqHolds (sdReal G) (condAgree (sdReal G) (sdChecked G)) fun _ Z => ∑ i₀ : Bool,
      eufcmaAdvantage (sdSig G).sch.toSigScheme
        (toEUFAdversary ((sdReal G).eufSigRed (sdSig G) i₀ Z)) :=
  SqHoldsH.mono (fun ν pre x hx => sdReal_condAgree_of_sigFml G ν pre x hx)
    (euf_sig_rule _ _ (sdReal_sigPos G))

/-- With the honest share tested, the key of each party is `g^(ab)`: the two protocols have the
same views, for a Diffie-Hellman function whose two shared values agree. -/
theorem sdChecked_view_eq
    (hcomm : ∀ x y, G.ecdh (G.priv y) (G.pub x) = G.ecdh (G.priv x) (G.pub y)) {ζ : Type}
    (Z : Strat ζ (SqEv (sdFun G) sdActs) (SqOut (sdFun G))) :
    view (sdChecked G).sys Z = view (sdHonest G).sys Z := by
  refine SqProto.view_sys_eq_of_condVal_outVal (P := sdChecked G) (Q := sdHonest G)
    (fun _ _ _ _ => rfl) ?_ rfl Z
  intro ν a i inp hc
  cases a <;> cases i
  · rfl
  · rfl
  · rfl
  all_goals
    simp only [sdChecked, sdVerChk, SqProto.condVal, STm.eval] at hc
    split_ifs at hc with hv
    · grind [Msg.isTrue, sdShare, SqProto.outVal, sdChecked, sdHonest, sdReal, sdKeyReal, sdGab,
        STm.eval]
    · simp [Msg.isTrue] at hc

/-- The exponents occur in `sdHonest` only in the shapes `g^a`, `g^b`, `g^(ab)`. -/
theorem sdHonest_dhSep : (sdHonest G).DHSep (sdDH G) := by
  intro a i
  cases a <;> cases i <;>
    simp [sdHonest, sdChecked, sdDH, sdPk, sdSendOut, sdShare, sdVerChk, sdVer, sdGab,
      STm.DHSep, STm.dhAbs, STm.isName, STm.occurs]

/-- The name `c[()]` does not occur in `sdHonest`. -/
theorem sdHonest_fresh : (sdHonest G).Fresh SDSym.c () := by
  intro a i
  cases a <;> cases i <;>
    simp [sdHonest, sdChecked, sdPk, sdSendOut, sdShare, sdVerChk, sdVer, sdGab, STm.occurs]

/-- **`ddh` on the exchange with the key `g^(ab)`.** -/
theorem sdHonest_ddh :
    Indist (sdHonest G).sys (sdIdealP G).sys fun _ Z =>
      DDH_Advantage (expDDH X G.priv G.pub G.ecdh) (ddhRed (sdHonest G) (sdDH G) Sum.inl Z) :=
  ddh_rule _ _ (sdHonest_dhSep G) SDFn.gexp SDSym.c () (sdHonest_fresh G)
    (by simp [sdDH]) (by simp [sdDH]) (by simp [sdDH]) Sum.inl G.priv G.pub G.ecdh
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl)

open Classical in
/-- **The chain to the protocol with a fresh key**: authentication, the key `g^(ab)`, `ddh`. -/
theorem sdReal_equiv_ideal
    (hcomm : ∀ x y, G.ecdh (G.priv y) (G.pub x) = G.ecdh (G.priv x) (G.pub y)) :
    Indist (sdReal G).sys (sdIdealP G).sys fun _ Z =>
      (∑ i₀ : Bool, eufcmaAdvantage (sdSig G).sch.toSigScheme
        (toEUFAdversary ((sdReal G).eufSigRed (sdSig G) i₀ Z))) +
      DDH_Advantage (expDDH X G.priv G.pub G.ecdh) (ddhRed (sdHonest G) (sdDH G) Sum.inl Z) := by
  have h1 : Indist (sdReal G).sys (sdChecked G).sys _ :=
    SqProto.indist_rewrite_cond (fun _ a _ _ => by cases a <;> rfl) rfl (sdReal_condAgree G)
  have h2 : Indist (sdChecked G).sys (sdIdealP G).sys fun _ Z =>
      DDH_Advantage (expDDH X G.priv G.pub G.ecdh) (ddhRed (sdHonest G) (sdDH G) Sum.inl Z) := by
    intro ζ
    have h : (view (sdChecked G).sys : Strat ζ _ _ → SPComp ζ) = view (sdHonest G).sys :=
      funext (sdChecked_view_eq G hcomm)
    rw [h]
    exact sdHonest_ddh G ζ
  exact Realizes.trans h1 h2

end Auth

/-! ## The ideal protocol computed -/

section Compute

variable (G : SDPrims X W SK S) [DecidableEq W]

/-- Messages of the signed exchange, as the type of its function signature. -/
abbrev SDEv (X W SK S : Type) [Fintype X] [Nonempty X] [SampleableType W] [Fintype SK]
    [Nonempty SK] : Type :=
  Ev sdActs (SDMsg X W SK S)

/-- Outputs of the signed exchange. -/
abbrev SDOut (X W SK S : Type) [Fintype X] [Nonempty X] [SampleableType W] [Fintype SK]
    [Nonempty SK] : Type :=
  Bool × SDMsg X W SK S

/-- Histories of the signed exchange. -/
abbrev SDHist (X W SK S : Type) [Fintype X] [Nonempty X] [SampleableType W] [Fintype SK]
    [Nonempty SK] : Type :=
  Hist sdActs (SDMsg X W SK S)

/-- The honest actions: the keys. -/
def sdHon : SDAct → Bool
  | .key => true
  | _ => false

/-- The valuation with the exponents and signing keys `v = (a, b, k_A, k_B)` and the key
element `c`. -/
def sdNameVal (v : X × X × SK × SK) (c : W) : NameVal (sdNames X W SK)
  | .a => fun _ => v.1
  | .b => fun _ => v.2.1
  | .c => fun _ => c
  | .k => fun i => bif i then v.2.2.2 else v.2.2.1

/-- The entry `x` is the instance `(a, i)`. -/
def sdInstIs (a : SDAct) (i : sdIx a) (x : Entry sdActs (SDMsg X W SK S)) : Bool :=
  decide (x.key = ⟨a, i⟩)

/-- The dependencies of an instance hold after a history, as a Boolean test. -/
def sdDepB (h : SDHist X W SK S) : (a : SDAct) → sdIx a → Bool
  | .key, i => h.any (sdInstIs .send i)
  | _, _ => true

/-- The enabled instances after a history, as a Boolean test. -/
def sdEnabledB (h : SDHist X W SK S) (a : SDAct) (i : sdIx a) : Bool :=
  !(h.any (sdInstIs a i)) && sdDepB h a i

/-- The value of a share at `v`. -/
def sdShareAt (v : X × X × SK × SK) : Bool → SDMsg X W SK S
  | false => .dat (.inl (G.pub v.1))
  | true => .dat (.inl (G.pub v.2.1))

/-- The signing key of a party at `v`. -/
def sdKeyAt (v : X × X × SK × SK) (i : Bool) : SK := bif i then v.2.2.2 else v.2.2.1

/-- Verification of the signature in `s` of `m` under the public key `p`. -/
def sdVerAt (p : S) (m : SDMsg X W SK S) : SDMsg X W SK S → Bool
  | .dat (.inr s) => G.ver p m s
  | _ => false

/-- The message is the group element `w`. -/
def sdIsElt (w : W) : SDMsg X W SK S → Bool
  | .dat (.inl w') => decide (w' = w)
  | _ => false

/-- The conditions of the ideal protocol at `v`, as Boolean tests. -/
noncomputable def sdCondAt (v : X × X × SK × SK) : (a : SDAct) → sdIx a → SDMsg X W SK S → Bool
  | .key, i, inp => sdVerAt G (G.pk (sdKeyAt v !i)) (.pair inp.fst (.bool i)) inp.snd &&
      sdIsElt (match !i with
        | false => G.pub v.1
        | true => G.pub v.2.1) inp.fst
  | _, _, _ => true

/-- The outputs of the ideal protocol at `v` and the key element `c`. -/
def sdOutAt (v : X × X × SK × SK) (c : W) : (a : SDAct) → sdIx a → SDMsg X W SK S
  | .pub, _ => .pair (.dat (.inr (G.pk v.2.2.1))) (.dat (.inr (G.pk v.2.2.2)))
  | .send, i => .pair (sdShareAt G v i)
      (.dat (.inr (G.sign (sdKeyAt v i) (.pair (sdShareAt G v i) (.bool !i)))))
  | .key, _ => .dat (.inl c)

/-- The step of the ideal protocol at `v` and `c`, computed with Boolean tests. -/
noncomputable def sdStepK (v : X × X × SK × SK) (c : W) (h : SDHist X W SK S) (e : SDEv X W SK S) :
    SDHist X W SK S × SDOut X W SK S :=
  if sdEnabledB h e.act e.ix = true then
    (⟨e.act, e.ix, e.inp, histExec h && sdCondAt G v e.act e.ix e.inp,
        if histExec h && sdCondAt G v e.act e.ix e.inp then sdOutAt G v c e.act e.ix
        else .empty⟩ :: h,
      (histExec h && sdCondAt G v e.act e.ix e.inp,
        if histExec h && sdCondAt G v e.act e.ix e.inp then sdOutAt G v c e.act e.ix
        else .empty))
  else (h, (false, .empty))

omit [DecidableEq W] in
/-- An instance occurs in a history exactly when `sdInstIs` holds at an entry. -/
theorem sd_mem_key_iff_any (h : SDHist X W SK S) (a : SDAct) (i : sdIx a) :
    (⟨a, i⟩ : (a : SDAct) × sdIx a) ∈ h.map Entry.key ↔ h.any (sdInstIs a i) = true := by
  simp only [List.mem_map, List.any_eq_true, sdInstIs, decide_eq_true_eq]

omit [DecidableEq W] in
/-- `sdEnabledB` decides the enabledness of the ideal protocol. -/
theorem sdEnabledB_iff (h : SDHist X W SK S) (a : SDAct) (i : sdIx a) :
    sdEnabledB h a i = true ↔ (sdIdealP G).Enabled h a i := by
  have hd : (sdIdealP G).dep = sdDep := rfl
  have hm : ∀ (b : SDAct) (j : sdIx b), h.any (sdInstIs b j) = false ↔
      (⟨b, j⟩ : (a : SDAct) × sdIx a) ∉ h.map Entry.key := fun b j => by
    rw [sd_mem_key_iff_any, Bool.not_eq_true]
  simp only [SqProto.Enabled, hd]
  cases a
  · simp [sdEnabledB, sdDepB, sdDep, hm]
  · simp [sdEnabledB, sdDepB, sdDep, hm]
  · constructor
    · intro H
      simp only [sdEnabledB, sdDepB, Bool.and_eq_true, Bool.not_eq_true'] at H
      refine ⟨(hm _ _).mp H.1, fun b j hb => ?_⟩
      cases b <;> simp only [sdDep, beq_iff_eq, Bool.false_eq_true] at hb
      subst hb
      exact (sd_mem_key_iff_any h _ _).mpr H.2
    · rintro ⟨H1, H2⟩
      have := (sd_mem_key_iff_any h _ _).mp (H2 .send i (by simp [sdDep]))
      simp only [sdEnabledB, sdDepB, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨(hm _ _).mpr H1, this⟩

omit [DecidableEq W] in
/-- `sdVerAt` is the verification of the function signature. -/
theorem sdVerAt_eq (p : S) (m s : SDMsg X W SK S) :
    sdVerAt G p m s = ((sdFun G).fn SDFn.ver (.pair s (.pair m (.dat (.inr p))))).isTrue := by
  rcases s with _ | (w | s) | _ | _ | _ <;> rfl

/-- `sdCondAt` gives the conditions of the ideal protocol at any key element. -/
theorem sdCondAt_eq (v : X × X × SK × SK) (c : W) (a : SDAct) (i : sdIx a)
    (inp : SDMsg X W SK S) :
    (sdIdealP G).condVal (sdNameVal v c) a i inp = sdCondAt G v a i inp := by
  cases a
  · rfl
  · rfl
  · classical
    have he : ∀ (w : W) (m : SDMsg X W SK S), sdIsElt w m = decide (m = .dat (.inl w)) := by
      intro w m
      rcases m with _ | (w' | s) | _ | _ | _ <;> simp [sdIsElt, eq_comm]
    have hite : ∀ (V d : Bool),
        (if V = true then Msg.bool d else Msg.bool false : SDMsg X W SK S).isTrue = (V && d) := by
      intro V d
      cases V <;> rfl
    cases i <;>
      change ((sdVerChk G _).eval (sdNameVal v c) inp Empty.elim).isTrue = _ <;>
      simp [sdCondAt, sdVerChk, sdVer, sdPk, sdShare, STm.eval, hite, he, sdVerAt_eq, sdNameVal,
        sdKeyAt] <;>
      congr

omit [DecidableEq W] in
/-- `sdOutAt` gives the outputs of the ideal protocol. -/
theorem sdOutAt_eq (v : X × X × SK × SK) (c : W) (a : SDAct) (i : sdIx a)
    (inp : SDMsg X W SK S) :
    (sdIdealP G).outVal (sdNameVal v c) a i inp = sdOutAt G v c a i := by
  cases a <;> cases i <;> rfl

/-- `sdStepK` is the step of the ideal protocol. -/
theorem sdStepK_eq (v : X × X × SK × SK) (c : W) (h : SDHist X W SK S) (e : SDEv X W SK S) :
    sdStepK G v c h e = (sdIdealP G).stepK (sdNameVal v c) h e := by
  by_cases hen : (sdIdealP G).Enabled h e.act e.ix
  · have hb := (sdEnabledB_iff G h e.act e.ix).mpr hen
    simp [sdStepK, SqProto.stepK, hen, hb, sdCondAt_eq, sdOutAt_eq]
  · have hb : sdEnabledB h e.act e.ix = false :=
      Bool.eq_false_iff.mpr fun hh => hen ((sdEnabledB_iff G h e.act e.ix).mp hh)
    simp [sdStepK, SqProto.stepK, hen, hb]

/-- A step that is not an enabled key event does not read the key element. -/
theorem sdStepK_val (v : X × X × SK × SK) (c c' : W) (h : SDHist X W SK S)
    (e : SDEv X W SK S) (he : ¬ (sdHon e.act = true ∧ sdEnabledB h e.act e.ix = true)) :
    sdStepK G v c h e = sdStepK G v c' h e := by
  rcases e with ⟨a, i, inp⟩
  cases a <;> simp_all [sdStepK, sdOutAt, sdHon]

/-- Recomputing the outputs at `sdNameVal v k` commutes with a step. -/
theorem sdRelog_stepK (v : X × X × SK × SK) (k c : W) (h : SDHist X W SK S)
    (e : SDEv X W SK S) :
    (sdIdealP G).relog (sdNameVal v k) (sdStepK G v c h e).1 =
      (sdStepK G v k ((sdIdealP G).relog (sdNameVal v k) h) e).1 := by
  rw [sdStepK_eq, sdStepK_eq]
  exact SqProto.relog_stepK_of_condVal (sdIdealP G) (sdNameVal v k) (sdNameVal v c)
    (fun a i inp => by rw [sdCondAt_eq G v c, sdCondAt_eq G v k]) h e

/-- The output of a step after a history with recomputed outputs. -/
theorem sdStepK_relog_snd (v : X × X × SK × SK) (k : W) (ν : NameVal (sdNames X W SK))
    (h : SDHist X W SK S) (e : SDEv X W SK S) :
    (sdStepK G v k ((sdIdealP G).relog ν h) e).2 = (sdStepK G v k h e).2 := by
  rw [sdStepK_eq, sdStepK_eq, SqProto.stepK_relog_snd]

end Compute

/-! ## The simulator -/

section Simulator

open FAKE
open PubView (eqView)

variable (G : SDPrims X W SK S) [DecidableEq W]

/-- The stage of the simulator: between activations (`idle`); in the first activation after
opening the session of `A` (`open1`), of `B` (`open2`), after the key delivery to `A` (`key1`)
and to `B` (`key2`); after asking for a key (`asked`). All but `idle` keep the pending event. -/
inductive SDStage (E : Type) where
  /-- Between activations. -/
  | idle
  /-- The session of `A` was opened. -/
  | open1 (e : E)
  /-- The session of `B` was opened. -/
  | open2 (e : E)
  /-- The key of `A` was delivered. -/
  | key1 (e : E)
  /-- The key of `B` was delivered. -/
  | key2 (e : E)
  /-- A key was asked for. -/
  | asked (e : E)

/-- The state of the simulator: its exponents and signing keys once drawn, its history, its
stage. -/
abbrev SDSimSt (X W SK S : Type) [Fintype X] [Nonempty X] [SampleableType W] [Fintype SK]
    [Nonempty SK] : Type :=
  Option (X × X × SK × SK) × SDHist X W SK S × SDStage (SDEv X W SK S)

/-- Decisions of the simulator: an event of `F_AKE` or an output of the exchange. -/
abbrev SDDec (X W SK S : Type) [Fintype X] [Nonempty X] [SampleableType W] [Fintype SK]
    [Nonempty SK] : Type :=
  (HEv ⊕ AEv W) ⊕ (SDOut X W SK S ⊕ SDOut X W SK S)

/-- The party of a key instance: `0` for `A`, `1` for `B`. -/
def sdPid : (a : SDAct) → sdIx a → ℕ
  | .key, true => 1
  | _, _ => 0

/-- The simulator at an event once its values `v` are drawn: on an enabled key event it asks
`F_AKE` for the key of the party's session `0`; on every other event it steps the ideal
protocol at `v`, with `g^a` in place of the key, and outputs on the port of the action. -/
noncomputable def sdProc (v : X × X × SK × SK) (h : SDHist X W SK S) (e : SDEv X W SK S) :
    SDSimSt X W SK S × SDDec X W SK S :=
  if (sdHon e.act && sdEnabledB h e.act e.ix) = true then
    ((some v, h, .asked e), .inl (.inl (.getKey 0 (sdPid e.act e.ix))))
  else
    ((some v, (sdStepK G v (G.pub v.1) h e).1, .idle),
      .inr (sqPort (sdHon e.act) (sdStepK G v (G.pub v.1) h e).2))

/-- The simulator on an answer of `F_AKE`: it opens the session of `B`, delivers the keys of
`A` and `B` (with the adversary key `g^a`, unused for sessions that are not exposed), handles
the pending event, and after asking for a key outputs the key action with the key of
`F_AKE` on the honest port. -/
noncomputable def sdResume :
    SDSimSt X W SK S → HOut W ⊕ AOut → SDSimSt X W SK S × SDDec X W SK S
  | (some v, h, .open1 e), _ =>
    ((some v, h, .open2 e), .inl (.inl (.newSession 0 1 0 .responder)))
  | (some v, h, .open2 e), _ => ((some v, h, .key1 e), .inl (.inr (.newKey 0 0 (G.pub v.1))))
  | (some v, h, .key1 e), _ => ((some v, h, .key2 e), .inl (.inr (.newKey 0 1 (G.pub v.1))))
  | (some v, h, .key2 e), _ => sdProc G v h e
  | (some v, h, .asked e), o =>
    ((some v, (sdStepK G v (G.pub v.1) h e).1, .idle),
      .inr (.inl (sdStepK G v (dhKeyOf (G.pub v.1) o) h e).2))
  | s, _ => (s, .inr (.inr (false, .empty)))

/-- The simulator on the answer to its last allowed call. -/
noncomputable def sdFinish (s : SDSimSt X W SK S) (o : HOut W ⊕ AOut) :
    SDSimSt X W SK S × (SDOut X W SK S ⊕ SDOut X W SK S) :=
  match sdResume G s o with
  | (s', .inr out) => (s', out)
  | (s', .inl _) => (s', .inr (false, .empty))

/-- The simulator on an outer event: at the first activation it draws two exponents and two
signing keys and opens the session `0` of `A` with peer `1` as initiator; afterwards
`sdProc`. -/
noncomputable def sdStart (s : SDSimSt X W SK S) (e : SDEv X W SK S) :
    SPComp (SDSimSt X W SK S × SDDec X W SK S) :=
  match s.1 with
  | none => SPComp.bind (SPComp.sample X) fun a => SPComp.bind (SPComp.sample X) fun b =>
      SPComp.bind (SPComp.sample SK) fun ka => SPComp.bind (SPComp.sample SK) fun kb =>
        SPComp.pure ((some (a, b, ka, kb), s.2.1, .open1 e),
          .inl (.inl (.newSession 0 0 1 .initiator)))
  | some v => SPComp.pure ((some v, s.2.1, .key2 e), .inl (.inr .idle))

/-- **The simulator** of the signed exchange against `F_AKE`, with at most five calls per
activation. -/
noncomputable def sdSimH :
    MultiHybrid (SDSimSt X W SK S) (SDEv X W SK S) (SDOut X W SK S ⊕ SDOut X W SK S)
      (HEv ⊕ AEv W) (HOut W ⊕ AOut) where
  init := (none, [], .idle)
  fuel := 4
  start := sdStart
  resume s o := SPComp.pure (sdResume G s o)
  finish s o := SPComp.pure (sdFinish G s o)
  start_noFail s e := by
    rcases s with ⟨_ | v, h, g⟩
    · simp only [sdStart]
      exact CatCrypt.Crypto.Assumptions.SPComp.bind_noFail
        (fun h => CatCrypt.Crypto.Assumptions.SPComp.sample_noFail h)
        fun _ => CatCrypt.Crypto.Assumptions.SPComp.bind_noFail
          (fun h => CatCrypt.Crypto.Assumptions.SPComp.sample_noFail h)
          fun _ => CatCrypt.Crypto.Assumptions.SPComp.bind_noFail
            (fun h => CatCrypt.Crypto.Assumptions.SPComp.sample_noFail h)
            fun _ => CatCrypt.Crypto.Assumptions.SPComp.bind_noFail
              (fun h => CatCrypt.Crypto.Assumptions.SPComp.sample_noFail h)
              fun _ => SPComp.pure_noFail _
    · exact SPComp.pure_noFail _
  resume_noFail _ _ := SPComp.pure_noFail _
  finish_noFail _ _ := SPComp.pure_noFail _

omit [DecidableEq W] in
/-- Equal decisions of the simulator are related for its views. -/
theorem sd_stepRel_refl (d : SDDec X W SK S) :
    PubView.StepRel (sqView : PubView (SDEv X W SK S) (SDOut X W SK S ⊕ SDOut X W SK S))
      ((keHonView (K := W)).sum (eqView : PubView (AEv W) AOut)) d d := by
  rcases d with (g | g) | (o | o)
  · exact Sum.LiftRel.inl rfl
  · exact Sum.LiftRel.inr rfl
  · exact Sum.LiftRel.inl trivial
  · exact Sum.LiftRel.inr rfl

omit [DecidableEq W] in
/-- Equal outputs are related for the view of the split interface. -/
theorem sd_sqView_out_refl (o : SDOut X W SK S ⊕ SDOut X W SK S) :
    (sqView : PubView (SDEv X W SK S) (SDOut X W SK S ⊕ SDOut X W SK S)).out o o := by
  rcases o with o | o
  · exact Sum.LiftRel.inl trivial
  · exact Sum.LiftRel.inr rfl

/-- **Opacity of the simulator**: its state and its decisions, up to the honest outputs, are
functions of the public parts of the answers of `F_AKE`. -/
theorem sdSimH_opaque : (sdSimH G).Opaque sqView (keHonView.sum eqView) := by
  refine ⟨Eq, rfl, ?_, ?_, ?_⟩
  · rintro s _ e _ rfl rfl
    refine rHoare_conseq (fun _ _ h => h) ?_ (rHoare_refl _)
    rintro r h r' h' ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, sd_stepRel_refl r.2⟩
  · rintro s _ o o' rfl ho
    refine rHoare_ret fun _ _ hh => ⟨hh, ?_, ?_⟩
    · rcases s with ⟨_ | v, h, _ | e | e | e | e | e⟩ <;> rfl
    · rcases s with ⟨_ | v, h, _ | e | e | e | e | e⟩ <;>
        first
        | exact sd_stepRel_refl _
        | exact Sum.LiftRel.inl (r := fun _ _ => True) (s := Eq) trivial
  · rintro s _ o o' rfl ho
    refine rHoare_ret fun _ _ hh => ⟨hh, ?_, ?_⟩
    · rcases s with ⟨_ | v, h, _ | e | e | e | e | e⟩ <;> rfl
    · rcases s with ⟨_ | v, h, _ | e | e | e | e | e⟩ <;>
        first
        | exact sd_sqView_out_refl _
        | exact Sum.LiftRel.inl (r := fun _ _ => True) (s := Eq) trivial

/-- The simulator as a simulator from `F_AKE` with its view to the split interface of the
signed exchange. -/
noncomputable def sdSim :
    Simulator (SDEv X W SK S) (SDOut X W SK S ⊕ SDOut X W SK S) (HEv ⊕ AEv W) (HOut W ⊕ AOut)
      sqView (keHonView.sum eqView) :=
  Simulator.ofMultiHybrid (sdSimH G) (sdSimH_opaque G)

/-- A step of the computed ideal protocol adds at most one entry to the history. -/
theorem sdStepK_length (v : X × X × SK × SK) (c : W) (h : SDHist X W SK S)
    (e : SDEv X W SK S) : (sdStepK G v c h e).1.length ≤ h.length + 1 := by
  unfold sdStepK
  split <;> simp

/-- `sdProc` adds at most one entry to the history. -/
theorem sdProc_length (v : X × X × SK × SK) (h : SDHist X W SK S) (e : SDEv X W SK S) :
    (sdProc G v h e).1.2.1.length ≤ h.length + 1 := by
  unfold sdProc
  split
  · simp
  · exact sdStepK_length G _ _ h e

/-- `sdResume` adds at most one entry to the history. -/
theorem sdResume_length (s : SDSimSt X W SK S) (o : HOut W ⊕ AOut) :
    (sdResume G s o).1.2.1.length ≤ s.2.1.length + 1 := by
  rcases s with ⟨_ | v, h, _ | e | e | e | e | e⟩
  all_goals first
    | exact sdProc_length G _ h e
    | exact sdStepK_length G _ _ h e
    | simp [sdResume]

/-- `sdFinish` adds at most one entry to the history. -/
theorem sdFinish_length (s : SDSimSt X W SK S) (o : HOut W ⊕ AOut) :
    (sdFinish G s o).1.2.1.length ≤ s.2.1.length + 1 := by
  have := sdResume_length G s o
  unfold sdFinish
  split <;> simp_all

/-! ## The view equality -/

/-- The valuations of the names of the signed exchange are the tuples of their values. -/
def sdNameValEquiv : ((X × X) × (SK × SK)) × W ≃ NameVal (sdNames X W SK) where
  toFun p := sdNameVal (p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2) p.2
  invFun ν := (((ν SDSym.a (), ν SDSym.b ()), (ν SDSym.k false, ν SDSym.k true)), ν SDSym.c ())
  left_inv _ := rfl
  right_inv ν := by
    funext s i
    cases s
    · rfl
    · rfl
    · rfl
    · cases i <;> rfl

omit [DecidableEq W] in
/-- Drawing a valuation of the names is drawing the exponents, the signing keys and the key
element. -/
theorem sd_sample_nameVal_bind {β : Type} (F : NameVal (sdNames X W SK) → SPComp β) :
    SPComp.bind (SPComp.sample (NameVal (sdNames X W SK))) F =
      SPComp.bind (SPComp.sample X) fun a => SPComp.bind (SPComp.sample X) fun b =>
        SPComp.bind (SPComp.sample SK) fun ka => SPComp.bind (SPComp.sample SK) fun kb =>
          SPComp.bind (SPComp.sample W) fun c => F (sdNameVal (a, b, ka, kb) c) := by
  rw [← SPComp.sample_bind_equiv sdNameValEquiv F]
  simp only [SPComp.sample_prod_eq, SPComp.bind_assoc, SPComp.pure_bind]
  rfl

/-- The invariant of the simulator running with `F_AKE` between activations: the initial
state, or drawn values with both sessions `0` of `F_AKE` holding the same key. -/
def SDInv (p : SDSimSt X W SK S × St W) : Prop :=
  (p.1.1 = none ∧ p.1.2.1 = [] ∧ p.1.2.2 = .idle ∧ p.2 = initSt) ∨
    ∃ v k, p.1.1 = some v ∧ p.1.2.2 = .idle ∧ keyOf p.2 (0, 0) = some k ∧
      keyOf p.2 (0, 1) = some k

/-- The state map to the ideal protocol: the valuation with the values of the simulator and
the key of `F_AKE` as `c[()]`, and the history with its outputs recomputed at it. -/
noncomputable def sdMap (p : SDSimSt X W SK S × St W) : SqState (sdFun G) sdActs :=
  match p.1.1 with
  | none => (none, p.1.2.1)
  | some v =>
    (some (sdNameVal v ((keyOf p.2 (0, 0)).getD (G.pub v.1))),
      (sdIdealP G).relog (sdNameVal v ((keyOf p.2 (0, 0)).getD (G.pub v.1))) p.1.2.1)

/-- The state of `F_AKE` after the sessions `0` of `A` and `B` are opened and receive keys,
the adversary key being `k` and the fresh samples `kf`, `kf'`. -/
def sdKeySt (k kf kf' : W) : St W :=
  newKeyStep (newKeyStep (addSession (addSession initSt (0, 0) 1 .initiator) (0, 1) 0 .responder)
    (0, 0) k kf) (0, 1) k kf'

omit [SampleableType W] [DecidableEq W] in
/-- The session of `A` holds the first fresh key. -/
theorem keyOf_sdKeySt_A (k kf kf' : W) : keyOf (sdKeySt k kf kf') (0, 0) = some kf := by
  simp [sdKeySt, keyOf, newKeyStep, addSession, initSt, setRec, newKeyVal, Exposed, Partner,
    Function.update]

omit [SampleableType W] [DecidableEq W] in
/-- The session of `B` holds the key of its partner `A`. -/
theorem keyOf_sdKeySt_B (k kf kf' : W) : keyOf (sdKeySt k kf kf') (0, 1) = some kf := by
  simp [sdKeySt, keyOf, newKeyStep, addSession, initSt, setRec, newKeyVal, Exposed, Partner,
    Function.update]

omit [DecidableEq W] in
/-- No key event is enabled at the empty history. -/
theorem sd_not_key_nil (e : SDEv X W SK S) :
    ¬ (sdHon e.act = true ∧ sdEnabledB ([] : SDHist X W SK S) e.act e.ix = true) := by
  rcases e with ⟨a, i, inp⟩
  cases a <;> simp [sdHon, sdEnabledB, sdDepB]

/-- The step of the simulator running with `F_AKE` at the first activation. -/
theorem sdComp_step_init (e : SDEv X W SK S) :
    ((sdSimH G).withSub (F_AKE (SPComp.sample W))).step ((none, [], .idle), initSt) e =
      SPComp.bind (SPComp.sample X) fun a => SPComp.bind (SPComp.sample X) fun b =>
        SPComp.bind (SPComp.sample SK) fun ka => SPComp.bind (SPComp.sample SK) fun kb =>
          SPComp.bind (SPComp.sample W) fun kf => SPComp.bind (SPComp.sample W) fun kf' =>
            SPComp.pure (((some (a, b, ka, kb),
                (sdStepK G (a, b, ka, kb) (G.pub a) [] e).1, .idle),
                sdKeySt (G.pub a) kf kf'),
              sqPort (sdHon e.act) (sdStepK G (a, b, ka, kb) (G.pub a) [] e).2) := by
  have hp : ∀ v : X × X × SK × SK, sdProc G v [] e =
      ((some v, (sdStepK G v (G.pub v.1) [] e).1, .idle),
        .inr (sqPort (sdHon e.act) (sdStepK G v (G.pub v.1) [] e).2)) := by
    intro v
    have h := sd_not_key_nil e
    simp only [sdProc]
    split_ifs with hh
    · exact absurd (by simpa using hh) h
    · rfl
  simp [MultiHybrid.withSub, MultiHybrid.drive, sdSimH, sdStart, sdResume, hp, F_AKE, F_AKEImp,
    F_AKEImpK, Sys.ofPorts, honSys, honStep, advSysImp, sdKeySt, SPComp.map, SPComp.bind_assoc,
    SPComp.pure_bind]

/-- The step of the simulator running with `F_AKE` after the first activation. -/
theorem sdComp_step_some (v : X × X × SK × SK) (h : SDHist X W SK S) (t : St W) (k : W)
    (hk0 : keyOf t (0, 0) = some k) (hk1 : keyOf t (0, 1) = some k) (e : SDEv X W SK S) :
    ((sdSimH G).withSub (F_AKE (SPComp.sample W))).step ((some v, h, .idle), t) e =
      SPComp.pure (((some v, (sdStepK G v (G.pub v.1) h e).1, .idle), t),
        sqPort (sdHon e.act) (sdStepK G v k h e).2) := by
  by_cases he : sdHon e.act = true ∧ sdEnabledB h e.act e.ix = true
  · have hp : sdProc G v h e = ((some v, h, .asked e), .inl (.inl (.getKey 0 (sdPid e.act e.ix))))
        := by simp [sdProc, he.1, he.2]
    have hpid : keyOf t (0, sdPid e.act e.ix) = some k := by
      rcases e with ⟨a, i, inp⟩
      cases a <;> cases i <;> simp_all [sdPid, sdHon]
    rw [show sdHon e.act = true from he.1]
    simp [MultiHybrid.withSub, MultiHybrid.drive, sdSimH, sdStart, sdResume, hp, F_AKE, F_AKEImp,
      F_AKEImpK, Sys.ofPorts, honSys, honStep, advSysImp, hpid, dhKeyOf, sqPort, SPComp.map,
      SPComp.pure_bind]
  · have hp : sdProc G v h e =
        ((some v, (sdStepK G v (G.pub v.1) h e).1, .idle),
          .inr (sqPort (sdHon e.act) (sdStepK G v (G.pub v.1) h e).2)) := by
      simp only [sdProc]
      split_ifs with hh
      · exact absurd (by simpa using hh) he
      · rfl
    rw [sdStepK_val G v k (G.pub v.1) h e he]
    simp [MultiHybrid.withSub, MultiHybrid.drive, sdSimH, sdStart, sdResume, hp, F_AKE, F_AKEImp,
      F_AKEImpK, Sys.ofPorts, advSysImp, SPComp.map, SPComp.pure_bind]

/-- **The view equality.** The ideal protocol, split at `sdHon`, has the views of the
simulator running with `F_AKE`. -/
theorem sdIdeal_view :
    Indist ((sdIdealP G).sysH sdHon)
      ((sdSim G).withSub (F_AKE (SPComp.sample W))) fun _ _ => 0 := by
  have h := realizes_zero_of_stepMap_on
    ((sdSimH G).withSub (F_AKE (SPComp.sample W)))
    (((sdIdealP G).keyed.lazy (nameDist _)).relabel (sqTag sdHon) sqPort :
      Sys _ (SqEv (sdFun G) sdActs) _) SDInv (sdMap G)
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩) rfl ?_ ?_
  · have hl := Open.realizes_relabel false (sqTag sdHon) sqPort (sdIdealP G).indist_sys_lazy
    intro ζ Z
    have := (hl.trans (UCCoupling.realizes_symm h)) ζ Z
    exact this.trans (le_of_eq (add_zero 0))
  · rintro ⟨⟨vo, l, g⟩, t⟩ e (⟨hv, hl, hg, ht⟩ | ⟨v, k, hv, hg, hk0, hk1⟩)
    · simp only at hv hl hg ht
      subst hv hl hg ht
      refine ⟨((X × X) × (SK × SK)) × W × W,
        SPComp.bind (SPComp.sample X) fun a => SPComp.bind (SPComp.sample X) fun b =>
          SPComp.bind (SPComp.sample SK) fun ka => SPComp.bind (SPComp.sample SK) fun kb =>
            SPComp.bind (SPComp.sample W) fun kf => SPComp.bind (SPComp.sample W) fun kf' =>
              SPComp.pure (((a, b), (ka, kb)), kf, kf'),
        fun p => (((some (p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2),
            (sdStepK G (p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2) (G.pub p.1.1.1) [] e).1, .idle),
            sdKeySt (G.pub p.1.1.1) p.2.1 p.2.2),
          sqPort (sdHon e.act)
            (sdStepK G (p.1.1.1, p.1.1.2, p.1.2.1, p.1.2.2) (G.pub p.1.1.1) [] e).2), ?_,
        fun p => Or.inr ⟨_, p.2.1, rfl, rfl, keyOf_sdKeySt_A _ _ _, keyOf_sdKeySt_B _ _ _⟩⟩
      rw [sdComp_step_init G]
      simp [SPComp.bind_assoc, SPComp.pure_bind]
    · simp only at hv hg
      subst hv hg
      refine ⟨Unit, SPComp.pure (),
        fun _ => (((some v, (sdStepK G v (G.pub v.1) l e).1, .idle), t),
          sqPort (sdHon e.act) (sdStepK G v k l e).2),
        ?_, fun _ => Or.inr ⟨v, k, rfl, rfl, hk0, hk1⟩⟩
      rw [sdComp_step_some G v l t k hk0 hk1]
      simp [SPComp.pure_bind]
  · rintro ⟨⟨vo, l, g⟩, t⟩ e (⟨hv, hl, hg, ht⟩ | ⟨v, k, hv, hg, hk0, hk1⟩)
    · simp only at hv hl hg ht
      subst hv hl hg ht
      rw [sdComp_step_init G]
      rw [show sdMap G ((none, [], .idle), initSt) = (none, []) from rfl]
      simp only [Sys.relabel, sqTag, KeyedSys.lazy, KeyedSys.lazyStep, SqProto.keyed, nameDist,
        ofPMF_uniformFintype, sampleFrom_uniform, ite_true, SPComp.pure_bind]
      conv_rhs => rw [sd_sample_nameVal_bind]
      simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
      congr 1; funext a; congr 1; funext b; congr 1; funext ka; congr 1; funext kb
      congr 1; funext kf
      simp only [sdMap, keyOf_sdKeySt_A, Option.getD_some, dead_sample]
      rw [sdRelog_stepK G, ← sdStepK_eq G]
      simp only [SqProto.relog, List.map_nil]
      rw [sdStepK_val G _ kf (G.pub a) [] e (sd_not_key_nil e)]
    · simp only at hv hg
      subst hv hg
      rw [sdComp_step_some G v l t k hk0 hk1]
      simp only [sdMap, hk0, Option.getD_some, Sys.relabel, sqTag, KeyedSys.lazy,
        KeyedSys.lazyStep, SqProto.keyed, SPComp.map, SPComp.pure_bind]
      rw [sdRelog_stepK G, ← sdStepK_eq G, sdStepK_relog_snd G]

end Simulator

/-! ## Realization of `F_AKE` -/

open FAKE in
open Classical in
/-- **The signed Diffie-Hellman exchange realizes `F_AKE`** (genuine UC).

* Ideal functionality: `F_AKE (SPComp.sample W)`, core's authenticated multi-session key
  exchange with uniform keys in `W` (no `impersonate`).
* Real world: the signed exchange `sdReal G` (each party outputs its share signed together
  with its peer's identity, and outputs the key `Y^x` of an input `⟨Y, τ⟩` whose signature
  verifies under its peer's public key), with the keys on the honest port and the public keys
  and signed shares on the adversary port (`SqProto.sysH sdHon`).
* Simulator: `sdSim G`, which draws its own exponents and signing keys, answers the public
  keys, the signed shares and the parties' tests from them, opens one session per party with
  `F_AKE`, has their keys delivered, and forwards the key of `F_AKE` on the honest port; its
  adversary outputs do not depend on the keys (`sdSimH_opaque`).

The bound, at the environment reduced by the port relabelling, is the sum over the two signing
keys of the EUF-CMA advantage of `eufSigRed` against the scheme of the signature spot, plus the
DDH advantage of `ddhRed` against `expDDH X G.priv G.pub G.ecdh`. The hypothesis `hcomm` is the
correctness of the Diffie-Hellman function: both parties compute the same shared value. -/
theorem sdReal_realizesSim_FAKE [DecidableEq W] (G : SDPrims X W SK S)
    (hcomm : ∀ x y, G.ecdh (G.priv y) (G.pub x) = G.ecdh (G.priv x) (G.pub y)) :
    RealizesSim ((sdReal G).sysH sdHon) (F_AKE (SPComp.sample W)) (sdSim G)
      (sqPortBound sdHon fun _ Z =>
        (∑ i₀ : Bool, eufcmaAdvantage (sdSig G).sch.toSigScheme
          (toEUFAdversary ((sdReal G).eufSigRed (sdSig G) i₀ Z))) +
        DDH_Advantage (expDDH X G.priv G.pub G.ecdh) (ddhRed (sdHonest G) (sdDH G) Sum.inl Z)) := by
  have h1 := sdReal_equiv_ideal G hcomm
  have h2 := sdIdeal_view G
  exact SqProto.realizesSim_of_indist (F := sdFun G) (A := sdActs) (P := sdReal G)
    (Q := sdIdealP G) sdHon (sdSim G) (F_AKE (SPComp.sample W)) h1 h2

end Examples.SignedDH

end CatCrypt.Crypto.SquirrelLogic

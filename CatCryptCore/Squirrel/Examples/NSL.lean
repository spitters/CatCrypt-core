/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Games.CCA2Multi
public import CatCryptCore.Squirrel.Structural

/-!
# Needham-Schroeder-Lowe: encrypted messages replaced by lengths

The protocol of Needham, Schroeder and Lowe in the bi-system of the Squirrel development
`crypto-usenix-26/nsl.sp`, one session of each role over a public-key scheme `S`:

```
A → B : enc(make1(nA, pkA), r1, pkB)
B → A : enc(make2(nA, nB, pkB), r2, pkA)
A → B : enc(make3(nB, nA), r3, pkB)
```

The protocol is parametric in the plaintext of each message: `nsl b₁ b₂ b₃` has the real
plaintext of message `k` when `b_k = true` and the length constant `len_k` otherwise. As in the
Squirrel file, a role that receives the challenge ciphertext of its peer does not decrypt it, and
continues with the known plaintext, and Alice outputs `⟨nA, nB⟩` when the protocol completes.

This is the closest form of Squirrel's statement that the protocol syntax `SqProto` expresses: a
term of `SqProto` reads the input of its own action and no earlier input, so Alice's intended
peer `pk`, an input of her first action in the Squirrel file, is the public key of Bob here, and
the branch for a dishonest peer is absent.

The equivalence of the real protocol and the protocol with all lengths is two steps of the
`crypto` rule at the multi-challenge IND-CCA2 equivalence `ccamEquiv`, one per key pair: messages
`2` under `pkA`, then messages `1` and `3` under `pkB`, as `equiv_left` and `equiv_right` of the
Squirrel file. The simulators call each challenge wherever the protocol term mentions it: the
oracle answers a repeated challenge with the same ciphertext, which is what Squirrel's memoizing
simulator provides. Each simulator computes its values against the typed side `ccamTypedSide`, and
its raw form deduces the protocol against the raw side `ccamSide` at the call bound of its budget
(`SimProto.ccam_deduces`).

## Main results

* `nNames`, `nFun`, `nsl` — the names, the function signature over `S` and the protocol.
* `simA`, `simA_deduces` — the simulator of the step on the key of Alice and the deduction of its
  raw form.
* `simB`, `simB_deduces` — the simulator of the step on the key of Bob and the deduction of its
  raw form.
* `nsl_lengths` — the real protocol and the protocol with lengths are equivalent with bound the
  sum of the IND-CCA oracle advantages of the hybrid reductions `ccaHybRed` at the reductions
  through `ccamFilter` of the two environments' reductions.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.NSL

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.PKE.Games
open scoped ENNReal

/-! ## Names and function symbols -/

/-- Name symbols: the key seeds, the coins of the message to Alice, the coins of the messages to
Bob, the coins of the encryptions on adversary-controlled data, and the nonces. -/
inductive NSym
  | sk
  | rA
  | rB
  | rr
  | n
  deriving DecidableEq

/-- The five name symbols. -/
instance NSym.fintype : Fintype NSym :=
  ⟨{.sk, .rA, .rB, .rr, .n}, fun x => by cases x <;> simp⟩

/-- Index types: `false` for Alice and `true` for Bob at the seeds and the nonces; one slot of
coins for the message to Alice, two for the messages to Bob; `false` for the third message and
`true` for the second at the coins on adversary-controlled data. -/
abbrev nIdx : NSym → Type
  | .sk => Bool
  | .rA => Fin 1
  | .rB => Fin 2
  | .rr => Bool
  | .n => Bool

/-- Value types. -/
abbrev nVal (V R Nn : Type) : NSym → Type
  | .sk => V
  | .rA => R
  | .rB => R
  | .rr => R
  | .n => Nn

/-- The index types are finite. -/
instance nIdx.fintype (s : NSym) : Fintype (nIdx s) := by
  cases s <;> infer_instance

/-- The index types have decidable equality. -/
instance nIdx.decEq (s : NSym) : DecidableEq (nIdx s) := by
  cases s <;> infer_instance

variable {V R Nn PK SK : Type} [Fintype V] [Nonempty V] [Fintype R] [Nonempty R] [Fintype Nn]
  [Nonempty Nn]

/-- The value types are finite. -/
instance nVal.fintype (s : NSym) : Fintype (nVal V R Nn s) := by
  cases s <;> infer_instance

/-- The value types are inhabited. -/
instance nVal.nonempty (s : NSym) : Nonempty (nVal V R Nn s) := by
  cases s <;> infer_instance

variable (V R Nn) in
/-- The names of one session of each role. -/
noncomputable abbrev nNames : NameSig where
  Sym := NSym
  Idx := nIdx
  Val := nVal V R Nn

/-- Data of the messages: public keys and the three length constants. -/
inductive NDat (PK : Type)
  /-- A public key. -/
  | pk (p : PK)
  /-- The length constant of a message. -/
  | len (i : Fin 3)

/-- Function symbols: the public key of a seed, the formatting functions of the messages and
the tag check. -/
inductive NFn
  | fpk
  | make1
  | make2
  | make3
  | get1na
  | get1id
  | get2na
  | get2nb
  | get2id
  | tag1

/-- Hash symbols: encryption `enc(m, ⟨pk, r⟩)` and decryption `dec(c, sk)`. -/
inductive NHs
  | enc
  | dec

variable (V R Nn PK) in
/-- The messages of the protocol. -/
abbrev NMsg := Msg (nNames V R Nn) (NDat PK)

variable (V R Nn) in
/-- The function signature over the scheme `S` with key generation `kg` of a seed: `fpk(sk[v])`
is the public key of `kg v`; encryption and decryption are those of `S`; the formatting
functions and the tag check are the arbitrary functions `op`. -/
noncomputable abbrev nFun (S : Scheme PK SK (NMsg V R Nn PK) (NMsg V R Nn PK) R)
    (kg : V → PK × SK) (op : NFn → NMsg V R Nn PK → NMsg V R Nn PK) :
    FunSig (nNames V R Nn) where
  D := NDat PK
  Fn := NFn
  Hs := NHs
  fn f x := match f, x with
    | .fpk, .name NSym.sk v => .dat (.pk (kg v).1)
    | .fpk, _ => .empty
    | f, x => op f x
  hash h x y := match h, x, y with
    | .enc, x, .pair (.dat (.pk p)) (.name NSym.rA w) => S.enc p x w
    | .enc, x, .pair (.dat (.pk p)) (.name NSym.rB w) => S.enc p x w
    | .enc, x, .pair (.dat (.pk p)) (.name NSym.rr w) => S.enc p x w
    | .enc, _, _ => .empty
    | .dec, c, .name NSym.sk v => (S.dec (kg v).2 c).getD .empty
    | .dec, _, _ => .empty

/-! ## The protocol -/

section Protocol

variable (S : Scheme PK SK (NMsg V R Nn PK) (NMsg V R Nn PK) R) (kg : V → PK × SK)
  (op : NFn → NMsg V R Nn PK → NMsg V R Nn PK)

/-- The actions: publication of the public keys, the two steps of Alice and the step of Bob. -/
inductive NAct
  | pub
  | a1
  | a2
  | b
  deriving DecidableEq

/-- The four actions. -/
instance NAct.fintype : Fintype NAct :=
  ⟨{.pub, .a1, .a2, .b}, fun x => by cases x <;> simp⟩

/-- One instance of each action. -/
abbrev nActs : ActSig where
  Act := NAct
  Ix _ := Unit

/-- Terms of the protocol. -/
abbrev NTm := STm (nNames V R Nn) (nFun V R Nn S kg op) Empty

/-- The public key of Alice (`false`) or Bob (`true`). -/
def pkT (i : Bool) : NTm S kg op := .fn .fpk (.name NSym.sk i)

/-- The nonce of Alice (`false`) or Bob (`true`). -/
def nT (i : Bool) : NTm S kg op := .name NSym.n i

/-- The encryption `enc(m, ⟨pk, r⟩)`. -/
def encT (m r pk : NTm S kg op) : NTm S kg op := .hash .enc m (.pair pk r)

/-- The decryption of `x` with the key seed of Alice (`false`) or Bob (`true`). -/
def decT (i : Bool) (x : NTm S kg op) : NTm S kg op := .hash .dec x (.name NSym.sk i)

/-- The term of value the empty message. -/
def emptyT : NTm S kg op := .fst (.bool false)

/-- The plaintext of the first message. -/
def make1T : NTm S kg op := .fn .make1 (.pair (nT S kg op false) (pkT S kg op false))

/-- The plaintext of the second message. -/
def make2T : NTm S kg op :=
  .fn .make2 (.pair (nT S kg op false) (.pair (nT S kg op true) (pkT S kg op true)))

/-- The plaintext of the third message. -/
def make3T : NTm S kg op := .fn .make3 (.pair (nT S kg op true) (nT S kg op false))

/-- The first message, of real plaintext when `b` holds and of length constant otherwise. -/
def msg1 (b : Bool) : NTm S kg op :=
  encT S kg op (if b then make1T S kg op else .cst (.len 0)) (.name NSym.rB 0) (pkT S kg op true)

/-- The second message. -/
def msg2 (b : Bool) : NTm S kg op :=
  encT S kg op (if b then make2T S kg op else .cst (.len 1)) (.name NSym.rA 0) (pkT S kg op false)

/-- The third message. -/
def msg3 (b : Bool) : NTm S kg op :=
  encT S kg op (if b then make3T S kg op else .cst (.len 2)) (.name NSym.rB 1) (pkT S kg op true)

/-- The output of Alice's second step on the input `x`: on the second message, the third message
and the pair of nonces; otherwise the checks of the decryption of `x`, the encryption of the
third message with the decrypted nonce and the pair of nonces. -/
def a2Out (b₂ b₃ : Bool) : NTm S kg op :=
  .ite (.eq .input (msg2 S kg op b₂))
    (.pair (msg3 S kg op b₃) (.pair (nT S kg op false) (nT S kg op true)))
    (.ite (.eq (.fn .get2na (decT S kg op false .input)) (nT S kg op false))
      (.ite (.eq (.fn .get2id (decT S kg op false .input)) (pkT S kg op true))
        (.pair
          (encT S kg op (.fn .make3 (.pair (.fn .get2nb (decT S kg op false .input))
            (nT S kg op false))) (.name NSym.rr false) (pkT S kg op true))
          (.pair (nT S kg op false) (nT S kg op true)))
        (emptyT S kg op))
      (emptyT S kg op))

/-- The output of Bob on the input `x`: on the first message, the second message; on the third
message, the empty message; otherwise the reply to the decryption of `x` when its tag checks. -/
def bOut (b₁ b₂ b₃ : Bool) : NTm S kg op :=
  .ite (.eq .input (msg1 S kg op b₁)) (msg2 S kg op b₂)
    (.ite (.eq .input (msg3 S kg op b₃)) (emptyT S kg op)
      (.ite (.fn .tag1 (decT S kg op true .input))
        (encT S kg op (.fn .make2 (.pair (.fn .get1na (decT S kg op true .input))
            (.pair (nT S kg op true) (pkT S kg op true))))
          (.name NSym.rr true) (.fn .get1id (decT S kg op true .input)))
        (emptyT S kg op)))

/-- **The protocol** with real (`true`) or length (`false`) plaintexts of the three messages. -/
def nsl (b₁ b₂ b₃ : Bool) : SqProto (nNames V R Nn) (nFun V R Nn S kg op) nActs where
  cond _ _ := .bool true
  out a _ := match a with
    | .pub => .pair (pkT S kg op false) (pkT S kg op true)
    | .a1 => msg1 S kg op b₁
    | .a2 => a2Out S kg op b₂ b₃
    | .b => bOut S kg op b₁ b₂ b₃
  dep a _ c _ := match a, c with
    | .a1, .pub => true
    | .b, .pub => true
    | .a2, .a1 => true
    | _, _ => false

/-! ## Comparisons with the input -/

section Compare

variable {N : NameSig} {F : FunSig N} {I : GameIface N F} {A : ActSig}

open Classical in
/-- The Boolean `input = t` of a protocol term is true when the input equals the value of `t`. -/
theorem eval_eq_input (t : STm N F Empty) (ν : NameVal N) (inp : SqMsg F) (ρ : Empty → SqMsg F) :
    ((STm.eq .input t).eval ν inp ρ).isTrue = true ↔ inp = t.eval ν inp ρ :=
  decide_eq_true_iff

open Classical in
/-- The Boolean `input = d` of a simulator term is true when the input equals the value of `d`. -/
theorem val_eq_input (S' : EquivSide I) (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F)
    (env : List (SqMsg F)) (d : DTm I A) :
    ((DTm.eq .input d).val S' ν h inp env).isTrue = true ↔ inp = d.val S' ν h inp env :=
  decide_eq_true_iff

open Classical in
/-- The Booleans `t = u` of a protocol term and `d = e` of a simulator term agree when the
compared values agree. -/
theorem eq_val_congr (S' : EquivSide I) (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F)
    (env : List (SqMsg F)) (ρ : Empty → SqMsg F) {t u : STm N F Empty} {d e : DTm I A}
    (ht : t.eval ν inp ρ = d.val S' ν h inp env) (hu : u.eval ν inp ρ = e.val S' ν h inp env) :
    ((STm.eq t u).eval ν inp ρ).isTrue = true ↔ ((DTm.eq d e).val S' ν h inp env).isTrue = true :=
  decide_eq_true_iff.trans ((by rw [ht, hu] : _ ↔ _).trans decide_eq_true_iff.symm)

/-- An `ite` of a protocol term and an `ite` of a simulator term have equal values when their
conditions agree and their branches have equal values. -/
theorem ite_val_congr (S' : EquivSide I) (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F)
    (env : List (SqMsg F)) (ρ : Empty → SqMsg F) {cL tL eL : STm N F Empty} {cD tD eD : DTm I A}
    (hc : (cL.eval ν inp ρ).isTrue = true ↔ (cD.val S' ν h inp env).isTrue = true)
    (ht : (cL.eval ν inp ρ).isTrue = true → tL.eval ν inp ρ = tD.val S' ν h inp env)
    (he : ¬ (cL.eval ν inp ρ).isTrue = true → eL.eval ν inp ρ = eD.val S' ν h inp env) :
    (STm.ite cL tL eL).eval ν inp ρ = (DTm.ite cD tD eD).val S' ν h inp env := by
  rw [STm.eval, DTm.val]
  by_cases hcL : (cL.eval ν inp ρ).isTrue = true
  · rw [ite_eq_left hcL, ite_eq_left (hc.1 hcL), ht hcL]
  · rw [ite_eq_right hcL, ite_eq_right (mt hc.2 hcL), he hcL]

end Compare

/-! ## The step on the key of Bob -/

/-- The message of a public key. -/
def pkMsg (p : PK) : NMsg V R Nn PK := .dat (.pk p)

/-- The message of a decryption result: the plaintext, or the empty message on a failure. -/
def decMsg (o : Option (NMsg V R Nn PK)) : NMsg V R Nn PK := o.getD .empty

/-- The encryption shapes of the key of Bob: the slots are the coins of the messages `1` and
`3`. -/
noncomputable abbrev spotB : CCAMSpot (nNames V R Nn) (nFun V R Nn S kg op) :=
  ⟨.fpk, .dec, .enc, NSym.sk, true, NSym.rB⟩

/-- The interface of the step on the key of Bob. -/
noncomputable abbrev IB : GameIface (nNames V R Nn) (nFun V R Nn S kg op) :=
  ccamIface (N := nNames V R Nn) (F := nFun V R Nn S kg op) NSym.rB pkMsg decMsg

/-- The simulator terms of the step on the key of Bob. -/
abbrev DB := DTm (IB S kg op) nActs

/-- The typed side of the step on the key of Bob, at which the simulator computes its values. -/
noncomputable abbrev sideB (b : Bool) :=
  ccamTypedSide (spotB S kg op) (by simp) S kg pkMsg decMsg (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) b

/-- The public key of Alice, computed. -/
def pkAB : DB S kg op := .fn .fpk (.name NSym.sk false)

/-- The public key of Bob, by a call. -/
def pkBB : DB S kg op := .call CCAMOrc.pk () Fin.elim0

/-- The nonce of Alice (`false`) or Bob (`true`). -/
def nB (i : Bool) : DB S kg op := .name NSym.n i

/-- The plaintext of the first message. -/
def m1B : DB S kg op := .fn .make1 (.pair (nB S kg op false) (pkAB S kg op))

/-- The plaintext of the third message. -/
def m3B : DB S kg op := .fn .make3 (.pair (nB S kg op true) (nB S kg op false))

/-- The challenge of the first message. -/
def chal1B : DB S kg op := .call CCAMOrc.chal (0 : Fin 2) ![m1B S kg op, .cst (.len 0)]

/-- The challenge of the third message. -/
def chal3B : DB S kg op := .call CCAMOrc.chal (1 : Fin 2) ![m3B S kg op, .cst (.len 2)]

/-- The decryption of the input with the key of Bob, both challenges logged. -/
noncomputable def decBB : DB S kg op :=
  .call CCAMOrc.dec (fun _ => true)
    (decArgs (N := nNames V R Nn) (α := DB S kg op) NSym.rB .input ![m1B S kg op, m3B S kg op]
      ![.cst (.len 0), .cst (.len 2)])

/-- The second message with its length plaintext, computed. -/
def msg2B : DB S kg op := .hash .enc (.cst (.len 1)) (.pair (pkAB S kg op) (.name NSym.rA 0))

/-- The decryption of the input with the key of Alice, computed. -/
def decAB : DB S kg op := .hash .dec .input (.name NSym.sk false)

/-- The empty message. -/
def emptyB : DB S kg op := .fst (.bool false)

/-- **The simulator of the step on the key of Bob**: the public key of Bob, the challenges of
the messages `1` and `3` and the decryptions with the key of Bob are calls; the rest is computed
from the names of the simulator. -/
noncomputable def simB : SimProto (IB S kg op) nActs where
  cond _ _ := .bool true
  out a _ := match a with
    | .pub => .pair (pkAB S kg op) (pkBB S kg op)
    | .a1 => chal1B S kg op
    | .a2 =>
      .ite (.eq .input (msg2B S kg op))
        (.pair (chal3B S kg op) (.pair (nB S kg op false) (nB S kg op true)))
        (.ite (.eq (.fn .get2na (decAB S kg op)) (nB S kg op false))
          (.ite (.eq (.fn .get2id (decAB S kg op)) (pkBB S kg op))
            (.pair
              (.hash .enc (.fn .make3 (.pair (.fn .get2nb (decAB S kg op)) (nB S kg op false)))
                (.pair (pkBB S kg op) (.name NSym.rr false)))
              (.pair (nB S kg op false) (nB S kg op true)))
            (emptyB S kg op))
          (emptyB S kg op))
    | .b =>
      .ite (.eq .input (chal1B S kg op)) (msg2B S kg op)
        (.ite (.eq .input (chal3B S kg op)) (emptyB S kg op)
          (.ite (.fn .tag1 (decBB S kg op))
            (.hash .enc (.fn .make2 (.pair (.fn .get1na (decBB S kg op))
                (.pair (nB S kg op true) (pkBB S kg op))))
              (.pair (.fn .get1id (decBB S kg op)) (.name NSym.rr true)))
            (emptyB S kg op)))
  dep := (nsl (V := V) (R := R) (Nn := Nn) S kg op true true true).dep

/-- The raw side of the step on the key of Bob at the call bound of `simB`. -/
noncomputable abbrev rawSideB (b : Bool) :=
  ccamSide (spotB S kg op) (by simp) b (simB S kg op).budget

/-- The equivalence of the step on the key of Bob at the call bound of `simB`. -/
noncomputable abbrev equivB :=
  ccamEquiv (spotB S kg op) (by simp) (simB S kg op).budget

/-- The messages logged at the slots of the step on the key of Bob, at the valuation `ν`. -/
noncomputable def canonB (ν : NameVal (nNames V R Nn)) :
    Fin 2 → NMsg V R Nn PK × NMsg V R Nn PK :=
  ![((make1T S kg op).eval ν .empty Empty.elim, .dat (.len 0)),
    ((make3T S kg op).eval ν .empty Empty.elim, .dat (.len 2))]

/-- A log whose slots are free or hold the messages of `canonB`. -/
def CanonB (ν : NameVal (nNames V R Nn))
    (s : Fin 2 → Option (NMsg V R Nn PK × NMsg V R Nn PK)) : Prop :=
  ∀ j, s j = none ∨ s j = some (canonB S kg op ν j)

/-- Logging the canonical messages of a slot keeps the log canonical. -/
theorem CanonB.update {ν : NameVal (nNames V R Nn)}
    {s : Fin 2 → Option (NMsg V R Nn PK × NMsg V R Nn PK)} (hs : CanonB S kg op ν s) (j : Fin 2) :
    CanonB S kg op ν (Function.update s j (some (canonB S kg op ν j))) := by
  intro j'
  by_cases hj : j' = j
  · subst hj
    simp
  · simpa [Function.update_of_ne hj] using hs j'

section ValueLemmas

variable (b : Bool) (ν : NameVal (nNames V R Nn))
  (h : SqHist (nFun V R Nn S kg op) nActs) (inp : SqMsg (nFun V R Nn S kg op))
  (env : List (SqMsg (nFun V R Nn S kg op)))
  (s : Fin 2 → Option (NMsg V R Nn PK × NMsg V R Nn PK))

/-- The value of the challenge of the first message on the side `b`. -/
theorem val_chal1B :
    (chal1B S kg op).val (sideB S kg op b) ν h inp env =
      (msg1 S kg op b).eval ν inp Empty.elim := by
  refine (val_call_chal (spotB S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp env 0 _ _).trans ?_
  cases b <;> rfl

/-- The value of the challenge of the third message on the side `b`. -/
theorem val_chal3B :
    (chal3B S kg op).val (sideB S kg op b) ν h inp env =
      (msg3 S kg op b).eval ν inp Empty.elim := by
  refine (val_call_chal (spotB S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp env 1 _ _).trans ?_
  cases b <;> rfl

/-- The challenge of the first message logs its messages. -/
theorem post_chal1B :
    (chal1B S kg op).post (sideB S kg op b) ν h inp env s =
      Function.update s 0 (some (canonB S kg op ν 0)) :=
  post_call_chal (spotB S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp env 0 (m1B S kg op)
    (.cst (.len 0)) rfl rfl s

/-- The challenge of the third message logs its messages. -/
theorem post_chal3B :
    (chal3B S kg op).post (sideB S kg op b) ν h inp env s =
      Function.update s 1 (some (canonB S kg op ν 1)) :=
  post_call_chal (spotB S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp env 1 (m3B S kg op)
    (.cst (.len 2)) rfl rfl s

/-- The challenge of the first message meets its precondition at a canonical log. -/
theorem pre_chal1B (hs : CanonB S kg op ν s) :
    (chal1B S kg op).Pre (sideB S kg op b) ν h inp env s :=
  (pre_call_chal (spotB S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp env 0 (m1B S kg op)
    (.cst (.len 0)) rfl rfl s).2 (hs 0)

/-- The challenge of the third message meets its precondition at a canonical log. -/
theorem pre_chal3B (hs : CanonB S kg op ν s) :
    (chal3B S kg op).Pre (sideB S kg op b) ν h inp env s :=
  (pre_call_chal (spotB S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp env 1 (m3B S kg op)
    (.cst (.len 2)) rfl rfl s).2 (hs 1)

/-- The decryption with the key of Bob leaves the log. -/
theorem post_decBB :
    (decBB S kg op).post (sideB S kg op b) ν h inp env s = s :=
  post_call_dec (spotB S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp env _ _ _ _ rfl
    (by intro j; fin_cases j <;> rfl) (by intro j; fin_cases j <;> rfl) s

/-- The decryption with the key of Bob meets its precondition once both challenges are logged. -/
theorem pre_decBB (h0 : s 0 = some (canonB S kg op ν 0)) (h1 : s 1 = some (canonB S kg op ν 1)) :
    (decBB S kg op).Pre (sideB S kg op b) ν h inp env s :=
  (pre_call_dec (spotB S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp env _ _ _ _ rfl
    (by intro j; fin_cases j <;> rfl) (by intro j; fin_cases j <;> rfl) s).2 (by
      intro j
      fin_cases j
      · exact h0
      · exact h1)

/-- The decryption of an input other than the two challenge ciphertexts is the decryption with
the key of Bob. -/
theorem val_decBB (h0 : inp ≠ (msg1 S kg op b).eval ν inp Empty.elim)
    (h1 : inp ≠ (msg3 S kg op b).eval ν inp Empty.elim) :
    (decBB S kg op).val (sideB S kg op b) ν h inp env =
      (decT S kg op true .input).eval ν inp Empty.elim := by
  refine val_call_dec (spotB S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp env _ _ _ _ ?_
  intro j _
  fin_cases j
  · cases b
    · exact h0
    · exact h0
  · cases b
    · exact h1
    · exact h1

/-- A term that only calls the public key leaves the log. -/
theorem postOK (t : DB S kg op) (ht : t.OnlyPk) :
    t.post (sideB S kg op b) ν h inp env s = s :=
  post_of_onlyPk (spotB S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp t ht env s

/-- A term that only calls the public key has no precondition. -/
theorem preOK (t : DB S kg op) (ht : t.OnlyPk) :
    t.Pre (sideB S kg op b) ν h inp env s :=
  pre_of_onlyPk (spotB S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp t ht env s

/-- The nonces leave the log. -/
theorem post_nB (i : Bool) : (nB S kg op i).post (sideB S kg op b) ν h inp env s = s :=
  postOK S kg op b ν h inp env s _ trivial

/-- The nonces have no precondition. -/
theorem pre_nB (i : Bool) : (nB S kg op i).Pre (sideB S kg op b) ν h inp env s :=
  preOK S kg op b ν h inp env s _ trivial

/-- The call of the public key leaves the log. -/
theorem post_pkBB : (pkBB S kg op).post (sideB S kg op b) ν h inp env s = s :=
  postOK S kg op b ν h inp env s _ rfl

/-- The call of the public key has no precondition. -/
theorem pre_pkBB : (pkBB S kg op).Pre (sideB S kg op b) ν h inp env s :=
  preOK S kg op b ν h inp env s _ rfl

/-- The simulator meets the precondition of its output at every canonical log. -/
theorem simB_pre_out (a : NAct) (i : Unit) (hs : CanonB S kg op ν s) :
    ((simB S kg op).out a i).Pre (sideB S kg op b) ν h inp [] s := by
  cases a with
  | pub => exact preOK S kg op b ν h inp [] s _ (by simp [simB, DTm.OnlyPk, pkAB, pkBB])
  | a1 => exact pre_chal1B S kg op b ν h inp [] s hs
  | a2 =>
    dsimp only [simB]
    rw [DTm.Pre, postOK S kg op b ν h inp [] s _ (by simp [DTm.OnlyPk, msg2B, pkAB])]
    refine ⟨preOK S kg op b ν h inp [] s _ (by simp [DTm.OnlyPk, msg2B, pkAB]), ?_⟩
    split
    · rw [DTm.Pre]
      exact ⟨pre_chal3B S kg op b ν h inp [] s hs,
        preOK S kg op b ν h inp [] _ _ (by simp [DTm.OnlyPk, nB])⟩
    · exact preOK S kg op b ν h inp [] s _
        (by simp [DTm.OnlyPk, nB, decAB, emptyB, pkBB])
  | b =>
    dsimp only [simB]
    rw [DTm.Pre]
    have hp1 : (DTm.eq DTm.input (chal1B S kg op) : DB S kg op).Pre (sideB S kg op b) ν h inp []
        s := And.intro trivial (pre_chal1B S kg op b ν h inp [] s hs)
    have hq1 : (DTm.eq DTm.input (chal1B S kg op) : DB S kg op).post (sideB S kg op b) ν h inp [] s
        = Function.update s 0 (some (canonB S kg op ν 0)) := post_chal1B S kg op b ν h inp [] s
    rw [hq1]
    refine ⟨hp1, ?_⟩
    have hC1 := hs.update S kg op 0
    generalize hs1 : Function.update s 0 (some (canonB S kg op ν 0)) = s1 at hC1 ⊢
    have h10 : s1 0 = some (canonB S kg op ν 0) := by rw [← hs1]; simp
    split
    · exact preOK S kg op b ν h inp [] s1 _ (by simp [DTm.OnlyPk, msg2B, pkAB])
    · rw [DTm.Pre]
      have hp3 : (DTm.eq DTm.input (chal3B S kg op) : DB S kg op).Pre (sideB S kg op b) ν h inp []
          s1 := And.intro trivial (pre_chal3B S kg op b ν h inp [] s1 hC1)
      have hq3 : (DTm.eq DTm.input (chal3B S kg op) : DB S kg op).post (sideB S kg op b) ν h inp []
          s1 = Function.update s1 1 (some (canonB S kg op ν 1)) :=
        post_chal3B S kg op b ν h inp [] s1
      rw [hq3]
      refine ⟨hp3, ?_⟩
      have h20 : (Function.update s1 1 (some (canonB S kg op ν 1))) 0 =
          some (canonB S kg op ν 0) := by simp [h10]
      have h21 : (Function.update s1 1 (some (canonB S kg op ν 1))) 1 =
          some (canonB S kg op ν 1) := by simp
      generalize Function.update s1 1 (some (canonB S kg op ν 1)) = s2 at h20 h21 ⊢
      split
      · exact preOK S kg op b ν h inp [] s2 _ (by simp [DTm.OnlyPk, emptyB])
      · have hd : (decBB S kg op).Pre (sideB S kg op b) ν h inp [] s2 :=
          pre_decBB S kg op b ν h inp [] s2 h20 h21
        rw [DTm.Pre]
        have hq : (DTm.fn NFn.tag1 (decBB S kg op) : DB S kg op).post (sideB S kg op b) ν h inp []
            s2 = s2 := post_decBB S kg op b ν h inp [] s2
        rw [hq]
        refine ⟨hd, ?_⟩
        split
        · simp only [DTm.Pre, DTm.post, post_decBB, post_nB, post_pkBB, pre_nB, pre_pkBB, hd,
            and_self]
        · exact preOK S kg op b ν h inp [] s2 _ (by simp [DTm.OnlyPk, emptyB])

/-- The simulator keeps a canonical log canonical. -/
theorem simB_post_out (a : NAct) (i : Unit) (hs : CanonB S kg op ν s) :
    CanonB S kg op ν (((simB S kg op).out a i).post (sideB S kg op b) ν h inp [] s) := by
  cases a with
  | pub =>
    rw [postOK S kg op b ν h inp [] s _ (by simp [simB, DTm.OnlyPk, pkAB, pkBB])]
    exact hs
  | a1 =>
    change CanonB S kg op ν ((chal1B S kg op).post (sideB S kg op b) ν h inp [] s)
    rw [post_chal1B]
    exact hs.update S kg op 0
  | a2 =>
    dsimp only [simB]
    rw [DTm.post, postOK S kg op b ν h inp [] s _ (by simp [DTm.OnlyPk, msg2B, pkAB])]
    split
    · rw [DTm.post, postOK S kg op b ν h inp [] _ _ (by simp [DTm.OnlyPk, nB]), post_chal3B]
      exact hs.update S kg op 1
    · rw [postOK S kg op b ν h inp [] s _ (by simp [DTm.OnlyPk, nB, decAB, emptyB, pkBB])]
      exact hs
  | b =>
    dsimp only [simB]
    rw [DTm.post]
    have hq1 : (DTm.eq DTm.input (chal1B S kg op) : DB S kg op).post (sideB S kg op b) ν h inp [] s
        = Function.update s 0 (some (canonB S kg op ν 0)) := post_chal1B S kg op b ν h inp [] s
    rw [hq1]
    have hC1 := hs.update S kg op 0
    generalize Function.update s 0 (some (canonB S kg op ν 0)) = s1 at hC1 ⊢
    split
    · rw [postOK S kg op b ν h inp [] s1 _ (by simp [DTm.OnlyPk, msg2B, pkAB])]
      exact hC1
    · rw [DTm.post]
      have hq3 : (DTm.eq DTm.input (chal3B S kg op) : DB S kg op).post (sideB S kg op b) ν h inp []
          s1 = Function.update s1 1 (some (canonB S kg op ν 1)) :=
        post_chal3B S kg op b ν h inp [] s1
      rw [hq3]
      have hC2 := hC1.update S kg op 1
      generalize Function.update s1 1 (some (canonB S kg op ν 1)) = s2 at hC2 ⊢
      split
      · rw [postOK S kg op b ν h inp [] s2 _ (by simp [DTm.OnlyPk, emptyB])]
        exact hC2
      · rw [DTm.post]
        have hq : (DTm.fn NFn.tag1 (decBB S kg op) : DB S kg op).post (sideB S kg op b) ν h inp []
            s2 = s2 := post_decBB S kg op b ν h inp [] s2
        rw [hq]
        split
        · simp only [DTm.post, post_decBB, post_nB, post_pkBB]
          exact hC2
        · rw [postOK S kg op b ν h inp [] s2 _ (by simp [DTm.OnlyPk, emptyB])]
          exact hC2

open Classical in
/-- The simulator computes the output of the protocol at the side `b`. -/
theorem simB_val_out (a : NAct) (i : Unit) :
    (nsl S kg op b false b).outVal ν a i inp =
      ((simB S kg op).out a i).val (sideB S kg op b) ν h inp [] := by
  cases a with
  | pub => rfl
  | a1 => exact (val_chal1B S kg op b ν h inp []).symm
  | a2 => cases b <;> rfl
  | b =>
    change (bOut S kg op b false b).eval ν inp Empty.elim = _
    have hc1 : ∀ x : NMsg V R Nn PK, x = (msg1 S kg op b).eval ν inp Empty.elim ↔
        x = (chal1B S kg op).val (sideB S kg op b) ν h inp [] := fun x => by
      rw [val_chal1B S kg op b ν h inp []]
    have hc3 : ∀ x : NMsg V R Nn PK, x = (msg3 S kg op b).eval ν inp Empty.elim ↔
        x = (chal3B S kg op).val (sideB S kg op b) ν h inp [] := fun x => by
      rw [val_chal3B S kg op b ν h inp []]
    refine ite_val_congr _ ν h inp [] _
      ((eval_eq_input _ _ _ _).trans ((hc1 inp).trans (val_eq_input _ ν h inp [] _).symm))
      (fun _ => rfl) fun hn1 => ite_val_congr _ ν h inp [] _
        ((eval_eq_input _ _ _ _).trans ((hc3 inp).trans (val_eq_input _ ν h inp [] _).symm))
        (fun _ => rfl) fun hn3 => ?_
    have hdv := val_decBB S kg op b ν h inp [] (mt (eval_eq_input _ _ _ _).2 hn1)
      (mt (eval_eq_input _ _ _ _).2 hn3)
    simp only [STm.eval, DTm.val, hdv, Msg.isTrue]
    rfl

/-- The replayed log of `simB` is canonical. -/
theorem simB_replay : ∀ h : SqHist (nFun V R Nn S kg op) nActs,
    CanonB S kg op ν ((simB S kg op).replay (sideB S kg op b) ν h)
  | [] => fun _ => Or.inl rfl
  | x :: h => by
    rw [SimProto.replay, SimProto.stepPost]
    split
    · exact simB_post_out S kg op b ν h x.inp _ x.act x.ix (simB_replay h)
    · exact simB_replay h

end ValueLemmas

/-- The names of the simulator of the step on the key of Bob are not owned by the typed side. -/
theorem simB_names_typed (b : Bool) (a : NAct) (i : Unit) :
    ((simB S kg op).out a i).SimNames (sideB S kg op b) := by
  have hm1 : (m1B S kg op).SimNames (sideB S kg op b) := by
    simp [m1B, nB, pkAB, DTm.SimNames, CCAMSpot.lens, NameLens.prod, NameLens.name, NameLens.sym]
  have hm3 : (m3B S kg op).SimNames (sideB S kg op b) := by
    simp [m3B, nB, DTm.SimNames, CCAMSpot.lens, NameLens.prod, NameLens.name, NameLens.sym]
  have hc1 : (chal1B S kg op).SimNames (sideB S kg op b) := by
    intro j
    fin_cases j
    · exact hm1
    · trivial
  have hc3 : (chal3B S kg op).SimNames (sideB S kg op b) := by
    intro j
    fin_cases j
    · exact hm3
    · trivial
  have hd : (decBB S kg op).SimNames (sideB S kg op b) :=
    decArgs_forall (N := nNames V R Nn) NSym.rB (fun t => DTm.SimNames (sideB S kg op b) t) trivial
      (by intro j; fin_cases j; exacts [hm1, hm3]) (by intro j; fin_cases j <;> trivial)
  have hnB : ∀ i, (nB S kg op i).SimNames (sideB S kg op b) := by
    intro i
    simp [nB, DTm.SimNames, CCAMSpot.lens, NameLens.prod, NameLens.name, NameLens.sym]
  have hpA : (pkAB S kg op).SimNames (sideB S kg op b) := by
    simp [pkAB, DTm.SimNames, CCAMSpot.lens, NameLens.prod, NameLens.name, NameLens.sym]
  have hpB : (pkBB S kg op).SimNames (sideB S kg op b) := fun j => j.elim0
  have hm2 : (msg2B S kg op).SimNames (sideB S kg op b) := by
    simp [msg2B, DTm.SimNames, hpA, CCAMSpot.lens, NameLens.prod, NameLens.name, NameLens.sym]
  have hdA : (decAB S kg op).SimNames (sideB S kg op b) := by
    simp [decAB, DTm.SimNames, CCAMSpot.lens, NameLens.prod, NameLens.name, NameLens.sym]
  have hem : (emptyB S kg op).SimNames (sideB S kg op b) := trivial
  cases a with
  | pub => exact ⟨hpA, hpB⟩
  | a1 => exact hc1
  | a2 =>
    simp [simB, DTm.SimNames, hm2, hc3, hnB, hdA, hpB, hem, CCAMSpot.lens, NameLens.prod,
      NameLens.name, NameLens.sym]
  | b =>
    simp [simB, DTm.SimNames, hm2, hc1, hc3, hd, hnB, hpB, hem, CCAMSpot.lens, NameLens.prod,
      NameLens.name, NameLens.sym]

/-- The raw and the typed side of the step on the key of Bob own the same names. -/
theorem owns_rawSideB (b : Bool) (s : NSym) (i : nIdx s) :
    (rawSideB S kg op b).lens.owns s i = (sideB S kg op b).lens.owns s i := by
  unfold rawSideB ccamSide
  simp only [EquivSide.ofTmpl]
  cases s <;> simp [SlotSpec.lens, nameLens, ccamSpec, CCAMSpot.names, CCAMSpot.lens,
    NameLens.prod, NameLens.name, NameLens.sym]

/-- The names of the raw form of the simulator of the step on the key of Bob are not owned by
the raw side. -/
theorem simB_names (b : Bool) (a : NAct) (i : Unit) :
    (((simB S kg op).cond a i).toRaw SqExt.none).SimNames (rawSideB S kg op b) ∧
      (((simB S kg op).out a i).toRaw SqExt.none).SimNames (rawSideB S kg op b) :=
  ⟨trivial, simNames_toRaw_of_owns _ _ (owns_rawSideB S kg op b) _
    (simB_names_typed S kg op b a i)⟩

/-- **The raw form of the simulator of the step on the key of Bob deduces the protocol** against
the raw side. -/
theorem simB_deduces (b : Bool) :
    ∃ Inv, ((simB S kg op).toRaw SqExt.none).Deduces (rawSideB S kg op b)
      (nsl S kg op b false b) Inv := by
  refine SimProto.ccam_deduces (spotB S kg op) (by simp) S kg pkMsg decMsg (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) b _ (simB S kg op) _ le_rfl (fun _ _ => True) rfl
    (simB_names S kg op b) (fun _ => trivial) (fun _ _ _ _ => trivial) ?_
  rintro ν h ⟨a, i, inp⟩ - -
  exact ⟨⟨trivial, fun _ => simB_pre_out S kg op b ν h inp _ a i (simB_replay S kg op b ν h)⟩, rfl,
    fun _ => simB_val_out S kg op b ν h inp a i⟩

/-! ## The step on the key of Alice -/

/-- The encryption shapes of the key of Alice: one slot, the coins of the message `2`. -/
noncomputable abbrev spotA : CCAMSpot (nNames V R Nn) (nFun V R Nn S kg op) :=
  ⟨.fpk, .dec, .enc, NSym.sk, false, NSym.rA⟩

/-- The interface of the step on the key of Alice. -/
noncomputable abbrev IA : GameIface (nNames V R Nn) (nFun V R Nn S kg op) :=
  ccamIface (N := nNames V R Nn) (F := nFun V R Nn S kg op) NSym.rA pkMsg decMsg

/-- The simulator terms of the step on the key of Alice. -/
abbrev DA := DTm (IA S kg op) nActs

/-- The typed side of the step on the key of Alice, at which the simulator computes its
values. -/
noncomputable abbrev sideA (b : Bool) :=
  ccamTypedSide (spotA S kg op) (by simp) S kg pkMsg decMsg (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) b

/-- The public key of Alice, by a call. -/
def pkAA : DA S kg op := .call CCAMOrc.pk () Fin.elim0

/-- The public key of Bob, computed. -/
def pkBA : DA S kg op := .fn .fpk (.name NSym.sk true)

/-- The nonce of Alice (`false`) or Bob (`true`). -/
def nA (i : Bool) : DA S kg op := .name NSym.n i

/-- The plaintext of the second message. -/
def m2A : DA S kg op :=
  .fn .make2 (.pair (nA S kg op false) (.pair (nA S kg op true) (pkBA S kg op)))

/-- The first message with its real plaintext. -/
def msg1A : DA S kg op :=
  .hash .enc (.fn .make1 (.pair (nA S kg op false) (pkAA S kg op)))
    (.pair (pkBA S kg op) (.name NSym.rB 0))

/-- The third message with its real plaintext. -/
def msg3A : DA S kg op :=
  .hash .enc (.fn .make3 (.pair (nA S kg op true) (nA S kg op false)))
    (.pair (pkBA S kg op) (.name NSym.rB 1))

/-- The challenge of the second message. -/
def chal2A : DA S kg op := .call CCAMOrc.chal (0 : Fin 1) ![m2A S kg op, .cst (.len 1)]

/-- The decryption of the input with the key of Alice, the challenge logged. -/
noncomputable def decAA : DA S kg op :=
  .call CCAMOrc.dec (fun _ => true)
    (decArgs (N := nNames V R Nn) (α := DA S kg op) NSym.rA .input ![m2A S kg op]
      ![.cst (.len 1)])

/-- The decryption of the input with the key of Bob, computed. -/
def decBA : DA S kg op := .hash .dec .input (.name NSym.sk true)

/-- The empty message. -/
def emptyA : DA S kg op := .fst (.bool false)

/-- **The simulator of the step on the key of Alice**: the public key of Alice, the challenge of
the message `2` and the decryptions with the key of Alice are calls; the rest is computed from the
names of the simulator. -/
noncomputable def simA : SimProto (IA S kg op) nActs where
  cond _ _ := .bool true
  out a _ := match a with
    | .pub => .pair (pkAA S kg op) (pkBA S kg op)
    | .a1 => msg1A S kg op
    | .a2 =>
      .ite (.eq .input (chal2A S kg op))
        (.pair (msg3A S kg op) (.pair (nA S kg op false) (nA S kg op true)))
        (.ite (.eq (.fn .get2na (decAA S kg op)) (nA S kg op false))
          (.ite (.eq (.fn .get2id (decAA S kg op)) (pkBA S kg op))
            (.pair
              (.hash .enc (.fn .make3 (.pair (.fn .get2nb (decAA S kg op)) (nA S kg op false)))
                (.pair (pkBA S kg op) (.name NSym.rr false)))
              (.pair (nA S kg op false) (nA S kg op true)))
            (emptyA S kg op))
          (emptyA S kg op))
    | .b =>
      .ite (.eq .input (msg1A S kg op)) (chal2A S kg op)
        (.ite (.eq .input (msg3A S kg op)) (emptyA S kg op)
          (.ite (.fn .tag1 (decBA S kg op))
            (.hash .enc (.fn .make2 (.pair (.fn .get1na (decBA S kg op))
                (.pair (nA S kg op true) (pkBA S kg op))))
              (.pair (.fn .get1id (decBA S kg op)) (.name NSym.rr true)))
            (emptyA S kg op)))
  dep := (nsl (V := V) (R := R) (Nn := Nn) S kg op true true true).dep

/-- The raw side of the step on the key of Alice at the call bound of `simA`. -/
noncomputable abbrev rawSideA (b : Bool) :=
  ccamSide (spotA S kg op) (by simp) b (simA S kg op).budget

/-- The equivalence of the step on the key of Alice at the call bound of `simA`. -/
noncomputable abbrev equivA :=
  ccamEquiv (spotA S kg op) (by simp) (simA S kg op).budget

/-- The messages logged at the slot of the step on the key of Alice. -/
noncomputable def canonA (ν : NameVal (nNames V R Nn)) :
    Fin 1 → NMsg V R Nn PK × NMsg V R Nn PK :=
  ![((make2T S kg op).eval ν .empty Empty.elim, .dat (.len 1))]

/-- A log whose slot is free or holds the messages of `canonA`. -/
def CanonA (ν : NameVal (nNames V R Nn))
    (s : Fin 1 → Option (NMsg V R Nn PK × NMsg V R Nn PK)) : Prop :=
  ∀ j, s j = none ∨ s j = some (canonA S kg op ν j)

/-- Logging the canonical messages gives a canonical log. -/
theorem CanonA.update {ν : NameVal (nNames V R Nn)}
    (s : Fin 1 → Option (NMsg V R Nn PK × NMsg V R Nn PK)) (j : Fin 1) :
    CanonA S kg op ν (Function.update s j (some (canonA S kg op ν j))) := by
  intro j'
  obtain rfl : j' = j := Subsingleton.elim _ _
  simp

section ValueLemmasA

variable (b : Bool) (ν : NameVal (nNames V R Nn))
  (h : SqHist (nFun V R Nn S kg op) nActs) (inp : SqMsg (nFun V R Nn S kg op))
  (env : List (SqMsg (nFun V R Nn S kg op)))
  (s : Fin 1 → Option (NMsg V R Nn PK × NMsg V R Nn PK))

/-- The value of the challenge of the second message on the side `b`. -/
theorem val_chal2A :
    (chal2A S kg op).val (sideA S kg op b) ν h inp env =
      (msg2 S kg op b).eval ν inp Empty.elim := by
  refine (val_call_chal (spotA S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp env 0 _ _).trans ?_
  cases b <;> rfl

/-- The challenge of the second message logs its messages. -/
theorem post_chal2A :
    (chal2A S kg op).post (sideA S kg op b) ν h inp env s =
      Function.update s 0 (some (canonA S kg op ν 0)) :=
  post_call_chal (spotA S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp env 0 (m2A S kg op)
    (.cst (.len 1)) rfl rfl s

/-- The challenge of the second message meets its precondition at a canonical log. -/
theorem pre_chal2A (hs : CanonA S kg op ν s) :
    (chal2A S kg op).Pre (sideA S kg op b) ν h inp env s :=
  (pre_call_chal (spotA S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp env 0 (m2A S kg op)
    (.cst (.len 1)) rfl rfl s).2 (hs 0)

/-- The decryption with the key of Alice leaves the log. -/
theorem post_decAA :
    (decAA S kg op).post (sideA S kg op b) ν h inp env s = s :=
  post_call_dec (spotA S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp env _ _ _ _ rfl
    (by intro j; fin_cases j; rfl) (by intro j; fin_cases j; rfl) s

/-- The decryption with the key of Alice meets its precondition once the challenge is logged. -/
theorem pre_decAA (h0 : s 0 = some (canonA S kg op ν 0)) :
    (decAA S kg op).Pre (sideA S kg op b) ν h inp env s :=
  (pre_call_dec (spotA S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp env _ _ _ _ rfl
    (by intro j; fin_cases j; rfl) (by intro j; fin_cases j; rfl) s).2 (by
      intro j
      fin_cases j
      exact h0)

/-- The decryption of an input other than the challenge ciphertext is the decryption with the
key of Alice. -/
theorem val_decAA (h0 : inp ≠ (msg2 S kg op b).eval ν inp Empty.elim) :
    (decAA S kg op).val (sideA S kg op b) ν h inp env =
      (decT S kg op false .input).eval ν inp Empty.elim := by
  refine val_call_dec (spotA S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp env _ _ _ _ ?_
  intro j _
  fin_cases j
  cases b
  · exact h0
  · exact h0

/-- A term that only calls the public key leaves the log. -/
theorem postOKA (t : DA S kg op) (ht : t.OnlyPk) :
    t.post (sideA S kg op b) ν h inp env s = s :=
  post_of_onlyPk (spotA S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp t ht env s

/-- A term that only calls the public key has no precondition. -/
theorem preOKA (t : DA S kg op) (ht : t.OnlyPk) :
    t.Pre (sideA S kg op b) ν h inp env s :=
  pre_of_onlyPk (spotA S kg op) _ S kg pkMsg decMsg _ _ _ b ν h inp t ht env s

/-- The nonces leave the log. -/
theorem post_nA (i : Bool) : (nA S kg op i).post (sideA S kg op b) ν h inp env s = s :=
  postOKA S kg op b ν h inp env s _ trivial

/-- The nonces have no precondition. -/
theorem pre_nA (i : Bool) : (nA S kg op i).Pre (sideA S kg op b) ν h inp env s :=
  preOKA S kg op b ν h inp env s _ trivial

/-- The public key of Bob leaves the log. -/
theorem post_pkBA : (pkBA S kg op).post (sideA S kg op b) ν h inp env s = s :=
  postOKA S kg op b ν h inp env s _ trivial

/-- The public key of Bob has no precondition. -/
theorem pre_pkBA : (pkBA S kg op).Pre (sideA S kg op b) ν h inp env s :=
  preOKA S kg op b ν h inp env s _ trivial

/-- The empty message leaves the log. -/
theorem post_emptyA : (emptyA S kg op).post (sideA S kg op b) ν h inp env s = s :=
  postOKA S kg op b ν h inp env s _ trivial

/-- The empty message has no precondition. -/
theorem pre_emptyA : (emptyA S kg op).Pre (sideA S kg op b) ν h inp env s :=
  preOKA S kg op b ν h inp env s _ trivial

/-- The first message calls only the public key. -/
theorem onlyPk_msg1A : (msg1A S kg op).OnlyPk := by
  simp [msg1A, DTm.OnlyPk, nA, pkAA, pkBA]

/-- The third message makes no call. -/
theorem onlyPk_msg3A : (msg3A S kg op).OnlyPk := by
  simp [msg3A, DTm.OnlyPk, nA, pkBA]

/-- The simulator meets the precondition of its output at every canonical log. -/
theorem simA_pre_out (a : NAct) (i : Unit) (hs : CanonA S kg op ν s) :
    ((simA S kg op).out a i).Pre (sideA S kg op b) ν h inp [] s := by
  cases a with
  | pub => exact preOKA S kg op b ν h inp [] s _ (by simp [simA, DTm.OnlyPk, pkAA, pkBA])
  | a1 => exact preOKA S kg op b ν h inp [] s _ (onlyPk_msg1A S kg op)
  | a2 =>
    dsimp only [simA]
    rw [DTm.Pre]
    have hp2 : (DTm.eq DTm.input (chal2A S kg op) : DA S kg op).Pre (sideA S kg op b) ν h inp []
        s := And.intro trivial (pre_chal2A S kg op b ν h inp [] s hs)
    have hq2 : (DTm.eq DTm.input (chal2A S kg op) : DA S kg op).post (sideA S kg op b) ν h inp [] s
        = Function.update s 0 (some (canonA S kg op ν 0)) := post_chal2A S kg op b ν h inp [] s
    rw [hq2]
    refine ⟨hp2, ?_⟩
    have h10 : (Function.update s 0 (some (canonA S kg op ν 0))) 0 =
        some (canonA S kg op ν 0) := by simp
    generalize Function.update s 0 (some (canonA S kg op ν 0)) = s1 at h10 ⊢
    split
    · exact preOKA S kg op b ν h inp [] s1 _
        (by simp [DTm.OnlyPk, onlyPk_msg3A, nA])
    · have hd : (decAA S kg op).Pre (sideA S kg op b) ν h inp [] s1 :=
        pre_decAA S kg op b ν h inp [] s1 h10
      simp only [DTm.Pre, DTm.post, post_decAA, post_nA, post_pkBA, pre_nA, pre_pkBA,
        pre_emptyA, hd, and_self, ite_self]
  | b =>
    dsimp only [simA]
    rw [DTm.Pre, postOKA S kg op b ν h inp [] s _ (by simp [DTm.OnlyPk, onlyPk_msg1A])]
    refine ⟨preOKA S kg op b ν h inp [] s _ (by simp [DTm.OnlyPk, onlyPk_msg1A]), ?_⟩
    split
    · exact pre_chal2A S kg op b ν h inp [] s hs
    · exact preOKA S kg op b ν h inp [] s _
        (by simp [DTm.OnlyPk, onlyPk_msg3A, emptyA, decBA, nA, pkBA])

/-- The simulator keeps a canonical log canonical. -/
theorem simA_post_out (a : NAct) (i : Unit) (hs : CanonA S kg op ν s) :
    CanonA S kg op ν (((simA S kg op).out a i).post (sideA S kg op b) ν h inp [] s) := by
  cases a with
  | pub =>
    rw [postOKA S kg op b ν h inp [] s _ (by simp [simA, DTm.OnlyPk, pkAA, pkBA])]
    exact hs
  | a1 =>
    change CanonA S kg op ν ((msg1A S kg op).post (sideA S kg op b) ν h inp [] s)
    rw [postOKA S kg op b ν h inp [] s _ (onlyPk_msg1A S kg op)]
    exact hs
  | a2 =>
    dsimp only [simA]
    rw [DTm.post]
    have hq2 : (DTm.eq DTm.input (chal2A S kg op) : DA S kg op).post (sideA S kg op b) ν h inp [] s
        = Function.update s 0 (some (canonA S kg op ν 0)) := post_chal2A S kg op b ν h inp [] s
    rw [hq2]
    have hC1 := CanonA.update S kg op (ν := ν) s 0
    generalize Function.update s 0 (some (canonA S kg op ν 0)) = s1 at hC1 ⊢
    split
    · rw [postOKA S kg op b ν h inp [] s1 _ (by simp [DTm.OnlyPk, onlyPk_msg3A, nA])]
      exact hC1
    · simp only [DTm.post, post_decAA, post_nA, post_pkBA, post_emptyA, ite_self]
      exact hC1
  | b =>
    dsimp only [simA]
    rw [DTm.post, postOKA S kg op b ν h inp [] s _ (by simp [DTm.OnlyPk, onlyPk_msg1A])]
    split
    · rw [post_chal2A]
      exact CanonA.update S kg op s 0
    · rw [postOKA S kg op b ν h inp [] s _
        (by simp [DTm.OnlyPk, onlyPk_msg3A, emptyA, decBA, nA, pkBA])]
      exact hs

open Classical in
/-- The simulator computes the output of the protocol at the side `b`. -/
theorem simA_val_out (a : NAct) (i : Unit) :
    (nsl S kg op true b true).outVal ν a i inp =
      ((simA S kg op).out a i).val (sideA S kg op b) ν h inp [] := by
  cases a with
  | pub => rfl
  | a1 => rfl
  | a2 =>
    change (a2Out S kg op b true).eval ν inp Empty.elim = _
    have hc2 : ∀ x : NMsg V R Nn PK, x = (msg2 S kg op b).eval ν inp Empty.elim ↔
        x = (chal2A S kg op).val (sideA S kg op b) ν h inp [] := fun x => by
      rw [val_chal2A S kg op b ν h inp []]
    refine ite_val_congr _ ν h inp [] _
      ((eval_eq_input _ _ _ _).trans ((hc2 inp).trans (val_eq_input _ ν h inp [] _).symm))
      (fun _ => rfl) fun hn => ?_
    have hdv := val_decAA S kg op b ν h inp [] (mt (eval_eq_input _ _ _ _).2 hn)
    refine ite_val_congr _ ν h inp [] _
      (eq_val_congr _ ν h inp [] _ (by rw [STm.eval, DTm.val, hdv]) rfl)
      (fun _ => ite_val_congr _ ν h inp [] _
        (eq_val_congr _ ν h inp [] _ (by rw [STm.eval, DTm.val, hdv]) rfl)
        (fun _ => ?_) fun _ => rfl) fun _ => rfl
    simp only [encT, STm.eval, DTm.val, hdv]
    rfl
  | b =>
    change (bOut S kg op true b true).eval ν inp Empty.elim = _
    refine ite_val_congr _ ν h inp [] _ (eq_val_congr _ ν h inp [] _ rfl rfl)
      (fun _ => (val_chal2A S kg op b ν h inp []).symm) fun _ => ?_
    exact ite_val_congr _ ν h inp [] _ (eq_val_congr _ ν h inp [] _ rfl rfl)
      (fun _ => rfl) fun _ => rfl

/-- The replayed log of `simA` is canonical. -/
theorem simA_replay : ∀ h : SqHist (nFun V R Nn S kg op) nActs,
    CanonA S kg op ν ((simA S kg op).replay (sideA S kg op b) ν h)
  | [] => fun _ => Or.inl rfl
  | x :: h => by
    rw [SimProto.replay, SimProto.stepPost]
    split
    · exact simA_post_out S kg op b ν h x.inp _ x.act x.ix (simA_replay h)
    · exact simA_replay h

end ValueLemmasA

/-- The names of the simulator of the step on the key of Alice are not owned by the typed
side. -/
theorem simA_names_typed (b : Bool) (a : NAct) (i : Unit) :
    ((simA S kg op).out a i).SimNames (sideA S kg op b) := by
  have hnA : ∀ i, (nA S kg op i).SimNames (sideA S kg op b) := by
    intro i
    simp [nA, DTm.SimNames, CCAMSpot.lens, NameLens.prod, NameLens.name, NameLens.sym]
  have hpB : (pkBA S kg op).SimNames (sideA S kg op b) := by
    simp [pkBA, DTm.SimNames, CCAMSpot.lens, NameLens.prod, NameLens.name, NameLens.sym]
  have hpA : (pkAA S kg op).SimNames (sideA S kg op b) := fun j => j.elim0
  have hm2 : (m2A S kg op).SimNames (sideA S kg op b) := by
    simp [m2A, DTm.SimNames, hnA, hpB]
  have hm1 : (msg1A S kg op).SimNames (sideA S kg op b) := by
    simp [msg1A, DTm.SimNames, hnA, hpA, hpB, CCAMSpot.lens, NameLens.prod, NameLens.name,
      NameLens.sym]
  have hm3 : (msg3A S kg op).SimNames (sideA S kg op b) := by
    simp [msg3A, DTm.SimNames, hnA, hpB, CCAMSpot.lens, NameLens.prod, NameLens.name,
      NameLens.sym]
  have hc2 : (chal2A S kg op).SimNames (sideA S kg op b) := by
    intro j
    fin_cases j
    · exact hm2
    · trivial
  have hd : (decAA S kg op).SimNames (sideA S kg op b) :=
    decArgs_forall (N := nNames V R Nn) NSym.rA (fun t => DTm.SimNames (sideA S kg op b) t) trivial
      (by intro j; fin_cases j; exact hm2) (by intro j; fin_cases j; trivial)
  have hdB : (decBA S kg op).SimNames (sideA S kg op b) := by
    simp [decBA, DTm.SimNames, CCAMSpot.lens, NameLens.prod, NameLens.name, NameLens.sym]
  have hem : (emptyA S kg op).SimNames (sideA S kg op b) := trivial
  cases a with
  | pub => exact ⟨hpA, hpB⟩
  | a1 => exact hm1
  | a2 =>
    simp [simA, DTm.SimNames, hm3, hc2, hnA, hd, hpB, hem, CCAMSpot.lens, NameLens.prod,
      NameLens.name, NameLens.sym]
  | b =>
    simp [simA, DTm.SimNames, hm1, hm3, hc2, hnA, hdB, hpB, hem, CCAMSpot.lens, NameLens.prod,
      NameLens.name, NameLens.sym]

/-- The raw and the typed side of the step on the key of Alice own the same names. -/
theorem owns_rawSideA (b : Bool) (s : NSym) (i : nIdx s) :
    (rawSideA S kg op b).lens.owns s i = (sideA S kg op b).lens.owns s i := by
  unfold rawSideA ccamSide
  simp only [EquivSide.ofTmpl]
  cases s <;> simp [SlotSpec.lens, nameLens, ccamSpec, CCAMSpot.names, CCAMSpot.lens,
    NameLens.prod, NameLens.name, NameLens.sym, Fin.fin_one_eq_zero]

/-- The names of the raw form of the simulator of the step on the key of Alice are not owned by
the raw side. -/
theorem simA_names (b : Bool) (a : NAct) (i : Unit) :
    (((simA S kg op).cond a i).toRaw SqExt.none).SimNames (rawSideA S kg op b) ∧
      (((simA S kg op).out a i).toRaw SqExt.none).SimNames (rawSideA S kg op b) :=
  ⟨trivial, simNames_toRaw_of_owns _ _ (owns_rawSideA S kg op b) _
    (simA_names_typed S kg op b a i)⟩

/-- **The raw form of the simulator of the step on the key of Alice deduces the protocol**
against the raw side. -/
theorem simA_deduces (b : Bool) :
    ∃ Inv, ((simA S kg op).toRaw SqExt.none).Deduces (rawSideA S kg op b)
      (nsl S kg op true b true) Inv := by
  refine SimProto.ccam_deduces (spotA S kg op) (by simp) S kg pkMsg decMsg (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) b _ (simA S kg op) _ le_rfl (fun _ _ => True) rfl
    (simA_names S kg op b) (fun _ => trivial) (fun _ _ _ _ => trivial) ?_
  rintro ν h ⟨a, i, inp⟩ - -
  exact ⟨⟨trivial, fun _ => simA_pre_out S kg op b ν h inp _ a i (simA_replay S kg op b ν h)⟩, rfl,
    fun _ => simA_val_out S kg op b ν h inp a i⟩

/-! ## The theorem -/

/-- Every query of the raw interface of the step on the coins `r` is well formed: its
well-formedness slot has cost `0`. -/
theorem wfSlot_ccamRaw (r : NSym) (o : CCAMOrc)
    (ix : CCAMOrc.Ix (N := nNames V R Nn) r o)
    (ms : Fin (CCAMOrc.arity (N := nNames V R Nn) r o) → NMsg V R Nn PK) :
    (fun x => if wfSlot (SqExt.none (N := nNames V R Nn) (F := nFun V R Nn S kg op))
      (CCAMOrc.arity (N := nNames V R Nn) r) (Ix := CCAMOrc.Ix (N := nNames V R Nn) r) x = none
      then 1 else 0)
      ((ccamRawIface (N := nNames V R Nn) (F := nFun V R Nn S kg op) r).query o ix ms) = 0 := by
  have := wfSlot_argVals (SqExt.none (N := nNames V R Nn) (F := nFun V R Nn S kg op))
    (CCAMOrc.arity (N := nNames V R Nn) r)
    (⟨o, ix⟩ : (o : CCAMOrc) × CCAMOrc.Ix (N := nNames V R Nn) r o) ms
  change (if wfSlot (SqExt.none (N := nNames V R Nn) (F := nFun V R Nn S kg op))
    (CCAMOrc.arity (N := nNames V R Nn) r)
    ((⟨o, ix⟩ : (o : CCAMOrc) × CCAMOrc.Ix (N := nNames V R Nn) r o),
      SlotSpec.argVals SqExt.none ms) = none then 1 else 0) = 0
  erw [this]
  rfl

open Classical in
/-- **Needham-Schroeder-Lowe, encrypted messages replaced by lengths.** The real protocol
`nsl true true true` and the protocol `nsl false false false` whose three messages encrypt length
constants are equivalent, for every environment `Z`, with bound the sum over the one slot of the
key of Alice of the IND-CCA oracle advantages of the hybrid reductions `ccaHybRed` at the
reduction through `ccamFilter` of the reduction of `Z` against the raw form of `simA`, plus the
sum over the two slots of the key of Bob of the same advantages against the raw form of `simB`,
for a scheme whose key generation is `kg` of a uniform seed. It is the
statement `nsl_security` of the Squirrel file for the case where Alice's peer is Bob. -/
theorem nsl_lengths (hkg : S.keygen = (PMF.uniformFintype V).map kg) :
    Indist (nsl S kg op true true true).sys (nsl S kg op false false false).sys fun _ Z =>
      (∑ i ∈ Finset.range (Fintype.card (Fin 1)), indccaOracleAdvantage S
          (ccaHybRed (offNum : Fin 1 → ℕ) Finset.univ.toList S
            ((ccamFilter (N := nNames V R Nn) (F := nFun V R Nn S kg op) NSym.rA pkMsg
              decMsg).simRed (((simA S kg op).toRaw SqExt.none).oprot.reduction Z)) i)) +
        ∑ i ∈ Finset.range (Fintype.card (Fin 2)), indccaOracleAdvantage S
          (ccaHybRed (offNum : Fin 2 → ℕ) Finset.univ.toList S
            ((ccamFilter (N := nNames V R Nn) (F := nFun V R Nn S kg op) NSym.rB pkMsg
              decMsg).simRed (((simB S kg op).toRaw SqExt.none).oprot.reduction Z)) i) := by
  obtain ⟨_, hA₁⟩ := simA_deduces S kg op true
  obtain ⟨_, hA₀⟩ := simA_deduces S kg op false
  obtain ⟨_, hB₁⟩ := simB_deduces S kg op true
  obtain ⟨_, hB₀⟩ := simB_deduces S kg op false
  have h := (crypto_rule (equivA S kg op) _ _ _ hA₁ hA₀).trans
    (crypto_rule (equivB S kg op) _ _ _ hB₁ hB₀)
  intro ζ
  refine DistC.mono (h ζ) fun Z => add_le_add ?_ ?_
  · refine ccamEquiv_adv_le (spotA S kg op) (by simp) S kg pkMsg decMsg (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl) hkg _ _
      (((simA S kg op).toRaw SqExt.none).isQueryBoundBy_reduction_zero _
        (wfSlot_ccamRaw S kg op NSym.rA) Z) ?_
    have hb := ((simA S kg op).toRaw SqExt.none).isQueryBound_reduction_budget Z
    rwa [SimProto.budget_toRaw] at hb
  · refine ccamEquiv_adv_le (spotB S kg op) (by simp) S kg pkMsg decMsg (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl) hkg _ _
      (((simB S kg op).toRaw SqExt.none).isQueryBoundBy_reduction_zero _
        (wfSlot_ccamRaw S kg op NSym.rB) Z) ?_
    have hb := ((simB S kg op).toRaw SqExt.none).isQueryBound_reduction_budget Z
    rwa [SimProto.budget_toRaw] at hb

end Protocol

end CatCrypt.Crypto.SquirrelLogic.Examples.NSL

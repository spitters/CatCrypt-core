/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Signatures.FSigReduction
public import CatCryptCore.Crypto.Signatures.FSigSys
public import CatCryptCore.Crypto.FiatShamirROM.Game
public import CatCryptCore.Crypto.UCGlobalSquare
public import CatCryptCore.Crypto.UCGlobalSetups

/-!
# The signature functionality with oracle access

A signature scheme in the random-oracle model signs and verifies with queries to an oracle.
Here a signing attempt and a verification are deterministic query trees (`OTree`), and the
functionality `F_SIG` of `FSigSys.fsig` is stated with oracle access: the registered algorithm
carries query trees, a signing attempt may give no signature, and the functionality records every
submitted message, with the signature when there is one. A verification runs the registered
verification tree against the oracle and then applies the rule of `F_SIG` to its result
(`verifyRuleO`). The functionality is a multi-call hybrid over the interface of the oracle.

## Main definitions

* `OTree`, `OTree.hybrid`: deterministic query trees and the multi-call hybrid that runs them.
* `SigAlgO`, `FSigStO`: the registered algorithm and the state of `F_SIG` with oracle access.
* `verifyRuleO`, `isForgeryO`, `isInconsO`: the verification rule, a forgery and an inconsistency.
* `fsigOAct`, `fsigO`: one activation and the functionality `F_SIG` with oracle access.

## Main results

* `verifyRuleO_eq`: without a forgery and without an inconsistency the rule returns the result of
  the verification.
* `fsigOAct_noFail`: the activations never fail.

## References

* [Canetti — Universally Composable Signature, Certification, and Authentication, CSFW 2004]
* [Cohen, Lindell, Osborn, Shany — ePrint 2024/1807]
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Signatures.FSigRO

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.Signatures.FSigSys
open scoped ENNReal

/-! ## Oracle trees -/

/-- A deterministic computation with queries in `K`, answers in `C` and result in `α`. -/
inductive OTree (K C α : Type) : Type where
  /-- The result. -/
  | ret (a : α)
  /-- A query at `k`, continued with the answer. -/
  | query (k : K) (cont : C → OTree K C α)

namespace OTree

variable {K C α β σ E O : Type}

/-- The tree with its results mapped by `f`. -/
def map (f : α → β) : OTree K C α → OTree K C β
  | .ret a => .ret (f a)
  | .query k c => .query k fun e => map f (c e)

/-- The run of a tree against the lazy random oracle with the answered points `t`. -/
noncomputable def run [DecidableEq K] [Fintype C] [Nonempty C] :
    OTree K C α → (K → Option C) → PMF (α × (K → Option C))
  | .ret a, t => PMF.pure (a, t)
  | .query k c, t => (lazyROStep t k).bind fun p => run (c p.2) p.1

/-- The decision of a hybrid at the tree `x` from the state `s`: the result of `x`, or its
first query with the continuation stored. -/
def decide (s : σ) : OTree K C (σ × O) → (σ × Option (C → OTree K C (σ × O))) × (K ⊕ O)
  | .ret p => ((p.1, none), .inr p.2)
  | .query k c => ((s, some c), .inl k)

/-- The decision of a hybrid on the answer `a` to its pending query. Without a pending query
the output is `dflt`. -/
def onAnswer (dflt : O) (s : σ × Option (C → OTree K C (σ × O))) (a : C) :
    (σ × Option (C → OTree K C (σ × O))) × (K ⊕ O) :=
  match s.2 with
  | some c => decide s.1 (c a)
  | none => ((s.1, none), .inr dflt)

/-- The output of a hybrid on the answer to its last allowed query: the result of the tree, and
`dflt` when the tree asks again. -/
def onLast (dflt : O) (s : σ × Option (C → OTree K C (σ × O))) (a : C) :
    (σ × Option (C → OTree K C (σ × O))) × O :=
  match (onAnswer dflt s a).2 with
  | .inr o => ((onAnswer dflt s a).1, o)
  | .inl _ => ((s.1, none), dflt)

/-- **The multi-call hybrid of tree-valued activations.** An activation on `e` from the state
`s` samples the tree `act s e`, whose queries are the subroutine calls and whose result is the
new state and the output. At most `fuel + 1` queries are answered. -/
noncomputable def hybrid (init : σ) (fuel : ℕ) (act : σ → E → SPComp (OTree K C (σ × O)))
    (hact : ∀ s e, SPComp.NoFail (act s e)) (dflt : O) :
    MultiHybrid (σ × Option (C → OTree K C (σ × O))) E O K C where
  init := (init, none)
  fuel := fuel
  start s e := SPComp.map (decide s.1) (act s.1 e)
  resume s a := SPComp.pure (onAnswer dflt s a)
  finish s a := SPComp.pure (onLast dflt s a)
  start_noFail s e := by
    simp only [SPComp.map]
    exact Assumptions.SPComp.bind_noFail (hact _ _) fun _ => SPComp.pure_noFail _
  resume_noFail _ _ := SPComp.pure_noFail _
  finish_noFail _ _ := SPComp.pure_noFail _

end OTree

variable {Msg PK SK Sig K C : Type}

/-! ## The functionality -/

/-- The honest output of a signing attempt: the signature, or `err` when there is none. -/
def sigOut : Option Sig → SigOut PK Sig
  | some σ => .sig σ
  | none => .err

/-- A signing algorithm with oracle access, registered by the adversary: a verification key, a
signing procedure that samples the query tree of an attempt, never fails and does not use the
heap, and the query tree of a verification. -/
structure SigAlgO (Msg PK Sig K C : Type) where
  /-- The verification key. -/
  vk : PK
  /-- The signing procedure: the query tree of an attempt. -/
  sign : Msg → SPComp (OTree K C (Option Sig))
  /-- The query tree of a verification. -/
  verify : PK → Msg → Sig → OTree K C Bool
  /-- The signing procedure never fails. -/
  sign_noFail : ∀ m, SPComp.NoFail (sign m)
  /-- The signing procedure does not use the heap. -/
  sign_isPure : ∀ m, SPComp.IsPure (sign m)

/-- The state of `F_SIG` with oracle access: the registered algorithm and the submitted
messages, each with the signature of its attempt when there is one. -/
structure FSigStO (Msg PK Sig K C : Type) where
  /-- The registered algorithm. -/
  alg : Option (SigAlgO Msg PK Sig K C)
  /-- The submitted messages with the signatures of their attempts. -/
  signed : List (Msg × Option Sig)

section Rule

variable [DecidableEq Msg] [DecidableEq PK] [DecidableEq Sig]

/-- The verification rule of `F_SIG` at the result `b` of the registered verification: under
the registered key `pk`, `true` on a recorded pair and `false` on a message never submitted;
otherwise `b`. -/
def verifyRuleO (pk : PK) (signed : List (Msg × Option Sig)) (m : Msg) (σ : Sig) (vk : PK)
    (b : Bool) : Bool :=
  if vk = pk then
    if (m, some σ) ∈ signed then true
    else if signed.any (fun p => decide (p.1 = m)) then b else false
  else b

/-- A forgery: the verification accepts, under the signer's key `pk`, a message never
submitted. -/
def isForgeryO (pk : PK) (signed : List (Msg × Option Sig)) (m : Msg) (vk : PK) (b : Bool) :
    Bool :=
  decide (vk = pk) && !(signed.any fun p => decide (p.1 = m)) && b

/-- An inconsistency: the verification rejects, under the signer's key `pk`, a recorded
pair. -/
def isInconsO (pk : PK) (signed : List (Msg × Option Sig)) (m : Msg) (σ : Sig) (vk : PK)
    (b : Bool) : Bool :=
  decide (vk = pk) && decide ((m, some σ) ∈ signed) && !b

/-- Without a forgery and without an inconsistency, the verification rule of `F_SIG` returns
the result of the verification. -/
theorem verifyRuleO_eq (pk : PK) (signed : List (Msg × Option Sig)) (m : Msg) (σ : Sig)
    (vk : PK) (b : Bool) (hf : isForgeryO pk signed m vk b = false)
    (hi : isInconsO pk signed m σ vk b = false) : verifyRuleO pk signed m σ vk b = b := by
  unfold verifyRuleO isForgeryO isInconsO at *
  grind

/-- Replay of a recorded pair: the rule answers `true` whatever the verification returns. -/
theorem verifyRuleO_recorded (pk : PK) (signed : List (Msg × Option Sig)) (m : Msg) (σ : Sig)
    (b : Bool) (h : (m, some σ) ∈ signed) : verifyRuleO pk signed m σ pk b = true := by
  simp [verifyRuleO, h]

/-- A message never submitted: the rule answers `false` whatever the verification returns. -/
theorem verifyRuleO_fresh (pk : PK) (signed : List (Msg × Option Sig)) (m : Msg) (σ : Sig)
    (b : Bool) (h : ∀ p ∈ signed, p.1 ≠ m) : verifyRuleO pk signed m σ pk b = false := by
  unfold verifyRuleO
  grind

/-- One activation of `F_SIG` with oracle access, as a query tree: the first registration
installs the algorithm; `keyGen` returns the registered key; `sign m` runs an attempt of the
registered signing procedure and records `m` with its result; `verify m σ vk` runs the
registered verification and applies `verifyRuleO`. Before a registration every honest event
is answered by `err`. -/
noncomputable def fsigOAct (t : FSigStO Msg PK Sig K C) :
    SigEv Msg PK Sig ⊕ SigAlgO Msg PK Sig K C →
      SPComp (OTree K C (FSigStO Msg PK Sig K C × (SigOut PK Sig ⊕ Unit)))
  | .inr a => SPComp.pure (.ret ({ t with alg := some (t.alg.getD a) }, .inr ()))
  | .inl e =>
    match t.alg, e with
    | none, _ => SPComp.pure (.ret (t, .inl .err))
    | some a, .keyGen => SPComp.pure (.ret (t, .inl (.vk a.vk)))
    | some a, .sign m =>
      SPComp.map (OTree.map fun r => ({ t with signed := (m, r) :: t.signed }, .inl (sigOut r)))
        (a.sign m)
    | some a, .verify m σ vk =>
      SPComp.pure ((a.verify vk m σ).map fun b =>
        (t, .inl (.result (verifyRuleO a.vk t.signed m σ vk b))))

/-- The activations of `F_SIG` with oracle access never fail. -/
theorem fsigOAct_noFail (t : FSigStO Msg PK Sig K C)
    (e : SigEv Msg PK Sig ⊕ SigAlgO Msg PK Sig K C) : SPComp.NoFail (fsigOAct t e) := by
  rcases e with e | a
  · rcases t with ⟨_ | a, signed⟩ <;> rcases e with _ | m | ⟨m, σ, vk⟩ <;>
      simp only [fsigOAct, SPComp.map] <;>
      first
      | exact SPComp.pure_noFail _
      | exact Assumptions.SPComp.bind_noFail (a.sign_noFail m) fun _ => SPComp.pure_noFail _
  · exact SPComp.pure_noFail _


/-- **The signature functionality `F_SIG` with oracle access**, as a multi-call hybrid over the
oracle interface `(K, C)` with at most `d + 1` queries per activation: the honest port of
`SigEv` and the adversary port of registrations. -/
noncomputable def fsigO (d : ℕ) :
    MultiHybrid
      (FSigStO Msg PK Sig K C ×
        Option (C → OTree K C (FSigStO Msg PK Sig K C × (SigOut PK Sig ⊕ Unit))))
      (SigEv Msg PK Sig ⊕ SigAlgO Msg PK Sig K C) (SigOut PK Sig ⊕ Unit) K C :=
  OTree.hybrid ⟨none, []⟩ d fsigOAct fsigOAct_noFail (.inl .err)

end Rule

end CatCrypt.Crypto.Signatures.FSigRO

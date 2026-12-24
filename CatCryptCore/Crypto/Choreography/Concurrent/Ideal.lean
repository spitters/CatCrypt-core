/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.Source

/-!
# Events and outputs of a Viaduct ideal functionality

The input events and outputs shared by the ideal functionality `F_P` of a source program
(Acay, Gancher, Recto and Myers, CSF 2024, §V; `SecureSynthesis.IdealEnv`) and the corruption
semantics of a choreography (`SecureSynthesis.ChoreoSys`). Honest hosts supply inputs `(h, v)`; the
adversary supplies the inputs of malicious hosts, values of pending untrusted bindings, and
activations declaring an override set `ov : CostedOv`, a membership test with the price of each
read. Outputs go to honest hosts, to the
adversary for corrupt hosts, or leak the value of a public binding to the adversary.

## Main definitions

* `CostedOv`, `CostedOv.read`: the override set of an activation and one priced read of it.
* `InA`: adversarial input events (`advInput h v`, `advValue v`, `activate ov`).
* `IEvent`: input events, honest or adversarial.
* `overrideOf`: the override set an input event declares.
* `Out`: outputs (`out h v`, `toAdv h v`, `leak x l v`).
* `leakOf`, `outOf`: the leak of a binding when its label is public, and the output of a
  value to a host, to the adversary when the host is corrupt.
* `inputSchedule`: the honest inputs an honest run of an event tree consumes, in program
  order.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

open CatCrypt.Core

/-- The override set of an activation with its read cost: `mem x` holds when the adversary
supplies the value of the untrusted binding `x`, `cost x` is the price of one read of the
activation set at `x`, and `price` is a declared bound on every such price, so that the import
of an activation is `1 + price`. -/
structure CostedOv where
  /-- Membership of a variable in the override set. -/
  mem : Var → Bool
  /-- The price of one read of the activation set at a variable. -/
  cost : Var → Nat
  /-- The declared price of the activation: a bound on the price of every read. -/
  price : Nat
  /-- Every read costs at most the declared price. -/
  cost_le : ∀ x, cost x ≤ price

/-- One read of the activation set `o` at `x`: whether `x` is in the override set. -/
def CostedOv.read (o : CostedOv) (x : Var) : Bool := o.mem x

/-- The price of one read `o.read x` of the activation set: `o.cost x`. -/
def CostedOv.read.timedCost (o : CostedOv) (x : Var) : Nat := o.cost x

/-- The unfolding lemma of `CostedOv.read`: a read is membership in `mem`. -/
@[simp] theorem CostedOv.read_eq (o : CostedOv) : o.read = o.mem := rfl

/-- Adversarial input events of the ideal functionality. -/
inductive InA (LL : LocalLang) (H : Type) where
  /-- The input `v` of the malicious host `h`. -/
  | advInput (h : H) (v : LL.Val)
  /-- The value `v` of the pending untrusted binding. -/
  | advValue (v : LL.Val)
  /-- An activation without input, declaring the override set `ov.mem`, priced per read by
  `ov.cost`, at most the declared price `ov.price`: the untrusted bindings whose values the
  adversary supplies. -/
  | activate (ov : CostedOv)

/-- Outputs of the ideal functionality. -/
inductive Out (LL : LocalLang) (H L : Type) where
  /-- Output `v` to the honest host `h`. -/
  | out (h : H) (v : LL.Val)
  /-- Output `v` to the corrupt host `h`, delivered to the adversary. -/
  | toAdv (h : H) (v : LL.Val)
  /-- The value `v` of the public binding `x` of label `l`, delivered to the adversary. -/
  | leak (x : Var) (l : L) (v : LL.Val)

/-- The input events of the ideal functionality: honest inputs `(h, v)` or adversarial
inputs. -/
abbrev IEvent (LL : LocalLang) (H : Type) : Type :=
  (H × LL.Val) ⊕ InA LL H

variable {LL : LocalLang} {H L : Type}

/-- The override set declared by an input event: `o.read` for `activate o`, otherwise the
current set `ov`. -/
def overrideOf (e : IEvent LL H) (ov : Var → Bool) : Var → Bool :=
  match e with
  | .inr (.activate o) => o.read
  | _ => ov

section Ideal

variable (pub : L → Bool) (corrupt : H → Bool)

/-- The leak of the binding `x : l := v`: one `leak` output when `l` is public. -/
def leakOf (x : Var) (l : L) (v : LL.Val) : List (Out LL H L) :=
  if pub l then [.leak x l v] else []

/-- The output of `v` to host `h`: to the adversary when `h` is corrupt. -/
def outOf (h : H) (v : LL.Val) : Out LL H L :=
  if corrupt h then .toAdv h v else .out h v

end Ideal

/-- The honest inputs an honest run of an event tree consumes from the hosts' queues, in
program order. -/
def inputSchedule [DecidableEq H] {α : Type} :
    EvTree LL H L α → (H → List LL.Val) → List (H × LL.Val)
  | .ret _, _ => []
  | .op (Event.input h) k, q =>
      match q h with
      | [] => []
      | v :: vs => (h, v) :: inputSchedule (k v) (Function.update q h vs)
  | .op (Event.output _ _) k, q => inputSchedule (k ()) q
  | .op (Event.assign _ _ v) k, q => inputSchedule (k v) q
  | .op Event.stuck _, _ => []

end CatCrypt.SecureSynthesis

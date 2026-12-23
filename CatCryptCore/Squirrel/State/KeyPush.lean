/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.RONames

/-!
# A keyed hash pushed into a candidate search

After `ro_names_ruleS` the key of an encryption is a candidate search
`ite (key = key c₁) (ans c₁) (… (ans x s))`, whose branches are names. The rules of keyed
primitives (`intctxt_ad_ruleS`) read a key position that is a name, so the hash is moved into the
branches: `STm.pushKey hs` rewrites every `h(t, ite c k₁ k₂)` with `hs h` to
`ite c h(t, k₁) h(t, k₂)`, recursively in the branches. The rewrite keeps the value of every term
(`STm.eval_pushKey`, from `STm.eval_hash_ite`), so the protocol with every term rewritten is
equivalent to the protocol with bound `0` (`SqProtoS.indist_pushKey`).

## Main results

* `STm.pushHash`, `STm.eval_pushHash` — a hash pushed into the branches of its key.
* `STm.pushKey`, `STm.eval_pushKey` — every hash of the symbols `hs` pushed into the branches of
  its key, with the value of the term.
* `SqProtoS.pushKey`, `SqProtoS.indist_pushKey` — the protocol with every term rewritten, and
  its equivalence to the protocol with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent

variable {N : NameSig} {F : FunSig N}

namespace STm

variable {V : Type}

/-- The hash `h(t, k)` with `h` pushed into the branches of the conditionals at the head of the
key: `h(t, ite c k₁ k₂)` becomes `ite c h(t, k₁) h(t, k₂)`, recursively in the branches. -/
def pushHash (h : F.Hs) (t : STm N F V) : STm N F V → STm N F V
  | .ite c k₁ k₂ => .ite c (pushHash h t k₁) (pushHash h t k₂)
  | k => .hash h t k

/-- A hash pushed into the branches of its key has the value of the hash. -/
theorem eval_pushHash (h : F.Hs) (t k : STm N F V) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) : (pushHash h t k).eval ν inp ρ = (STm.hash h t k).eval ν inp ρ := by
  induction k with
  | ite c k₁ k₂ _ ih₁ ih₂ =>
    rw [eval_hash_ite]
    simp only [pushHash, eval, ih₁, ih₂]
  | _ => rfl

/-- Every `hash h t (ite c k₁ k₂)` with `h ∈ hs` rewritten to `ite c (hash h t k₁) (hash h t k₂)`,
recursively. -/
def pushKey (hs : F.Hs → Bool) : STm N F V → STm N F V
  | .name s i => .name s i
  | .cst c => .cst c
  | .bool b => .bool b
  | .fn f t => .fn f (pushKey hs t)
  | .hash h t k => if hs h then pushHash h (pushKey hs t) (pushKey hs k)
      else .hash h (pushKey hs t) (pushKey hs k)
  | .pair t u => .pair (pushKey hs t) (pushKey hs u)
  | .fst t => .fst (pushKey hs t)
  | .snd t => .snd (pushKey hs t)
  | .ite c t e => .ite (pushKey hs c) (pushKey hs t) (pushKey hs e)
  | .eq t u => .eq (pushKey hs t) (pushKey hs u)
  | .input => .input
  | .var x => .var x

/-- **The value of the rewrite.** Pushing the hashes of `hs` into the branches of their keys
keeps the value of a term. -/
theorem eval_pushKey (hs : F.Hs → Bool) (t : STm N F V) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) : (t.pushKey hs).eval ν inp ρ = t.eval ν inp ρ := by
  induction t with
  | hash h t k iht ihk =>
    by_cases hh : hs h = true
    · simp only [pushKey, hh, ite_true]
      rw [eval_pushHash]
      simp only [eval, iht, ihk]
    · simp only [pushKey, hh, Bool.false_eq_true, ite_false, eval, iht, ihk]
  | _ => simp_all [pushKey, eval]

end STm

namespace SqProtoS

variable {A : ActSig} {C : CellSig}

/-- The protocol with every term rewritten by `STm.pushKey hs`. -/
def pushKey (P : SqProtoS N F A C) (hs : F.Hs → Bool) : SqProtoS N F A C where
  init r := (P.init r).pushKey hs
  cond a i := (P.cond a i).pushKey hs
  out a i := (P.out a i).pushKey hs
  upd a i r := (P.upd a i r).map (STm.pushKey hs)
  dep := P.dep

/-- The cells of the rewritten protocol have the values of the cells of `P`. -/
theorem cellVal_pushKey (P : SqProtoS N F A C) (hs : F.Hs → Bool) (ν : NameVal N)
    (w : SqStore F C) : (P.pushKey hs).cellVal ν w = P.cellVal ν w := by
  funext r
  simp only [cellVal, pushKey, STm.eval_pushKey]

/-- **The rewrite of the keys is an equivalence.** The protocol with every hash of `hs` pushed
into the branches of its key is equivalent to `P` with bound `0`. -/
theorem indist_pushKey (P : SqProtoS N F A C) (hs : F.Hs → Bool) :
    Indist P.sysS (P.pushKey hs).sysS fun _ _ => 0 := by
  refine SqProtoS.indist_of_holds_agree (fun _ _ _ => true) rfl (fun ν h e _ => ?_)
    (SqHoldsHS.of_inv P _ (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ => trivial)
      fun ν t _ => by simp [locBadH])
  refine ⟨?_, ?_, ?_⟩
  · simp only [condVal, cellVal_pushKey]
    simp only [pushKey, STm.eval_pushKey]
  · simp only [outVal, cellVal_pushKey]
    simp only [pushKey, STm.eval_pushKey]
  · funext r
    simp only [updStore, cellVal_pushKey]
    cases hu : P.upd e.act e.ix r with
    | none => simp [pushKey, hu]
    | some u => simp [pushKey, hu, STm.eval_pushKey]

end SqProtoS

end CatCrypt.Crypto.SquirrelLogic

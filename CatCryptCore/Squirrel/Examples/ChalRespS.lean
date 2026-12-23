/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.FlowState

/-!
# A responder that reads its first input in its second block

The responder of a keyed challenge-response, as a flow description with one role and `m`
sessions. Session `j` receives `x` in its first block and outputs its nonce `nR[j]`; its second
block receives `y` and accepts when `y = h(⟨x, nR[j]⟩, key)`, a test that reads the earlier input
`x`. The description is outside `FlowDesc.SqOK`, so `toSq` does not express it; `toSqS` stores
`x` in the cell of the first block of session `j`.

## Main results

* `crDesc` — the flow description, over any function signature with a hash symbol `hs`.
* `crDesc_condVal_accept` — at the store after a history, the acceptance test of session `j` is
  `y = h(⟨x, nR[j]⟩, key)` with `x` the first input of session `j` recorded in the history.
* `crDesc_fresh` — through `fresh_localS`: no input of the run equals the name `nE`, which the
  protocol does not use, except with probability `q / |V|`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.ChalRespS

open scoped ENNReal

/-! ## Names and actions -/

/-- Name symbols: the key, the responder's nonces and a nonce that the protocol does not use. -/
inductive CSym
  | key
  | nr
  | ne
  deriving DecidableEq

/-- The three name symbols. -/
instance CSym.fintype : Fintype CSym :=
  ⟨{.key, .nr, .ne}, fun x => by cases x <;> simp⟩

/-- Index types: one key, the nonces `nR[j]` of the `m` sessions, and one nonce `nE`. -/
abbrev cIdx (m : ℕ) : CSym → Type
  | .key => Unit
  | .nr => Fin m
  | .ne => Unit

/-- The index types are finite. -/
instance cIdx.fintype (m : ℕ) (s : CSym) : Fintype (cIdx m s) := by
  cases s <;> infer_instance

/-- The index types have decidable equality. -/
instance cIdx.decEq (m : ℕ) (s : CSym) : DecidableEq (cIdx m s) := by
  cases s <;> infer_instance

variable (m : ℕ) (V : Type) [Fintype V] [Nonempty V]

/-- The names with `m` sessions and values in `V`. -/
noncomputable abbrev cNames : NameSig where
  Sym := CSym
  Idx := cIdx m
  Val _ := V

/-- Actions: the first block, and the success and failure actions of the second block. -/
inductive CAct
  | r0
  | r1
  | r1f
  deriving DecidableEq

/-- The three actions. -/
instance CAct.fintype : Fintype CAct :=
  ⟨{.r0, .r1, .r1f}, fun x => by cases x <;> simp⟩

/-- The actions, each indexed by the session. -/
abbrev cActs : ActSig where
  Act := CAct
  Ix _ := Fin m

/-! ## The flow description -/

variable {m V} {F : FunSig (cNames m V)} (hs : F.Hs)

/-- The first block of session `j`: no check, output `nR[j]`. -/
def blk0 (j : Fin m) : Block (cNames m V) F Empty (Fin 0) where
  checks := []
  event := none
  out := .name CSym.nr j
  onFail := none

/-- The second block of session `j`: accept the input `y` when `y = h(⟨x, nR[j]⟩, key)`, `x` the
input of the first block (variable `0`). -/
def blk1 (j : Fin m) : Block (cNames m V) F Empty (Fin 1) where
  checks := [.test (.eq .input
    (.hash hs (.pair (.var 0) (.name CSym.nr j)) (.name CSym.key ())))]
  event := none
  out := .bool true
  onFail := some (.bool false)

/-- The blocks of session `j`. -/
def blkOf (j : Fin m) : (b : Fin 2) → Block (cNames m V) F Empty (Fin b.val)
  | ⟨0, _⟩ => blk0 j
  | ⟨1, _⟩ => blk1 hs j

/-- **The responder as a flow description.** One role with `m` sessions of two blocks; the
action `r0` is the first block, `r1` and `r1f` the success and failure actions of the second. -/
def crDesc : FlowDesc (cNames m V) F (cActs m) where
  Role := Unit
  Sess _ := Fin m
  len _ := 2
  Evt := Empty
  blk _ j b := blkOf hs j b
  role _ := ()
  pos
    | .r0 => 0
    | .r1 => 1
    | .r1f => 1
  ok
    | .r1f => false
    | _ => true
  sess _ j := j

/-- The role type of `crDesc` is finite. -/
instance : Fintype (crDesc hs).Role := inferInstanceAs (Fintype Unit)

/-- The role type of `crDesc` has decidable equality. -/
instance : DecidableEq (crDesc hs).Role := inferInstanceAs (DecidableEq Unit)

/-- The session types of `crDesc` are finite. -/
instance (r : (crDesc hs).Role) : Fintype ((crDesc hs).Sess r) :=
  inferInstanceAs (Fintype (Fin m))

/-- The session types of `crDesc` have decidable equality. -/
instance (r : (crDesc hs).Role) : DecidableEq ((crDesc hs).Sess r) :=
  inferInstanceAs (DecidableEq (Fin m))

/-! ## Properties of its protocol with cells -/

open Classical in
/-- **The acceptance test reads the first input.** At the store after the history `h`, the
condition of the success action of the second block of session `j` at the input `y` holds
exactly when `y = h(⟨x, nR[j]⟩, key)`, `x` the input of the first block of session `j`
recorded in `h`. -/
theorem crDesc_condVal_accept (ν : NameVal (cNames m V)) (h : SqHist F (cActs m)) (j : Fin m)
    (y : SqMsg F) :
    (crDesc hs).toSqS.condVal ν ((crDesc hs).toSqS.storeOf ν h) CAct.r1 j y =
      decide (y = F.hash hs
        (.pair ((crDesc hs).inputAt h ((crDesc hs).cellAt () j ⟨0, Nat.two_pos⟩))
          (.name CSym.nr (ν CSym.nr j))) (.name CSym.key (ν CSym.key ()))) := by
  rw [FlowDesc.toSqS_condVal]
  simp only [crDesc, FlowDesc.blkAt, blkOf, blk1, Check.tm, STm.eval, Msg.isTrue,
    FlowDesc.earlier, List.all_cons, List.all_nil, Bool.and_true, Bool.cond_true]
  rfl

/-- **Freshness through a stateful rule.** In the protocol with cells of the responder, no input
of an executed action equals the nonce `nE`, except with probability at most `q / |V|`, `q` the
number of activations of the environment. -/
theorem crDesc_fresh :
    SqHoldsHS (crDesc hs).toSqS
      (fun ν _ x => freshFml (N := cNames m V) CSym.ne () (fun _ _ => .input) ν x)
      fun _ Z => (Z.input.rounds : ℝ≥0∞) / Fintype.card V := by
  refine fresh_localS (crDesc hs).toSqS CSym.ne () (fun _ _ => .input) ?_ ?_
  · refine FlowDesc.toSqS_fresh _ _ _ fun a i => ?_
    cases a <;>
      simp [crDesc, FlowDesc.blkAt, blkOf, blk0, blk1, Block.guard, STm.conj, Check.tm,
        STm.occurs]
  · intro _ _
    rfl

end CatCrypt.Crypto.SquirrelLogic.Examples.ChalRespS

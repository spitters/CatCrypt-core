/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.NoiseIKKey
public import CatCryptCore.Squirrel.State.Reach

/-!
# Secrecy of the Noise IK session key

The flow `IKAuth.ikSec` computes the two keys of the Noise IK key schedule of `IKAuth.ikProto`
into their cells, `k1 = kdf(ss, es)` and `k2 = kdf(⟨k1, se⟩, ee)`, outputs the public keys
`⟨g^eI, g^sI⟩` and `g^eR`, reveals the static secret keys `sI`, `sR` and the key `k1` once `k1` is
computed, and outputs the session key `k2` from its cell at the test. It is equivalent to the flow
`IKAuth.ikSecRand` in which the test outputs the fresh key `key2[()]`, which occurs nowhere else,
with bound the snPRF-ODH advantage of `snPrfOdhRed` of the reduction of the environment against
the simulator of the PRF-ODH rule over cells (`IKAuth.ikSec_ror`). The session key of the honest
pair is therefore indistinguishable from a uniform key, even when both static keys and the key of
message 1 are revealed: the forward secrecy of `k2` from the ephemeral value `ee`.

The rule replaces `k2` (spot `IKAuth.ikSpot2`: the exponents `eR`, `eI` and the fresh key `key2`)
by the fresh key in its cell; the static keys, `k1` and the value `es` occur only as names the
simulator samples. The flow with the fresh key in the cell is `IKAuth.ikSecRand` with bound `0`:
the test follows the key computation of message 2, so the cell holds the fresh key whenever the
test is enabled.

## Main results

* `IKAuth.ikSec`, `IKAuth.ikSec_sep`, `IKAuth.ikSec_odh` — the flow, its separation at the names
  of the PRF-ODH game of `k2`, and the replacement of `k2` by the fresh key in its cell.
* `IKAuth.ikSecOdh_upd`, `IKAuth.ikSecOdh_store`, `IKAuth.ikSecOdh_rand` — the update of the cell
  of `k2` and the cell at the reachable histories of the flow with the fresh key in the cell, and
  its equivalence with bound `0` to `IKAuth.ikSecRand`.
* `IKAuth.ikSec_ror` — the session key is indistinguishable from the fresh key, with bound the
  snPRF-ODH advantage.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.IKAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {X K M : Type} [Fintype X] [Nonempty X] [SampleableType K] [Inhabited K]
  [Fintype M] [Nonempty M]

variable {G : Type} [Inhabited G]

variable (gpow : X → G) (dh : G → X → G) (kdf : G → Msg (kNames X K M) (G ⊕ K) → K)
  (aenc adec : K → Msg (kNames X K M) (G ⊕ K) → Msg (kNames X K M) (G ⊕ K))

/-! ## The flow -/

/-- Actions: the two key computations, the revelation of the static keys and of `k1`, and the
test of the session key. -/
inductive SAct
  | ka1
  | ka2
  | reveal
  | test
  deriving DecidableEq

/-- The four actions. -/
instance SAct.fintype : Fintype SAct :=
  ⟨{.ka1, .ka2, .reveal, .test}, fun x => by cases x <;> simp⟩

/-- One instance of each action. -/
abbrev sActs : ActSig where
  Act := SAct
  Ix _ := Unit

/-- The dependencies: the key computation of message 2 and the revelation follow the key
computation of message 1, the test follows the key computation of message 2. -/
def sDep : (a : SAct) → Unit → (b : SAct) → Unit → Bool
  | .ka2, _, .ka1, _ => true
  | .reveal, _, .ka1, _ => true
  | .test, _, .ka2, _ => true
  | _, _, _, _ => false

/-- **The flow of the IK session key with its test.** The initiator outputs `⟨g^eI, g^sI⟩` and
stores `k1 = kdf(ss, es)`; the responder outputs `g^eR` and stores `k2 = kdf(⟨k1, se⟩, ee)`; the
revelation outputs `⟨sI, ⟨sR, k1⟩⟩`; the test outputs `k2`. -/
noncomputable def ikSec : SqProtoS (kNames X K M) (kFun gpow dh kdf aenc adec) sActs kCells where
  init _ := .bool false
  cond _ _ := .bool true
  out a _ := match a with
    | .ka1 => .pair (.fn () (.name KSym.eI ())) (.fn () (.name KSym.sI ()))
    | .ka2 => .fn () (.name KSym.eR ())
    | .reveal => .pair (.name KSym.sI ()) (.pair (.name KSym.sR ()) (.var kc1))
    | .test => .var kc2
  upd a _ r := match a, r with
    | .ka1, ⟨.k1, _⟩ => some ((ikSpot1 gpow dh kdf aenc adec).prfT
        (ikSpot1 gpow dh kdf aenc adec).gbT (ikLabel1 gpow dh kdf aenc adec))
    | .ka2, ⟨.k2, _⟩ => some ((ikSpot2 gpow dh kdf aenc adec).prfT
        (ikSpot2 gpow dh kdf aenc adec).gbT (ikLabel2 gpow dh kdf aenc adec))
    | _, _ => none
  dep := sDep

/-- The flow is separated at the names of the PRF-ODH game of `k2`. -/
theorem ikSec_sep :
    (ikSec gpow dh kdf aenc adec).OdhSepAt (ikSpot2 gpow dh kdf aenc adec)
      (ikOwn2 gpow dh kdf aenc adec) SAct.ka2 () kc2 (ikLabel2 gpow dh kdf aenc adec) := by
  refine ⟨fun r s j h => by simp [ikSec, STm.occurs] at h, fun a i => ?_,
    fun a i r t ht hn => ?_, ?_⟩
  · cases a <;> simp [ikSec, STm.OdhSep, ikSpot2, OdhSpot.toDH, DHSpot.lensR, DHSpot.lensL,
      NameLens.prod, NameLens.name, ikOwn2]
  · obtain ⟨r, ⟨⟩⟩ := r
    cases a <;> cases r <;> simp [ikSec] at ht
    · subst ht
      simp [STm.OdhSep, ikSpot1, ikSpot2, ikLabel1, OdhSpot.prfT, OdhSpot.gbT, OdhSpot.toDH,
        DHSpot.lensR, DHSpot.lensL, NameLens.prod, NameLens.name, ikOwn2]
    · exact absurd ⟨rfl, rfl⟩ hn
  · simp [ikLabel2, STm.OdhSep, ikSpot2, OdhSpot.toDH, DHSpot.lensR, DHSpot.lensL,
      NameLens.prod, NameLens.name, ikOwn2]

open Classical in
/-- **The session key is replaced by a fresh key.** The flow is equivalent to the flow with the
fresh key `key2[()]` in the cell of `k2`, with bound at the environment `Z` the snPRF-ODH
advantage, for the public map `x ↦ g^x` and the function `(u, S, m) ↦ kdf(S^u, m)`, of
`snPrfOdhRed` of the reduction of `Z` against `odhSimS`. -/
theorem ikSec_odh :
    Indist (ikSec gpow dh kdf aenc adec).sysS
      ((ikSec gpow dh kdf aenc adec).odhAt (ikSpot2 gpow dh kdf aenc adec) SAct.ka2 () kc2).sysS
      fun _ Z =>
        snPrfOdhAdvantage
          (fun x => (.dat (.inl (gpow x)) : SqMsg (kFun gpow dh kdf aenc adec)))
          (fun u S m => kdf (dh (grp S) u) m)
          (fun pu pv => snPrfOdhRed pu pv
            ((odhSimS (ikSpot2 gpow dh kdf aenc adec) (fun r : K => .dat (Sum.inr r))
              (ikSec gpow dh kdf aenc adec) SAct.ka2 () kc2
              (ikLabel2 gpow dh kdf aenc adec)).oprot.reduction Z)) :=
  odh_ruleS (ikSpot2 gpow dh kdf aenc adec) (by simp [ikSpot2]) (by simp [ikSpot2])
    (by simp [ikSpot2]) (Equiv.refl X) (Equiv.refl X) (Equiv.refl K)
    (fun x => (.dat (.inl (gpow x)) : SqMsg (kFun gpow dh kdf aenc adec)))
    (fun u S m => kdf (dh (grp S) u) m) (fun r : K => .dat (Sum.inr r)) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (ikSec gpow dh kdf aenc adec) SAct.ka2 () kc2 (ikLabel2 gpow dh kdf aenc adec) rfl
    (ikSec_sep gpow dh kdf aenc adec)

/-- The flow with the fresh key `key2[()]` in the cell of `k2`, the right side of `ikSec_odh`. -/
noncomputable abbrev ikSecOdh :
    SqProtoS (kNames X K M) (kFun gpow dh kdf aenc adec) sActs kCells :=
  (ikSec gpow dh kdf aenc adec).odhAt (ikSpot2 gpow dh kdf aenc adec) SAct.ka2 () kc2

/-- **The flow with a random session key.** As `ikSec`, with the test outputting the fresh key
`key2[()]`, which occurs nowhere else, and no update of the cell of `k2`. -/
noncomputable def ikSecRand :
    SqProtoS (kNames X K M) (kFun gpow dh kdf aenc adec) sActs kCells where
  init _ := .bool false
  cond _ _ := .bool true
  out a _ := match a with
    | .ka1 => .pair (.fn () (.name KSym.eI ())) (.fn () (.name KSym.sI ()))
    | .ka2 => .fn () (.name KSym.eR ())
    | .reveal => .pair (.name KSym.sI ()) (.pair (.name KSym.sR ()) (.var kc1))
    | .test => .fn () (.name KSym.key2 ())
  upd a _ r := match a, r with
    | .ka1, ⟨.k1, _⟩ => some ((ikSpot1 gpow dh kdf aenc adec).prfT
        (ikSpot1 gpow dh kdf aenc adec).gbT (ikLabel1 gpow dh kdf aenc adec))
    | _, _ => none
  dep := sDep

/-! ## The flow with the fresh key in the cell -/

/-- The update of the cell of `k2` in the flow with the fresh key in the cell: `key2[()]` at the
key computation of message 2, none elsewhere. -/
theorem ikSecOdh_upd (a : SAct) :
    (ikSecOdh gpow dh kdf aenc adec).upd a () kc2 =
      if a = SAct.ka2 then some (.fn () (.name KSym.key2 ())) else none := by
  cases a <;> simp [SqProtoS.odhAt, ikSec, kc1, kc2, ikSpot2]

/-- In a reachable history of the flow with the fresh key in the cell whose `exec` value is true
and which contains the key computation of message 2, the cell of `k2` holds `key2[()]`. -/
theorem ikSecOdh_store (ν : NameVal (kNames X K M))
    {h : SqHist (kFun gpow dh kdf aenc adec) sActs}
    (hR : (ikSecOdh gpow dh kdf aenc adec).Reach ν h) :
    histExec h = true →
      (⟨SAct.ka2, ()⟩ : (a : sActs.Act) × sActs.Ix a) ∈ h.map Entry.key →
        (ikSecOdh gpow dh kdf aenc adec).storeOf ν h kc2 =
          some (.dat (.inr (ν KSym.key2 ()))) := by
  induction hR with
  | nil => simp
  | @step h e hR ih =>
    intro hx hk
    by_cases hE : (ikSecOdh gpow dh kdf aenc adec).Enabled h e.act e.ix
    · rw [SqProtoS.stepKS_hist _ _ _ _ hE] at hx hk ⊢
      obtain ⟨a, ⟨⟩, inp⟩ := e
      have hx' : histExec h = true := by
        simp only [histExec_cons, SqProtoS.stepEntry, Bool.and_eq_true] at hx
        exact hx.1
      have hx1 : (SqProtoS.stepEntry _ ν (h, _) ⟨a, (), inp⟩).exec = true := hx
      simp only [SqProtoS.storeOf, hx1, ite_true]
      simp only [List.map_cons, List.mem_cons] at hk
      simp only [SqProtoS.updStore, SqProtoS.stepEntry, ikSecOdh_upd]
      by_cases ha : a = SAct.ka2
      · subst ha
        rfl
      · simp only [ha, ite_false]
        refine ih hx' (hk.resolve_left fun h' => ha ?_)
        simp only [SqProtoS.stepEntry, Entry.key, Sigma.mk.injEq] at h'
        exact h'.1.symm
    · have hs : ((ikSecOdh gpow dh kdf aenc adec).stepKS ν
          (h, (ikSecOdh gpow dh kdf aenc adec).storeOf ν h) e).1.1 = h := by
        simp [SqProtoS.stepKS, hE]
      rw [hs] at hx hk ⊢
      exact ih hx hk

/-- The update of the cell of `k1` in the flow with the fresh key in the cell of `k2`: `k1` at the
key computation of message 1, none elsewhere. -/
theorem ikSecOdh_upd1 (a : SAct) :
    (ikSecOdh gpow dh kdf aenc adec).upd a () kc1 =
      if a = SAct.ka1 then some ((ikSpot1 gpow dh kdf aenc adec).prfT
        (ikSpot1 gpow dh kdf aenc adec).gbT (ikLabel1 gpow dh kdf aenc adec)) else none := by
  cases a <;> simp [SqProtoS.odhAt, ikSec, kc1, kc2, ikSpot2]

/-- The update of the cell of `k1` in `ikSecRand`: `k1` at the key computation of message 1,
none elsewhere. -/
theorem ikSecRand_upd1 (a : SAct) :
    (ikSecRand gpow dh kdf aenc adec).upd a () kc1 =
      if a = SAct.ka1 then some ((ikSpot1 gpow dh kdf aenc adec).prfT
        (ikSpot1 gpow dh kdf aenc adec).gbT (ikLabel1 gpow dh kdf aenc adec)) else none := by
  cases a <;> simp [ikSecRand, kc1]

/-- The cell of `k1` has the same value in the flow with the fresh key in the cell of `k2` and in
`ikSecRand`, after every history: both update it with the same term, which reads no cell, at the
key computation of message 1, and nowhere else. -/
theorem ikSecOdh_store1 (ν : NameVal (kNames X K M)) :
    ∀ h : SqHist (kFun gpow dh kdf aenc adec) sActs,
      (ikSecOdh gpow dh kdf aenc adec).storeOf ν h kc1 =
        (ikSecRand gpow dh kdf aenc adec).storeOf ν h kc1
  | [] => rfl
  | x :: h => by
    obtain ⟨a, ⟨⟩, inp, ex, out⟩ := x
    have ih := ikSecOdh_store1 ν h
    cases ex
    · simpa [SqProtoS.storeOf] using ih
    · simp only [SqProtoS.storeOf, ite_true, SqProtoS.updStore, ikSecOdh_upd1, ikSecRand_upd1]
      by_cases ha : a = SAct.ka1
      · subst ha
        rfl
      · simpa [ha] using ih

/-- **The fresh key in the cell is the random session key.** The flow with the fresh key in the
cell of `k2` is equivalent to `ikSecRand`, with bound `0`. -/
theorem ikSecOdh_rand :
    Indist (ikSecOdh gpow dh kdf aenc adec).sysS (ikSecRand gpow dh kdf aenc adec).sysS
      fun _ _ => 0 := by
  refine SqProtoS.indist_of_agree_reach rfl fun ν h e hR hE hx => ?_
  have hs := ikSecOdh_store gpow dh kdf aenc adec ν hR hx
  obtain ⟨a, ⟨⟩, inp⟩ := e
  cases a
  · simp [SqProtoS.condVal, SqProtoS.outVal, ikSec, ikSecRand, SqProtoS.odhAt, STm.eval]
  · simp [SqProtoS.condVal, SqProtoS.outVal, ikSec, ikSecRand, SqProtoS.odhAt, STm.eval]
  · have hv : (ikSecOdh gpow dh kdf aenc adec).cellVal ν
        ((ikSecOdh gpow dh kdf aenc adec).storeOf ν h) kc1 =
        (ikSecRand gpow dh kdf aenc adec).cellVal ν
          ((ikSecRand gpow dh kdf aenc adec).storeOf ν h) kc1 := by
      simp only [SqProtoS.cellVal, ikSecOdh_store1 gpow dh kdf aenc adec ν h]
      rfl
    simp only [SqProtoS.condVal, SqProtoS.outVal]
    generalize (ikSecOdh gpow dh kdf aenc adec).cellVal ν
      ((ikSecOdh gpow dh kdf aenc adec).storeOf ν h) = ρ at hv ⊢
    generalize (ikSecRand gpow dh kdf aenc adec).cellVal ν
      ((ikSecRand gpow dh kdf aenc adec).storeOf ν h) = ρ' at hv ⊢
    simp [ikSec, ikSecRand, SqProtoS.odhAt, STm.eval, hv]
  · have hv : (ikSecOdh gpow dh kdf aenc adec).cellVal ν
        ((ikSecOdh gpow dh kdf aenc adec).storeOf ν h) kc2 = .dat (.inr (ν KSym.key2 ())) := by
      simp only [SqProtoS.cellVal, hs (hE.2 SAct.ka2 () rfl), Option.getD_some]
    simp only [SqProtoS.condVal, SqProtoS.outVal]
    generalize (ikSecOdh gpow dh kdf aenc adec).cellVal ν
      ((ikSecOdh gpow dh kdf aenc adec).storeOf ν h) = ρ at hv ⊢
    simp [ikSec, ikSecRand, SqProtoS.odhAt, STm.eval, hv]

/-! ## Secrecy -/

open Classical in
/-- **Secrecy of the Noise IK session key.** The flow `ikSec`, which outputs the session key
`k2` at the test and reveals both static keys and `k1`, is equivalent to the flow `ikSecRand`,
which outputs a fresh key at the test, with bound at the environment `Z` the snPRF-ODH advantage
of `snPrfOdhRed` of the reduction of `Z` against `odhSimS`. -/
theorem ikSec_ror :
    Indist (ikSec gpow dh kdf aenc adec).sysS (ikSecRand gpow dh kdf aenc adec).sysS
      fun _ Z =>
        snPrfOdhAdvantage
          (fun x => (.dat (.inl (gpow x)) : SqMsg (kFun gpow dh kdf aenc adec)))
          (fun u S m => kdf (dh (grp S) u) m)
          (fun pu pv => snPrfOdhRed pu pv
            ((odhSimS (ikSpot2 gpow dh kdf aenc adec) (fun r : K => .dat (Sum.inr r))
              (ikSec gpow dh kdf aenc adec) SAct.ka2 () kc2
              (ikLabel2 gpow dh kdf aenc adec)).oprot.reduction Z)) := by
  have h := (ikSec_odh gpow dh kdf aenc adec).trans (ikSecOdh_rand gpow dh kdf aenc adec)
  intro ζ Z
  simpa using h ζ Z

end CatCrypt.Crypto.SquirrelLogic.Examples.IKAuth

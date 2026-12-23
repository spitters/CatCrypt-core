/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.OdhS
public import CatCryptCore.Squirrel.State.IntCtxtAD

/-!
# The Noise IK key schedule at the PRF-ODH rule over cells

A two-party flow with the key schedule of the Noise IK pattern over a Diffie-Hellman group `G`,
with exponents `X`, keys `K` and messages `M`. The initiator holds the static key `sI` and the
ephemeral key `eI`, the responder the static key `sR` and the ephemeral key `eR`; the initiator
knows `g^sR`.

* Message 1 (`→ e, es, s, ss`): the initiator outputs `⟨g^eI, g^sI⟩` and stores the key
  `k1 = kdf(ss, es)` with `es = (g^eI)^sR` and `ss = (g^sR)^sI`; it then sends the payload
  `enc(⟨m1, ad1⟩, k1)`, which the responder accepts when its decryption carries `ad1`.
* Message 2 (`← e, ee, se`): the responder outputs `g^eR` and stores the key
  `k2 = kdf(⟨k1, se⟩, ee)`, chained from `k1`, with `ee = (g^eI)^eR` and `se = (g^eR)^sI`; it
  then sends `enc(⟨m2, ad2⟩, k2)`, which the initiator accepts when its decryption carries `ad2`.

Each key is the key derivation keyed by a Diffie-Hellman value of two honest keys, `es` between
`sR` and `eI` and `ee` between `eR` and `eI`, at a label in which every other occurrence of these
keys is a public value raised to another exponent. The PRF-ODH rule over cells (`odh_ruleS`)
replaces `k1` by the fresh key `key1[()]` (spot `ikSpot1`), and then `k2` by the fresh key
`key2[()]` (spot `ikSpot2`); the label of `k2` reads `k1` from its cell, which the rule reads as a
slot. On the flow `ikFresh` whose encryptions are under the two fresh names, the INT-CTXT rule
(`intctxt_ad_ruleS`) holds at each of the two decryptions.

The extracted IK code (`NoiseIK.ik_initiator_msg1`, `NoiseIK.ik_responder_msg2`) encrypts no
payload; the flow of its extracted functions is `NoiseIKFlow.ikFlow`. The payload encryptions here
are those of the Noise IK pattern, under the keys of its schedule.

## Main results

* `IKAuth.kNames`, `IKAuth.kFun`, `IKAuth.ikSpot1`, `IKAuth.ikSpot2` — the names, the function
  signature over `G` and the PRF-ODH shapes of the two keys.
* `IKAuth.ikProto` — the flow with the two keys in cells.
* `IKAuth.ikProto_odh1`, `IKAuth.ikOdh1_odh2` — the two replacements of a key by a fresh key,
  each with bound the snPRF-ODH advantage of `snPrfOdhRed` of the reduction against `odhSimS`.
* `IKAuth.ikFresh`, `IKAuth.ikFresh_ctxt1`, `IKAuth.ikFresh_ctxt2` — the flow with the encryptions
  under the fresh names, and INT-CTXT at each decryption with bound the INT-CTXT advantage of
  `intCtxtAdRed`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.IKAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

/-! ## Names and functions -/

/-- Name symbols: the four exponents of IK, the two fresh keys and the two payloads. -/
inductive KSym
  | sI
  | sR
  | eI
  | eR
  | key1
  | key2
  | msg1
  | msg2
  deriving DecidableEq

/-- The eight name symbols. -/
instance KSym.fintype : Fintype KSym :=
  ⟨{.sI, .sR, .eI, .eR, .key1, .key2, .msg1, .msg2}, fun x => by cases x <;> simp⟩

/-- Value types: exponents `X`, keys `K`, payloads `M`. -/
abbrev kVal (X K M : Type) : KSym → Type
  | .key1 => K
  | .key2 => K
  | .msg1 => M
  | .msg2 => M
  | _ => X

variable {X K M : Type} [Fintype X] [Nonempty X] [SampleableType K] [Inhabited K]
  [Fintype M] [Nonempty M]

/-- The value types are finite. -/
instance kVal.fintype (s : KSym) : Fintype (kVal X K M s) := by
  cases s <;> infer_instance

/-- The value types are nonempty. -/
instance kVal.nonempty (s : KSym) : Nonempty (kVal X K M s) := by
  cases s <;> infer_instance

variable (X K M) in
/-- The names: one of each symbol. -/
noncomputable abbrev kNames : NameSig where
  Sym := KSym
  Idx _ := Unit
  Val := kVal X K M

/-- Hash symbols: exponentiation, key derivation, encryption and decryption. -/
inductive KHs
  | exp
  | kdf
  | enc
  | dec
  deriving DecidableEq

variable {G : Type} [Inhabited G]

/-- The exponent a message stands for: the value of a name of an exponent symbol. -/
noncomputable def expOf : Msg (kNames X K M) (G ⊕ K) → Option X
  | .name KSym.sI x => some x
  | .name KSym.sR x => some x
  | .name KSym.eI x => some x
  | .name KSym.eR x => some x
  | _ => none

/-- The group element a message stands for. -/
def grp : Msg (kNames X K M) (G ⊕ K) → G
  | .dat (.inl g) => g
  | _ => default

/-- The key a message stands for: a key datum or the value of a name of `key1` or `key2`. -/
def keyOf : Msg (kNames X K M) (G ⊕ K) → K
  | .dat (.inr r) => r
  | .name KSym.key1 r => r
  | .name KSym.key2 r => r
  | _ => default

/-- The function signature over the group `G`: the function symbol maps an exponent `x` to
`gpow x` and a key name to its key; `exp(S, x)` is `dh S x`, `kdf(m, k)` is `kdf k m`, and
`enc`, `dec` are `aenc`, `adec` at the key of their second argument. -/
noncomputable abbrev kFun (gpow : X → G) (dh : G → X → G)
    (kdf : G → Msg (kNames X K M) (G ⊕ K) → K)
    (aenc adec : K → Msg (kNames X K M) (G ⊕ K) → Msg (kNames X K M) (G ⊕ K)) :
    FunSig (kNames X K M) where
  D := G ⊕ K
  Fn := Unit
  Hs := KHs
  fn _ m := match m with
    | .name KSym.key1 r => .dat (.inr r)
    | .name KSym.key2 r => .dat (.inr r)
    | m => match expOf m with
      | some x => .dat (.inl (gpow x))
      | none => .empty
  hash h m k := match h with
    | .exp => match expOf k with
      | some x => .dat (.inl (dh (grp m) x))
      | none => .empty
    | .kdf => .dat (.inr (kdf (grp k) m))
    | .enc => aenc (keyOf k) m
    | .dec => adec (keyOf k) m

variable (gpow : X → G) (dh : G → X → G) (kdf : G → Msg (kNames X K M) (G ⊕ K) → K)
  (aenc adec : K → Msg (kNames X K M) (G ⊕ K) → Msg (kNames X K M) (G ⊕ K))

/-- The PRF-ODH shapes of `k1`: the exponents `sR[()]` (`a`) and `eI[()]` (`b`), the value `es`,
and the fresh key `key1[()]`. -/
def ikSpot1 : OdhSpot (kNames X K M) (kFun gpow dh kdf aenc adec) :=
  ⟨(), KHs.exp, KHs.kdf, (), KSym.sR, (), KSym.eI, (), KSym.key1, ()⟩

/-- The PRF-ODH shapes of `k2`: the exponents `eR[()]` (`a`) and `eI[()]` (`b`), the value `ee`,
and the fresh key `key2[()]`. -/
def ikSpot2 : OdhSpot (kNames X K M) (kFun gpow dh kdf aenc adec) :=
  ⟨(), KHs.exp, KHs.kdf, (), KSym.eR, (), KSym.eI, (), KSym.key2, ()⟩

/-! ## The flow -/

/-- Actions: the initiator's key computation of message 1, its payload and the responder's
reception of it; the responder's key computation of message 2, its payload and the initiator's
reception of it. -/
inductive KAct
  | ka1
  | send1
  | recv1
  | ka2
  | send2
  | recv2
  deriving DecidableEq

/-- The six actions. -/
instance KAct.fintype : Fintype KAct :=
  ⟨{.ka1, .send1, .recv1, .ka2, .send2, .recv2}, fun x => by cases x <;> simp⟩

/-- One instance of each action. -/
abbrev kActs : ActSig where
  Act := KAct
  Ix _ := Unit

/-- Cell symbols: the keys of the two messages. -/
inductive KCell
  | k1
  | k2
  deriving DecidableEq

/-- The two cell symbols. -/
instance KCell.fintype : Fintype KCell :=
  ⟨{.k1, .k2}, fun x => by cases x <;> simp⟩

/-- Two cells, the keys of the two messages. -/
abbrev kCells : CellSig where
  Cell := KCell
  Idx _ := Unit

/-- The cell of `k1`. -/
def kc1 : CRef kCells := ⟨KCell.k1, ()⟩

/-- The cell of `k2`. -/
def kc2 : CRef kCells := ⟨KCell.k2, ()⟩

/-- The label of `k1`: `ss = (g^sR)^sI`. -/
def ikLabel1 : STm (kNames X K M) (kFun gpow dh kdf aenc adec) (CRef kCells) :=
  .hash KHs.exp (.fn () (.name KSym.sR ())) (.name KSym.sI ())

/-- The label of `k2`: `⟨k1, se⟩` with `se = (g^eR)^sI`, the key `k1` read from its cell. -/
def ikLabel2 : STm (kNames X K M) (kFun gpow dh kdf aenc adec) (CRef kCells) :=
  .pair (.var kc1) (.hash KHs.exp (.fn () (.name KSym.eR ())) (.name KSym.sI ()))

/-- The dependencies: the payload of message 1, its reception and the key computation of
message 2 follow the key computation of message 1; the payload of message 2 and its reception
follow the key computation of message 2. -/
def kDep : (a : KAct) → Unit → (b : KAct) → Unit → Bool
  | .send1, _, .ka1, _ => true
  | .recv1, _, .ka1, _ => true
  | .ka2, _, .ka1, _ => true
  | .send2, _, .ka2, _ => true
  | .recv2, _, .ka2, _ => true
  | _, _, _, _ => false

/-- **The flow with the IK key schedule.** The initiator outputs `⟨g^eI, g^sI⟩` and stores
`k1 = kdf(ss, es)`; it outputs `enc(⟨m1, ad1⟩, k1)`, and the responder accepts an input whose
decryption under `k1` carries `ad1`. The responder outputs `g^eR` and stores
`k2 = kdf(⟨k1, se⟩, ee)`; it outputs `enc(⟨m2, ad2⟩, k2)`, and the initiator accepts an input
whose decryption under `k2` carries `ad2`. -/
noncomputable def ikProto (ad1 ad2 : G ⊕ K) :
    SqProtoS (kNames X K M) (kFun gpow dh kdf aenc adec) kActs kCells where
  init _ := .bool false
  cond a _ := match a with
    | .recv1 => .eq (.snd (.hash KHs.dec .input (.var kc1))) (.cst ad1)
    | .recv2 => .eq (.snd (.hash KHs.dec .input (.var kc2))) (.cst ad2)
    | _ => .bool true
  out a _ := match a with
    | .ka1 => .pair (.fn () (.name KSym.eI ())) (.fn () (.name KSym.sI ()))
    | .send1 => .hash KHs.enc (.pair (.name KSym.msg1 ()) (.cst ad1)) (.var kc1)
    | .recv1 => .fst (.hash KHs.dec .input (.var kc1))
    | .ka2 => .fn () (.name KSym.eR ())
    | .send2 => .hash KHs.enc (.pair (.name KSym.msg2 ()) (.cst ad2)) (.var kc2)
    | .recv2 => .fst (.hash KHs.dec .input (.var kc2))
  upd a _ r := match a, r with
    | .ka1, ⟨.k1, _⟩ => some ((ikSpot1 gpow dh kdf aenc adec).prfT
        (ikSpot1 gpow dh kdf aenc adec).gbT (ikLabel1 gpow dh kdf aenc adec))
    | .ka2, ⟨.k2, _⟩ => some ((ikSpot2 gpow dh kdf aenc adec).prfT
        (ikSpot2 gpow dh kdf aenc adec).gbT (ikLabel2 gpow dh kdf aenc adec))
    | _, _ => none
  dep := kDep

/-- The lens of the names of the PRF-ODH game of `k1`. -/
noncomputable abbrev ikOwn1 : (s : KSym) → Unit → Bool :=
  ((ikSpot1 gpow dh kdf aenc adec).toDH.lensR (ikSpot1 gpow dh kdf aenc adec).c ()
    (by simp [ikSpot1, OdhSpot.toDH]) (by simp [ikSpot1, OdhSpot.toDH])
    (by simp [ikSpot1, OdhSpot.toDH]) (Equiv.refl X) (Equiv.refl X) (Equiv.refl K)).owns

/-- The lens of the names of the PRF-ODH game of `k2`. -/
noncomputable abbrev ikOwn2 : (s : KSym) → Unit → Bool :=
  ((ikSpot2 gpow dh kdf aenc adec).toDH.lensR (ikSpot2 gpow dh kdf aenc adec).c ()
    (by simp [ikSpot2, OdhSpot.toDH]) (by simp [ikSpot2, OdhSpot.toDH])
    (by simp [ikSpot2, OdhSpot.toDH]) (Equiv.refl X) (Equiv.refl X) (Equiv.refl K)).owns

/-- The flow is separated at the names of the PRF-ODH game of `k1`. -/
theorem ikProto_sep1 (ad1 ad2 : G ⊕ K) :
    (ikProto gpow dh kdf aenc adec ad1 ad2).OdhSepAt (ikSpot1 gpow dh kdf aenc adec)
      (ikOwn1 gpow dh kdf aenc adec) KAct.ka1 () kc1 (ikLabel1 gpow dh kdf aenc adec) := by
  refine ⟨fun r s j h => by simp [ikProto, STm.occurs] at h, fun a i => ?_,
    fun a i r t ht hn => ?_, ?_⟩
  · cases a <;> simp [ikProto, STm.OdhSep, ikSpot1, OdhSpot.toDH, DHSpot.lensR, DHSpot.lensL,
      NameLens.prod, NameLens.name, ikOwn1]
  · obtain ⟨r, ⟨⟩⟩ := r
    cases a <;> cases r <;> simp [ikProto] at ht
    · exact absurd ⟨rfl, rfl⟩ hn
    · subst ht
      simp [STm.OdhSep, ikSpot1, ikSpot2, ikLabel2, OdhSpot.prfT, OdhSpot.gbT, OdhSpot.toDH,
        DHSpot.lensR, DHSpot.lensL, NameLens.prod, NameLens.name, ikOwn1]
  · simp [ikLabel1, STm.OdhSep, ikSpot1, OdhSpot.toDH, DHSpot.lensR, DHSpot.lensL,
      NameLens.prod, NameLens.name, ikOwn1]

open Classical in
/-- **The key of message 1 is replaced by a fresh key.** The flow is equivalent to the flow with
the fresh key `key1[()]` in the cell of `k1`, with bound at the environment `Z` the snPRF-ODH
advantage, for the public map `x ↦ g^x` and the function `(u, S, m) ↦ kdf(S^u, m)`, of
`snPrfOdhRed` of the reduction of `Z` against `odhSimS`. -/
theorem ikProto_odh1 (ad1 ad2 : G ⊕ K) :
    Indist (ikProto gpow dh kdf aenc adec ad1 ad2).sysS
      ((ikProto gpow dh kdf aenc adec ad1 ad2).odhAt (ikSpot1 gpow dh kdf aenc adec) KAct.ka1 ()
        kc1).sysS
      fun _ Z =>
        snPrfOdhAdvantage
          (fun x => (.dat (.inl (gpow x)) : SqMsg (kFun gpow dh kdf aenc adec)))
          (fun u S m => kdf (dh (grp S) u) m)
          (fun pu pv => snPrfOdhRed pu pv
            ((odhSimS (ikSpot1 gpow dh kdf aenc adec) (fun r : K => .dat (Sum.inr r))
              (ikProto gpow dh kdf aenc adec ad1 ad2) KAct.ka1 () kc1
              (ikLabel1 gpow dh kdf aenc adec)).oprot.reduction Z)) :=
  odh_ruleS (ikSpot1 gpow dh kdf aenc adec) (by simp [ikSpot1]) (by simp [ikSpot1])
    (by simp [ikSpot1]) (Equiv.refl X) (Equiv.refl X) (Equiv.refl K)
    (fun x => (.dat (.inl (gpow x)) : SqMsg (kFun gpow dh kdf aenc adec)))
    (fun u S m => kdf (dh (grp S) u) m) (fun r : K => .dat (Sum.inr r)) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (ikProto gpow dh kdf aenc adec ad1 ad2) KAct.ka1 () kc1 (ikLabel1 gpow dh kdf aenc adec) rfl
    (ikProto_sep1 gpow dh kdf aenc adec ad1 ad2)

/-- The flow with the fresh key `key1[()]` in the cell of `k1`, the right side of
`ikProto_odh1`. -/
noncomputable abbrev ikOdh1 (ad1 ad2 : G ⊕ K) :
    SqProtoS (kNames X K M) (kFun gpow dh kdf aenc adec) kActs kCells :=
  (ikProto gpow dh kdf aenc adec ad1 ad2).odhAt (ikSpot1 gpow dh kdf aenc adec) KAct.ka1 () kc1

/-- The flow with the fresh key of message 1 is separated at the names of the PRF-ODH game of
`k2`. -/
theorem ikOdh1_sep2 (ad1 ad2 : G ⊕ K) :
    (ikOdh1 gpow dh kdf aenc adec ad1 ad2).OdhSepAt (ikSpot2 gpow dh kdf aenc adec)
      (ikOwn2 gpow dh kdf aenc adec) KAct.ka2 () kc2 (ikLabel2 gpow dh kdf aenc adec) := by
  refine ⟨fun r s j h => by simp [SqProtoS.odhAt, ikProto, STm.occurs] at h,
    fun a i => ?_, fun a i r t ht hn => ?_, ?_⟩
  · cases a <;> simp [SqProtoS.odhAt, ikProto, STm.OdhSep, ikSpot2, OdhSpot.toDH, DHSpot.lensR,
      DHSpot.lensL, NameLens.prod, NameLens.name, ikOwn2]
  · obtain ⟨r, ⟨⟩⟩ := r
    cases a <;> cases r <;> simp [SqProtoS.odhAt, ikProto, kc1] at ht
    · subst ht
      simp [STm.OdhSep, ikSpot1, ikSpot2, OdhSpot.toDH, DHSpot.lensR, DHSpot.lensL,
        NameLens.prod, NameLens.name, ikOwn2]
    · exact absurd ⟨rfl, rfl⟩ hn
  · simp [ikLabel2, STm.OdhSep, ikSpot2, OdhSpot.toDH, DHSpot.lensR, DHSpot.lensL,
      NameLens.prod, NameLens.name, ikOwn2]

open Classical in
/-- **The key of message 2 is replaced by a fresh key.** The flow with the fresh key of
message 1 is equivalent to the flow with, in addition, the fresh key `key2[()]` in the cell of
`k2`, with bound at the environment `Z` the snPRF-ODH advantage of `snPrfOdhRed` of the
reduction of `Z` against `odhSimS`. -/
theorem ikOdh1_odh2 (ad1 ad2 : G ⊕ K) :
    Indist (ikOdh1 gpow dh kdf aenc adec ad1 ad2).sysS
      ((ikOdh1 gpow dh kdf aenc adec ad1 ad2).odhAt (ikSpot2 gpow dh kdf aenc adec) KAct.ka2 ()
        kc2).sysS
      fun _ Z =>
        snPrfOdhAdvantage
          (fun x => (.dat (.inl (gpow x)) : SqMsg (kFun gpow dh kdf aenc adec)))
          (fun u S m => kdf (dh (grp S) u) m)
          (fun pu pv => snPrfOdhRed pu pv
            ((odhSimS (ikSpot2 gpow dh kdf aenc adec) (fun r : K => .dat (Sum.inr r))
              (ikOdh1 gpow dh kdf aenc adec ad1 ad2) KAct.ka2 () kc2
              (ikLabel2 gpow dh kdf aenc adec)).oprot.reduction Z)) :=
  odh_ruleS (ikSpot2 gpow dh kdf aenc adec) (by simp [ikSpot2]) (by simp [ikSpot2])
    (by simp [ikSpot2]) (Equiv.refl X) (Equiv.refl X) (Equiv.refl K)
    (fun x => (.dat (.inl (gpow x)) : SqMsg (kFun gpow dh kdf aenc adec)))
    (fun u S m => kdf (dh (grp S) u) m) (fun r : K => .dat (Sum.inr r)) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (ikOdh1 gpow dh kdf aenc adec ad1 ad2) KAct.ka2 () kc2 (ikLabel2 gpow dh kdf aenc adec)
    (by simp [SqProtoS.odhAt, ikProto, kc1, kc2])
    (ikOdh1_sep2 gpow dh kdf aenc adec ad1 ad2)

/-- The flow with both fresh keys in the cells, the right side of `ikOdh1_odh2`. -/
noncomputable abbrev ikOdh2 (ad1 ad2 : G ⊕ K) :
    SqProtoS (kNames X K M) (kFun gpow dh kdf aenc adec) kActs kCells :=
  (ikOdh1 gpow dh kdf aenc adec ad1 ad2).odhAt (ikSpot2 gpow dh kdf aenc adec) KAct.ka2 () kc2

/-! ## INT-CTXT under the fresh keys -/

/-- **The flow under the fresh keys.** As `ikProto`, with the encryptions and decryptions of
message 1 under the name `key1[()]`, those of message 2 under the name `key2[()]`, and no cell
update. -/
def ikFresh (ad1 ad2 : G ⊕ K) :
    SqProtoS (kNames X K M) (kFun gpow dh kdf aenc adec) kActs kCells where
  init _ := .bool false
  cond a _ := match a with
    | .recv1 => .eq (.snd (.hash KHs.dec .input (.name KSym.key1 ()))) (.cst ad1)
    | .recv2 => .eq (.snd (.hash KHs.dec .input (.name KSym.key2 ()))) (.cst ad2)
    | _ => .bool true
  out a _ := match a with
    | .ka1 => .pair (.fn () (.name KSym.eI ())) (.fn () (.name KSym.sI ()))
    | .send1 => .hash KHs.enc (.pair (.name KSym.msg1 ()) (.cst ad1)) (.name KSym.key1 ())
    | .recv1 => .fst (.hash KHs.dec .input (.name KSym.key1 ()))
    | .ka2 => .fn () (.name KSym.eR ())
    | .send2 => .hash KHs.enc (.pair (.name KSym.msg2 ()) (.cst ad2)) (.name KSym.key2 ())
    | .recv2 => .fst (.hash KHs.dec .input (.name KSym.key2 ()))
  upd _ _ _ := none
  dep := kDep

/-- The encryption spot of the fresh key of message 1. -/
abbrev ikAd1 (fail : SqMsg (kFun gpow dh kdf aenc adec)) :
    AdSpot (kNames X K M) (kFun gpow dh kdf aenc adec) :=
  ⟨KSym.key1, KHs.enc, KHs.dec, fail⟩

/-- The encryption spot of the fresh key of message 2. -/
abbrev ikAd2 (fail : SqMsg (kFun gpow dh kdf aenc adec)) :
    AdSpot (kNames X K M) (kFun gpow dh kdf aenc adec) :=
  ⟨KSym.key2, KHs.enc, KHs.dec, fail⟩

/-- The fresh key of message 1 occurs in `ikFresh` only as the key of encryptions and
decryptions. -/
theorem ikFresh_adPos1 (ad1 ad2 : G ⊕ K) (fail : SqMsg (kFun gpow dh kdf aenc adec)) :
    (ikFresh gpow dh kdf aenc adec ad1 ad2).AdPos (ikAd1 gpow dh kdf aenc adec fail) := by
  refine ⟨fun c s => by simp [ikFresh, STm.occurs], fun a i => ?_, fun a i => ?_,
    fun _ _ _ _ h => by simp [ikFresh] at h⟩
  · cases a <;> simp [ikFresh, STm.AdPos, STm.keyIdx]
  · cases a <;> simp [ikFresh, STm.AdPos, STm.keyIdx]

/-- The fresh key of message 2 occurs in `ikFresh` only as the key of encryptions and
decryptions. -/
theorem ikFresh_adPos2 (ad1 ad2 : G ⊕ K) (fail : SqMsg (kFun gpow dh kdf aenc adec)) :
    (ikFresh gpow dh kdf aenc adec ad1 ad2).AdPos (ikAd2 gpow dh kdf aenc adec fail) := by
  refine ⟨fun c s => by simp [ikFresh, STm.occurs], fun a i => ?_, fun a i => ?_,
    fun _ _ _ _ h => by simp [ikFresh] at h⟩
  · cases a <;> simp [ikFresh, STm.AdPos, STm.keyIdx]
  · cases a <;> simp [ikFresh, STm.AdPos, STm.keyIdx]

/-- **INT-CTXT at the decryption of message 1 under the fresh key.** -/
theorem ikFresh_ctxt1 (ad1 ad2 : G ⊕ K) (fail : SqMsg (kFun gpow dh kdf aenc adec)) :
    SqHoldsHS (ikFresh gpow dh kdf aenc adec ad1 ad2)
      ((ikFresh gpow dh kdf aenc adec ad1 ad2).adFml (ikAd1 gpow dh kdf aenc adec fail))
      fun _ Z => IntCtxt_Advantage (ikAd1 gpow dh kdf aenc adec fail).sch
        ((ikFresh gpow dh kdf aenc adec ad1 ad2).intCtxtAdRed (ikAd1 gpow dh kdf aenc adec fail)
          Z) :=
  intctxt_ad_ruleS _ _ (ikFresh_adPos1 gpow dh kdf aenc adec ad1 ad2 fail)

/-- **INT-CTXT at the decryption of message 2 under the fresh key.** -/
theorem ikFresh_ctxt2 (ad1 ad2 : G ⊕ K) (fail : SqMsg (kFun gpow dh kdf aenc adec)) :
    SqHoldsHS (ikFresh gpow dh kdf aenc adec ad1 ad2)
      ((ikFresh gpow dh kdf aenc adec ad1 ad2).adFml (ikAd2 gpow dh kdf aenc adec fail))
      fun _ Z => IntCtxt_Advantage (ikAd2 gpow dh kdf aenc adec fail).sch
        ((ikFresh gpow dh kdf aenc adec ad1 ad2).intCtxtAdRed (ikAd2 gpow dh kdf aenc adec fail)
          Z) :=
  intctxt_ad_ruleS _ _ (ikFresh_adPos2 gpow dh kdf aenc adec ad1 ad2 fail)

end CatCrypt.Crypto.SquirrelLogic.Examples.IKAuth

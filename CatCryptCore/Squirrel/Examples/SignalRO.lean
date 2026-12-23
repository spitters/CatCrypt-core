/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.RO
public import CatCryptCore.Squirrel.Examples.SignalFlow

/-!
# Signal's key derivations as one random oracle

The Squirrel protocol with cells of the Signal flow (`SignalFlow.signalSqS`) at the random
oracle (`SqProtoS.withRO`): every key derivation `kdf .x3dh`, `kdf .root`, `kdf .chain` is a
site of one oracle, domain-separated by the tag of its derivation, and the adversary has `q`
hash queries. The answers are names of the answer symbols, one for each action and each of `K`
sites of an instance, added to the names of the flow (`roNames`); the protocol is read over them
along the inclusion of the names (`sigMap`). The interpretations of the symbols over the
extended names are parameters `I`, `H`.

## Main results

* `roNames`, `roFun`, `sigMap` — the names of the flow with the answer symbols, the function
  signature over them and the inclusion.
* `sigRO` — the oracle: the key derivations, their tags and the answer names.
* `signalSqR`, `signalRO` — the Signal protocol with cells over the extended names, and at the
  random oracle.
* `signalSqR_ansFree` — the answer symbols do not occur in the Signal protocol.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.SignalRO

open SignalFlow

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ)

/-- The names of the flow and the answer symbols, one for each action of the flow or the hash
queries and each of `K` sites, whose names are indexed by the instances of the flow and the hash
queries. -/
abbrev roNames : NameSig where
  Sym := SSym ⊕ ((sActs n m).Act ⊕ Unit) × Fin K
  Idx := Sum.elim (sIdx n m) fun _ => (sActs n m).InstQ q
  Val _ := V
  symFin := by
    letI := (sActs n m).actFin
    exact inferInstance
  symDec := by
    letI := (sActs n m).actDec
    exact inferInstance
  idxFin s := match s with
    | .inl s => inferInstanceAs (Fintype (sIdx n m s))
    | .inr _ => inferInstanceAs (Fintype ((sActs n m).InstQ q))
  idxDec s := match s with
    | .inl s => inferInstanceAs (DecidableEq (sIdx n m s))
    | .inr _ => inferInstanceAs (DecidableEq ((sActs n m).InstQ q))

/-- The function signature of the flow over the names with answer symbols: data `D`, the
function symbols interpreted by `I`, the hash symbols by `H`. -/
abbrev roFun (D : Type) (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
    (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D →
      Msg (roNames n m V K q) D) : FunSig (roNames n m V K q) where
  D := D
  Fn := SFn
  Hs := SHs
  fn := I
  hash := H

variable (D : Type) (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (pm : SPay n D)

/-- The function interpretation at which the protocol of the flow is read as syntax: the
identity. The terms of `signalSqS` do not read the interpretations. -/
abbrev synI : SFn → Msg (sNames n m V) D → Msg (sNames n m V) D := fun _ x => x

/-- The hash interpretation at which the protocol of the flow is read as syntax: the first
projection. -/
abbrev synH : SHs → Msg (sNames n m V) D → Msg (sNames n m V) D → Msg (sNames n m V) D :=
  fun _ x _ => x

/-- The inclusion of the names of the flow into the names with answer symbols. -/
def sigMap : SqSigMap (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D))
    (roNames n m V K q) (roFun n m V K q D I H) where
  sym := .inl
  idx _ i := i
  dat := id
  fn := id
  hs := id

/-- The tag of a key derivation in the keys of the oracle. -/
def kdfTag {W : Type} : SHs → STm (roNames n m V K q) (roFun n m V K q D I H) W
  | .kdf .x3dh => .bool true
  | .kdf .root => .bool false
  | .kdf .chain => .pair (.bool true) (.bool true)
  | _ => .bool false

/-- **The random oracle of the key derivations**: the symbols `kdf f`, tagged by `kdfTag`, with
the answer symbols `inr (b, j)` of an action `b` and a site `j` indexed by the instances, and
lookups of depth `cap`. -/
def sigRO (cap : ℕ) : ROSpot (roNames n m V K q) (roFun n m V K q D I H) (sActs n m) q where
  isRO h := h matches .kdf _
  tag := kdfTag n m V K q D I H
  tag_occ h s y := by
    cases h with
    | kdf f => cases f <;> rfl
    | _ => rfl
  tag_inj h h' hh hh' ν he := by
    cases h <;> cases h' <;> simp at hh hh'
    rename_i f f'
    cases f <;> cases f' <;> simp_all [kdfTag, STm.eval]
  nsite := K
  ans b j := .inr (b, j)
  ans_inj _ _ h := Sum.inr_injective h
  ix _ x := x
  ix_inj_act _ _ _ _ h := eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
  ix_inj_qry _ _ _ h := Sum.inr.inj h
  cap := cap

/-- The Signal protocol with cells over the names with answer symbols, in the payload mode `pm`. -/
noncomputable abbrev signalSqR :
    SqProtoS (roNames n m V K q) (roFun n m V K q D I H) (sActs n m)
      (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP :=
  (signalSqS n m V D (synI n m V D) (synH n m V D) pm).mapSig (sigMap n m V K q D I H)

/-- **The Signal protocol at the random oracle** of its key derivations, with `q` hash queries,
`K` sites per instance and lookups of depth `cap`. -/
noncomputable abbrev signalRO (cap : ℕ) :
    SqProtoS (roNames n m V K q) (roFun n m V K q D I H) ((sActs n m).withRO q)
      (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP.withTbl :=
  (signalSqR n m V K q D I H pm).withRO (sigRO n m V K q D I H cap)

/-- The answer symbols do not occur in the Signal protocol. -/
theorem signalSqR_ansFree (cap : ℕ) :
    (signalSqR n m V K q D I H pm).AnsFree (sigRO n m V K q D I H cap) :=
  SqProtoS.ansFree_mapSig _ _ _ fun _ _ _ => Sum.inl_ne_inr

end CatCrypt.Crypto.SquirrelLogic.Examples.SignalRO

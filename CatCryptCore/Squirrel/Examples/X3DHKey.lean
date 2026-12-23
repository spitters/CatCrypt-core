/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.OdhS
public import CatCryptCore.Squirrel.State.IntCtxtAD

/-!
# An X3DH-shaped key derivation at the PRF-ODH rule over cells

A two-party flow whose session key is derived as in X3DH from four Diffie-Hellman values of the
identity keys `ikA`, `ikB`, the signed prekey `spk`, the ephemeral key `ek` and the one-time
prekey `opk`: `DH1 = (g^spk)^ikA`, `DH2 = (g^ek)^ikB`, `DH3 = (g^ek)^spk`, `DH4 = (g^ek)^opk`.
The key is `kdf(⟨DH1, ⟨DH2, DH4⟩⟩, DH3)`, the key derivation keyed by `DH3` at the label of the
other three values, held in a cell. Alice outputs `g^ek` and stores the key; she then sends
`enc(⟨m, ad⟩, key)`, and Bob accepts an input whose decryption carries the associated data `ad`.

`DH3` is the value between two honest keys, `spk` and `ek`; in the label every other occurrence
of `spk` and `ek` is a public value `g^spk`, `g^ek` raised to an exponent the simulator samples.
The rule `odh_ruleS` replaces the key by the fresh key `key[()]`, with bound the snPRF-ODH
advantage of `snPrfOdhRed` of the reduction of the environment. On the flow whose encryptions are
under the name `key[()]`, the INT-CTXT rule `intctxt_ad_ruleS` holds at Bob's decryption.

## Main results

* `X3.xNames`, `X3.xFun`, `X3.xSpot` — the names, the function signature over a group `G` with
  key derivation `kdf`, and the PRF-ODH shapes.
* `X3.x3Proto`, `X3.x3Label` — the flow with the derived key in a cell, and the label.
* `X3.x3Proto_odh` — the flow is equivalent to the flow with the fresh key in the cell, with bound
  the snPRF-ODH advantage of `snPrfOdhRed` of the reduction against `odhSimS`.
* `X3.x3Fresh`, `X3.x3Fresh_ctxt` — the flow with the encryptions under the name of the fresh key,
  and INT-CTXT at Bob's decryption with bound the INT-CTXT advantage of `intCtxtAdRed`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.X3

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

/-! ## Names and functions -/

/-- Name symbols: the five exponents of X3DH, the fresh key and the message. -/
inductive XSym
  | ikA
  | ikB
  | spk
  | ek
  | opk
  | key
  | msg
  deriving DecidableEq

/-- The seven name symbols. -/
instance XSym.fintype : Fintype XSym :=
  ⟨{.ikA, .ikB, .spk, .ek, .opk, .key, .msg}, fun x => by cases x <;> simp⟩

/-- Value types: exponents `X`, the key `K`, the message `M`. -/
abbrev xVal (X K M : Type) : XSym → Type
  | .key => K
  | .msg => M
  | _ => X

variable {X K M : Type} [Fintype X] [Nonempty X] [SampleableType K] [Inhabited K]
  [Fintype M] [Nonempty M]

/-- The value types are finite. -/
instance xVal.fintype (s : XSym) : Fintype (xVal X K M s) := by
  cases s <;> infer_instance

/-- The value types are nonempty. -/
instance xVal.nonempty (s : XSym) : Nonempty (xVal X K M s) := by
  cases s <;> infer_instance

variable (X K M) in
/-- The names: one of each symbol. -/
noncomputable abbrev xNames : NameSig where
  Sym := XSym
  Idx _ := Unit
  Val := xVal X K M

/-- Hash symbols: exponentiation, key derivation, encryption and decryption. -/
inductive XHs
  | exp
  | kdf
  | enc
  | dec
  deriving DecidableEq

variable {G : Type} [Inhabited G]

/-- The exponent a message stands for: the value of a name of an exponent symbol. -/
noncomputable def expOf : Msg (xNames X K M) (G ⊕ K) → Option X
  | .name XSym.ikA x => some x
  | .name XSym.ikB x => some x
  | .name XSym.spk x => some x
  | .name XSym.ek x => some x
  | .name XSym.opk x => some x
  | _ => none

/-- The group element a message stands for. -/
def grp : Msg (xNames X K M) (G ⊕ K) → G
  | .dat (.inl g) => g
  | _ => default

/-- The key a message stands for: a key datum or the value of a name of `key`. -/
def keyOf : Msg (xNames X K M) (G ⊕ K) → K
  | .dat (.inr r) => r
  | .name XSym.key r => r
  | _ => default

/-- The function signature over the group `G`: the function symbol maps an exponent `x` to
`gpow x` and a key name to its key; `exp(S, x)` is `dh S x`, `kdf(m, k)` is `kdf k m`, and
`enc`, `dec` are `aenc`, `adec` at the key of their second argument. -/
noncomputable abbrev xFun (gpow : X → G) (dh : G → X → G)
    (kdf : G → Msg (xNames X K M) (G ⊕ K) → K)
    (aenc adec : K → Msg (xNames X K M) (G ⊕ K) → Msg (xNames X K M) (G ⊕ K)) :
    FunSig (xNames X K M) where
  D := G ⊕ K
  Fn := Unit
  Hs := XHs
  fn _ m := match m with
    | .name XSym.key r => .dat (.inr r)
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

variable (gpow : X → G) (dh : G → X → G) (kdf : G → Msg (xNames X K M) (G ⊕ K) → K)
  (aenc adec : K → Msg (xNames X K M) (G ⊕ K) → Msg (xNames X K M) (G ⊕ K))

/-- The PRF-ODH shapes: exponentiation, the hash symbols `exp` and `kdf`, the key embedding, the
exponents `spk[()]` (`a`) and `ek[()]` (`b`) and the fresh key `key[()]`. -/
def xSpot : OdhSpot (xNames X K M) (xFun gpow dh kdf aenc adec) :=
  ⟨(), XHs.exp, XHs.kdf, (), XSym.spk, (), XSym.ek, (), XSym.key, ()⟩

/-! ## The flow -/

/-- Actions: Alice's key computation, her message, Bob's reception. -/
inductive XAct
  | ka
  | send
  | recv
  deriving DecidableEq

/-- The three actions. -/
instance XAct.fintype : Fintype XAct :=
  ⟨{.ka, .send, .recv}, fun x => by cases x <;> simp⟩

/-- One instance of each action. -/
abbrev xActs : ActSig where
  Act := XAct
  Ix _ := Unit

/-- One cell, the session key. -/
abbrev xCells : CellSig where
  Cell := Unit
  Idx _ := Unit

/-- The key cell. -/
def kc : CRef xCells := ⟨(), ()⟩

/-- The label of the key derivation: `⟨DH1, ⟨DH2, DH4⟩⟩` with `DH1 = (g^spk)^ikA`,
`DH2 = (g^ek)^ikB`, `DH4 = (g^ek)^opk`. -/
def x3Label : STm (xNames X K M) (xFun gpow dh kdf aenc adec) (CRef xCells) :=
  .pair (.hash XHs.exp (.fn () (.name XSym.spk ())) (.name XSym.ikA ()))
    (.pair (.hash XHs.exp (.fn () (.name XSym.ek ())) (.name XSym.ikB ()))
      (.hash XHs.exp (.fn () (.name XSym.ek ())) (.name XSym.opk ())))

/-- The dependencies: Alice's message and Bob's reception follow the key computation. -/
def xDep : (a : XAct) → Unit → (b : XAct) → Unit → Bool
  | .send, _, .ka, _ => true
  | .recv, _, .ka, _ => true
  | _, _, _, _ => false

/-- **The flow with an X3DH-shaped key.** Alice outputs `g^ek` and stores the key
`kdf(⟨DH1, ⟨DH2, DH4⟩⟩, DH3)` with `DH3 = (g^ek)^spk`; she outputs `enc(⟨m, ad⟩, key)`; Bob
accepts an input whose decryption carries `ad` and outputs its message. -/
noncomputable def x3Proto (ad : G ⊕ K) :
    SqProtoS (xNames X K M) (xFun gpow dh kdf aenc adec) xActs xCells where
  init _ := .bool false
  cond a _ := match a with
    | .recv => .eq (.snd (.hash XHs.dec .input (.var kc))) (.cst ad)
    | _ => .bool true
  out a _ := match a with
    | .ka => .fn () (.name XSym.ek ())
    | .send => .hash XHs.enc (.pair (.name XSym.msg ()) (.cst ad)) (.var kc)
    | .recv => .fst (.hash XHs.dec .input (.var kc))
  upd a _ _ := match a with
    | .ka => some ((xSpot gpow dh kdf aenc adec).prfT (xSpot gpow dh kdf aenc adec).gbT
        (x3Label gpow dh kdf aenc adec))
    | _ => none
  dep := xDep

/-- The flow is separated at the names of the PRF-ODH game. -/
theorem x3Proto_sep (ad : G ⊕ K) :
    (x3Proto gpow dh kdf aenc adec ad).OdhSepAt (xSpot gpow dh kdf aenc adec)
      ((xSpot gpow dh kdf aenc adec).toDH.lensR (xSpot gpow dh kdf aenc adec).c ()
        (by simp [xSpot, OdhSpot.toDH]) (by simp [xSpot, OdhSpot.toDH])
        (by simp [xSpot, OdhSpot.toDH]) (Equiv.refl X) (Equiv.refl X)
        (Equiv.refl K)).owns XAct.ka () kc (x3Label gpow dh kdf aenc adec) := by
  refine ⟨fun r s j h => by simp [x3Proto, STm.occurs] at h, fun a i => ?_,
    fun a i r t ht hn => ?_, ?_⟩
  · cases a <;> simp [x3Proto, STm.OdhSep, xSpot, OdhSpot.toDH, DHSpot.lensR, DHSpot.lensL,
      NameLens.prod, NameLens.name]
  · cases a
    · exact absurd ⟨rfl, rfl⟩ hn
    · simp [x3Proto] at ht
    · simp [x3Proto] at ht
  · simp [x3Label, STm.OdhSep, xSpot, OdhSpot.toDH, DHSpot.lensR, DHSpot.lensL,
      NameLens.prod, NameLens.name]

open Classical in
/-- **The key of the flow is replaced by a fresh key.** The flow with the derived key is
equivalent to the flow with the fresh key `key[()]` in the cell, with bound at the environment
`Z` the snPRF-ODH advantage, for the public map `x ↦ g^x` and the function
`(u, S, m) ↦ kdf(S^u, m)`, of `snPrfOdhRed` of the reduction of `Z` against `odhSimS`. -/
theorem x3Proto_odh (ad : G ⊕ K) :
    Indist (x3Proto gpow dh kdf aenc adec ad).sysS
      ((x3Proto gpow dh kdf aenc adec ad).odhAt (xSpot gpow dh kdf aenc adec) XAct.ka () kc).sysS
      fun _ Z =>
        snPrfOdhAdvantage
          (fun x => (.dat (.inl (gpow x)) : SqMsg (xFun gpow dh kdf aenc adec)))
          (fun u S m => kdf (dh (grp S) u) m)
          (fun pu pv => snPrfOdhRed pu pv
            ((odhSimS (xSpot gpow dh kdf aenc adec) (fun r : K => .dat (Sum.inr r))
              (x3Proto gpow dh kdf aenc adec ad) XAct.ka () kc
              (x3Label gpow dh kdf aenc adec)).oprot.reduction Z)) := by
  have hA : ∀ x : X, (xFun gpow dh kdf aenc adec).fn () (.name XSym.spk x) =
      .dat (.inl (gpow x)) := fun _ => rfl
  have hB : ∀ x : X, (xFun gpow dh kdf aenc adec).fn () (.name XSym.ek x) =
      .dat (.inl (gpow x)) := fun _ => rfl
  have hO : ∀ (x : X) (S m : SqMsg (xFun gpow dh kdf aenc adec)),
      (xFun gpow dh kdf aenc adec).hash XHs.kdf m
        ((xFun gpow dh kdf aenc adec).hash XHs.exp S (.name XSym.spk x)) =
      .dat (.inr (kdf (dh (grp S) x) m)) := fun _ _ _ => rfl
  have hC : ∀ r : K, (xFun gpow dh kdf aenc adec).fn () (.name XSym.key r) =
      .dat (.inr r) := fun _ => rfl
  exact odh_ruleS (xSpot gpow dh kdf aenc adec) (by simp [xSpot]) (by simp [xSpot])
    (by simp [xSpot]) (Equiv.refl X) (Equiv.refl X) (Equiv.refl K)
    (fun x => (.dat (.inl (gpow x)) : SqMsg (xFun gpow dh kdf aenc adec)))
    (fun u S m => kdf (dh (grp S) u) m) (fun r : K => .dat (Sum.inr r)) hA hB hO hC
    (x3Proto gpow dh kdf aenc adec ad) XAct.ka () kc (x3Label gpow dh kdf aenc adec) rfl
    (x3Proto_sep gpow dh kdf aenc adec ad)

/-! ## INT-CTXT under the fresh key -/

/-- **The flow under the fresh key.** As `x3Proto`, with the encryption and the decryption under
the name `key[()]` and no cell update. -/
def x3Fresh (ad : G ⊕ K) :
    SqProtoS (xNames X K M) (xFun gpow dh kdf aenc adec) xActs xCells where
  init _ := .bool false
  cond a _ := match a with
    | .recv => .eq (.snd (.hash XHs.dec .input (.name XSym.key ()))) (.cst ad)
    | _ => .bool true
  out a _ := match a with
    | .ka => .fn () (.name XSym.ek ())
    | .send => .hash XHs.enc (.pair (.name XSym.msg ()) (.cst ad)) (.name XSym.key ())
    | .recv => .fst (.hash XHs.dec .input (.name XSym.key ()))
  upd _ _ _ := none
  dep := xDep

/-- The encryption spot of the fresh key. -/
abbrev xAd (fail : SqMsg (xFun gpow dh kdf aenc adec)) :
    AdSpot (xNames X K M) (xFun gpow dh kdf aenc adec) :=
  ⟨XSym.key, XHs.enc, XHs.dec, fail⟩

/-- The fresh key occurs in `x3Fresh` only as the key of encryptions and decryptions. -/
theorem x3Fresh_adPos (ad : G ⊕ K) (fail : SqMsg (xFun gpow dh kdf aenc adec)) :
    (x3Fresh gpow dh kdf aenc adec ad).AdPos (xAd gpow dh kdf aenc adec fail) := by
  refine ⟨fun c s => by simp [x3Fresh, STm.occurs], fun a i => ?_, fun a i => ?_,
    fun _ _ _ _ h => by simp [x3Fresh] at h⟩
  · cases a <;> simp [x3Fresh, STm.AdPos, STm.keyIdx]
  · cases a <;> simp [x3Fresh, STm.AdPos, STm.keyIdx]

/-- **INT-CTXT at Bob's decryption under the fresh key.** In the flow under the fresh key, every
successful decryption at an executed instance is at a ciphertext that an encryption under the
key produced before it, except with the INT-CTXT advantage of the reduction `intCtxtAdRed`
against the deterministic scheme of the spot. -/
theorem x3Fresh_ctxt (ad : G ⊕ K) (fail : SqMsg (xFun gpow dh kdf aenc adec)) :
    SqHoldsHS (x3Fresh gpow dh kdf aenc adec ad)
      ((x3Fresh gpow dh kdf aenc adec ad).adFml (xAd gpow dh kdf aenc adec fail)) fun _ Z =>
        IntCtxt_Advantage (xAd gpow dh kdf aenc adec fail).sch
          ((x3Fresh gpow dh kdf aenc adec ad).intCtxtAdRed (xAd gpow dh kdf aenc adec fail) Z) :=
  intctxt_ad_ruleS _ _ (x3Fresh_adPos gpow dh kdf aenc adec ad fail)

end CatCrypt.Crypto.SquirrelLogic.Examples.X3

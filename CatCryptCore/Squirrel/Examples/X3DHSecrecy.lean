/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.X3DHKey
public import CatCryptCore.Squirrel.State.Reach
public import CatCryptCore.Squirrel.State.AeadS

/-!
# Message secrecy of the X3DH-shaped flow

The flow `X3.x3Sec m ad` computes the X3DH-shaped key of `X3.x3Proto` into the cell, Alice
outputs the encryption `enc(⟨m, ad⟩, key)` of the message `m` with the associated data `ad`
under the key in the cell, and the third action outputs the identity keys `⟨ikA, ikB⟩`. The flow
is equivalent to the flow `X3.x3Rand` in which Alice outputs a uniform ciphertext, with bound the
snPRF-ODH advantage of `snPrfOdhRed` plus the AEAD advantage of `aeadChalRed`, each of the
reduction of the environment against the simulator of its rule. Two messages are then
indistinguishable, with twice the sum (`X3.x3Sec_lr`).

The ciphertexts of the scheme `D : AEADDef K K AD` are keys: the uniform ciphertext of the ideal
side is the fresh key `key[()]` read through the function symbol, the only uniform name of a key
type in the signature `X3.xFun`. The hypothesis `henc` states that `aenc` encrypts the plaintext
`⟨m, ad⟩` as `D` does.

The identity keys are output at every point of the trace, before and after the key computation,
and the bound does not change: they occur in the label of the key derivation only as exponents the
simulator of the PRF-ODH rule samples. This is the forward secrecy of the message against a later
compromise of the identity keys, without a phase.

## Main results

* `X3.x3Sec`, `X3.x3Sec_sep`, `X3.x3Sec_odh` — the flow, its separation at the names of the
  PRF-ODH game, and the replacement of its key by the fresh key in the cell.
* `X3.x3SecOdh_store`, `X3.x3SecOdh_fresh` — the cell at the reachable histories of the flow with
  the fresh key in the cell, and its equivalence with bound `0` to the flow `X3.x3SecFresh` with
  the encryption under the name `key[()]`.
* `X3.xAead`, `X3.x3SecFresh_aeadSep`, `X3.x3SecFresh_aeadAt` — the AEAD spot, the separation
  of `X3.x3SecFresh`, and its uniform-ciphertext form `X3.x3Rand`.
* `X3.x3Sec_ror` — the ciphertext of `x3Sec m ad` is indistinguishable from a uniform ciphertext,
  with bound the snPRF-ODH advantage plus the AEAD advantage.
* `X3.x3Sec_lr` — the flows encrypting `m₀` and `m₁` are indistinguishable.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.X3

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform CatCrypt.Crypto.Assumptions
open scoped ENNReal

variable {X K M : Type} [Fintype X] [Nonempty X] [SampleableType K] [Inhabited K]
  [Fintype M] [Nonempty M]

variable {G : Type} [Inhabited G]

variable (gpow : X → G) (dh : G → X → G) (kdf : G → Msg (xNames X K M) (G ⊕ K) → K)
  (aenc adec : K → Msg (xNames X K M) (G ⊕ K) → Msg (xNames X K M) (G ⊕ K))

/-! ## The flow -/

/-- **The secrecy flow.** Alice outputs `g^ek` and stores the key of `x3Proto`; she outputs
`enc(⟨m, ad⟩, key)`; the third action outputs the identity keys `⟨ikA, ikB⟩`. -/
noncomputable def x3Sec (m ad : G ⊕ K) :
    SqProtoS (xNames X K M) (xFun gpow dh kdf aenc adec) xActs xCells where
  init _ := .bool false
  cond _ _ := .bool true
  out a _ := match a with
    | .ka => .fn () (.name XSym.ek ())
    | .send => .hash XHs.enc (.pair (.cst m) (.cst ad)) (.var kc)
    | .recv => .pair (.name XSym.ikA ()) (.name XSym.ikB ())
  upd a _ _ := match a with
    | .ka => some ((xSpot gpow dh kdf aenc adec).prfT (xSpot gpow dh kdf aenc adec).gbT
        (x3Label gpow dh kdf aenc adec))
    | _ => none
  dep := xDep

/-- The secrecy flow is separated at the names of the PRF-ODH game. -/
theorem x3Sec_sep (m ad : G ⊕ K) :
    (x3Sec gpow dh kdf aenc adec m ad).OdhSepAt (xSpot gpow dh kdf aenc adec)
      ((xSpot gpow dh kdf aenc adec).toDH.lensR (xSpot gpow dh kdf aenc adec).c ()
        (by simp [xSpot, OdhSpot.toDH]) (by simp [xSpot, OdhSpot.toDH])
        (by simp [xSpot, OdhSpot.toDH]) (Equiv.refl X) (Equiv.refl X)
        (Equiv.refl K)).owns XAct.ka () kc (x3Label gpow dh kdf aenc adec) := by
  refine ⟨fun r s j h => by simp [x3Sec, STm.occurs] at h, fun a i => ?_,
    fun a i r t ht hn => ?_, ?_⟩
  · cases a <;> simp [x3Sec, STm.OdhSep, xSpot, OdhSpot.toDH, DHSpot.lensR, DHSpot.lensL,
      NameLens.prod, NameLens.name]
  · cases a
    · exact absurd ⟨rfl, rfl⟩ hn
    · simp [x3Sec] at ht
    · simp [x3Sec] at ht
  · simp [x3Label, STm.OdhSep, xSpot, OdhSpot.toDH, DHSpot.lensR, DHSpot.lensL,
      NameLens.prod, NameLens.name]

open Classical in
/-- **The key of the secrecy flow is replaced by a fresh key**, with bound at the environment `Z`
the snPRF-ODH advantage of `snPrfOdhRed` of the reduction of `Z` against `odhSimS`. -/
theorem x3Sec_odh (m ad : G ⊕ K) :
    Indist (x3Sec gpow dh kdf aenc adec m ad).sysS
      ((x3Sec gpow dh kdf aenc adec m ad).odhAt (xSpot gpow dh kdf aenc adec) XAct.ka () kc).sysS
      fun _ Z =>
        snPrfOdhAdvantage
          (fun x => (.dat (.inl (gpow x)) : SqMsg (xFun gpow dh kdf aenc adec)))
          (fun u S m => kdf (dh (grp S) u) m)
          (fun pu pv => snPrfOdhRed pu pv
            ((odhSimS (xSpot gpow dh kdf aenc adec) (fun r : K => .dat (Sum.inr r))
              (x3Sec gpow dh kdf aenc adec m ad) XAct.ka () kc
              (x3Label gpow dh kdf aenc adec)).oprot.reduction Z)) :=
  odh_ruleS (xSpot gpow dh kdf aenc adec) (by simp [xSpot]) (by simp [xSpot])
    (by simp [xSpot]) (Equiv.refl X) (Equiv.refl X) (Equiv.refl K)
    (fun x => (.dat (.inl (gpow x)) : SqMsg (xFun gpow dh kdf aenc adec)))
    (fun u S m => kdf (dh (grp S) u) m) (fun r : K => .dat (Sum.inr r)) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (x3Sec gpow dh kdf aenc adec m ad) XAct.ka () kc (x3Label gpow dh kdf aenc adec) rfl
    (x3Sec_sep gpow dh kdf aenc adec m ad)

/-! ## The fresh key by name -/

/-- The secrecy flow with the fresh key `key[()]` in the cell. -/
noncomputable abbrev x3SecOdh (m ad : G ⊕ K) :
    SqProtoS (xNames X K M) (xFun gpow dh kdf aenc adec) xActs xCells :=
  (x3Sec gpow dh kdf aenc adec m ad).odhAt (xSpot gpow dh kdf aenc adec) XAct.ka () kc

/-- **The secrecy flow under the fresh key.** As `x3Sec`, with the encryption under the name
`key[()]` and no cell update. -/
def x3SecFresh (m ad : G ⊕ K) :
    SqProtoS (xNames X K M) (xFun gpow dh kdf aenc adec) xActs xCells where
  init _ := .bool false
  cond _ _ := .bool true
  out a _ := match a with
    | .ka => .fn () (.name XSym.ek ())
    | .send => .hash XHs.enc (.pair (.cst m) (.cst ad)) (.name XSym.key ())
    | .recv => .pair (.name XSym.ikA ()) (.name XSym.ikB ())
  upd _ _ _ := none
  dep := xDep

/-- In a reachable history of the secrecy flow with the fresh key in the cell whose `exec` value
is true and which contains the key computation, the cell holds the fresh key. -/
theorem x3SecOdh_store (m ad : G ⊕ K) (ν : NameVal (xNames X K M))
    {h : SqHist (xFun gpow dh kdf aenc adec) xActs}
    (hR : (x3SecOdh gpow dh kdf aenc adec m ad).Reach ν h) :
    histExec h = true → (⟨XAct.ka, ()⟩ : (a : xActs.Act) × xActs.Ix a) ∈ h.map Entry.key →
      (x3SecOdh gpow dh kdf aenc adec m ad).storeOf ν h kc =
        some (.dat (.inr (ν XSym.key ()))) := by
  induction hR with
  | nil => simp
  | @step h e hR ih =>
    intro hx hk
    by_cases hE : (x3SecOdh gpow dh kdf aenc adec m ad).Enabled h e.act e.ix
    · rw [SqProtoS.stepKS_hist _ _ _ _ hE] at hx hk ⊢
      obtain ⟨a, i, inp⟩ := e
      cases a
      · simp only [SqProtoS.storeOf, histExec_cons] at hx ⊢
        rw [ite_eq_left hx]
        simp [SqProtoS.updStore, SqProtoS.stepEntry, SqProtoS.odhAt, xSpot, STm.eval]
      all_goals
        have hx' : histExec h = true := by
          simp only [histExec_cons, SqProtoS.stepEntry, Bool.and_eq_true] at hx
          exact hx.1
        have hk' : (⟨XAct.ka, ()⟩ : (a : xActs.Act) × xActs.Ix a) ∈ h.map Entry.key := by
          simpa [SqProtoS.stepEntry, Entry.key] using hk
        simp only [SqProtoS.storeOf]
        split_ifs
        · simp only [SqProtoS.updStore, SqProtoS.stepEntry, SqProtoS.odhAt]
          simp only [x3Sec, Sigma.mk.injEq, reduceCtorEq, false_and, ite_false]
          exact ih hx' hk'
        · exact ih hx' hk'
    · have hs : ((x3SecOdh gpow dh kdf aenc adec m ad).stepKS ν
          (h, (x3SecOdh gpow dh kdf aenc adec m ad).storeOf ν h) e).1.1 = h := by
        simp [SqProtoS.stepKS, hE]
      rw [hs] at hx hk ⊢
      exact ih hx hk

/-- **The fresh key in the cell is the fresh key by name.** The secrecy flow with the fresh key
in the cell is equivalent to `x3SecFresh`, with bound `0`. -/
theorem x3SecOdh_fresh (m ad : G ⊕ K) :
    Indist (x3SecOdh gpow dh kdf aenc adec m ad).sysS
      (x3SecFresh gpow dh kdf aenc adec m ad).sysS fun _ _ => 0 := by
  refine SqProtoS.indist_of_agree_reach rfl fun ν h e hR hE hx => ?_
  obtain ⟨a, i, inp⟩ := e
  cases a
  · simp [SqProtoS.condVal, SqProtoS.outVal, x3Sec, x3SecFresh, SqProtoS.odhAt, STm.eval]
  all_goals
    have hk : (⟨XAct.ka, ()⟩ : (a : xActs.Act) × xActs.Ix a) ∈ h.map Entry.key :=
      hE.2 XAct.ka () rfl
    have hs := x3SecOdh_store gpow dh kdf aenc adec m ad ν hR hx hk
    have hc : (x3SecOdh gpow dh kdf aenc adec m ad).cellVal ν
        ((x3SecOdh gpow dh kdf aenc adec m ad).storeOf ν h) =
          fun _ => .dat (.inr (ν XSym.key ())) := by
      funext r
      obtain ⟨⟨⟩, ⟨⟩⟩ := r
      simp only [SqProtoS.cellVal]
      rw [show (⟨(), ()⟩ : CRef xCells) = kc from rfl, hs, Option.getD_some]
    simp only [SqProtoS.condVal, SqProtoS.outVal, hc]
    simp [x3Sec, x3SecFresh, SqProtoS.odhAt, STm.eval, keyOf]

/-! ## The ciphertext under the fresh key -/

/-- The AEAD spot of the flow: the key `key[()]`, the encryption `enc`, and the uniform
ciphertext `key[()]` read through the function symbol. -/
def xAead : AEADSpot (xNames X K M) (xFun gpow dh kdf aenc adec) :=
  ⟨XSym.key, (), XHs.enc, XSym.key, (), ()⟩

/-- **The flow with a uniform ciphertext.** As `x3SecFresh`, with Alice's output the uniform
ciphertext `femb(key[()])`. -/
def x3Rand : SqProtoS (xNames X K M) (xFun gpow dh kdf aenc adec) xActs xCells where
  init _ := .bool false
  cond _ _ := .bool true
  out a _ := match a with
    | .ka => .fn () (.name XSym.ek ())
    | .send => .fn () (.name XSym.key ())
    | .recv => .pair (.name XSym.ikA ()) (.name XSym.ikB ())
  upd _ _ _ := none
  dep := xDep

/-- The flow under the fresh key is separated at the name `key[()]`. -/
theorem x3SecFresh_aeadSep (m ad : G ⊕ K) :
    (x3SecFresh gpow dh kdf aenc adec m ad).AeadSepAt (xAead gpow dh kdf aenc adec) m ad
      (NameLens.name (N := xNames X K M) XSym.key () (Equiv.refl K)).owns := by
  refine ⟨fun r s j h => by simp [x3SecFresh, STm.occurs] at h, fun a i => ?_,
    fun _ _ _ _ h => by simp [x3SecFresh] at h⟩
  cases a <;> simp [x3SecFresh, STm.AeadSep, xAead, AEADSpot.realT, NameLens.name]

/-- With the encryption replaced by the uniform ciphertext, the flow under the fresh key is
`x3Rand`. -/
theorem x3SecFresh_aeadAt (m ad : G ⊕ K) :
    (x3SecFresh gpow dh kdf aenc adec m ad).aeadAt (xAead gpow dh kdf aenc adec) m ad =
      x3Rand gpow dh kdf aenc adec := by
  unfold SqProtoS.aeadAt
  simp only [x3SecFresh, x3Rand, SqProtoS.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_⟩
  · funext a i
    simp [STm.aeadSub]
  · funext a i
    cases a <;> simp [STm.aeadSub, xAead, AEADSpot.realT, AEADSpot.idealT]
  · funext a i r
    simp

/-! ## Secrecy -/

open Classical in
/-- **Real-or-random secrecy of the ciphertext.** If `aenc` encrypts `⟨m, ad⟩` as the scheme `D`
encrypts the plaintext `pt` with the associated data `adD`, the secrecy flow is equivalent to the
flow with a uniform ciphertext, with bound at the environment `Z` the snPRF-ODH advantage of
`snPrfOdhRed` of the reduction of `Z` against `odhSimS` plus the AEAD advantage of
`aeadChalRed` of the reduction of `Z` against `aeadSimS`. -/
theorem x3Sec_ror (m ad : G ⊕ K) {AD : Type} (D : AEADDef K K AD) (pt : K) (adD : AD)
    (henc : ∀ κ, aenc κ (.pair (.dat m) (.dat ad)) = .dat (.inr (D.encrypt κ pt adD))) :
    Indist (x3Sec gpow dh kdf aenc adec m ad).sysS (x3Rand gpow dh kdf aenc adec).sysS
      fun _ Z =>
      snPrfOdhAdvantage
          (fun x => (.dat (.inl (gpow x)) : SqMsg (xFun gpow dh kdf aenc adec)))
          (fun u S m => kdf (dh (grp S) u) m)
          (fun pu pv => snPrfOdhRed pu pv
            ((odhSimS (xSpot gpow dh kdf aenc adec) (fun r : K => .dat (Sum.inr r))
              (x3Sec gpow dh kdf aenc adec m ad) XAct.ka () kc
              (x3Label gpow dh kdf aenc adec)).oprot.reduction Z)) +
        AEAD_Advantage D pt adD (aeadChalRed
          ((aeadSimS (xAead gpow dh kdf aenc adec) m ad
            (fun r : K => (.dat (.inr r) : SqMsg (xFun gpow dh kdf aenc adec)))
            (x3SecFresh gpow dh kdf aenc adec m ad)).oprot.reduction Z)) := by
  have h3 := aead_ruleS (xAead gpow dh kdf aenc adec) m ad D pt adD (Equiv.refl K)
    (Equiv.refl K) (fun r : K => (.dat (.inr r) : SqMsg (xFun gpow dh kdf aenc adec))) henc
    (fun _ => rfl) (x3SecFresh gpow dh kdf aenc adec m ad)
    (x3SecFresh_aeadSep gpow dh kdf aenc adec m ad)
    (x3SecFresh_aeadSep gpow dh kdf aenc adec m ad)
  rw [x3SecFresh_aeadAt] at h3
  have h := ((x3Sec_odh gpow dh kdf aenc adec m ad).trans
    (x3SecOdh_fresh gpow dh kdf aenc adec m ad)).trans h3
  intro ζ
  exact DistC.mono (h ζ) fun _ => by simp

open Classical in
/-- **Message secrecy.** If `aenc` encrypts `⟨m₀, ad⟩` and `⟨m₁, ad⟩` as `D` encrypts `pt₀` and
`pt₁`, the secrecy flows encrypting `m₀` and `m₁` are indistinguishable, with bound the sum of the
two bounds of `x3Sec_ror`. -/
theorem x3Sec_lr (m₀ m₁ ad : G ⊕ K) {AD : Type} (D : AEADDef K K AD) (pt₀ pt₁ : K) (adD : AD)
    (henc₀ : ∀ κ, aenc κ (.pair (.dat m₀) (.dat ad)) = .dat (.inr (D.encrypt κ pt₀ adD)))
    (henc₁ : ∀ κ, aenc κ (.pair (.dat m₁) (.dat ad)) = .dat (.inr (D.encrypt κ pt₁ adD))) :
    Indist (x3Sec gpow dh kdf aenc adec m₀ ad).sysS (x3Sec gpow dh kdf aenc adec m₁ ad).sysS
      fun _ Z =>
        (snPrfOdhAdvantage
            (fun x => (.dat (.inl (gpow x)) : SqMsg (xFun gpow dh kdf aenc adec)))
            (fun u S m => kdf (dh (grp S) u) m)
            (fun pu pv => snPrfOdhRed pu pv
              ((odhSimS (xSpot gpow dh kdf aenc adec) (fun r : K => .dat (Sum.inr r))
                (x3Sec gpow dh kdf aenc adec m₀ ad) XAct.ka () kc
                (x3Label gpow dh kdf aenc adec)).oprot.reduction Z)) +
          AEAD_Advantage D pt₀ adD (aeadChalRed
            ((aeadSimS (xAead gpow dh kdf aenc adec) m₀ ad
              (fun r : K => (.dat (.inr r) : SqMsg (xFun gpow dh kdf aenc adec)))
              (x3SecFresh gpow dh kdf aenc adec m₀ ad)).oprot.reduction Z))) +
        (snPrfOdhAdvantage
            (fun x => (.dat (.inl (gpow x)) : SqMsg (xFun gpow dh kdf aenc adec)))
            (fun u S m => kdf (dh (grp S) u) m)
            (fun pu pv => snPrfOdhRed pu pv
              ((odhSimS (xSpot gpow dh kdf aenc adec) (fun r : K => .dat (Sum.inr r))
                (x3Sec gpow dh kdf aenc adec m₁ ad) XAct.ka () kc
                (x3Label gpow dh kdf aenc adec)).oprot.reduction Z)) +
          AEAD_Advantage D pt₁ adD (aeadChalRed
            ((aeadSimS (xAead gpow dh kdf aenc adec) m₁ ad
              (fun r : K => (.dat (.inr r) : SqMsg (xFun gpow dh kdf aenc adec)))
              (x3SecFresh gpow dh kdf aenc adec m₁ ad)).oprot.reduction Z))) :=
  (x3Sec_ror gpow dh kdf aenc adec m₀ ad D pt₀ adD henc₀).trans
    fun ζ => (x3Sec_ror gpow dh kdf aenc adec m₁ ad D pt₁ adD henc₁ ζ).symm

end CatCrypt.Crypto.SquirrelLogic.Examples.X3

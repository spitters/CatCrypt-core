/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.X3DHSecrecy

/-!
# Message secrecy of the X3DH-shaped flow with a receiver that acknowledges

The flow `X3.x3Ack m ad` computes the X3DH-shaped key of `X3.x3Proto` into the cell, Alice
outputs `enc(⟨m, ad⟩, key)`, and Bob accepts an input whose decryption under the key carries the
associated data `ad` and outputs the acknowledgement `true`. Bob decrypts, and his acceptance is
visible to the environment; his output does not carry the plaintext.

The proof has four steps. The PRF-ODH rule replaces the key by the fresh key in the cell, which
is the fresh key by name (`X3.x3AckFresh`). Under the fresh key, Bob's decryption test is
replaced by the lookup of Alice's ciphertext: Bob accepts an input exactly when it is
`enc(⟨m, ad⟩, key)` (`X3.x3AckLook`), with bound the INT-CTXT advantage of `intCtxtAdRed`
(`X3.x3AckFresh_look`). The ciphertexts that the INT-CTXT oracle records are the encryptions of
Alice, all equal to `enc(⟨m, ad⟩, key)`, so a successful decryption at another input is a
forgery; conversely the decryption of Alice's ciphertext carries `ad`. In the lookup flow the key
occurs only in the encryption `enc(⟨m, ad⟩, key)`, and the AEAD rule `aead_ruleS` replaces it by
the uniform ciphertext in Alice's output and in Bob's test (`X3.x3AckRand`).

## Main results

* `X3.x3Ack`, `X3.x3Ack_odh` — the flow and the replacement of its key by the fresh key in the
  cell.
* `X3.x3AckFresh`, `X3.x3AckOdh_fresh` — the flow under the fresh key by name, equivalent with
  bound `0`.
* `X3.x3AckFresh_rec`, `X3.x3AckLook`, `X3.x3AckFresh_look` — the ciphertexts recorded by the
  INT-CTXT oracle, the flow in which Bob looks up Alice's ciphertext, and the equivalence of the
  decryption test and the lookup with the INT-CTXT advantage.
* `X3.x3AckRand`, `X3.x3AckLook_aeadAt` — the flow with the uniform ciphertext, the image of the
  lookup flow under the AEAD rule.
* `X3.x3Ack_ror` — the flow is equivalent to `X3.x3AckRand`, with bound the snPRF-ODH advantage
  plus the INT-CTXT advantage plus the AEAD advantage.
* `X3.x3Ack_lr` — message secrecy: the flows sending `m₀` and `m₁` are indistinguishable.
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

/-- **The flow with an acknowledging receiver.** Alice outputs `g^ek` and stores the key of
`x3Proto`; she outputs `enc(⟨m, ad⟩, key)`; Bob accepts an input whose decryption carries `ad`
and outputs `true`. -/
noncomputable def x3Ack (m ad : G ⊕ K) :
    SqProtoS (xNames X K M) (xFun gpow dh kdf aenc adec) xActs xCells where
  init _ := .bool false
  cond a _ := match a with
    | .recv => .eq (.snd (.hash XHs.dec .input (.var kc))) (.cst ad)
    | _ => .bool true
  out a _ := match a with
    | .ka => .fn () (.name XSym.ek ())
    | .send => .hash XHs.enc (.pair (.cst m) (.cst ad)) (.var kc)
    | .recv => .bool true
  upd a _ _ := match a with
    | .ka => some ((xSpot gpow dh kdf aenc adec).prfT (xSpot gpow dh kdf aenc adec).gbT
        (x3Label gpow dh kdf aenc adec))
    | _ => none
  dep := xDep

/-- The flow is separated at the names of the PRF-ODH game. -/
theorem x3Ack_sep (m ad : G ⊕ K) :
    (x3Ack gpow dh kdf aenc adec m ad).OdhSepAt (xSpot gpow dh kdf aenc adec)
      ((xSpot gpow dh kdf aenc adec).toDH.lensR (xSpot gpow dh kdf aenc adec).c ()
        (by simp [xSpot, OdhSpot.toDH]) (by simp [xSpot, OdhSpot.toDH])
        (by simp [xSpot, OdhSpot.toDH]) (Equiv.refl X) (Equiv.refl X)
        (Equiv.refl K)).owns XAct.ka () kc (x3Label gpow dh kdf aenc adec) := by
  refine ⟨fun r s j h => by simp [x3Ack, STm.occurs] at h, fun a i => ?_,
    fun a i r t ht hn => ?_, ?_⟩
  · cases a <;> simp [x3Ack, STm.OdhSep, xSpot, OdhSpot.toDH, DHSpot.lensR, DHSpot.lensL,
      NameLens.prod, NameLens.name]
  · cases a
    · exact absurd ⟨rfl, rfl⟩ hn
    · simp [x3Ack] at ht
    · simp [x3Ack] at ht
  · simp [x3Label, STm.OdhSep, xSpot, OdhSpot.toDH, DHSpot.lensR, DHSpot.lensL,
      NameLens.prod, NameLens.name]

open Classical in
/-- **The key of the flow is replaced by a fresh key**, with bound at the environment `Z` the
snPRF-ODH advantage of `snPrfOdhRed` of the reduction of `Z` against `odhSimS`. -/
theorem x3Ack_odh (m ad : G ⊕ K) :
    Indist (x3Ack gpow dh kdf aenc adec m ad).sysS
      ((x3Ack gpow dh kdf aenc adec m ad).odhAt (xSpot gpow dh kdf aenc adec) XAct.ka () kc).sysS
      fun _ Z =>
        snPrfOdhAdvantage
          (fun x => (.dat (.inl (gpow x)) : SqMsg (xFun gpow dh kdf aenc adec)))
          (fun u S m => kdf (dh (grp S) u) m)
          (fun pu pv => snPrfOdhRed pu pv
            ((odhSimS (xSpot gpow dh kdf aenc adec) (fun r : K => .dat (Sum.inr r))
              (x3Ack gpow dh kdf aenc adec m ad) XAct.ka () kc
              (x3Label gpow dh kdf aenc adec)).oprot.reduction Z)) :=
  odh_ruleS (xSpot gpow dh kdf aenc adec) (by simp [xSpot]) (by simp [xSpot])
    (by simp [xSpot]) (Equiv.refl X) (Equiv.refl X) (Equiv.refl K)
    (fun x => (.dat (.inl (gpow x)) : SqMsg (xFun gpow dh kdf aenc adec)))
    (fun u S m => kdf (dh (grp S) u) m) (fun r : K => .dat (Sum.inr r)) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    (x3Ack gpow dh kdf aenc adec m ad) XAct.ka () kc (x3Label gpow dh kdf aenc adec) rfl
    (x3Ack_sep gpow dh kdf aenc adec m ad)

/-! ## The fresh key by name -/

/-- The flow with the fresh key `key[()]` in the cell. -/
noncomputable abbrev x3AckOdh (m ad : G ⊕ K) :
    SqProtoS (xNames X K M) (xFun gpow dh kdf aenc adec) xActs xCells :=
  (x3Ack gpow dh kdf aenc adec m ad).odhAt (xSpot gpow dh kdf aenc adec) XAct.ka () kc

/-- **The flow under the fresh key.** As `x3Ack`, with the encryption and the decryption under
the name `key[()]` and no cell update. -/
def x3AckFresh (m ad : G ⊕ K) :
    SqProtoS (xNames X K M) (xFun gpow dh kdf aenc adec) xActs xCells where
  init _ := .bool false
  cond a _ := match a with
    | .recv => .eq (.snd (.hash XHs.dec .input (.name XSym.key ()))) (.cst ad)
    | _ => .bool true
  out a _ := match a with
    | .ka => .fn () (.name XSym.ek ())
    | .send => .hash XHs.enc (.pair (.cst m) (.cst ad)) (.name XSym.key ())
    | .recv => .bool true
  upd _ _ _ := none
  dep := xDep

/-- In a reachable history of the flow with the fresh key in the cell whose `exec` value is true
and which contains the key computation, the cell holds the fresh key. -/
theorem x3AckOdh_store (m ad : G ⊕ K) (ν : NameVal (xNames X K M))
    {h : SqHist (xFun gpow dh kdf aenc adec) xActs}
    (hR : (x3AckOdh gpow dh kdf aenc adec m ad).Reach ν h) :
    histExec h = true → (⟨XAct.ka, ()⟩ : (a : xActs.Act) × xActs.Ix a) ∈ h.map Entry.key →
      (x3AckOdh gpow dh kdf aenc adec m ad).storeOf ν h kc =
        some (.dat (.inr (ν XSym.key ()))) := by
  induction hR with
  | nil => simp
  | @step h e hR ih =>
    intro hx hk
    by_cases hE : (x3AckOdh gpow dh kdf aenc adec m ad).Enabled h e.act e.ix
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
          simp only [x3Ack, Sigma.mk.injEq, reduceCtorEq, false_and, ite_false]
          exact ih hx' hk'
        · exact ih hx' hk'
    · have hs : ((x3AckOdh gpow dh kdf aenc adec m ad).stepKS ν
          (h, (x3AckOdh gpow dh kdf aenc adec m ad).storeOf ν h) e).1.1 = h := by
        simp [SqProtoS.stepKS, hE]
      rw [hs] at hx hk ⊢
      exact ih hx hk

/-- **The fresh key in the cell is the fresh key by name**, with bound `0`. -/
theorem x3AckOdh_fresh (m ad : G ⊕ K) :
    Indist (x3AckOdh gpow dh kdf aenc adec m ad).sysS
      (x3AckFresh gpow dh kdf aenc adec m ad).sysS fun _ _ => 0 := by
  refine SqProtoS.indist_of_agree_reach rfl fun ν h e hR hE hx => ?_
  obtain ⟨a, i, inp⟩ := e
  cases a
  · simp [SqProtoS.condVal, SqProtoS.outVal, x3Ack, x3AckFresh, SqProtoS.odhAt, STm.eval]
  all_goals
    have hk : (⟨XAct.ka, ()⟩ : (a : xActs.Act) × xActs.Ix a) ∈ h.map Entry.key :=
      hE.2 XAct.ka () rfl
    have hs := x3AckOdh_store gpow dh kdf aenc adec m ad ν hR hx hk
    have hc : (x3AckOdh gpow dh kdf aenc adec m ad).cellVal ν
        ((x3AckOdh gpow dh kdf aenc adec m ad).storeOf ν h) =
          fun _ => .dat (.inr (ν XSym.key ())) := by
      funext r
      obtain ⟨⟨⟩, ⟨⟩⟩ := r
      simp only [SqProtoS.cellVal]
      rw [show (⟨(), ()⟩ : CRef xCells) = kc from rfl, hs, Option.getD_some]
    simp only [SqProtoS.condVal, SqProtoS.outVal, hc]
    simp [x3Ack, x3AckFresh, SqProtoS.odhAt, STm.eval, keyOf]
    try congr

/-! ## Bob's decryption as a lookup -/

/-- **The flow with Bob's lookup.** As `x3AckFresh`, with Bob's condition the equality of the
input with Alice's ciphertext `enc(⟨m, ad⟩, key[()])`. -/
def x3AckLook (m ad : G ⊕ K) :
    SqProtoS (xNames X K M) (xFun gpow dh kdf aenc adec) xActs xCells where
  init _ := .bool false
  cond a _ := match a with
    | .recv => .eq .input (.hash XHs.enc (.pair (.cst m) (.cst ad)) (.name XSym.key ()))
    | _ => .bool true
  out a _ := match a with
    | .ka => .fn () (.name XSym.ek ())
    | .send => .hash XHs.enc (.pair (.cst m) (.cst ad)) (.name XSym.key ())
    | .recv => .bool true
  upd _ _ _ := none
  dep := xDep

/-- The fresh key occurs in `x3AckFresh` only as the key of encryptions and decryptions. -/
theorem x3AckFresh_adPos (m ad : G ⊕ K) (fail : SqMsg (xFun gpow dh kdf aenc adec)) :
    (x3AckFresh gpow dh kdf aenc adec m ad).AdPos (xAd gpow dh kdf aenc adec fail) := by
  refine ⟨fun c s => by simp [x3AckFresh, STm.occurs], fun a i => ?_, fun a i => ?_,
    fun _ _ _ _ h => by simp [x3AckFresh] at h⟩
  · cases a <;> simp [x3AckFresh, STm.AdPos, STm.keyIdx]
  · cases a <;> simp [x3AckFresh, STm.AdPos, STm.keyIdx]

/-- The flow under the fresh key updates no cell over the INT-CTXT oracle. -/
theorem x3AckFresh_updAL (m ad : G ⊕ K) (d : AdSpot (xNames X K M) (xFun gpow dh kdf aenc adec))
    (ν : NameVal (xNames X K M)) (w : SqStore (xFun gpow dh kdf aenc adec) xCells) (a : XAct)
    (i : xActs.Ix a) (inp : SqMsg (xFun gpow dh kdf aenc adec)) :
    ∀ L, (x3AckFresh gpow dh kdf aenc adec m ad).updAL d ν w a i inp L = .ret w := by
  intro L
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [SqProtoS.updAL, ih]
    rfl

/-- In a reachable history of the flow under the fresh key, every ciphertext that the INT-CTXT
oracle records is Alice's ciphertext `enc(⟨m, ad⟩, key[()])`. -/
theorem x3AckFresh_rec (m ad : G ⊕ K) (fail : SqMsg (xFun gpow dh kdf aenc adec))
    (ν : NameVal (xNames X K M)) {h : SqHist (xFun gpow dh kdf aenc adec) xActs}
    (hR : (x3AckFresh gpow dh kdf aenc adec m ad).Reach ν h) :
    ∀ c, ((), c) ∈ ((x3AckFresh gpow dh kdf aenc adec m ad).recAd
      (xAd gpow dh kdf aenc adec fail) ν h).1 →
        c = aenc (ν XSym.key ()) (.pair (.dat m) (.dat ad)) := by
  induction hR with
  | nil => simp [SqProtoS.recAd]
  | @step h e hR ih =>
    by_cases hE : (x3AckFresh gpow dh kdf aenc adec m ad).Enabled h e.act e.ix
    · rw [SqProtoS.stepKS_hist _ _ _ _ hE]
      obtain ⟨a, i, inp⟩ := e
      simp only [SqProtoS.recAd, SqProtoS.stepEntry, SqProtoS.stepAd, hE, ite_true,
        x3AckFresh_updAL]
      cases a
      · simp only [x3AckFresh, STm.evalAd, Bool.and_eq_true, OracleAdv.bind_ret]
        split <;> simpa [runDet, x3AckFresh] using ih
      · simp only [x3AckFresh, STm.evalAd, STm.keyIdx, Bool.and_eq_true, OracleAdv.bind_ret]
        split
        · simp only [↓reduceDIte, ↓reduceIte, runDet_bind, runDet, icStep, Sum.elim_inl, id_eq,
            Option.bind_some, Option.map_some, Option.getD_some, List.mem_cons, Prod.mk.injEq,
            true_and, forall_eq_or_imp]
          refine ⟨?_, fun c hc => ih c hc⟩
          simp_all [AdSpot.sch, keyOf]
        · simp only [runDet, Option.map_some, Option.getD_some]
          exact fun c hc => ih c hc
      · intro c hc
        refine ih c ?_
        simp only [x3AckFresh, STm.evalAd, STm.keyIdx, runDet_bind, runDet, Bool.and_eq_true,
          OracleAdv.bind_ret, ↓reduceDIte, xAd, reduceCtorEq, ↓reduceIte, Option.bind_some] at hc
        split at hc <;>
          (simp only [runDet, icStep, Option.map_some, Option.getD_some] at hc; exact hc)
    · have hs : ((x3AckFresh gpow dh kdf aenc adec m ad).stepKS ν
          (h, (x3AckFresh gpow dh kdf aenc adec m ad).storeOf ν h) e).1.1 = h := by
        simp [SqProtoS.stepKS, hE]
      rw [hs]
      exact ih

open Classical in
/-- **Bob's decryption is the lookup of Alice's ciphertext.** If the decryption of Alice's
ciphertext carries `ad` and the failure message of the decryption does not, the conditions of
`x3AckFresh` and `x3AckLook` agree at every instance, except with the INT-CTXT advantage of
`intCtxtAdRed`. -/
theorem x3AckFresh_look (m ad : G ⊕ K) (fail : SqMsg (xFun gpow dh kdf aenc adec))
    (hfail : fail.snd ≠ .dat ad)
    (hdec : ∀ κ, (adec κ (aenc κ (.pair (.dat m) (.dat ad)))).snd = .dat ad) :
    Indist (x3AckFresh gpow dh kdf aenc adec m ad).sysS
      (x3AckLook gpow dh kdf aenc adec m ad).sysS
      fun _ Z => IntCtxt_Advantage (xAd gpow dh kdf aenc adec fail).sch
        ((x3AckFresh gpow dh kdf aenc adec m ad).intCtxtAdRed
          (xAd gpow dh kdf aenc adec fail) Z) := by
  refine SqProtoS.indist_rewrite_cond (fun _ _ a _ _ => by cases a <;> rfl)
    (fun _ _ a _ _ => rfl) rfl ?_
  refine (intctxt_ad_ruleS _ _ (x3AckFresh_adPos gpow dh kdf aenc adec m ad fail)).weaken_reach
    fun ν pre x hR hφ => ?_
  obtain ⟨hpre, hE, hx⟩ := hR.cons_inv x pre rfl
  obtain ⟨a, i, inp, ex, out⟩ := x
  cases a
  · simp [SqProtoS.condAgreeS, SqProtoS.condVal, x3AckFresh, x3AckLook, STm.eval]
  · simp [SqProtoS.condAgreeS, SqProtoS.condVal, x3AckFresh, x3AckLook, STm.eval]
  · have hrec := x3AckFresh_rec gpow dh kdf aenc adec m ad fail ν hpre
    simp only [SqProtoS.condAgreeS, SqProtoS.condVal, x3AckFresh, x3AckLook, STm.eval, keyOf]
    by_cases hq : inp = aenc (ν XSym.key ()) (.pair (.dat m) (.dat ad))
    · subst hq
      simp [hdec, Msg.isTrue]
    by_cases hc : (adec (ν XSym.key ()) inp).snd = .dat ad
    · exfalso
      have hf : adec (ν XSym.key ()) inp ≠ fail := fun hf => hfail (hf ▸ hc)
      simp only [SqProtoS.adFml, SqProtoS.stepAd, hE, ite_true, x3AckFresh_updAL] at hφ
      simp [x3AckFresh, STm.evalAd, STm.keyIdx, runDet_bind, runDet, icStep, AdSpot.sch,
        keyOf, hf, hc, Msg.isTrue] at hφ
      have hn : ((), inp) ∉ ((x3AckFresh gpow dh kdf aenc adec m ad).recAd
          (xAd gpow dh kdf aenc adec fail) ν pre).1 := fun h => hq (hrec inp h)
      simp only [x3AckFresh] at hn
      split at hφ <;> simp [hn, runDet] at hφ
    · simp [hq, hc, Msg.isTrue]

/-! ## The uniform ciphertext -/

/-- **The flow with a uniform ciphertext.** As `x3AckLook`, with Alice's ciphertext replaced by
the uniform ciphertext `femb(key[()])` in her output and in Bob's lookup. -/
def x3AckRand : SqProtoS (xNames X K M) (xFun gpow dh kdf aenc adec) xActs xCells where
  init _ := .bool false
  cond a _ := match a with
    | .recv => .eq .input (.fn () (.name XSym.key ()))
    | _ => .bool true
  out a _ := match a with
    | .ka => .fn () (.name XSym.ek ())
    | .send => .fn () (.name XSym.key ())
    | .recv => .bool true
  upd _ _ _ := none
  dep := xDep

/-- The lookup flow is separated at the name `key[()]`. -/
theorem x3AckLook_aeadSep (m ad : G ⊕ K) :
    (x3AckLook gpow dh kdf aenc adec m ad).AeadSepAt (xAead gpow dh kdf aenc adec) m ad
      (NameLens.name (N := xNames X K M) XSym.key () (Equiv.refl K)).owns := by
  refine ⟨fun r s j h => by simp [x3AckLook, STm.occurs] at h, fun a i => ?_,
    fun _ _ _ _ h => by simp [x3AckLook] at h⟩
  cases a <;> simp [x3AckLook, STm.AeadSep, xAead, AEADSpot.realT, NameLens.name]

/-- With the encryption replaced by the uniform ciphertext, the lookup flow is `x3AckRand`. -/
theorem x3AckLook_aeadAt (m ad : G ⊕ K) :
    (x3AckLook gpow dh kdf aenc adec m ad).aeadAt (xAead gpow dh kdf aenc adec) m ad =
      x3AckRand gpow dh kdf aenc adec := by
  unfold SqProtoS.aeadAt
  simp only [x3AckLook, x3AckRand, SqProtoS.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_⟩
  · funext a i
    cases a <;> simp [STm.aeadSub, xAead, AEADSpot.realT, AEADSpot.idealT]
  · funext a i
    cases a <;> simp [STm.aeadSub, xAead, AEADSpot.realT, AEADSpot.idealT]
  · funext a i r
    simp

/-! ## Secrecy -/

open Classical in
/-- **Real-or-random secrecy of the ciphertext against an acknowledging receiver.** If `aenc`
encrypts `⟨m, ad⟩` as the scheme `D` encrypts `pt` with the associated data `adD`, the decryption
of that ciphertext carries `ad` and the failure message does not, the flow `x3Ack m ad` is
equivalent to `x3AckRand`, with bound at the environment `Z` the snPRF-ODH advantage of
`snPrfOdhRed` plus the INT-CTXT advantage of `intCtxtAdRed` plus the AEAD advantage of
`aeadChalRed`, each of the reduction of `Z` against the simulator of its rule. -/
theorem x3Ack_ror (m ad : G ⊕ K) (fail : SqMsg (xFun gpow dh kdf aenc adec))
    (hfail : fail.snd ≠ .dat ad)
    (hdec : ∀ κ, (adec κ (aenc κ (.pair (.dat m) (.dat ad)))).snd = .dat ad)
    {AD : Type} (D : AEADDef K K AD) (pt : K) (adD : AD)
    (henc : ∀ κ, aenc κ (.pair (.dat m) (.dat ad)) = .dat (.inr (D.encrypt κ pt adD))) :
    Indist (x3Ack gpow dh kdf aenc adec m ad).sysS (x3AckRand gpow dh kdf aenc adec).sysS
      fun _ Z =>
      snPrfOdhAdvantage
          (fun x => (.dat (.inl (gpow x)) : SqMsg (xFun gpow dh kdf aenc adec)))
          (fun u S m => kdf (dh (grp S) u) m)
          (fun pu pv => snPrfOdhRed pu pv
            ((odhSimS (xSpot gpow dh kdf aenc adec) (fun r : K => .dat (Sum.inr r))
              (x3Ack gpow dh kdf aenc adec m ad) XAct.ka () kc
              (x3Label gpow dh kdf aenc adec)).oprot.reduction Z)) +
        IntCtxt_Advantage (xAd gpow dh kdf aenc adec fail).sch
          ((x3AckFresh gpow dh kdf aenc adec m ad).intCtxtAdRed
            (xAd gpow dh kdf aenc adec fail) Z) +
        AEAD_Advantage D pt adD (aeadChalRed
          ((aeadSimS (xAead gpow dh kdf aenc adec) m ad
            (fun r : K => (.dat (.inr r) : SqMsg (xFun gpow dh kdf aenc adec)))
            (x3AckLook gpow dh kdf aenc adec m ad)).oprot.reduction Z)) := by
  have h4 := aead_ruleS (xAead gpow dh kdf aenc adec) m ad D pt adD (Equiv.refl K)
    (Equiv.refl K) (fun r : K => (.dat (.inr r) : SqMsg (xFun gpow dh kdf aenc adec))) henc
    (fun _ => rfl) (x3AckLook gpow dh kdf aenc adec m ad)
    (x3AckLook_aeadSep gpow dh kdf aenc adec m ad)
    (x3AckLook_aeadSep gpow dh kdf aenc adec m ad)
  rw [x3AckLook_aeadAt] at h4
  have h := (((x3Ack_odh gpow dh kdf aenc adec m ad).trans
    (x3AckOdh_fresh gpow dh kdf aenc adec m ad)).trans
    (x3AckFresh_look gpow dh kdf aenc adec m ad fail hfail hdec)).trans h4
  intro ζ
  exact DistC.mono (h ζ) fun _ => by simp

open Classical in
/-- **Message secrecy against an acknowledging receiver.** If `aenc` encrypts `⟨m₀, ad⟩` and
`⟨m₁, ad⟩` as `D` encrypts `pt₀` and `pt₁`, the decryptions of these ciphertexts carry `ad` and
the failure message does not, the flows sending `m₀` and `m₁` are indistinguishable, with bound
the sum of the two bounds of `x3Ack_ror`. -/
theorem x3Ack_lr (m₀ m₁ ad : G ⊕ K) (fail : SqMsg (xFun gpow dh kdf aenc adec))
    (hfail : fail.snd ≠ .dat ad)
    (hdec₀ : ∀ κ, (adec κ (aenc κ (.pair (.dat m₀) (.dat ad)))).snd = .dat ad)
    (hdec₁ : ∀ κ, (adec κ (aenc κ (.pair (.dat m₁) (.dat ad)))).snd = .dat ad)
    {AD : Type} (D : AEADDef K K AD) (pt₀ pt₁ : K) (adD : AD)
    (henc₀ : ∀ κ, aenc κ (.pair (.dat m₀) (.dat ad)) = .dat (.inr (D.encrypt κ pt₀ adD)))
    (henc₁ : ∀ κ, aenc κ (.pair (.dat m₁) (.dat ad)) = .dat (.inr (D.encrypt κ pt₁ adD))) :
    Indist (x3Ack gpow dh kdf aenc adec m₀ ad).sysS (x3Ack gpow dh kdf aenc adec m₁ ad).sysS
      fun _ Z =>
        (snPrfOdhAdvantage
            (fun x => (.dat (.inl (gpow x)) : SqMsg (xFun gpow dh kdf aenc adec)))
            (fun u S m => kdf (dh (grp S) u) m)
            (fun pu pv => snPrfOdhRed pu pv
              ((odhSimS (xSpot gpow dh kdf aenc adec) (fun r : K => .dat (Sum.inr r))
                (x3Ack gpow dh kdf aenc adec m₀ ad) XAct.ka () kc
                (x3Label gpow dh kdf aenc adec)).oprot.reduction Z)) +
          IntCtxt_Advantage (xAd gpow dh kdf aenc adec fail).sch
            ((x3AckFresh gpow dh kdf aenc adec m₀ ad).intCtxtAdRed
              (xAd gpow dh kdf aenc adec fail) Z) +
          AEAD_Advantage D pt₀ adD (aeadChalRed
            ((aeadSimS (xAead gpow dh kdf aenc adec) m₀ ad
              (fun r : K => (.dat (.inr r) : SqMsg (xFun gpow dh kdf aenc adec)))
              (x3AckLook gpow dh kdf aenc adec m₀ ad)).oprot.reduction Z))) +
        (snPrfOdhAdvantage
            (fun x => (.dat (.inl (gpow x)) : SqMsg (xFun gpow dh kdf aenc adec)))
            (fun u S m => kdf (dh (grp S) u) m)
            (fun pu pv => snPrfOdhRed pu pv
              ((odhSimS (xSpot gpow dh kdf aenc adec) (fun r : K => .dat (Sum.inr r))
                (x3Ack gpow dh kdf aenc adec m₁ ad) XAct.ka () kc
                (x3Label gpow dh kdf aenc adec)).oprot.reduction Z)) +
          IntCtxt_Advantage (xAd gpow dh kdf aenc adec fail).sch
            ((x3AckFresh gpow dh kdf aenc adec m₁ ad).intCtxtAdRed
              (xAd gpow dh kdf aenc adec fail) Z) +
          AEAD_Advantage D pt₁ adD (aeadChalRed
            ((aeadSimS (xAead gpow dh kdf aenc adec) m₁ ad
              (fun r : K => (.dat (.inr r) : SqMsg (xFun gpow dh kdf aenc adec)))
              (x3AckLook gpow dh kdf aenc adec m₁ ad)).oprot.reduction Z))) :=
  (x3Ack_ror gpow dh kdf aenc adec m₀ ad fail hfail hdec₀ D pt₀ adD henc₀).trans
    fun ζ => (x3Ack_ror gpow dh kdf aenc adec m₁ ad fail hfail hdec₁ D pt₁ adD henc₁ ζ).symm

end CatCrypt.Crypto.SquirrelLogic.Examples.X3

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.X3DHKey
public import CatCryptCore.Squirrel.State.Reach
public import CatCryptCore.Squirrel.State.HistTransfer

/-!
# Message authentication of the X3DH-shaped flow

Bob's reception in the flow `X3.x3Proto` of an X3DH-shaped key authenticates Alice's message:
whenever Bob's reception is executed at an input `c`, an earlier executed message of Alice output
`c`. The bound is the INT-CTXT advantage of `intCtxtAdRed` plus the snPRF-ODH advantage of
`snPrfOdhRed` at the environment `histEnv` that rebuilds the history.

The key in the cell is replaced by the fresh key `key[()]` (`X3.x3Proto_odh`). The flow with the
fresh key in the cell is the flow `X3.x3Fresh` with the encryptions under the name `key[()]`, with
bound `0`: Alice's message and Bob's reception depend on the key computation, which runs first
and stores the key, so the cell holds the key whenever they are enabled. In `X3.x3Fresh` the
correspondence follows from the INT-CTXT formula at the reachable histories: the ciphertexts that
the INT-CTXT oracle records are the outputs of Alice's executed messages, and a decryption that
carries the associated data is not a failure. The correspondence reads the history only, so it
transfers across the two equivalences (`SqHoldsHS.of_equiv`).

## Main results

* `X3.x3Odh`, `X3.x3Odh_store`, `X3.x3Odh_fresh` — the flow with the fresh key in the cell, the
  cell at its reachable histories, and its equivalence with bound `0` to `X3.x3Fresh`.
* `X3.x3Corr` — the correspondence: an executed reception at input `c` follows an executed message
  of Alice with output `c`.
* `X3.x3Fresh_rec`, `X3.x3Fresh_corr` — the ciphertexts recorded by the INT-CTXT oracle, and the
  correspondence in `X3.x3Fresh` with the INT-CTXT advantage of `intCtxtAdRed`.
* `X3.x3Proto_auth` — the correspondence in `X3.x3Proto` with the INT-CTXT advantage of
  `intCtxtAdRed` plus the snPRF-ODH advantage of `snPrfOdhRed`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.X3

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {X K M : Type} [Fintype X] [Nonempty X] [SampleableType K] [Inhabited K]
  [Fintype M] [Nonempty M]

variable {G : Type} [Inhabited G]

variable (gpow : X → G) (dh : G → X → G) (kdf : G → Msg (xNames X K M) (G ⊕ K) → K)
  (aenc adec : K → Msg (xNames X K M) (G ⊕ K) → Msg (xNames X K M) (G ⊕ K))

/-! ## The flow with the fresh key in the cell -/

/-- The flow with the fresh key `key[()]` in the cell, the right side of `x3Proto_odh`. -/
noncomputable abbrev x3Odh (ad : G ⊕ K) :
    SqProtoS (xNames X K M) (xFun gpow dh kdf aenc adec) xActs xCells :=
  (x3Proto gpow dh kdf aenc adec ad).odhAt (xSpot gpow dh kdf aenc adec) XAct.ka () kc

/-- In a reachable history of the flow with the fresh key in the cell whose `exec` value is true
and which contains the key computation, the cell holds the fresh key. -/
theorem x3Odh_store (ad : G ⊕ K) (ν : NameVal (xNames X K M))
    {h : SqHist (xFun gpow dh kdf aenc adec) xActs}
    (hR : (x3Odh gpow dh kdf aenc adec ad).Reach ν h) :
    histExec h = true → (⟨XAct.ka, ()⟩ : (a : xActs.Act) × xActs.Ix a) ∈ h.map Entry.key →
      (x3Odh gpow dh kdf aenc adec ad).storeOf ν h kc = some (.dat (.inr (ν XSym.key ()))) := by
  induction hR with
  | nil => simp
  | @step h e hR ih =>
    intro hx hk
    by_cases hE : (x3Odh gpow dh kdf aenc adec ad).Enabled h e.act e.ix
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
          simp only [x3Proto, Sigma.mk.injEq, reduceCtorEq, false_and, ite_false]
          exact ih hx' hk'
        · exact ih hx' hk'
    · have hs : ((x3Odh gpow dh kdf aenc adec ad).stepKS ν
          (h, (x3Odh gpow dh kdf aenc adec ad).storeOf ν h) e).1.1 = h := by
        simp [SqProtoS.stepKS, hE]
      rw [hs] at hx hk ⊢
      exact ih hx hk

/-- **The fresh key in the cell is the fresh key by name.** The flow with the fresh key in the
cell is equivalent to the flow `x3Fresh` with the encryptions under the name `key[()]`, with
bound `0`. -/
theorem x3Odh_fresh (ad : G ⊕ K) :
    Indist (x3Odh gpow dh kdf aenc adec ad).sysS (x3Fresh gpow dh kdf aenc adec ad).sysS
      fun _ _ => 0 := by
  refine SqProtoS.indist_of_agree_reach rfl fun ν h e hR hE hx => ?_
  obtain ⟨a, i, inp⟩ := e
  cases a
  · simp [SqProtoS.condVal, SqProtoS.outVal, x3Proto, x3Fresh, SqProtoS.odhAt, STm.eval]
  all_goals
    have hk : (⟨XAct.ka, ()⟩ : (a : xActs.Act) × xActs.Ix a) ∈ h.map Entry.key :=
      hE.2 XAct.ka () rfl
    have hs := x3Odh_store gpow dh kdf aenc adec ad ν hR hx hk
    have hc : (x3Odh gpow dh kdf aenc adec ad).cellVal ν
        ((x3Odh gpow dh kdf aenc adec ad).storeOf ν h) = fun _ => .dat (.inr (ν XSym.key ())) := by
      funext r
      obtain ⟨⟨⟩, ⟨⟩⟩ := r
      simp only [SqProtoS.cellVal]
      rw [show (⟨(), ()⟩ : CRef xCells) = kc from rfl, hs, Option.getD_some]
    simp only [SqProtoS.condVal, SqProtoS.outVal, hc]
    simp [x3Proto, x3Fresh, SqProtoS.odhAt, STm.eval, keyOf]
    try congr

/-! ## The correspondence under the fresh key -/

open Classical in
/-- **The correspondence of the flow.** At an executed reception (`recv`) at input `c`, some
earlier executed message of Alice (`send`) output `c`. The formula reads the history only. -/
noncomputable def x3Corr {N : NameSig} {F : FunSig N} (pre : SqHist F xActs)
    (x : Entry xActs (SqMsg F)) : Bool :=
  decide (x.act = XAct.recv → x.exec = true →
    ∃ y ∈ pre, y.act = XAct.send ∧ y.exec = true ∧ y.out = x.inp)

/-- The flow under the fresh key updates no cell over the INT-CTXT oracle. -/
theorem x3Fresh_updAL (ad : G ⊕ K) (d : AdSpot (xNames X K M) (xFun gpow dh kdf aenc adec))
    (ν : NameVal (xNames X K M)) (w : SqStore (xFun gpow dh kdf aenc adec) xCells) (a : XAct)
    (i : xActs.Ix a) (inp : SqMsg (xFun gpow dh kdf aenc adec)) :
    ∀ L, (x3Fresh gpow dh kdf aenc adec ad).updAL d ν w a i inp L = .ret w := by
  intro L
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [SqProtoS.updAL, ih]
    rfl

/-- In a reachable history of the flow under the fresh key, every ciphertext that the INT-CTXT
oracle records is the output of an executed message of Alice. -/
theorem x3Fresh_rec (ad : G ⊕ K) (fail : SqMsg (xFun gpow dh kdf aenc adec))
    (ν : NameVal (xNames X K M)) {h : SqHist (xFun gpow dh kdf aenc adec) xActs}
    (hR : (x3Fresh gpow dh kdf aenc adec ad).Reach ν h) :
    ∀ c, ((), c) ∈ ((x3Fresh gpow dh kdf aenc adec ad).recAd (xAd gpow dh kdf aenc adec fail)
      ν h).1 → ∃ y ∈ h, y.act = XAct.send ∧ y.exec = true ∧ y.out = c := by
  induction hR with
  | nil => simp [SqProtoS.recAd]
  | @step h e hR ih =>
    by_cases hE : (x3Fresh gpow dh kdf aenc adec ad).Enabled h e.act e.ix
    · rw [SqProtoS.stepKS_hist _ _ _ _ hE]
      obtain ⟨a, i, inp⟩ := e
      simp only [SqProtoS.recAd, SqProtoS.stepEntry, SqProtoS.stepAd, hE, ite_true,
        x3Fresh_updAL]
      cases a
      · simp only [x3Fresh, STm.evalAd, Bool.and_eq_true, OracleAdv.bind_ret, List.mem_cons,
          exists_eq_or_imp, reduceCtorEq, false_and, false_or]
        split <;> simpa [runDet, x3Fresh] using ih
      · simp only [x3Fresh, STm.evalAd, STm.keyIdx, Bool.and_eq_true, OracleAdv.bind_ret,
          List.mem_cons, exists_eq_or_imp, true_and]
        split
        · simp only [↓reduceDIte, ↓reduceIte, runDet_bind, runDet, icStep, Sum.elim_inl, id_eq,
            Option.bind_some, Option.map_some, Option.getD_some, List.mem_cons, Prod.mk.injEq,
            true_and, forall_eq_or_imp]
          refine ⟨Or.inl ?_, fun c hc => Or.inr (ih c hc)⟩
          simp_all [SqProtoS.condVal, SqProtoS.outVal, STm.eval, AdSpot.sch, AdSpot.hide]
        · simp only [runDet, Option.map_some, Option.getD_some]
          exact fun c hc => Or.inr (ih c hc)
      · simp only [x3Fresh, STm.evalAd, STm.keyIdx, runDet_bind, runDet, Bool.and_eq_true,
          OracleAdv.bind_ret, List.mem_cons, exists_eq_or_imp, reduceCtorEq, false_and, false_or,
          ↓reduceDIte, xAd, ↓reduceIte, Option.bind_some]
        split
        · simp only [icStep, Classical.decide_not]
          exact ih
        · simp only [runDet, icStep, Classical.decide_not, Option.map_some, Option.getD_some]
          exact ih
    · have hs : ((x3Fresh gpow dh kdf aenc adec ad).stepKS ν
          (h, (x3Fresh gpow dh kdf aenc adec ad).storeOf ν h) e).1.1 = h := by
        simp [SqProtoS.stepKS, hE]
      rw [hs]
      exact ih

/-- **The correspondence under the fresh key.** If the failure message of the decryption does
not carry the associated data, the correspondence `x3Corr` holds in the flow under the fresh key
with the INT-CTXT advantage of the reduction `intCtxtAdRed`. -/
theorem x3Fresh_corr (ad : G ⊕ K) (fail : SqMsg (xFun gpow dh kdf aenc adec))
    (hfail : fail.snd ≠ .dat ad) :
    SqHoldsHS (x3Fresh gpow dh kdf aenc adec ad) (fun _ => x3Corr) fun _ Z =>
      IntCtxt_Advantage (xAd gpow dh kdf aenc adec fail).sch
        ((x3Fresh gpow dh kdf aenc adec ad).intCtxtAdRed (xAd gpow dh kdf aenc adec fail) Z) := by
  refine (x3Fresh_ctxt gpow dh kdf aenc adec ad fail).weaken_reach fun ν pre x hR hφ => ?_
  obtain ⟨hpre, hE, hx⟩ := hR.cons_inv x pre rfl
  obtain ⟨a, i, inp, ex, out⟩ := x
  simp only [x3Corr, decide_eq_true_eq]
  rintro (rfl : a = XAct.recv) (rfl : ex = true)
  simp only [SqProtoS.stepEntry, SqProtoS.condVal, x3Fresh, STm.eval, keyOf, Bool.and_eq_true,
    Entry.mk.injEq, heq_eq_eq, Bool.true_eq, true_and] at hx
  have hex : histExec pre = true := hx.1.1
  have hc : (adec (ν XSym.key ()) inp).snd = .dat ad := by grind [Msg.isTrue]
  refine x3Fresh_rec gpow dh kdf aenc adec ad fail ν hpre inp ?_
  by_contra hn
  by_cases hf : adec (ν XSym.key ()) inp = fail
  · exact hfail (hf ▸ hc)
  simp only [SqProtoS.adFml, SqProtoS.stepAd, hE, ite_true, x3Fresh_updAL] at hφ
  simp [x3Fresh, STm.evalAd, STm.keyIdx, runDet_bind, runDet, icStep, AdSpot.sch,
    keyOf, hf, hc, hex, Msg.isTrue] at hφ
  simp only [x3Fresh] at hn
  simp [hn] at hφ

/-! ## Message authentication -/

open Classical in
/-- **Message authentication of the X3DH-shaped flow.** If the failure message of the
decryption does not carry the associated data, then in the flow `x3Proto` with the X3DH-shaped
key every executed reception at input `c` follows an executed message of Alice with output `c`,
except with the INT-CTXT advantage of `intCtxtAdRed` at the environment `Z` plus the snPRF-ODH
advantage of `snPrfOdhRed` of the reduction against `odhSimS` at the environment `histEnv` that
rebuilds the history of `Z`. -/
theorem x3Proto_auth (ad : G ⊕ K) (fail : SqMsg (xFun gpow dh kdf aenc adec))
    (hfail : fail.snd ≠ .dat ad) :
    SqHoldsHS (x3Proto gpow dh kdf aenc adec ad) (fun _ => x3Corr) fun _ Z =>
      IntCtxt_Advantage (xAd gpow dh kdf aenc adec fail).sch
          ((x3Fresh gpow dh kdf aenc adec ad).intCtxtAdRed (xAd gpow dh kdf aenc adec fail) Z) +
        snPrfOdhAdvantage
          (fun x => (.dat (.inl (gpow x)) : SqMsg (xFun gpow dh kdf aenc adec)))
          (fun u S m => kdf (dh (grp S) u) m)
          (fun pu pv => snPrfOdhRed pu pv
            ((odhSimS (xSpot gpow dh kdf aenc adec) (fun r : K => .dat (Sum.inr r))
              (x3Proto gpow dh kdf aenc adec ad) XAct.ka () kc
              (x3Label gpow dh kdf aenc adec)).oprot.reduction
                (histEnv (x3Proto gpow dh kdf aenc adec ad).dep x3Corr Z))) := by
  have h := SqHoldsHS.of_equiv (P := x3Proto gpow dh kdf aenc adec ad)
    (Q := x3Fresh gpow dh kdf aenc adec ad) rfl x3Corr
    (x3Fresh_corr gpow dh kdf aenc adec ad fail hfail)
    ((x3Proto_odh gpow dh kdf aenc adec ad).trans (x3Odh_fresh gpow dh kdf aenc adec ad))
  intro ζ Z
  simpa using h ζ Z

end CatCrypt.Crypto.SquirrelLogic.Examples.X3

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.NoiseIKKey
public import CatCryptCore.Squirrel.State.Reach
public import CatCryptCore.Squirrel.State.HistTransfer

/-!
# Authentication of the Noise IK flow

In the flow `IKAuth.ikProto` with the key schedule of Noise IK, both receptions authenticate the
peer's message: whenever the responder's reception of message 1 is executed at an input `c`, an
earlier executed payload of message 1 of the initiator output `c`, and whenever the initiator's
reception of message 2 is executed at an input `c`, an earlier executed payload of message 2 of
the responder output `c`. The bound is the sum of the INT-CTXT advantages of `intCtxtAdRed` at the
two fresh keys, at the environment `Z`, and of the snPRF-ODH advantages of `snPrfOdhRed` of the
two key replacements, at the environment `histEnv` that rebuilds the history.

The two keys in their cells are replaced by the fresh keys `key1[()]` and `key2[()]`
(`IKAuth.ikProto_odh1`, `IKAuth.ikOdh1_odh2`). The flow with the fresh keys in the cells is the
flow `IKAuth.ikFresh` with the encryptions under the names, with bound `0`: each payload and each
reception depends on the key computation of its message, which runs first and stores the key, so
the cell holds the key whenever they are enabled. In `IKAuth.ikFresh` each correspondence follows
from the INT-CTXT formula of its key at the reachable histories: the ciphertexts that the INT-CTXT
oracle of a key records are the outputs of the executed payloads under that key, and a decryption
that carries the associated data is not a failure. The correspondences read the history only, so
they transfer across the equivalences (`SqHoldsHS.of_equiv`).

## Main results

* `IKAuth.ikOdh2_upd1`, `IKAuth.ikOdh2_upd2`, `IKAuth.ikOdh2_store`, `IKAuth.ikOdh2_fresh` — the
  updates of the two cells and the cells at the reachable histories of the flow with the fresh keys
  in the cells, and its equivalence with bound `0` to `IKAuth.ikFresh`.
* `IKAuth.ikCorr1`, `IKAuth.ikCorr2`, `IKAuth.ikCorr` — the correspondences of the responder and of
  the initiator, and their conjunction.
* `IKAuth.ikFresh_rec1`, `IKAuth.ikFresh_rec2` — the ciphertexts recorded by the INT-CTXT oracles.
* `IKAuth.ikFresh_corr1`, `IKAuth.ikFresh_corr2` — the correspondences in `IKAuth.ikFresh` with
  the INT-CTXT advantage of `intCtxtAdRed` at the key of their message.
* `IKAuth.ikProto_auth` — both correspondences in `IKAuth.ikProto` with the two INT-CTXT
  advantages plus the two snPRF-ODH advantages.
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

/-! ## The flow with the fresh keys in the cells -/

/-- The update of the cell of `k1` in the flow with the fresh keys in the cells: `key1[()]` at the
key computation of message 1, none elsewhere. -/
theorem ikOdh2_upd1 (ad1 ad2 : G ⊕ K) (a : KAct) :
    (ikOdh2 gpow dh kdf aenc adec ad1 ad2).upd a () kc1 =
      if a = KAct.ka1 then some (.fn () (.name KSym.key1 ())) else none := by
  cases a <;> simp [SqProtoS.odhAt, ikProto, kc1, kc2, ikSpot1, ikSpot2]

/-- The update of the cell of `k2` in the flow with the fresh keys in the cells: `key2[()]` at the
key computation of message 2, none elsewhere. -/
theorem ikOdh2_upd2 (ad1 ad2 : G ⊕ K) (a : KAct) :
    (ikOdh2 gpow dh kdf aenc adec ad1 ad2).upd a () kc2 =
      if a = KAct.ka2 then some (.fn () (.name KSym.key2 ())) else none := by
  cases a <;> simp [SqProtoS.odhAt, ikProto, kc1, kc2, ikSpot1, ikSpot2]

/-- In a reachable history of the flow with the fresh keys in the cells whose `exec` value is
true, the cell of `k1` holds `key1[()]` once the key computation of message 1 is in the history,
and the cell of `k2` holds `key2[()]` once the key computation of message 2 is. -/
theorem ikOdh2_store (ad1 ad2 : G ⊕ K) (ν : NameVal (kNames X K M))
    {h : SqHist (kFun gpow dh kdf aenc adec) kActs}
    (hR : (ikOdh2 gpow dh kdf aenc adec ad1 ad2).Reach ν h) :
    histExec h = true →
      ((⟨KAct.ka1, ()⟩ : (a : kActs.Act) × kActs.Ix a) ∈ h.map Entry.key →
        (ikOdh2 gpow dh kdf aenc adec ad1 ad2).storeOf ν h kc1 =
          some (.dat (.inr (ν KSym.key1 ())))) ∧
      ((⟨KAct.ka2, ()⟩ : (a : kActs.Act) × kActs.Ix a) ∈ h.map Entry.key →
        (ikOdh2 gpow dh kdf aenc adec ad1 ad2).storeOf ν h kc2 =
          some (.dat (.inr (ν KSym.key2 ())))) := by
  induction hR with
  | nil => simp
  | @step h e hR ih =>
    intro hx
    by_cases hE : (ikOdh2 gpow dh kdf aenc adec ad1 ad2).Enabled h e.act e.ix
    · rw [SqProtoS.stepKS_hist _ _ _ _ hE] at hx ⊢
      obtain ⟨a, ⟨⟩, inp⟩ := e
      have hx' : histExec h = true := by
        simp only [histExec_cons, SqProtoS.stepEntry, Bool.and_eq_true] at hx
        exact hx.1
      have hx1 : (SqProtoS.stepEntry _ ν (h, _) ⟨a, (), inp⟩).exec = true := hx
      obtain ⟨ih1, ih2⟩ := ih hx'
      simp only [SqProtoS.storeOf, hx1, ite_true, List.map_cons, List.mem_cons]
      have hkey : ∀ b : KAct, ((⟨b, ()⟩ : (a : kActs.Act) × kActs.Ix a) =
          (SqProtoS.stepEntry (ikOdh2 gpow dh kdf aenc adec ad1 ad2) ν
            (h, (ikOdh2 gpow dh kdf aenc adec ad1 ad2).storeOf ν h) ⟨a, (), inp⟩).key) ↔ b = a :=
        fun b => by simp [SqProtoS.stepEntry, Entry.key]
      refine ⟨fun hk => ?_, fun hk => ?_⟩
      · simp only [SqProtoS.updStore, SqProtoS.stepEntry, ikOdh2_upd1]
        by_cases ha : a = KAct.ka1
        · subst ha
          rfl
        · simp only [ha, ite_false]
          exact ih1 (hk.resolve_left fun h' => ha ((hkey _).1 h').symm)
      · simp only [SqProtoS.updStore, SqProtoS.stepEntry, ikOdh2_upd2]
        by_cases ha : a = KAct.ka2
        · subst ha
          rfl
        · simp only [ha, ite_false]
          exact ih2 (hk.resolve_left fun h' => ha ((hkey _).1 h').symm)
    · have hs : ((ikOdh2 gpow dh kdf aenc adec ad1 ad2).stepKS ν
          (h, (ikOdh2 gpow dh kdf aenc adec ad1 ad2).storeOf ν h) e).1.1 = h := by
        simp [SqProtoS.stepKS, hE]
      rw [hs] at hx ⊢
      exact ih hx

/-- **The fresh keys in the cells are the fresh keys by name.** The flow with the fresh keys in
the cells is equivalent to the flow `ikFresh` with the encryptions under the names `key1[()]` and
`key2[()]`, with bound `0`. -/
theorem ikOdh2_fresh (ad1 ad2 : G ⊕ K) :
    Indist (ikOdh2 gpow dh kdf aenc adec ad1 ad2).sysS
      (ikFresh gpow dh kdf aenc adec ad1 ad2).sysS fun _ _ => 0 := by
  refine SqProtoS.indist_of_agree_reach rfl fun ν h e hR hE hx => ?_
  obtain ⟨hs1, hs2⟩ := ikOdh2_store gpow dh kdf aenc adec ad1 ad2 ν hR hx
  obtain ⟨a, i, inp⟩ := e
  cases a
  · simp [SqProtoS.condVal, SqProtoS.outVal, ikProto, ikFresh, SqProtoS.odhAt, STm.eval]
  · have hv : (ikOdh2 gpow dh kdf aenc adec ad1 ad2).cellVal ν
        ((ikOdh2 gpow dh kdf aenc adec ad1 ad2).storeOf ν h) kc1 =
          .dat (.inr (ν KSym.key1 ())) := by
      simp only [SqProtoS.cellVal, hs1 (hE.2 KAct.ka1 () rfl), Option.getD_some]
    simp only [SqProtoS.condVal, SqProtoS.outVal]
    generalize (ikOdh2 gpow dh kdf aenc adec ad1 ad2).cellVal ν
      ((ikOdh2 gpow dh kdf aenc adec ad1 ad2).storeOf ν h) = ρ at hv ⊢
    have hk : keyOf (G := G) (X := X) (M := M) (ρ kc1) = ν KSym.key1 () := by
      rw [hv]; rfl
    simp [ikProto, ikFresh, SqProtoS.odhAt, STm.eval, Msg.isTrue]
    have e : keyOf (G := G) (X := X) (M := M) (ρ kc1) =
        keyOf (G := G) (Msg.name KSym.key1 (ν KSym.key1 ())) := hk
    rw [e]
  · have hv : (ikOdh2 gpow dh kdf aenc adec ad1 ad2).cellVal ν
        ((ikOdh2 gpow dh kdf aenc adec ad1 ad2).storeOf ν h) kc1 =
          .dat (.inr (ν KSym.key1 ())) := by
      simp only [SqProtoS.cellVal, hs1 (hE.2 KAct.ka1 () rfl), Option.getD_some]
    simp only [SqProtoS.condVal, SqProtoS.outVal]
    generalize (ikOdh2 gpow dh kdf aenc adec ad1 ad2).cellVal ν
      ((ikOdh2 gpow dh kdf aenc adec ad1 ad2).storeOf ν h) = ρ at hv ⊢
    have hk : keyOf (G := G) (X := X) (M := M) (ρ kc1) = ν KSym.key1 () := by
      rw [hv]; rfl
    simp [ikProto, ikFresh, SqProtoS.odhAt, STm.eval, Msg.isTrue]
    have e : keyOf (G := G) (X := X) (M := M) (ρ kc1) =
        keyOf (G := G) (Msg.name KSym.key1 (ν KSym.key1 ())) := hk
    exact ⟨decide_eq_decide.mpr (by rw [e]), fun _ => by rw [e]⟩
  · simp [SqProtoS.condVal, SqProtoS.outVal, ikProto, ikFresh, SqProtoS.odhAt, STm.eval]
  · have hv : (ikOdh2 gpow dh kdf aenc adec ad1 ad2).cellVal ν
        ((ikOdh2 gpow dh kdf aenc adec ad1 ad2).storeOf ν h) kc2 =
          .dat (.inr (ν KSym.key2 ())) := by
      simp only [SqProtoS.cellVal, hs2 (hE.2 KAct.ka2 () rfl), Option.getD_some]
    simp only [SqProtoS.condVal, SqProtoS.outVal]
    generalize (ikOdh2 gpow dh kdf aenc adec ad1 ad2).cellVal ν
      ((ikOdh2 gpow dh kdf aenc adec ad1 ad2).storeOf ν h) = ρ at hv ⊢
    have hk : keyOf (G := G) (X := X) (M := M) (ρ kc2) = ν KSym.key2 () := by
      rw [hv]; rfl
    simp [ikProto, ikFresh, SqProtoS.odhAt, STm.eval, Msg.isTrue]
    have e : keyOf (G := G) (X := X) (M := M) (ρ kc2) =
        keyOf (G := G) (Msg.name KSym.key2 (ν KSym.key2 ())) := hk
    rw [e]
  · have hv : (ikOdh2 gpow dh kdf aenc adec ad1 ad2).cellVal ν
        ((ikOdh2 gpow dh kdf aenc adec ad1 ad2).storeOf ν h) kc2 =
          .dat (.inr (ν KSym.key2 ())) := by
      simp only [SqProtoS.cellVal, hs2 (hE.2 KAct.ka2 () rfl), Option.getD_some]
    simp only [SqProtoS.condVal, SqProtoS.outVal]
    generalize (ikOdh2 gpow dh kdf aenc adec ad1 ad2).cellVal ν
      ((ikOdh2 gpow dh kdf aenc adec ad1 ad2).storeOf ν h) = ρ at hv ⊢
    have hk : keyOf (G := G) (X := X) (M := M) (ρ kc2) = ν KSym.key2 () := by
      rw [hv]; rfl
    simp [ikProto, ikFresh, SqProtoS.odhAt, STm.eval, Msg.isTrue]
    have e : keyOf (G := G) (X := X) (M := M) (ρ kc2) =
        keyOf (G := G) (Msg.name KSym.key2 (ν KSym.key2 ())) := hk
    exact ⟨decide_eq_decide.mpr (by rw [e]), fun _ => by rw [e]⟩

/-! ## The correspondences under the fresh keys -/

open Classical in
/-- **The correspondence of the responder.** At an executed reception of message 1 at input `c`,
some earlier executed payload of message 1 output `c`. The formula reads the history only. -/
noncomputable def ikCorr1 {N : NameSig} {F : FunSig N} (pre : SqHist F kActs)
    (x : Entry kActs (SqMsg F)) : Bool :=
  decide (x.act = KAct.recv1 → x.exec = true →
    ∃ y ∈ pre, y.act = KAct.send1 ∧ y.exec = true ∧ y.out = x.inp)

open Classical in
/-- **The correspondence of the initiator.** At an executed reception of message 2 at input `c`,
some earlier executed payload of message 2 output `c`. The formula reads the history only. -/
noncomputable def ikCorr2 {N : NameSig} {F : FunSig N} (pre : SqHist F kActs)
    (x : Entry kActs (SqMsg F)) : Bool :=
  decide (x.act = KAct.recv2 → x.exec = true →
    ∃ y ∈ pre, y.act = KAct.send2 ∧ y.exec = true ∧ y.out = x.inp)

/-- **The two correspondences of IK**, the responder's and the initiator's. -/
noncomputable def ikCorr {N : NameSig} {F : FunSig N} (pre : SqHist F kActs)
    (x : Entry kActs (SqMsg F)) : Bool :=
  ikCorr1 pre x && ikCorr2 pre x

/-- The flow under the fresh keys updates no cell over an INT-CTXT oracle. -/
theorem ikFresh_updAL (ad1 ad2 : G ⊕ K) (d : AdSpot (kNames X K M) (kFun gpow dh kdf aenc adec))
    (ν : NameVal (kNames X K M)) (w : SqStore (kFun gpow dh kdf aenc adec) kCells) (a : KAct)
    (i : kActs.Ix a) (inp : SqMsg (kFun gpow dh kdf aenc adec)) :
    ∀ L, (ikFresh gpow dh kdf aenc adec ad1 ad2).updAL d ν w a i inp L = .ret w := by
  intro L
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [SqProtoS.updAL, ih]
    rfl

/-- In a reachable history of the flow under the fresh keys, every ciphertext that the INT-CTXT
oracle of `key1[()]` records is the output of an executed payload of message 1. -/
theorem ikFresh_rec1 (ad1 ad2 : G ⊕ K) (fail : SqMsg (kFun gpow dh kdf aenc adec))
    (ν : NameVal (kNames X K M)) {h : SqHist (kFun gpow dh kdf aenc adec) kActs}
    (hR : (ikFresh gpow dh kdf aenc adec ad1 ad2).Reach ν h) :
    ∀ c, ((), c) ∈ ((ikFresh gpow dh kdf aenc adec ad1 ad2).recAd
      (ikAd1 gpow dh kdf aenc adec fail) ν h).1 →
      ∃ y ∈ h, y.act = KAct.send1 ∧ y.exec = true ∧ y.out = c := by
  induction hR with
  | nil => simp [SqProtoS.recAd]
  | @step h e hR ih =>
    by_cases hE : (ikFresh gpow dh kdf aenc adec ad1 ad2).Enabled h e.act e.ix
    · rw [SqProtoS.stepKS_hist _ _ _ _ hE]
      obtain ⟨a, i, inp⟩ := e
      simp only [SqProtoS.recAd, SqProtoS.stepEntry, SqProtoS.stepAd, hE, ite_true,
        ikFresh_updAL]
      cases a
      · simp only [ikFresh, STm.evalAd, Bool.and_eq_true, OracleAdv.bind_ret,
          List.mem_cons, exists_eq_or_imp, reduceCtorEq, false_and, false_or]
        split <;> simpa [runDet, ikFresh] using ih
      · simp only [ikFresh, STm.evalAd, STm.keyIdx, Bool.and_eq_true, OracleAdv.bind_ret,
          List.mem_cons, exists_eq_or_imp, true_and]
        split
        · simp only [↓reduceDIte, ↓reduceIte, runDet_bind, runDet, icStep, Sum.elim_inl, id_eq,
            Option.bind_some, Option.map_some, Option.getD_some, List.mem_cons, Prod.mk.injEq,
            true_and, forall_eq_or_imp]
          refine ⟨Or.inl ?_, fun c hc => Or.inr (ih c hc)⟩
          simp_all [SqProtoS.condVal, SqProtoS.outVal, STm.eval, AdSpot.sch, AdSpot.hide]
        · simp only [runDet, Option.map_some, Option.getD_some]
          exact fun c hc => Or.inr (ih c hc)
      · simp only [ikFresh, STm.evalAd, STm.keyIdx, runDet_bind, runDet, Bool.and_eq_true,
          OracleAdv.bind_ret, List.mem_cons, exists_eq_or_imp, reduceCtorEq, false_and, false_or,
          ↓reduceDIte, ↓reduceIte, Option.bind_some]
        split
        · simp only [icStep, Classical.decide_not]
          exact ih
        · simp only [runDet, icStep, Classical.decide_not, Option.map_some, Option.getD_some]
          exact ih
      · simp only [ikFresh, STm.evalAd, Bool.and_eq_true, OracleAdv.bind_ret,
          List.mem_cons, exists_eq_or_imp, reduceCtorEq, false_and, false_or]
        split <;> simpa [runDet, ikFresh] using ih
      · simp only [ikFresh, STm.evalAd, STm.keyIdx, Bool.and_eq_true, OracleAdv.bind_ret,
          List.mem_cons, exists_eq_or_imp, reduceCtorEq, false_and, false_or]
        split <;> simpa [runDet, ikFresh] using ih
      · simp only [ikFresh, STm.evalAd, STm.keyIdx, Bool.and_eq_true,
          OracleAdv.bind_ret, List.mem_cons, exists_eq_or_imp, reduceCtorEq, false_and, false_or,
          ↓reduceDIte]
        split
        all_goals simpa [runDet, ikFresh] using ih
    · have hs : ((ikFresh gpow dh kdf aenc adec ad1 ad2).stepKS ν
          (h, (ikFresh gpow dh kdf aenc adec ad1 ad2).storeOf ν h) e).1.1 = h := by
        simp [SqProtoS.stepKS, hE]
      rw [hs]
      exact ih

/-- In a reachable history of the flow under the fresh keys, every ciphertext that the INT-CTXT
oracle of `key2[()]` records is the output of an executed payload of message 2. -/
theorem ikFresh_rec2 (ad1 ad2 : G ⊕ K) (fail : SqMsg (kFun gpow dh kdf aenc adec))
    (ν : NameVal (kNames X K M)) {h : SqHist (kFun gpow dh kdf aenc adec) kActs}
    (hR : (ikFresh gpow dh kdf aenc adec ad1 ad2).Reach ν h) :
    ∀ c, ((), c) ∈ ((ikFresh gpow dh kdf aenc adec ad1 ad2).recAd
      (ikAd2 gpow dh kdf aenc adec fail) ν h).1 →
      ∃ y ∈ h, y.act = KAct.send2 ∧ y.exec = true ∧ y.out = c := by
  induction hR with
  | nil => simp [SqProtoS.recAd]
  | @step h e hR ih =>
    by_cases hE : (ikFresh gpow dh kdf aenc adec ad1 ad2).Enabled h e.act e.ix
    · rw [SqProtoS.stepKS_hist _ _ _ _ hE]
      obtain ⟨a, i, inp⟩ := e
      simp only [SqProtoS.recAd, SqProtoS.stepEntry, SqProtoS.stepAd, hE, ite_true,
        ikFresh_updAL]
      cases a
      · simp only [ikFresh, STm.evalAd, Bool.and_eq_true, OracleAdv.bind_ret,
          List.mem_cons, exists_eq_or_imp, reduceCtorEq, false_and, false_or]
        split <;> simpa [runDet, ikFresh] using ih
      · simp only [ikFresh, STm.evalAd, STm.keyIdx, Bool.and_eq_true, OracleAdv.bind_ret,
          List.mem_cons, exists_eq_or_imp, reduceCtorEq, false_and, false_or]
        split <;> simpa [runDet, ikFresh] using ih
      · simp only [ikFresh, STm.evalAd, STm.keyIdx, Bool.and_eq_true,
          OracleAdv.bind_ret, List.mem_cons, exists_eq_or_imp, reduceCtorEq, false_and, false_or,
          ↓reduceDIte]
        split
        all_goals simpa [runDet, ikFresh] using ih
      · simp only [ikFresh, STm.evalAd, Bool.and_eq_true, OracleAdv.bind_ret,
          List.mem_cons, exists_eq_or_imp, reduceCtorEq, false_and, false_or]
        split <;> simpa [runDet, ikFresh] using ih
      · simp only [ikFresh, STm.evalAd, STm.keyIdx, Bool.and_eq_true, OracleAdv.bind_ret,
          List.mem_cons, exists_eq_or_imp, true_and]
        split
        · simp only [↓reduceDIte, ↓reduceIte, runDet_bind, runDet, icStep, Sum.elim_inl, id_eq,
            Option.bind_some, Option.map_some, Option.getD_some, List.mem_cons, Prod.mk.injEq,
            true_and, forall_eq_or_imp]
          refine ⟨Or.inl ?_, fun c hc => Or.inr (ih c hc)⟩
          simp_all [SqProtoS.condVal, SqProtoS.outVal, STm.eval, AdSpot.sch, AdSpot.hide]
        · simp only [runDet, Option.map_some, Option.getD_some]
          exact fun c hc => Or.inr (ih c hc)
      · simp only [ikFresh, STm.evalAd, STm.keyIdx, runDet_bind, runDet, Bool.and_eq_true,
          OracleAdv.bind_ret, List.mem_cons, exists_eq_or_imp, reduceCtorEq, false_and, false_or,
          ↓reduceDIte, ↓reduceIte, Option.bind_some]
        split
        · simp only [icStep, Classical.decide_not]
          exact ih
        · simp only [runDet, icStep, Classical.decide_not, Option.map_some, Option.getD_some]
          exact ih
    · have hs : ((ikFresh gpow dh kdf aenc adec ad1 ad2).stepKS ν
          (h, (ikFresh gpow dh kdf aenc adec ad1 ad2).storeOf ν h) e).1.1 = h := by
        simp [SqProtoS.stepKS, hE]
      rw [hs]
      exact ih

/-- **The correspondence of the responder under the fresh key.** If the failure message of the
decryption does not carry the associated data `ad1`, the correspondence `ikCorr1` holds in the
flow under the fresh keys with the INT-CTXT advantage of `intCtxtAdRed` at `key1[()]`. -/
theorem ikFresh_corr1 (ad1 ad2 : G ⊕ K) (fail : SqMsg (kFun gpow dh kdf aenc adec))
    (hfail : fail.snd ≠ .dat ad1) :
    SqHoldsHS (ikFresh gpow dh kdf aenc adec ad1 ad2) (fun _ => ikCorr1) fun _ Z =>
      IntCtxt_Advantage (ikAd1 gpow dh kdf aenc adec fail).sch
        ((ikFresh gpow dh kdf aenc adec ad1 ad2).intCtxtAdRed (ikAd1 gpow dh kdf aenc adec fail)
          Z) := by
  refine (ikFresh_ctxt1 gpow dh kdf aenc adec ad1 ad2 fail).weaken_reach fun ν pre x hR hφ => ?_
  obtain ⟨hpre, hE, hx⟩ := hR.cons_inv x pre rfl
  obtain ⟨a, i, inp, ex, out⟩ := x
  simp only [ikCorr1, decide_eq_true_eq]
  rintro (rfl : a = KAct.recv1) (rfl : ex = true)
  simp only [SqProtoS.stepEntry, SqProtoS.condVal, ikFresh, STm.eval, keyOf, Bool.and_eq_true,
    Entry.mk.injEq, heq_eq_eq, Bool.true_eq, true_and] at hx
  have hex : histExec pre = true := hx.1.1
  have hc : (adec (ν KSym.key1 ()) inp).snd = .dat ad1 := by grind [Msg.isTrue]
  refine ikFresh_rec1 gpow dh kdf aenc adec ad1 ad2 fail ν hpre inp ?_
  by_contra hn
  by_cases hf : adec (ν KSym.key1 ()) inp = fail
  · exact hfail (hf ▸ hc)
  simp only [SqProtoS.adFml, SqProtoS.stepAd, hE, ite_true, ikFresh_updAL] at hφ
  simp [ikFresh, STm.evalAd, STm.keyIdx, runDet_bind, runDet, icStep, AdSpot.sch,
    keyOf, hf, hc, hex, Msg.isTrue] at hφ
  simp only [ikFresh] at hn
  simp [hn] at hφ

/-- **The correspondence of the initiator under the fresh key.** If the failure message of the
decryption does not carry the associated data `ad2`, the correspondence `ikCorr2` holds in the
flow under the fresh keys with the INT-CTXT advantage of `intCtxtAdRed` at `key2[()]`. -/
theorem ikFresh_corr2 (ad1 ad2 : G ⊕ K) (fail : SqMsg (kFun gpow dh kdf aenc adec))
    (hfail : fail.snd ≠ .dat ad2) :
    SqHoldsHS (ikFresh gpow dh kdf aenc adec ad1 ad2) (fun _ => ikCorr2) fun _ Z =>
      IntCtxt_Advantage (ikAd2 gpow dh kdf aenc adec fail).sch
        ((ikFresh gpow dh kdf aenc adec ad1 ad2).intCtxtAdRed (ikAd2 gpow dh kdf aenc adec fail)
          Z) := by
  refine (ikFresh_ctxt2 gpow dh kdf aenc adec ad1 ad2 fail).weaken_reach fun ν pre x hR hφ => ?_
  obtain ⟨hpre, hE, hx⟩ := hR.cons_inv x pre rfl
  obtain ⟨a, i, inp, ex, out⟩ := x
  simp only [ikCorr2, decide_eq_true_eq]
  rintro (rfl : a = KAct.recv2) (rfl : ex = true)
  simp only [SqProtoS.stepEntry, SqProtoS.condVal, ikFresh, STm.eval, keyOf, Bool.and_eq_true,
    Entry.mk.injEq, heq_eq_eq, Bool.true_eq, true_and] at hx
  have hex : histExec pre = true := hx.1.1
  have hc : (adec (ν KSym.key2 ()) inp).snd = .dat ad2 := by grind [Msg.isTrue]
  refine ikFresh_rec2 gpow dh kdf aenc adec ad1 ad2 fail ν hpre inp ?_
  by_contra hn
  by_cases hf : adec (ν KSym.key2 ()) inp = fail
  · exact hfail (hf ▸ hc)
  simp only [SqProtoS.adFml, SqProtoS.stepAd, hE, ite_true, ikFresh_updAL] at hφ
  simp [ikFresh, STm.evalAd, STm.keyIdx, runDet_bind, runDet, icStep, AdSpot.sch,
    keyOf, hf, hc, hex, Msg.isTrue] at hφ
  simp only [ikFresh] at hn
  simp [hn] at hφ

/-! ## Authentication -/

open Classical in
/-- **Mutual authentication of the Noise IK flow.** If the failure message of the decryption
carries neither associated data, then in the flow `ikProto` with the IK key schedule every
executed reception of message 1 at input `c` follows an executed payload of message 1 with
output `c`, and every executed reception of message 2 at input `c` follows an executed payload of
message 2 with output `c`, except with the INT-CTXT advantages of `intCtxtAdRed` at the two fresh
keys at the environment `Z`, plus the snPRF-ODH advantages of `snPrfOdhRed` of the reductions
against `odhSimS` of the two key replacements at the environment `histEnv` that rebuilds the
history of `Z`. -/
theorem ikProto_auth (ad1 ad2 : G ⊕ K) (fail : SqMsg (kFun gpow dh kdf aenc adec))
    (hfail1 : fail.snd ≠ .dat ad1) (hfail2 : fail.snd ≠ .dat ad2) :
    SqHoldsHS (ikProto gpow dh kdf aenc adec ad1 ad2) (fun _ => ikCorr) fun _ Z =>
      IntCtxt_Advantage (ikAd1 gpow dh kdf aenc adec fail).sch
          ((ikFresh gpow dh kdf aenc adec ad1 ad2).intCtxtAdRed
            (ikAd1 gpow dh kdf aenc adec fail) Z) +
        IntCtxt_Advantage (ikAd2 gpow dh kdf aenc adec fail).sch
          ((ikFresh gpow dh kdf aenc adec ad1 ad2).intCtxtAdRed
            (ikAd2 gpow dh kdf aenc adec fail) Z) +
        (snPrfOdhAdvantage
          (fun x => (.dat (.inl (gpow x)) : SqMsg (kFun gpow dh kdf aenc adec)))
          (fun u S m => kdf (dh (grp S) u) m)
          (fun pu pv => snPrfOdhRed pu pv
            ((odhSimS (ikSpot1 gpow dh kdf aenc adec) (fun r : K => .dat (Sum.inr r))
              (ikProto gpow dh kdf aenc adec ad1 ad2) KAct.ka1 () kc1
              (ikLabel1 gpow dh kdf aenc adec)).oprot.reduction
                (histEnv (ikProto gpow dh kdf aenc adec ad1 ad2).dep ikCorr Z))) +
        snPrfOdhAdvantage
          (fun x => (.dat (.inl (gpow x)) : SqMsg (kFun gpow dh kdf aenc adec)))
          (fun u S m => kdf (dh (grp S) u) m)
          (fun pu pv => snPrfOdhRed pu pv
            ((odhSimS (ikSpot2 gpow dh kdf aenc adec) (fun r : K => .dat (Sum.inr r))
              (ikOdh1 gpow dh kdf aenc adec ad1 ad2) KAct.ka2 () kc2
              (ikLabel2 gpow dh kdf aenc adec)).oprot.reduction
                (histEnv (ikProto gpow dh kdf aenc adec ad1 ad2).dep ikCorr Z)))) := by
  have hF := SqHoldsHS.and (ikFresh_corr1 gpow dh kdf aenc adec ad1 ad2 fail hfail1)
    (ikFresh_corr2 gpow dh kdf aenc adec ad1 ad2 fail hfail2)
  have h := SqHoldsHS.of_equiv (P := ikProto gpow dh kdf aenc adec ad1 ad2)
    (Q := ikFresh gpow dh kdf aenc adec ad1 ad2) rfl ikCorr hF
    (((ikProto_odh1 gpow dh kdf aenc adec ad1 ad2).trans
      (ikOdh1_odh2 gpow dh kdf aenc adec ad1 ad2)).trans
      (ikOdh2_fresh gpow dh kdf aenc adec ad1 ad2))
  intro ζ Z
  simpa using h ζ Z

end CatCrypt.Crypto.SquirrelLogic.Examples.IKAuth

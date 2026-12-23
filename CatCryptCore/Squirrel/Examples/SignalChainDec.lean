/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.SignalChain
public import CatCryptCore.Squirrel.Examples.SignalIntCtxt
public import CatCryptCore.Squirrel.State.IntCtxtTrace

/-!
# INT-CTXT at Signal's receipts

At an executed receipt of Signal's rewritten cut at the oracle whose message key is a name of the
key symbol of a message-key site, the formula `roFml` of that site gives that the ciphertext is
in the record of the INT-CTXT oracle under the index of the key (`sig_recv_ic`).

Every receiving block decrypts under a key derivation without encryption and decryption
(`sigRecvKeyOK_cond`, by kernel reduction per block), so that its condition at the oracle has the
shape that `SqProtoS.mem_recRo_of_roFml` reads (`sig_recv_cond_ro`). The message key at the
oracle is a lookup in the symbolic table, whose values are clean or symbolic names of the key
symbol and never clean names of it; a lookup that reads the name `k[w]` is therefore the
symbolic name `k[y]` with the value `w` (`sig_tblVal_keyName`).

## Main results

* `SignalAuth.sigIsKdf`, `SignalAuth.sigRecvKeyOK`, `SignalAuth.sigRecvKeyOK_cond` — the message
  key of every receiving condition is a key derivation without encryption and decryption.
* `SignalAuth.sig_recv_cond_ro` — the condition of a receipt at the oracle.
* `SignalAuth.sig_tblVal_keyName` — a table lookup that reads a key name is a symbolic key name.
* `SignalAuth.sig_recv_ic` — a checked decryption under a message key is at a ciphertext of the
  record.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open SignalFlow SignalRO

variable {n m : ℕ} {V : Type} [Fintype V] [Nonempty V] {K q : ℕ} {D : Type}
  {I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D}
  {H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D}
  {pm : SPay n D}

/-- Whether a term of Signal is a key derivation, a site of the oracle. -/
def sigIsKdf : SigTm n m V K q D I H pm → Bool
  | .hash (.kdf _) _ _ => true
  | _ => false

/-- Whether a condition of the shape of `sigRecv` decrypts under a key derivation without
encryption and decryption of the spot `ad`; `true` at a condition of another shape. -/
def sigRecvKeyOK (ad : AdSpot (roNames n m V K q) (roFun n m V K q D I H)) :
    SigTm n m V K q D I H pm → Bool :=
  match pm with
  | .fresh => fun
    | .ite _ (.ite (.eq (.snd (.hash _ _ mk)) _) _ _) _ =>
      (SqProtoS.liftC mk).adFree ad && sigIsKdf mk
    | _ => true
  | .env _ => fun
    | .ite _ (.ite (.eq (.fst (.snd (.hash _ _ mk))) _) _ _) _ =>
      (SqProtoS.liftC mk).adFree ad && sigIsKdf mk
    | _ => true

/-- Every condition of the rewritten cut of Signal of the shape of `sigRecv` decrypts under a
key derivation without encryption and decryption of the spot of a site. -/
theorem sigRecvKeyOK_cond (cap : ℕ) (b : (sActs n m).Act) (j : Fin K) (a : (sActs n m).Act)
    (x : Fin n × Fin m) :
    sigRecvKeyOK (sigAd n m V K q D I H cap b j) ((signalRepl n m V K q D I H pm).cond a x) =
      true := by
  obtain ⟨r, bl⟩ := a
  cases pm <;> cases r with
  | alice o => cases o <;> fin_cases bl <;> rfl
  | bob o => cases o <;> fin_cases bl <;> rfl
  | leak => fin_cases bl <;> rfl

/-- The key check of a receipt condition: the message key of `sigRecv` has no encryption and
decryption of the spot and is a key derivation. -/
theorem sigRecvKeyOK_sigRecv (ad : AdSpot (roNames n m V K q) (roFun n m V K q D I H))
    (i : Fin n) (c mk : SigTm n m V K q D I H pm) :
    sigRecvKeyOK ad (sigRecv n m V K q D I H pm i c mk) =
      ((SqProtoS.liftC mk).adFree ad && sigIsKdf mk) := by
  cases pm <;> rfl

/-- **A checked decryption at the first component of the associated data is at a ciphertext of
the record.** The companion of `SqProtoS.mem_recRo_of_roFml` for the check
`fst (snd (dec(CT, MK))) = AD`. -/
theorem sig_mem_recRo_of_roFmlFst {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}
    {q₀ : ℕ} [DecidableEq F.Hs] (P : SqProtoS N F A C) (d : ROSpot N F A q₀) (a : AdSpot N F)
    (ν : NameVal N) (pre : SqHist F (A.withRO q₀))
    (x : Entry (A.withRO q₀) (SqMsg F)) (PH CT MK AD T₁ T₂ T₃ : STm N F (CRef C.withTbl))
    (y : N.Idx a.k) (hfml : P.roFml d a ν pre x = true)
    (hen : (P.withRO d).Enabled pre x.act x.ix) (hne : a.henc ≠ a.hdec)
    (hc : (P.withRO d).cond x.act x.ix =
      .ite PH (.ite (.eq (.fst (.snd (.hash a.hdec CT MK))) AD) T₁ T₂) T₃)
    (hPH : PH.adFree a = true) (hCT : CT.adFree a = true) (hMK : MK.adFree a = true)
    (hAD : AD.adFree a = true) (hT₁ : T₁.adFree a = true) (hT₂ : T₂.adFree a = true)
    (hph : (P.stepVal d a ν pre x PH).isTrue = true)
    (hk : SymMsg.keyIdx a.k (P.stepVal d a ν pre x MK) = some y)
    (hdec : (a.sch.dec (ν a.k y) (SymMsg.lower (P.stepVal d a ν pre x CT))).isSome = true) :
    (y, SymMsg.lower (P.stepVal d a ν pre x CT)) ∈ (P.recRo d a ν pre).1 := by
  by_contra hnot
  simp only [SqProtoS.stepVal] at hph hk hdec hnot
  have hcv : ∃ cv, runDet (icStep a.sch (ν a.k) fun _ => ())
      (((P.withRO d).cond x.act x.ix).evalO a (a.symVal (a.hide ν)) (SymMsg.lift x.inp)
        (P.symCell d (a.hide ν) (P.symStoreK d a ν pre))) ((P.recRo d a ν pre).1, false) =
        some (cv, ((P.recRo d a ν pre).1, true)) := by
    rw [hc]
    simp [STm.evalO, STm.evalO_of_adFree a (ν a.k) _ _ _ _ hPH,
      STm.evalO_of_adFree a (ν a.k) _ _ _ _ hCT, STm.evalO_of_adFree a (ν a.k) _ _ _ _ hMK,
      STm.evalO_of_adFree a (ν a.k) _ _ _ _ hAD, STm.evalO_of_adFree a (ν a.k) _ _ _ _ hT₁,
      STm.evalO_of_adFree a (ν a.k) _ _ _ _ hT₂, SqProtoS.symVal_hide, hph, hk, hne.symm,
      OracleAdv.bind, runDet, icStep, hnot, hdec]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨cv, hcv⟩ := hcv
  obtain ⟨z, hz, hz₂⟩ := SqProtoS.runDet_stepO_flag P d a (ν a.k) (a.hide ν)
    (pre, P.symStoreK d a ν pre) ⟨x.act, x.ix, x.inp⟩ hen _ _ cv hcv
  simp [SqProtoS.roFml, hz, hz₂] at hfml

/-- **A checked decryption is at a ciphertext of the record, at the payload mode.** At an enabled
instance whose condition is the test `PH` and then the check of `sigAdChk` of `dec(CT, MK)` against
`AD`, with pieces without encryption and decryption, if the formula holds at the instance, the test
holds and the decryption under the symbolic name `k[y]` succeeds, then the pair of `y` and the
ciphertext is in the record of the history before the instance. -/
theorem sig_mem_recRo_of_roFml {C : CellSig}
    (P : SqProtoS (roNames n m V K q) (roFun n m V K q D I H) (sActs n m) C)
    (d : ROSpot (roNames n m V K q) (roFun n m V K q D I H) (sActs n m) q)
    (a : AdSpot (roNames n m V K q) (roFun n m V K q D I H))
    (ν : NameVal (roNames n m V K q)) (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)))
    (PH CT MK AD T₁ T₂ T₃ : STm (roNames n m V K q) (roFun n m V K q D I H) (CRef C.withTbl))
    (y : (roNames n m V K q).Idx a.k) (hfml : P.roFml d a ν pre x = true)
    (hen : (P.withRO d).Enabled pre x.act x.ix) (hne : a.henc ≠ a.hdec)
    (hc : (P.withRO d).cond x.act x.ix =
      .ite PH (.ite (.eq (sigAdChk n m V K q D I H pm (.hash a.hdec CT MK)) AD) T₁ T₂) T₃)
    (hPH : PH.adFree a = true) (hCT : CT.adFree a = true) (hMK : MK.adFree a = true)
    (hAD : AD.adFree a = true) (hT₁ : T₁.adFree a = true) (hT₂ : T₂.adFree a = true)
    (hph : (P.stepVal d a ν pre x PH).isTrue = true)
    (hk : SymMsg.keyIdx a.k (P.stepVal d a ν pre x MK) = some y)
    (hdec : (a.sch.dec (ν a.k y) (SymMsg.lower (P.stepVal d a ν pre x CT))).isSome = true) :
    (y, SymMsg.lower (P.stepVal d a ν pre x CT)) ∈ (P.recRo d a ν pre).1 := by
  cases pm
  · exact SqProtoS.mem_recRo_of_roFml P d a ν pre x PH CT MK AD T₁ T₂ T₃ y hfml hen hne hc hPH hCT
      hMK hAD hT₁ hT₂ hph hk hdec
  · exact sig_mem_recRo_of_roFmlFst P d a ν pre x PH CT MK AD T₁ T₂ T₃ y hfml hen hne hc hPH hCT
      hMK hAD hT₁ hT₂ hph hk hdec

/-- **The condition of a receipt at the oracle.** The condition `sigRecv i c mk` with the
ciphertext `c` read from the input has, in the rewritten cut at the oracle, the message key `mk`
threaded through the table from the first site and every other piece unchanged. -/
theorem sig_recv_cond_ro (cap : ℕ) (ar : (sActs n m).Act) (i : Fin n × Fin m)
    (c mk : SigTm n m V K q D I H pm)
    (hcond : (signalRepl n m V K q D I H pm).cond ar i = sigRecv n m V K q D I H pm i.1 c mk)
    (hc : c = .input ∨ c = .snd .input) :
    ((signalRepl n m V K q D I H pm).withRO (sigRO n m V K q D I H cap)).cond (.inl ar) i =
      .ite (SqProtoS.liftC (sigPhTest n m V K q D I H pm))
        (.ite (.eq (sigAdChk n m V K q D I H pm (.hash SHs.dec (SqProtoS.liftC c)
            ((SqProtoS.liftC mk).roize (sigRO n m V K q D I H cap)
              ((sigRO n m V K q D I H cap).siteAns (.inl ⟨ar, i⟩))
              (0, .var (CellSig.roTbl _))).1))
          (SqProtoS.liftC (sigAdC n m V K q D I H pm i.1))) (.bool true) (.bool false))
        (.bool false) := by
  change ((SqProtoS.liftC ((signalRepl n m V K q D I H pm).cond ar i)).roize
    (sigRO n m V K q D I H cap) ((sigRO n m V K q D I H cap).siteAns (.inl ⟨ar, i⟩))
    (0, .var (CellSig.roTbl _))).1 = _
  rw [hcond]
  cases pm <;> rcases hc with rfl | rfl <;> rfl

/-- **A table lookup that reads a key name is a symbolic key name.** A lookup in a simulated
table term whose reading is a name `k[w]` of the key symbol of the spot is a symbolic name
`k[y]` with `ν k y = w`: the values of the table are clean or symbolic names of the key symbol,
and none is a clean name of it. -/
theorem sig_tblVal_keyName {W : Type}
    (d : ROSpot (roNames n m V K q) (roFun n m V K q D I H) (sActs n m) q)
    (a : AdSpot (roNames n m V K q) (roFun n m V K q D I H)) (mkS : (sActs n m).Act → ℕ → Bool)
    (labs : SHs → List LabShape) (ν : NameVal (roNames n m V K q))
    (inp : SqMsg (roFun n m V K q D I H)) (ρ : W → SymMsg (roNames n m V K q) D) (k : ℕ)
    (T Kt : STm (roNames n m V K q) (roFun n m V K q D I H) W)
    (hT : SqProtoS.TblSim d a mkS labs ν inp ρ T) (w : (roNames n m V K q).Val a.k)
    (hw : SymMsg.real ν (STm.evalSym a ν inp ρ (STm.tblVal k T Kt)) = .name a.k w) :
    ∃ y, STm.evalSym a ν inp ρ (STm.tblVal k T Kt) = .name a.k (.inr y) ∧ ν a.k y = w := by
  obtain ⟨⟨l, hl, hinv⟩, -⟩ := hT
  have key : ∀ o : Option (SymMsg (roNames n m V K q) D × SymMsg (roNames n m V K q) D),
      (∀ e, o = some e → e ∈ l) →
      SymMsg.real ν ((o.map Prod.snd).getD (.bool false)) = .name a.k w →
      ∃ y, (o.map Prod.snd).getD (.bool false) = .name a.k (.inr y) ∧ ν a.k y = w := by
    rintro (_ | e) ho hr
    · simp [SymMsg.real] at hr
    · obtain ⟨-, hcl, hnin, -⟩ := hinv e (ho e rfl)
      change SymMsg.real ν e.2 = _ at hr
      change ∃ y, e.2 = _ ∧ _
      rcases hcl with hcl | ⟨⟨y, hy⟩, -⟩
      · refine absurd ?_ (hnin w)
        rw [← SymMsg.lift_lower_of_clean hcl, ← SymMsg.real_of_clean ν hcl, hr]
        rfl
      · refine ⟨y, hy, ?_⟩
        rw [hy] at hr
        simpa [SymMsg.real] using hr
  rw [SqProtoS.evalSym_tblVal a ν inp ρ k T Kt l hl] at hw ⊢
  exact key _ (fun e hf => List.mem_of_mem_take (List.mem_of_find?_eq_some hf)) hw

/-- **A checked decryption is at a ciphertext of the record.** At an executed receipt `x` of the
rewritten cut at the oracle whose condition is `sigRecv i c mk`, if the message key read by the
sites of `mk` is the name `k[y]` of the key symbol `k` of the message-key site `(b', j')` and the
formula `roFml` of that site holds at `x`, then the ciphertext is in the record of the
INT-CTXT oracle under `y`. -/
theorem sig_recv_ic (cap : ℕ) (b' : (sActs n m).Act) (j' : Fin K) (hmk : sigMk n m b' j' = true)
    (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)) (ar : (sActs n m).Act)
    (i : Fin n × Fin m) (inp out : SqMsg (roFun n m V K q D I H))
    (c mk : SigTm n m V K q D I H pm)
    (hcond : (signalRepl n m V K q D I H pm).cond ar i = sigRecv n m V K q D I H pm i.1 c mk)
    (hc : c = .input ∨ c = .snd .input)
    (hR : (signalReplRO n m V K q D I H pm cap).Reach ν (⟨.inl ar, i, inp, true, out⟩ :: pre))
    (hfml : (signalRepl n m V K q D I H pm).roFml (sigRO n m V K q D I H cap)
      (sigAd n m V K q D I H cap b' j') ν pre ⟨.inl ar, i, inp, true, out⟩ = true)
    (w : V) (hw : (sigRV n m V K q D I H pm cap ν pre ar i inp mk).1 =
      .name ((sigRO n m V K q D I H cap).ans (.inl b') j') w) :
    ∃ y, ν ((sigRO n m V K q D I H cap).ans (.inl b') j') y = w ∧
      (y, (SqProtoS.liftC c).eval ν inp (sigCV n m V K q D I H pm cap ν pre)) ∈
        ((signalRepl n m V K q D I H pm).recRo (sigRO n m V K q D I H cap)
          (sigAd n m V K q D I H cap b' j') ν pre).1 := by
  have hP := signalRepl_mkTyped n m V K q D I H pm cap b' j'
  have htag := sigRO_tagConst n m V K q D I H cap
  have hks : SqProtoS.KSites (sigRO n m V K q D I H cap) (sigAd n m V K q D I H cap b' j')
      (sigMk n m) := SqProtoS.kSites_of_ans _ _ _ b' j' rfl hmk
  -- the ciphertext
  have hcsf : c.siteFree (sigRO n m V K q D I H cap) = true := by
    rcases hc with rfl | rfl <;> rfl
  have hCT : (SqProtoS.liftC c).adFree (sigAd n m V K q D I H cap b' j') = true := by
    rcases hc with rfl | rfl <;> rfl
  have hcmk : c.mkTy (sigRO n m V K q D I H cap) (sigAd n m V K q D I H cap b' j') (sigMk n m)
      sigMkLabs ar 0 = some (false, 0) := by
    rcases hc with rfl | rfl <;> rfl
  -- the message key: typed, without key names, a key derivation without encryption
  obtain ⟨⟨τ, nk⟩, hmkty⟩ : ∃ r, mk.mkTy (sigRO n m V K q D I H cap)
      (sigAd n m V K q D I H cap b' j') (sigMk n m) sigMkLabs ar 0 = some r := by
    have hty := hP.typed ar i
    unfold SqProtoS.instMkTy at hty
    rw [show _ = sigRecv n m V K q D I H pm i.1 c mk from hcond] at hty
    cases h : mk.mkTy (sigRO n m V K q D I H cap) (sigAd n m V K q D I H cap b' j') (sigMk n m)
      sigMkLabs ar 0 with
    | none => cases pm <;> simp [sigRecv, sigAdChk, sigPhTest, sigAdC, STm.mkTy, hcmk, h] at hty
    | some r => exact ⟨r, rfl⟩
  have hocc : ∀ y, mk.occurs (sigAd n m V K q D I H cap b' j').k y = false := by
    intro y
    have h := SqProtoS.occurs_key_eq_false hks _ (hP.ansFree.cond ar i) y
    rw [show _ = sigRecv n m V K q D I H pm i.1 c mk from hcond] at h
    cases pm <;> simp only [sigRecv, sigAdChk, STm.occurs, Bool.or_eq_false_iff] at h <;>
      exact h.1.2.1.1.1.2
  have hok := sigRecvKeyOK_cond (V := V) (q := q) (D := D) (I := I) (H := H) (pm := pm) cap b' j' ar i
  rw [hcond] at hok
  have hokB : ((SqProtoS.liftC mk).adFree (sigAd n m V K q D I H cap b' j') &&
      sigIsKdf mk) = true := (sigRecvKeyOK_sigRecv _ i.1 c mk).symm.trans hok
  obtain ⟨hadf, hkdf⟩ := Bool.and_eq_true_iff.mp hokB
  obtain ⟨f, lab, ck, rfl⟩ : ∃ f lab ck, mk = .hash (SHs.kdf f) lab ck := by
    rcases mk with _ | _ | _ | _ | ⟨_ | _ | f | _ | _ | _ | _, lab, ck⟩ | _ | _ | _ | _ | _ | _ | _
    all_goals first | exact ⟨f, lab, ck, rfl⟩ | exact (Bool.false_ne_true hkdf).elim
  -- the executed instance and its real condition
  obtain ⟨-, hen, hx⟩ := hR.cons_inv _ pre rfl
  have hex := (congrArg Entry.exec hx).symm
  simp only [SqProtoS.stepEntry] at hex
  have hcvl := (Bool.and_eq_true _ _ ▸ hex).2
  -- the symbolic store
  obtain ⟨hst, hci⟩ := SqProtoS.storeOf_symStoreK (signalRepl n m V K q D I H pm)
    (sigRO n m V K q D I H cap) (sigAd n m V K q D I H cap b' j') (sigMk n m) sigMkLabs hP htag
    hks ν pre
  have hcvs := SqProtoS.cellVal_sim (signalRepl n m V K q D I H pm) (sigRO n m V K q D I H cap)
    (sigAd n m V K q D I H cap b' j') (sigMk n m) hP.ansFree hks ν _ _ hst
  set ρ := ((signalRepl n m V K q D I H pm).symProto (sigRO n m V K q D I H cap)
    (sigAd n m V K q D I H cap b' j') ν).cellVal ((sigAd n m V K q D I H cap b' j').symVal ν)
    ((signalRepl n m V K q D I H pm).symStoreK (sigRO n m V K q D I H cap)
      (sigAd n m V K q D I H cap b' j') ν pre) with hρ
  have hsv : ∀ t, (signalRepl n m V K q D I H pm).stepVal (sigRO n m V K q D I H cap)
      (sigAd n m V K q D I H cap b' j') ν pre ⟨.inl ar, i, inp, true, out⟩ t =
      STm.evalSym (sigAd n m V K q D I H cap b' j') ν inp ρ t := fun t => by
    simp only [SqProtoS.stepVal, STm.evalSym, hρ,
      SqProtoS.symCell_hide _ _ _ _ hP.ansFree hks]
  -- the condition at the oracle
  have hcRO := sig_recv_cond_ro cap ar i c _ hcond hc
  -- the message key at the oracle: its reading is the name `k[w]`
  have hreal := (STm.eval_roize (sigRO n m V K q D I H cap)
    ((sigRO n m V K q D I H cap).siteAns (.inl ⟨ar, i⟩)) ν inp (sigCV n m V K q D I H pm cap ν pre)
    (SqProtoS.liftC (.hash (SHs.kdf f) lab ck)) (0, .var (CellSig.roTbl _))
    (sigTbl n m V K q D I H pm cap ν pre) (sigCV_tbl n m V K q D I H pm cap ν pre)).1.trans hw
  rw [show sigCV n m V K q D I H pm cap ν pre = _ from hcvs] at hreal
  obtain ⟨l0, hl0, hinv0⟩ := hci.2
  obtain ⟨-, hTf, hVf⟩ := SqProtoS.roize_sim (sigRO n m V K q D I H cap)
    (sigAd n m V K q D I H cap b' j') (sigMk n m) sigMkLabs htag hks ν ar i inp _ hci.1
    (.hash (SHs.kdf f) lab ck) (0, .var (CellSig.roTbl _)) τ nk hocc hmkty ⟨⟨l0, hl0, hinv0⟩, rfl⟩
  rw [hVf.1] at hreal
  obtain ⟨Kt, hMKeq⟩ : ∃ Kt, ((SqProtoS.liftC (.hash (SHs.kdf f) lab ck)).roize
      (sigRO n m V K q D I H cap) ((sigRO n m V K q D I H cap).siteAns (.inl ⟨ar, i⟩))
      (0, .var (CellSig.roTbl _))).1 = STm.tblVal ((sigRO n m V K q D I H cap).cap + 1)
      ((SqProtoS.liftC (.hash (SHs.kdf f) lab ck)).roize (sigRO n m V K q D I H cap)
        ((sigRO n m V K q D I H cap).siteAns (.inl ⟨ar, i⟩)) (0, .var (CellSig.roTbl _))).2.2 Kt :=
    ⟨_, by rw [SqProtoS.liftC_hash, STm.roize_hash_ro _ _ _ _ _ _ rfl]⟩
  rw [hMKeq] at hreal
  obtain ⟨y, hy, hyw⟩ := sig_tblVal_keyName _ _ _ _ ν inp _ _ _ Kt hTf w hreal
  rw [← hMKeq] at hy
  -- the phase test holds at the symbolic store
  have hsym := (SqProtoS.vals_sim (signalRepl n m V K q D I H pm) (sigRO n m V K q D I H cap)
    (sigAd n m V K q D I H cap b' j') (sigMk n m) sigMkLabs hP htag hks ν pre (.inl ar) i
    inp).1.symm.trans hcvl
  have hph : (STm.evalSym (sigAd n m V K q D I H cap b' j') ν inp ρ
      (SqProtoS.liftC (sigPhTest n m V K q D I H pm))).isTrue = true := by
    by_contra hne
    have h2 : (STm.evalSym (sigAd n m V K q D I H cap b' j') ν inp ρ
        (((signalRepl n m V K q D I H pm).withRO (sigRO n m V K q D I H cap)).cond
          (.inl ar) i)).isTrue = true := hsym
    rw [hcRO, STm.evalSym_ite, ite_eq_right hne] at h2
    exact Bool.false_ne_true h2
  -- the ciphertext and the decryption
  have hct : SymMsg.lower ((signalRepl n m V K q D I H pm).stepVal (sigRO n m V K q D I H cap)
      (sigAd n m V K q D I H cap b' j') ν pre ⟨.inl ar, i, inp, true, out⟩
      (SqProtoS.liftC c)) = (SqProtoS.liftC c).eval ν inp (sigCV n m V K q D I H pm cap ν pre) := by
    rcases hc with rfl | rfl
    · simp [SqProtoS.stepVal, SqProtoS.liftC, STm.bind, STm.mapSig, STm.eval]
    · cases inp <;> simp [SqProtoS.stepVal, SqProtoS.liftC, STm.bind, STm.mapSig, STm.eval,
        SymMsg.lift, SymMsg.lower, Msg.snd]
  have hstep := (sig_recv_step cap ν pre ar i inp out c _ hcond hcsf hR).1
  rw [hw, ← hyw] at hstep
  have hdec : ((sigAd n m V K q D I H cap b' j').sch.dec (ν (sigAd n m V K q D I H cap b' j').k y)
      (SymMsg.lower ((signalRepl n m V K q D I H pm).stepVal (sigRO n m V K q D I H cap)
        (sigAd n m V K q D I H cap b' j') ν pre ⟨.inl ar, i, inp, true, out⟩
        (SqProtoS.liftC c)))).isSome = true := by
    rw [hct]
    simp only [AdSpot.sch]
    split
    · rename_i he
      have hemp : H SHs.dec ((SqProtoS.liftC c).eval ν inp (sigCV n m V K q D I H pm cap ν pre))
          (.name ((sigRO n m V K q D I H cap).ans (.inl b') j')
            (ν (sigAd n m V K q D I H cap b' j').k y)) = .empty := he
      rw [hemp] at hstep
      cases pm <;> simp [sigDecAdOf, sigAdC, SqProtoS.liftC, STm.bind, STm.eval, Msg.snd, Msg.fst] at hstep
    · rfl
  -- the record
  have hmem := sig_mem_recRo_of_roFml (pm := pm) (signalRepl n m V K q D I H pm)
    (sigRO n m V K q D I H cap) (sigAd n m V K q D I H cap b' j') ν pre
    ⟨.inl ar, i, inp, true, out⟩ (SqProtoS.liftC (sigPhTest n m V K q D I H pm)) (SqProtoS.liftC c) _
    (SqProtoS.liftC (sigAdC n m V K q D I H pm i.1)) (.bool true) (.bool false) (.bool false) y hfml
    hen (fun h => SHs.noConfusion h) hcRO rfl hCT
    (STm.adFree_roize (sigRO n m V K q D I H cap) (sigAd n m V K q D I H cap b' j')
      ((sigRO n m V K q D I H cap).siteAns (.inl ⟨ar, i⟩))
      (fun j => by unfold ROSpot.siteAns; split <;> rfl)
      (fun h => by rcases h with _ | _ | g | _ | _ | _ | _ <;> (try cases g) <;> rfl)
      _ (0, .var (CellSig.roTbl _)) hadf rfl).1 rfl rfl rfl (by rw [hsv]; exact hph)
    (by rw [hsv, hy]; exact SymMsg.keyIdx_name _ _) hdec
  rw [hct] at hmem
  exact ⟨y, hyw, hmem⟩

end CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

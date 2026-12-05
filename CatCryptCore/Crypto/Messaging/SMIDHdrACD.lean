/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SMIDACD
public import CatCryptCore.Crypto.Messaging.SMIDGhost
public import CatCryptCore.Crypto.Messaging.SMHdr

/-!
# The cuts of the header-aware ACD construction as a ghost state

The invariant `ACDIDHdrInv G pub₀ cut` of the header-aware ACD construction `acdIDHdrSM` with
the skip check `ACDIDSt.recvSkipOk` records, for each closed receiving epoch whose skip check
failed, the position `cut p e` at which party `p` closed it. The inputs of the check are lost by
later deliveries, so the cuts are not a function of the bookkeeping of the game. At the receipt
itself they are: the next position of the receiving chain is `acdNr` of the log, the `PN` in
transit is the count `acdPNBook` of the messages of the previous epoch of the opener, and the
number of stored keys is the number of the log entries of `acdQualAt` (`acd_length_eq`).

This file computes the cuts from the bookkeeping at each receipt (`acdCutStep`) and carries them
as the ghost state of the view `acdIDViewG` of `SMIDViewG`. With it, the header-aware
construction is over the ACD construction with headers `acdHdrSM` (`acdIDHdrSM_over`), which
bounds its advantage with immediate decryption by its integrity advantage and the corruption
advantage over `acdHdrSM` (`acdIDHdrSM_idAdvantage_le`).

## Main definitions

* `acdPNBook`, `acdSkipOkBook` — the `PN` in transit and the skip check from the bookkeeping
* `acdCutStep` — the cuts after a query of the corruption game
* `acdIDViewG` — the view of the header-aware construction, with the cuts as its ghost state
* `acdIDHdrProj`, `acdIDHdrEmb` — the projection to and the embedding of the states of
  `acdHdrSM`

## Main results

* `acdSkipOkBook_eq` — the skip check of a party is that of the bookkeeping, under the invariant
* `acdIDHdr_inv_step_cut` — the oracle with decryption from the log keeps the invariant at the
  cuts updated by `acdCutStep`
* `acdIDRKey_hdr` — the key lookup keeps the base state, `pubS` and `ns`
* `acdIDHdrSM_over` — the header-aware construction over `acdHdrSM`, with the cuts as ghost state
* `acdIDHdrSM_idAdvantage_le` —
  `Adv_id(A) ≤ Adv_int(A) + Adv_corrupt,acdHdrSM(smIDRedG A)`
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open scoped ENNReal

section Cut

variable {W Ct Msg : Type}

/-- The `PN` in transit computed from the bookkeeping `x` and the epoch counters `sh`: the
number of messages logged in the previous epoch of the opener, `0` up to the epoch `1`. -/
def acdPNBook (x : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct) (sh : CKAGameSt Unit Unit) : ℕ :=
  if max (sh.t .A) (sh.t .B) ≤ 1 then 0 else acdCnt x.log (max (sh.t .A) (sh.t .B) - 2)

/-- The skip check of party `p` at the receipt of the `PN` in transit, computed from the
bookkeeping `x`, the epoch counters `sh` and the cuts `cut`: at most `maxSkip` positions are
skipped from the next position of the receiving chain, and the stored keys, counted as the log
entries of `acdQualAt`, with the skipped keys number at most `maxStored`. -/
def acdSkipOkBook (maxSkip maxStored : ℕ) (cut : CKAParty → ℕ → Option ℕ)
    (x : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct) (sh : CKAGameSt Unit Unit) (p : CKAParty) : Bool :=
  decide (acdPNBook x sh - acdNr x.log (smRecvEpoch sh p) ≤ maxSkip ∧
    (x.log.filter (acdQualAt cut p (smRecvEpoch sh p) (acdNr x.log (smRecvEpoch sh p)))).length +
      (acdPNBook x sh - acdNr x.log (smRecvEpoch sh p)) ≤ maxStored)

/-- The cuts after the query `q` of the corruption game, from the bookkeeping `x` and the epoch
counters `sh` before it: a receipt of party `p` that may receive closes its receiving epoch at
the next position of the receiving chain, with the skip check `acdSkipOkBook`; every other query
keeps the cuts. -/
def acdCutStep (maxSkip maxStored : ℕ) (x : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct)
    (sh : CKAGameSt Unit Unit) :
    SMQuery W → (CKAParty → ℕ → Option ℕ) → CKAParty → ℕ → Option ℕ
  | .recv p, cut =>
    if sh.canRecv p then
      acdCutRecv (acdSkipOkBook maxSkip maxStored cut x sh p) cut p (smRecvEpoch sh p)
        (acdNr x.log (smRecvEpoch sh p))
    else cut
  | _, cut => cut

variable {Sc RK Sa Kt : Type}

/-- **The view of the header-aware ACD construction, with the cuts as a ghost state.** The key
lookup and the corruption answer are those of `acdIDViewAt` at the cuts `γ`, the corruption
answer read from the state `base b` of the ACD construction in the base corruption answer `b`
(for `acdHdrSM`, `SMHdrSt.base`); the message of the base scheme is the message; the cuts start
empty and move by `acdCutStep`. -/
def acdIDViewG {L₀ : Type} [Inhabited Msg] [DecidableEq Msg] (G : PRGDef Sa (Kt × Sa))
    (maxSkip maxStored : ℕ) (pub₀ : Msg → Msg) (base : L₀ → SMPartySt Sc RK Sa) :
    SMIDViewG (CKAParty → ℕ → Option ℕ) W (Msg × ℕ) (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt) W
      Msg L₀ where
  hdr x sh p := (acdPubSAt pub₀ x.pubs (sh.t p) p, acdNs x.log (sh.t p) p)
  rkeyOk γ := (acdIDViewAt (Sc := Sc) (RK := RK) G maxSkip maxStored (fun _ m => m) pub₀ γ).rkeyOk
  leak γ x sh p b := (acdIDViewAt G maxSkip maxStored (fun _ m => m) pub₀ γ).leak x sh p (base b)
  msg _ m := m
  pub x sh p T := (T, acdNs x.log (sh.t p) p)
  pubInit T := (T, 0)
  γ₀ _ _ := none
  step := acdCutStep maxSkip maxStored

/-- **The skip check from the bookkeeping.** Under the invariant of the header-aware
construction at the cuts `cut`, the skip check of party `p` at the `PN` in transit is the check
`acdSkipOkBook` computed from the bookkeeping, the epoch counters and the cuts. -/
theorem acdSkipOkBook_eq [Inhabited Msg] (G : PRGDef Sa (Kt × Sa)) (pub₀ : Msg → Msg)
    (cut : CKAParty → ℕ → Option ℕ) (maxSkip maxStored : ℕ)
    (s : SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt) (Msg × ℕ) × SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct)
    (hs : ACDIDHdrInv G pub₀ cut s) (p : CKAParty) :
    ACDIDSt.recvSkipOk maxSkip maxStored (s.1.ck.st p) s.1.ck.msg.2 =
      acdSkipOkBook maxSkip maxStored cut s.2 (ckaShadow s.1.ck) p := by
  obtain ⟨-, her, -, -, hnr, -, -, hnd', hsd, hcp⟩ := hs.party p
  have hlen := acd_length_eq s.2.log (s.1.ck.st p).store
    (acdQualAt cut p (s.1.ck.st p).er (s.1.ck.st p).nr) hs.log_nodup hnd'
    (fun el hel => (hsd el hel).1) hcp
  have hpn : s.1.ck.msg.2 = acdPNBook s.2 (ckaShadow s.1.ck) := hs.msg
  unfold ACDIDSt.recvSkipOk acdSkipOkBook
  rw [hlen, hpn, hnr, her]

end Cut

section Step

variable {Sc Msg Key Rand RK Sa W Ct : Type} [Fintype Rand] [Nonempty Rand] [SampleableType W]
  [SampleableType Ct] [Fintype RK] [Nonempty RK] [Inhabited Msg] [DecidableEq Msg]
  [DecidableEq W] [DecidableEq Ct] {Kt : Type} [SampleableType Kt]
  (C : CKADef Sc Msg Key) [CKACoins C Rand] (R : PRGDef (RK × Key) (RK × Sa))
  (G : PRGDef Sa (Kt × Sa)) {AD : Type} (DH : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg → AD)
  (pub₀ : Msg → Msg) (cut : CKAParty → ℕ → Option ℕ) (maxSkip maxStored : ℕ)

omit [SampleableType Kt] in
/-- **The oracle keeps the invariant at the cuts of the ghost state.** For the header-aware
construction with the skip check `ACDIDSt.recvSkipOk`, every call of the oracle with decryption
from the log keeps the invariant at the cuts updated by the ghost step of `acdIDViewG`, computed
from the bookkeeping before the call. -/
theorem acdIDHdr_inv_step_cut {L₀ : Type} (base : L₀ → SMPartySt Sc RK Sa) (ΔFS ΔPCS t : ℕ)
    (idealC : Bool)
    (s : SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt) (Msg × ℕ) × SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct)
    (d : SMIDQuery W (ACDHdr Msg) Ct) (hs : ACDIDHdrInv G pub₀ cut s)
    (z) (hz : z ∈ (smIDOracleAt (acdIDHdrSM C R G DH hdrAD pub₀
      (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip maxStored) ΔFS ΔPCS t idealC (fun _ => true)
      s d).support) :
    ACDIDHdrInv G pub₀ (smIDStepG (acdIDViewG (Sc := Sc) (RK := RK) (Ct := Ct) G maxSkip maxStored
      pub₀ base) s.2 (ckaShadow s.1.ck) d cut) z.2 := by
  rcases d with q | ⟨p, h, ad, c⟩
  · simp only [smIDOracleAt] at hz
    split_ifs at hz with hg
    · simp only [smIDStepG, hg, ite_true]
      rw [PMF.mem_support_map_iff] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      cases q with
      | ratchet p =>
        change ACDIDHdrInv G pub₀ cut _
        simp only [smSchemeOracle] at hy
        split_ifs at hy with hc
        · simp only [PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
            Set.mem_singleton_iff] at hy
          obtain ⟨r, -, rfl⟩ := hy
          exact acdIDHdr_inv_ratchet C R G DH hdrAD pub₀ _ cut maxSkip maxStored s hs p hc r
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
          subst hy
          exact acdIDInvAt_aux G s _ hs rfl rfl
      | recv p =>
        simp only [smSchemeOracle] at hy
        split_ifs at hy with hc
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
          subst hy
          obtain ⟨-, her, -, -, hnr, -⟩ := hs.party p
          have hcut : acdCutRecv (ACDIDSt.recvSkipOk maxSkip maxStored (s.1.ck.st p)
              s.1.ck.msg.2) cut p (s.1.ck.st p).er (s.1.ck.st p).nr =
              (acdIDViewG (Sc := Sc) (RK := RK) (Ct := Ct) G maxSkip maxStored pub₀ base).step s.2
                (ckaShadow s.1.ck) (.recv p) cut := by
            have hc' : (ckaShadow s.1.ck).canRecv p = true := hc
            simp only [acdIDViewG, acdCutStep, hc', ite_true]
            rw [acdSkipOkBook_eq G pub₀ cut maxSkip maxStored s hs p, hnr, her]
          rw [← hcut]
          exact acdIDInvAt_aux G _ _ (acdIDHdr_inv_recv C R G DH hdrAD pub₀ _ cut maxSkip
            maxStored s hs p hc) rfl rfl
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
          subst hy
          have hc' : (ckaShadow s.1.ck).canRecv p = false := by simpa using hc
          simp only [acdIDViewG, acdCutStep, hc']
          exact acdIDInvAt_aux G s _ hs rfl rfl
      | send p m =>
        change ACDIDHdrInv G pub₀ cut _
        simp only [smSchemeOracle] at hy
        split_ifs at hy with hc
        · cases hM : (acdIDHdrSM C R G DH hdrAD pub₀ (ACDIDSt.recvSkipOk maxSkip maxStored)
              maxSkip maxStored).toSMScheme.send (s.1.ck.st p) m with
          | none =>
            simp only [hM, PMF.support_pure, Set.mem_singleton_iff] at hy
            subst hy
            exact acdIDInvAt_aux G s _ hs rfl rfl
          | some y' =>
            simp only [hM, PMF.support_pure, Set.mem_singleton_iff] at hy
            subst hy
            exact acdIDHdr_inv_send C R G DH hdrAD pub₀ _ cut maxSkip maxStored s hs p
              (by simpa using hc) m y' hM y'.2 s.1.done
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
          subst hy
          exact acdIDInvAt_aux G s _ hs rfl rfl
      | chall p m =>
        change ACDIDHdrInv G pub₀ cut _
        simp only [smSchemeOracle] at hy
        by_cases hc : (!s.1.done && ckaSender (s.1.ck.t p) == p && s.1.ck.t p == t) = true
        · rw [ite_eq_left hc] at hy
          have hc' : ckaSender (s.1.ck.t p) = p := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            exact hc.1.2
          cases hM : (acdIDHdrSM C R G DH hdrAD pub₀ (ACDIDSt.recvSkipOk maxSkip maxStored)
              maxSkip maxStored).toSMScheme.send (s.1.ck.st p) m with
          | none =>
            simp only [hM, PMF.support_pure, Set.mem_singleton_iff] at hy
            subst hy
            exact acdIDInvAt_aux G s _ hs rfl rfl
          | some y' =>
            simp only [hM] at hy
            rw [PMF.mem_support_bind_iff] at hy
            obtain ⟨c', -, hy⟩ := hy
            simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
            subst hy
            exact acdIDHdr_inv_send C R G DH hdrAD pub₀ _ cut maxSkip maxStored s hs p
              hc' m y' hM c' true
        · rw [ite_eq_right hc] at hy
          simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
          subst hy
          exact acdIDInvAt_aux G s _ hs rfl rfl
      | corrupt p =>
        change ACDIDHdrInv G pub₀ cut _
        simp only [smSchemeOracle, PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact acdIDInvAt_aux G s _ hs (by split <;> rfl) (by split <;> rfl)
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp only [smIDStepG, hg]
      exact hs
  · simp only [smIDOracleAt, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact acdIDHdr_inv_deliver C R G DH hdrAD pub₀ _ cut maxSkip maxStored ΔFS ΔPCS s hs
      p h ad c

end Step

section Over

variable {Sc Msg Key Rand RK Sa W Ct Kt : Type}

/-- The key lookup keeps the state of the ACD construction, the public value of the sending
epoch and the number of messages sent. -/
theorem acdIDRKey_hdr [DecidableEq Msg] (G : PRGDef Sa (Kt × Sa)) (maxSkip maxStored : ℕ)
    (x : ACDIDSt Sc RK Sa Msg Kt) (h : ACDHdr Msg) (y : ACDIDSt Sc RK Sa Msg Kt × Kt)
    (hy : acdIDRKey G maxSkip maxStored x h = some y) :
    y.1.base = x.base ∧ y.1.pubS = x.pubS ∧ y.1.ns = x.ns := by
  unfold acdIDRKey at hy
  split at hy
  · simp at hy
  · split_ifs at hy
    · obtain ⟨sa, -, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨el, -, rfl⟩ := Option.map_eq_some_iff.1 hy
      exact ⟨rfl, rfl, rfl⟩

/-- The state of the ACD construction with headers of a state of the header-aware construction:
the state of the ACD construction, with the header data of the public value of the sending
epoch and the number of messages sent. -/
def acdIDHdrProj (x : ACDIDSt Sc RK Sa Msg Kt) : SMHdrSt Sc RK Sa Msg :=
  ⟨x.base, ⟨x.pubS.1, x.pubS.2, x.ns⟩⟩

/-- The state of the header-aware construction of a state of the ACD construction with headers:
its public value and counters from the header data, no epochs and an empty store. -/
def acdIDHdrEmb (x : SMHdrSt Sc RK Sa Msg) : ACDIDSt Sc RK Sa Msg Kt :=
  ⟨x.base, (x.hd.pub, x.hd.pn), x.hd.ns, 0, 0, 0, [], []⟩

variable [Fintype Rand] [Nonempty Rand] [SampleableType W]
  [SampleableType Ct] [Fintype RK] [Nonempty RK] [Inhabited Msg] [DecidableEq Msg]
  [DecidableEq W] [DecidableEq Ct] [SampleableType Kt]
  (C : CKADef Sc Msg Key) [CKACoins C Rand] (R : PRGDef (RK × Key) (RK × Sa))
  (G : PRGDef Sa (Kt × Sa)) {AD : Type} (DH : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg → AD)
  (maxSkip maxStored : ℕ)

omit [SampleableType Kt] in
/-- **The header-aware construction over the ACD construction with headers.** The construction
`acdIDHdrSM` with the skip check `ACDIDSt.recvSkipOk` and the public values `id` is over
`acdHdrSM` with the projection `acdIDHdrProj`, the view `acdIDViewG` and the invariant
`ACDIDHdrInv` at the cuts of the ghost state. -/
theorem acdIDHdrSM_over :
    (acdIDHdrSM C R G DH hdrAD id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip
      maxStored).OverG (acdHdrSM C R G DH hdrAD) acdIDHdrProj Prod.fst acdIDHdrEmb
      (acdIDViewG (Sc := Sc) (RK := RK) (Ct := Ct) G maxSkip maxStored id SMHdrSt.base)
      (fun s γ => ACDIDHdrInv G id γ s) where
  init := by
    simp only [acdIDHdrSM, acdHdrSM, acdIDHdrBase, acdSMAD, SPComp.bind_assoc,
      SPComp.pure_bind]
    rfl
  proj_emb _ := rfl
  proj_pubInit _ := rfl
  proj_pub _ _ _ _ := rfl
  ratchet _ _ := rfl
  ratchet_pub s γ p r hs _ := Prod.ext rfl (hs.party p).ns
  recv _ _ := rfl
  send x m := by
    cases hs : x.base.snd <;>
      simp [acdIDHdrSM, acdHdrSM, acdIDHdrBase, acdHdrBase, acdSMAD, acdIDViewG, acdIDHdrProj,
        SMHdrData.hdr, hs]
  idealCt := rfl
  rkey x h y hy := by
    obtain ⟨h1, h2, h3⟩ := acdIDRKey_hdr G maxSkip maxStored x h y hy
    simp only [acdIDHdrProj, h1, h2, h3]
  inv_init i hi := by
    simp only [acdHdrSM] at hi
    obtain ⟨a, -, ha⟩ := UCTransparent.isOutcome_bind hi
    obtain ⟨rk, -, hr⟩ := UCTransparent.isOutcome_bind ha
    obtain rfl := UCTransparent.isOutcome_pure hr
    exact acdIDHdr_inv_init G id (fun _ _ => none)
      (a.1, ⟨a.2.1, rk, none, none⟩, ⟨a.2.2, rk, none, none⟩)
  inv_step ΔFS ΔPCS t idealC s γ d hs z hz :=
    acdIDHdr_inv_step_cut C R G DH hdrAD id γ maxSkip maxStored SMHdrSt.base ΔFS ΔPCS t idealC
      s d hs z hz
  hdr_eq s γ p hs := Prod.ext (hs.party p).pubS (hs.party p).ns
  rkeyOk_eq s γ p h e ad c hs he hf :=
    acdIDHdr_rkeyOk_eq G id γ maxSkip maxStored (fun _ m => m) s p h e ad c hs he hf
  expose s γ p hs hc :=
    acdIDHdr_expose C R G DH hdrAD id (ACDIDSt.recvSkipOk maxSkip maxStored) γ maxSkip maxStored
      (fun _ m => m) s p hs hc

omit [SampleableType Kt] in
/-- **Immediate decryption of the header-aware construction** from its integrity and the
corruption game of the ACD construction with headers at the reduction `smIDRedG` with the view
`acdIDViewG`. -/
theorem acdIDHdrSM_idAdvantage_le (ΔFS ΔPCS : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt)) :
    (acdIDHdrSM C R G DH hdrAD id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip
      maxStored).idAdvantage ΔFS ΔPCS A ≤
      (acdIDHdrSM C R G DH hdrAD id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip
        maxStored).intAdvantage ΔFS ΔPCS A +
        (acdHdrSM C R G DH hdrAD).corruptAdvantage ΔFS ΔPCS
          (smIDRedG (acdIDHdrSM C R G DH hdrAD id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip
              maxStored)
            (acdIDViewG (Sc := Sc) (RK := RK) (Ct := Ct) G maxSkip maxStored id SMHdrSt.base)
            ΔFS ΔPCS A) :=
  SMIDScheme.OverG.idAdvantage_le (acdIDHdrSM_over C R G DH hdrAD maxSkip maxStored) ΔFS ΔPCS A

end Over

end CatCrypt.Crypto.Messaging

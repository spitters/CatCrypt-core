/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SMIDAuthHdr
public import CatCryptCore.Crypto.Messaging.SMIDAuthFS
import CatCryptCore.Tactics.AutoDispatchExt

/-!
# Integrity of the header-aware ACD construction: the FS-AEAD integrity hop

The module is a proof step with no numbered counterpart in ACD19 (Alwen, Coretti and Dodis,
EUROCRYPT 2019); the FS-AEAD scheme is that of Figure 6.

The FS-AEAD integrity hop of each forgery event of the integrity game over the header-aware ACD
construction `acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored`, whose AEAD `D` has
associated data in a type `AD` and encrypts and decrypts at `hdrAD ad h`, and the integrity
bound of that construction.

## The simulator of the base at associated data in `AD`

The simulator `smAuthFSImplAt` of the secure-messaging queries answers them against the
FS-AEAD integrity game of `G` and `D` at associated data in `AD`, with the chain of the epoch
`k` held by that game; at every query other than a corruption that reaches the epoch `k`, it is
the oracle with the root output `(rkS, sa)` at the epoch `k` (`smAuthFSImplAt_step`). Its
invariant `AuthFSInv` relates the log of the integrity game to the log of the honest
ciphertexts of the epoch `k` in the bookkeeping `SMAuthAux W Ct AD`.

## The FS-AEAD integrity hop

The hop games `acdIDHdrHopGame … k root A` keep the invariant `ACDIDHdrHopInv` (the invariant
`ACDInv` of the base at some root KDF and `ACDIDHdrInv` of the joined state at some cuts). At
the uniform root output of the epoch `k`, the reduction `acdIDHdrFSRed` embeds the challenger of
the FS-AEAD integrity game of `G` and `D` as the chain of the epoch `k`: its simulator
`acdIDHdrFSImpl` answers the queries of the corruption game by `smAuthFSImplAt`, keeps the
bookkeeping of `acdIDHdrSM` with a value in place of that chain, and asks each delivery into the
epoch `k` with a successful key lookup to the `dec` oracle at the associated data `hdrAD ad h`.
The abstraction `acdIDHdrFSAbs` puts the chain back (`acdIDFixSt`). With a skip check `pnX` that
does not see `acdIDFixSt`, the real integrity game of the reduction is the hop game at a uniform
root output (`acdIDHdrFS_real_eq`); with `hdrAD` injective, the ideal one never raises the flag
(`acdIDHdrFS_ideal_eq_zero`). Hence (`acdIDHdrSM_intAdvantage_le`)

  `Adv_int(A) ≤ ∑_{k < N} (Adv_CKA(acdIDHdrCKARed k A) + Adv_PRF-PRNG(acdIDHdrRootRed k A) +
    Adv_FS-INT(acdIDHdrFSRed k A))`.

## Main definitions

* `ACDIDHdrHopInv` — the invariant of the hop states over `acdIDHdrSM`
* `acdIDHdrFSSmF`, `acdIDHdrFSImpl`, `acdIDHdrFSInit`, `acdIDHdrFSTree`, `acdIDHdrFSRed` — the
  FS-AEAD integrity reduction
* `acdIDHdrFSAbs`, `smAuxOfIDAD`, `ACDIDHdrFSInv` — the abstraction and the invariant of the
  simulation

## Main results

* `smAuthFSImplAtAD_rcvk1` — the receivers one epoch ahead along the simulator of the base
* `acdIDHdrHopOracle_hopInv`, `acdIDHdrHopInv_init` — the invariant of the hop states
* `acdIDHdrXUpd_fixX`, `acdIDHdrDeliver_fix`, `acdIDHdrDeliver_fix_flag`,
  `acdIDHdrHopOracle_normHop` — the bookkeeping with the chain of the epoch `k` held elsewhere
* `acdIDHdrFS_step`, `acdIDHdrFS_inv`, `ACDIDHdrFSInv.logDec_eq`, `acdIDHdrFS_ideal_flag` — the
  simulation
* `acdIDHdrFS_real_eq`, `acdIDHdrFS_ideal_eq_zero`, `acdIDHdrHopGame_le_fsint` — the FS-AEAD
  integrity hop
* `acdIDHdrSM_intAdvantage_le` — the integrity bound above
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open scoped ENNReal

/-! ## The invariant along the simulator of the base at associated data in `AD` -/

section ADInvStep

variable {Sc Msg Key Rand RK Sa W Ct AD Kt : Type} [Fintype Rand] [Nonempty Rand] [SampleableType W]
  [SampleableType Ct] [DecidableEq Ct] [DecidableEq AD]

omit [SampleableType Ct] in
/-- **A receiver of the epoch `k` one epoch ahead keeps the chain of the integrity game** along
the calls of the simulator of the base at associated data in `AD`. -/
theorem smAuthFSImplAtAD_rcvk1 (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (ΔFS ΔPCS t k : ℕ) (rkS : RK) (sa : Sa) (b : Bool) (x : FSSim Sc Msg RK Sa)
    (aux : SMAuthAux W Ct AD) (f : Bool) (u : FSIntSt Sa W Ct AD)
    (hx : AuthFSInv k sa (((x, aux), f), u))
    (h1 : ∀ p, p ≠ ckaSender k → x.s.ck.t p = k + 1 → 1 ≤ k → x.rcvX p = true)
    (q : SMQuery W AD) (y)
    (hy : y ∈ (OracleAdv.simOracle (smAuthFSImplAt C R G D ΔFS ΔPCS t k rkS)
      (fsIntOracle G D b) (x, u) q).support) :
    ∀ p, p ≠ ckaSender k → y.2.1.s.ck.t p = k + 1 → 1 ≤ k → y.2.1.rcvX p = true := by
  intro p hp ht hk
  have hstep : ∀ n, (n = x.s.ck.t p ∨ n = x.s.ck.t p + 1) → n = k + 1 → x.rcvX p = true := by
    intro n hn hnk
    rcases hn with rfl | rfl
    · exact h1 p hp hnk hk
    · rcases hx.rcvk p hp (show x.s.ck.t p = k by omega) with h | ⟨h0, -⟩
      · exact h
      · omega
  have hreach : ckaReach x.s.ck := hx.fs.reach
  cases q with
  | ratchet p' =>
    simp only [OracleAdv.simOracle, smAuthFSImplAt, OracleAdv.run_mapQueryAnswer, smFSRatchet,
      PMF.support_map, Set.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    split at hz
    · simp only [OracleAdv.run_rand, PMF.support_bind, Set.mem_iUnion] at hz
      obtain ⟨r, -, hz⟩ := hz
      split at hz <;>
        simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz <;>
        subst hz <;> simp only [CKAGameSt.sent_t] at ht ⊢ <;>
        exact hstep _ (by split_ifs <;> simp_all) ht
    · simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hstep _ (Or.inl rfl) ht
  | recv p' =>
    simp only [OracleAdv.simOracle, smAuthFSImplAt, OracleAdv.run_mapQueryAnswer, smFSRecv,
      PMF.support_map, Set.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    by_cases hc : x.s.ck.canRecv p' = true
    · obtain ⟨hto, hso⟩ := ckaReach_recv hreach hc
      have hzs : z.1.2.s.ck = x.s.ck.recvd p' (C.recv (x.s.ck.st p') x.s.ck.msg).1 ∧
          (p ≠ p' → z.1.2.rcvX p = x.rcvX p) := by
        by_cases ho : x.outX = true
        · simp only [hc, ho, ite_true, OracleAdv.run_ret, PMF.support_pure,
            Set.mem_singleton_iff] at hz
          subst hz
          exact ⟨rfl, fun h => by simp [Function.update_of_ne h]⟩
        · have ho' : x.outX = false := by simpa using ho
          cases hl : x.s.loc.out with
          | none =>
            simp only [hc, ho', hl, Bool.false_eq_true, ite_true, ite_false, OracleAdv.run_ret,
              PMF.support_pure, Set.mem_singleton_iff] at hz
            subst hz
            exact ⟨rfl, fun _ => rfl⟩
          | some yy =>
            simp only [hc, ho', hl, Bool.false_eq_true, ite_true, ite_false, OracleAdv.run_ret,
              PMF.support_pure, Set.mem_singleton_iff] at hz
            subst hz
            exact ⟨rfl, fun h => by simp [Function.update_of_ne h]⟩
      by_cases hpp : p = p'
      · subst hpp
        exfalso
        have hz' : z.1.2.s.ck.t p = x.s.ck.t p + 1 := by
          rw [hzs.1]
          simp
        have htk : x.s.ck.t p = k := by
          change z.1.2.s.ck.t p = k + 1 at ht
          omega
        rw [htk] at hto
        rw [hto] at hso
        rcases CKAParty.eq_or_eq_other p (ckaSender k) with h | h
        · exact hp h
        · exact ckaSender_succ_ne k (hso.trans (by rw [h, CKAParty.other_other]))
      · have hz' : z.1.2.s.ck.t p = x.s.ck.t p ∧ z.1.2.rcvX p = x.rcvX p := by
          refine ⟨?_, hzs.2 hpp⟩
          rw [hzs.1]
          simp [hpp]
        change z.1.2.s.ck.t p = k + 1 at ht
        change z.1.2.rcvX p = true
        rw [hz'.2]
        exact hstep _ (Or.inl hz'.1) ht
    · simp only [hc, Bool.false_eq_true, ite_false, OracleAdv.run_ret, PMF.support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      exact hstep _ (Or.inl rfl) ht
  | send p' m =>
    simp only [OracleAdv.simOracle, smAuthFSImplAt, OracleAdv.run_mapQueryAnswer, smFSSend,
      PMF.support_map, Set.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hz' : z.1.2.s.ck = x.s.ck ∧ z.1.2.rcvX = x.rcvX := by
      split at hz <;> (try split at hz) <;> (try split at hz) <;>
        simp_all [OracleAdv.run_ret, OracleAdv.run_query, fsIntOracle, fsIntQ, fsIntA]
    change z.1.2.s.ck.t p = k + 1 at ht
    change z.1.2.rcvX p = true
    rw [hz'.2]
    rw [hz'.1] at ht
    exact hstep _ (Or.inl rfl) ht
  | chall p' m =>
    simp only [OracleAdv.simOracle, smAuthFSImplAt, smAuthFSChall, PMF.support_map,
      Set.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hz' : z.1.2.s.ck = x.s.ck ∧ z.1.2.rcvX = x.rcvX := by
      by_cases hs : x.sndX p' = true
      · by_cases hok : challOk x.s.loc t (x.s.ck.t p') p' = true
        · simp only [hs, hok, ite_true, OracleAdv.run_mapQueryAnswer, smFSChall,
            OracleAdv.run_query, fsIntQ, fsIntOracle, PMF.pure_map, PMF.pure_bind, fsIntA,
            OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact ⟨rfl, rfl⟩
        · have hok' : challOk x.s.loc t (x.s.ck.t p') p' = false := by simpa using hok
          simp only [hs, hok', ite_true, Bool.false_eq_true, ite_false,
            OracleAdv.run_mapQueryAnswer, smFSChall, OracleAdv.run_ret,
            PMF.support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact ⟨rfl, rfl⟩
      · have hs' : x.sndX p' = false := by simpa using hs
        cases hl : x.s.loc.snd p' with
        | none =>
          simp only [hs', hl, Bool.false_eq_true, ite_false, OracleAdv.run_ret,
            PMF.support_pure, Set.mem_singleton_iff] at hz
          subst hz
          exact ⟨rfl, rfl⟩
        | some sa' =>
          by_cases hok : challOk x.s.loc t (x.s.ck.t p') p' = true
          · simp only [hs', hl, hok, Bool.false_eq_true, ite_true, ite_false, OracleAdv.run_ret,
              PMF.support_pure, Set.mem_singleton_iff] at hz
            subst hz
            exact ⟨rfl, rfl⟩
          · have hok' : challOk x.s.loc t (x.s.ck.t p') p' = false := by simpa using hok
            simp only [hs', hl, hok', Bool.false_eq_true, ite_false, OracleAdv.run_ret,
              PMF.support_pure, Set.mem_singleton_iff] at hz
            subst hz
            exact ⟨rfl, rfl⟩
    change z.1.2.s.ck.t p = k + 1 at ht
    change z.1.2.rcvX p = true
    rw [hz'.2]
    rw [hz'.1] at ht
    exact hstep _ (Or.inl rfl) ht
  | corrupt p' =>
    simp only [OracleAdv.simOracle, smAuthFSImplAt, OracleAdv.run_mapQueryAnswer, smFSCorr,
      PMF.support_map, Set.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    split at hz <;> simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz <;>
      subst hz <;> exact hstep _ (Or.inl rfl) ht

end ADInvStep

/-! ## The invariant of the hop states over `acdIDHdrSM` -/

section HopInv

variable {Sc Msg Key Rand RK Sa W Ct AD Kt : Type} [Fintype Rand] [Nonempty Rand] [SampleableType W]
  [SampleableType Ct] [Fintype RK] [Nonempty RK] [Inhabited Msg] [DecidableEq Msg]
  [DecidableEq W] [DecidableEq Ct]

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] [DecidableEq Msg] [DecidableEq W]
  [DecidableEq Ct] in
/-- **A step of the secure-messaging oracle at any root step is a step at the real root step of
some root KDF** keeping the invariant `ACDInv`, for the AEAD `D` whose associated data have the
type `AD`. -/
theorem smOracleOfAt_support_realAD (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R R₀ : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    {J : Sc → Sc → Prop} (ΔFS ΔPCS t k : ℕ) (root : RK → Key → PMF (RK × Sa))
    (σ : SMSt Sc Msg RK Sa) (hσ : ACDInv C R₀ J σ) (q : SMQuery W AD)
    (w : SMAns Sc Msg RK Sa Ct × SMSt Sc Msg RK Sa)
    (hw : w ∈ (smOracleOfAt C R G D ΔFS ΔPCS t k false root σ q).support) :
    ∃ R' : PRGDef (RK × Key) (RK × Sa), ACDInv C R' J σ ∧
      w ∈ (smOracleOfAt C R' G D ΔFS ΔPCS t k false (realRoot R') σ q).support := by
  cases q with
  | ratchet p =>
    by_cases hc : σ.ck.canSend p = true
    · simp only [smOracleOfAt, smOracleOf, hc, ite_true, PMF.support_bind, Set.mem_iUnion,
        PMF.support_uniformFintype] at hw
      obtain ⟨r, -, y, hy, hw⟩ := hw
      refine ⟨constPRG y, hσ.of_canSend hc _, ?_⟩
      simp only [smOracleOfAt, smOracleOf, hc, ite_true, PMF.support_bind, Set.mem_iUnion,
        PMF.support_uniformFintype, realRoot, ite_self]
      exact ⟨r, Set.mem_univ _, y, by simp [constPRG], hw⟩
    · refine ⟨R₀, hσ, ?_⟩
      simpa [smOracleOfAt, smOracleOf, hc] using hw
  | recv p => exact ⟨R₀, hσ, by simpa [smOracleOfAt, smOracleOf] using hw⟩
  | send p m => exact ⟨R₀, hσ, by simpa [smOracleOfAt, smOracleOf] using hw⟩
  | chall p m => exact ⟨R₀, hσ, by simpa [smOracleOfAt, smOracleOf] using hw⟩
  | corrupt p => exact ⟨R₀, hσ, by simpa [smOracleOfAt, smOracleOf] using hw⟩

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
/-- **A step of a hop game over `acdIDHdrSM` at any root step is a step of the hop game at the
real root step of some root KDF** keeping the invariant `ACDInv` of the base state. -/
theorem acdIDHdrHopOracle_support_real (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R R₀ : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored : ℕ) {J : Sc → Sc → Prop} (ΔFS ΔPCS t k : ℕ)
    (root : RK → Key → PMF (RK × Sa)) (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt)
    (hσ : ACDInv C R₀ J s.1.1.1) (d : SMIDQuery W (ACDHdr Msg) Ct)
    (z : ACDIDAns Sc Msg RK Sa W Ct Kt × ACDIDHopSt Sc Msg RK Sa W Ct Kt)
    (hz : z ∈ (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root s
      d).support) :
    ∃ R' : PRGDef (RK × Key) (RK × Sa), ACDInv C R' J s.1.1.1 ∧
      z ∈ (acdIDHdrHopOracle C R' G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k (realRoot R') s
        d).support := by
  simp only [acdIDHdrHopOracle, PMF.support_map, Set.mem_image] at hz ⊢
  obtain ⟨w, hw, rfl⟩ := hz
  by_cases hs : s.1.2.epochSafe ΔFS ΔPCS k = true
  · simp only [hs, ite_true] at hw ⊢
    cases d with
    | sm q =>
      by_cases hg : smIDGate s.1.2 (ckaShadow s.1.1.1.ck) q = true
      · simp only [acdIDHdrHopStep, hg, ite_true, PMF.support_map, Set.mem_image] at hw ⊢
        obtain ⟨v, hv, rfl⟩ := hw
        obtain ⟨R', hR', hv'⟩ := smOracleOfAt_support_realAD C R R₀ G D ΔFS ΔPCS t k root
          s.1.1.1 hσ _ v hv
        exact ⟨R', hR', _, ⟨v, hv', rfl⟩, rfl⟩
      · exact ⟨R₀, hσ, w, by simpa [acdIDHdrHopStep, hg] using hw, rfl⟩
    | deliver p h ad c => exact ⟨R₀, hσ, w, by simpa [acdIDHdrHopStep] using hw, rfl⟩
  · exact ⟨R₀, hσ, w, by simpa [hs] using hw, rfl⟩

/-- The invariant of the states of the hop games over `acdIDHdrSM` at the start value `pub₀`:
the invariant `ACDInv` of the base state at some root KDF, and the invariant `ACDIDHdrInv` of
the joined state at some cuts. -/
structure ACDIDHdrHopInv (C : CKADef Sc Msg Key) (J : Sc → Sc → Prop) (G : PRGDef Sa (Kt × Sa))
    (pub₀ : Msg → Msg) (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt) : Prop where
  /-- The invariant of the base state at some root KDF. -/
  base : ∃ R : PRGDef (RK × Key) (RK × Sa), ACDInv C R J s.1.1.1
  /-- The invariant of the joined state at some cuts. -/
  book : ∃ cut : CKAParty → ℕ → Option ℕ, ACDIDHdrInv G pub₀ cut (acdIDEmb s).1

/-- The truncated oracle with decryption from the log over `acdIDHdrSM` keeps the invariant
`ACDIDHdrInv`, at some cuts. -/
theorem acdIDHdr_inv_trunc (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg) (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (cut : CKAParty → ℕ → Option ℕ)
    (s : (SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt) (Msg × ℕ) ×
      SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct) × Bool) (hs : ACDIDHdrInv G pub₀ cut s.1)
    (d : SMIDQuery W (ACDHdr Msg) Ct) (w)
    (hw : w ∈ (smIDTruncOracle (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored) ΔFS ΔPCS
      t false (fun _ => true) k s d).support) :
    ∃ cut' : CKAParty → ℕ → Option ℕ, ACDIDHdrInv G pub₀ cut' w.2.1 := by
  simp only [smIDTruncOracle] at hw
  split at hw
  · simp only [smIDFlagOracle, PMF.support_map, Set.mem_image] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    obtain ⟨cut', h, -⟩ := acdIDHdr_inv_step C R G D hdrAD pub₀ pnOk cut maxSkip maxStored ΔFS
      ΔPCS t false s.1 d hs y hy
    exact ⟨cut', h⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨cut, hs⟩

set_option linter.unusedFintypeInType false in
/-- **The hop oracle over `acdIDHdrSM` at any root step keeps the invariant of the hop states**,
when the CKA is correct along `J` and the skip check `pnOk` is read through `pnX`. -/
theorem acdIDHdrHopOracle_hopInv (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg) (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      pnOk (x.withBase b) = pnX x) (maxSkip maxStored : ℕ) {J : Sc → Sc → Prop}
    (hJ : CKACorrect C J) (ΔFS ΔPCS t k : ℕ)
    (root : RK → Key → PMF (RK × Sa)) (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt)
    (hs : ACDIDHdrHopInv C J G pub₀ s) (d : SMIDQuery W (ACDHdr Msg) Ct) :
    ∀ z ∈ (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root s d).support,
      ACDIDHdrHopInv C J G pub₀ z.2 := by
  intro z hz
  obtain ⟨R₀, h₀⟩ := hs.base
  obtain ⟨cut, hc⟩ := hs.book
  obtain ⟨R', hR', hz'⟩ := acdIDHdrHopOracle_support_real C R R₀ G D hdrAD pnX maxSkip maxStored
    ΔFS ΔPCS t k root s h₀ d z hz
  refine ⟨⟨R', acdIDHdrHop_acdInv C R' G D hdrAD pnX maxSkip maxStored hJ ΔFS ΔPCS t k s hR' d z
    hz'⟩, ?_⟩
  have hm : Prod.map id acdIDEmb z ∈ ((smIDTruncOracle (acdIDHdrSM C R' G D hdrAD pub₀ pnOk
      maxSkip maxStored) ΔFS ΔPCS t false (fun _ => true) k (acdIDEmb s) d).map
        (acdIDCut ΔFS ΔPCS k)).support := by
    rw [← acdIDHdrHop_step C R' G D hdrAD pub₀ pnOk pnX hpn maxSkip maxStored J ΔFS ΔPCS t k s
      hR' d, PMF.support_map]
    exact ⟨z, hz', rfl⟩
  rw [PMF.support_map] at hm
  obtain ⟨w, hw, hwz⟩ := hm
  have h2 : (acdIDCut ΔFS ΔPCS k w).2 = w.2 := by
    unfold acdIDCut
    split <;> rfl
  have he : acdIDEmb z.2 = w.2 := by
    rw [← h2, hwz]
    rfl
  rw [he]
  exact acdIDHdr_inv_trunc C R' G D hdrAD pub₀ pnOk maxSkip maxStored ΔFS ΔPCS t k cut _ hc d w
    hw

omit [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [DecidableEq Msg]
  [DecidableEq W] [DecidableEq Ct] in
/-- The invariant of the hop states over `acdIDHdrSM` holds at the initial state, for initial
CKA states related by `J`. -/
theorem acdIDHdrHopInv_init (C : CKADef Sc Msg Key) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (pub₀ : Msg → Msg) {J : Sc → Sc → Prop} (i : Msg × Sc × Sc)
    (hi : J i.2.1 i.2.2) (rk : RK) :
    ACDIDHdrHopInv C J G pub₀ ((((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)),
      false) : ACDIDHopSt Sc Msg RK Sa W Ct Kt) := by
  refine ⟨⟨R, acdInv_smInit C R i hi rk⟩, ⟨fun _ _ => none, ?_⟩⟩
  have he : (acdIDEmb ((((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)), false) :
      ACDIDHopSt Sc Msg RK Sa W Ct Kt)).1 =
      (SMSchemeSt.init ((i.1, 0),
        (⟨⟨i.2.1, rk, none, none⟩, (pub₀ i.1, 0), 0, 0, 0, 0, [], []⟩ : ACDIDSt Sc RK Sa Msg Kt),
        (⟨⟨i.2.2, rk, none, none⟩, (pub₀ i.1, 0), 0, 0, 0, 0, [], []⟩ :
          ACDIDSt Sc RK Sa Msg Kt)), SMIDAux.init (i.1, 0)) := by
    simp only [acdIDEmb, Prod.mk.injEq, and_true]
    refine SMSchemeSt.ext_of (funext fun q => ?_) rfl rfl rfl
    cases q <;> rfl
  rw [he]
  exact acdIDHdr_inv_init G pub₀ (fun _ _ => none)
    (i.1, ⟨i.2.1, rk, none, none⟩, ⟨i.2.2, rk, none, none⟩)

omit [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [DecidableEq Msg]
  [DecidableEq W] [DecidableEq Ct] in
/-- **Under the restricted corruption gate the store holds keys of the receiving epoch only**,
on a state of the invariant `ACDIDHdrInv`. -/
theorem ACDIDHdrInv.store_epoch_of_storeClear {G : PRGDef Sa (Kt × Sa)} {pub₀ : Msg → Msg}
    {cut : CKAParty → ℕ → Option ℕ}
    {s : SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt) (Msg × ℕ) × SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct}
    (hs : ACDIDHdrInv G pub₀ cut s) (p : CKAParty)
    (hc : s.2.storeClear (ckaShadow s.1.ck) p = true) :
    ∀ el ∈ (s.1.ck.st p).store, el.1 = smRecvEpoch (ckaShadow s.1.ck) p := by
  intro el hel
  obtain ⟨l, hl, hq0, ht⟩ := ((hs.party p).sound el hel).1
  have hq := acdQual_of_acdQualAt hq0
  have hc' := List.all_eq_true.1 hc l hl
  have her := (hs.party p).er
  simp only [acdQual, acdTag, ACDIDSt.tag, Prod.mk.injEq] at hq ht
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc'
  rw [her] at hq
  grind

omit [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [DecidableEq Msg]
  [DecidableEq W] [DecidableEq Ct] in
/-- **An answered corruption with the epoch `k` outside its window finds no key of the epoch
`k` in the store**, on a state of the invariant `ACDIDHdrInv`, with `2 ≤ ΔFS` and
`1 ≤ ΔPCS`. -/
theorem ACDIDHdrInv.store_ne_of_allowCorr {G : PRGDef Sa (Kt × Sa)} {pub₀ : Msg → Msg}
    {cut : CKAParty → ℕ → Option ℕ} {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS) (k : ℕ)
    {s : SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt) (Msg × ℕ) × SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct}
    (hs : ACDIDHdrInv G pub₀ cut s) (p : CKAParty)
    (hc : s.2.storeClear (ckaShadow s.1.ck) p = true)
    (hk : ckaAllowCorr ΔFS ΔPCS k (ckaShadow s.1.ck) p = true) :
    ∀ el ∈ (s.1.ck.st p).store, el.1 ≠ k := by
  intro el hel hek
  have he := ACDIDHdrInv.store_epoch_of_storeClear hs p hc el hel
  have hw : ckaAllowCorr ΔFS ΔPCS k (ckaShadow s.1.ck) p = false := by
    refine not_allowCorr_of_window hFS hPCS ?_ ?_ <;>
      simp only [smRecvEpoch] at he <;> split at he <;> omega
  rw [hw] at hk
  exact absurd hk (by decide)

omit [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [DecidableEq W]
  [DecidableEq Ct] in
/-- **A successful key lookup is at an undelivered position**, on a state of the invariant
`ACDIDHdrInv`: the public value of the header resolves to an epoch `e` of the game, and every
logged message at the epoch `e` and the position of the header is undelivered. -/
theorem ACDIDHdrInv.undelivered_of_rkey {G : PRGDef Sa (Kt × Sa)} {pub₀ : Msg → Msg}
    {cut : CKAParty → ℕ → Option ℕ} (maxSkip maxStored : ℕ)
    {s : SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt) (Msg × ℕ) × SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct}
    (hs : ACDIDHdrInv G pub₀ cut s) (p : CKAParty) (h : ACDHdr Msg)
    (y : ACDIDSt Sc RK Sa Msg Kt × Kt)
    (hy : acdIDRKey G maxSkip maxStored (s.1.ck.st p) h = some y) :
    ∃ e, s.2.epochOf (ckaShadow s.1.ck) p h.1 = some e ∧
      ∀ l ∈ s.2.log, acdTag l = (e, h.2) → l.delivered = false := by
  have hp := hs.party p
  unfold acdIDRKey at hy
  split at hy
  · simp at hy
  · rename_i q hq
    rw [hp.rpubs] at hq
    obtain ⟨he, -⟩ := acdRPubs_find_epochOf s.2 (ckaShadow s.1.ck) p h.1
      (ACDIDInvAt.pubs_sorted hs) q hq
    refine ⟨q.1, he, fun l hl ht => ?_⟩
    simp only [acdTag, Prod.mk.injEq] at ht
    split_ifs at hy with h1 h2
    · by_contra hd
      have := acdNr_gt s.2.log _ l hl (by simpa using hd) (ht.1.trans h1.1)
      rw [← hp.nr] at this
      omega
    · obtain ⟨el, hel, -⟩ := Option.map_eq_some_iff.1 hy
      have hmem := List.mem_of_find?_eq_some hel
      have htag : ACDIDSt.tag el = (q.1, h.2) := by
        simpa using List.find?_some hel
      obtain ⟨l', hl', hq', ht'⟩ := (hp.sound el hmem).1
      have hll : l = l' :=
        List.inj_on_of_nodup_map hs.log_nodup hl hl' (by rw [ht', htag]; simp [acdTag, ht])
      subst hll
      have hq'' := acdQual_of_acdQualAt hq'
      simp only [acdQual, Bool.and_eq_true, Bool.not_eq_true'] at hq''
      exact hq''.1.1.1

variable [Fintype Sa] [Nonempty Sa]

omit [Inhabited Msg] in
/-- **Eager sampling of the root output at the epoch `k`** in the hop oracle over `acdIDHdrSM`:
the run with a uniform root output at the epoch `k` is the run with the root output drawn in
advance. -/
theorem acdIDHdrHop_run_eager_unif (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) {α : Type}
    (A : OracleAdv (SMIDQuery W (ACDHdr Msg) Ct) (ACDIDAns Sc Msg RK Sa W Ct Kt) α)
    (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt) :
    OracleAdv.run (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k unifRoot)
        A s =
      (PMF.uniformFintype (RK × Sa)).bind fun y =>
        OracleAdv.run (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
          (constRoot (Key := Key) y)) A s := by
  refine OracleAdv.run_eq_bind_eager _ _ (PMF.uniformFintype (RK × Sa)) (acdIDRootCrit ΔFS ΔPCS k)
    ?_ ?_ (fun s => smOpened k s.1.1.1) ?_ ?_ ?_ A s
  · intro s d hc
    cases d with
    | sm q =>
      simp only [acdIDRootCrit, Bool.and_eq_true] at hc
      obtain ⟨⟨hs, hg⟩, hq⟩ := hc
      cases q with
      | ratchet p =>
        have hroot : ∀ rk I, (unifRoot rk I : PMF (RK × Sa)) =
            (PMF.uniformFintype (RK × Sa)).bind fun v => constRoot (Key := Key) v rk I :=
          fun _ _ => (PMF.bind_pure _).symm
        simp only [smCrit, Bool.and_eq_true] at hq
        have h : smOracleOfAt C R G D ΔFS ΔPCS t k false unifRoot
            s.1.1.1 (acdIDHdrBaseQuery hdrAD s.1.1.2 (.ratchet p)) =
            (PMF.uniformFintype (RK × Sa)).bind fun v =>
              smOracleOfAt C R G D ΔFS ΔPCS t k false (constRoot v)
                s.1.1.1 (acdIDHdrBaseQuery hdrAD s.1.1.2 (.ratchet p)) := by
          simp only [acdIDHdrBaseQuery, smOracleOfAt, smOracleOf, hq.1, hq.2,
            ite_true, hroot, PMF.bind_bind]
          exact PMF.bind_comm _ _ _
        simp only [acdIDHdrHopOracle, hs, ite_true,
          acdIDHdrHopStep_sm C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k _ s _ hg, h,
          PMF.map_bind]
      | _ => simp [smCrit] at hq
    | deliver p h ad c => simp [acdIDRootCrit] at hc
  · intro v s d hc
    exact acdIDHdrHopOracle_root_congr C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k _ _ s d
      hc
  · intro v s d hc x hx
    exact acdIDHdrHopOracle_opened_of_crit C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k _ s
      d hc x hx
  · intro s d hs x hx
    exact acdIDHdrHopOracle_opened C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k _ s d hs x hx
  · intro s d hs
    cases d with
    | sm q => simp [acdIDRootCrit, smCrit_of_opened k s.1.1.1 hs q]
    | deliver p h ad c => rfl

end HopInv

/-! ## The bookkeeping with the chain of the epoch `k` held elsewhere -/

section FixKeys

variable {Msg Sa W Kt : Type}

/-- The receive of a party with the chain `sa` of the epoch `k` in the bookkeeping, at the
result `ok` of the skip check. -/
theorem acdIDFixSt_recvXHdr (G : PRGDef Sa (Kt × Sa)) (k : ℕ) (sa : Sa) (ok : Bool)
    (x : ACDIDSt Unit Unit Sa Msg Kt) (rS rR : Option Sa)
    (hR : 1 ≤ x.er → (x.er = k → rR = some sa ∧ rS.isSome) ∧ (x.er ≠ k → rS = rR))
    (T : Msg × ℕ) :
    acdIDFixSt G k sa (x.recvXHdr G ok rS T) =
      acdIDNormSt ((acdIDFixSt G k sa x).recvXHdr G ok rR T) := by
  simp only [ACDIDSt.recvXHdr, acdIDFixSt, acdIDNormSt, List.map_append, ACDIDSt.mk.injEq,
    true_and]
  by_cases h0 : x.er = 0
  · simp [h0]
  · obtain ⟨h1, h2⟩ := hR (by omega)
    cases ok
    · simp [h0]
    · by_cases hk : x.er = k
      · obtain ⟨hr, hs⟩ := h1 hk
        obtain ⟨sa', hsa'⟩ := Option.isSome_iff_exists.1 hs
        subst hk
        simp [h0, hr, hsa', acdIDFixEl_skipKeys]
      · rw [h2 hk]
        cases rR <;> simp [h0, acdIDFixEl_skipKeys, hk]

/-- **The bookkeeping update of the header-aware construction with the chain of the epoch `k`
held elsewhere.** With receiving chains `rS` that agree with `rR` outside the receiving epoch
`k`, `rR` the chain `sa` at the receiving epoch `k`, and a skip check `pnX` that does not see
`acdIDFixSt`, the update of the bookkeeping commutes with `acdIDFixX`. -/
theorem acdIDHdrXUpd_fixX {Sc RK Ct : Type} (G : PRGDef Sa (Kt × Sa)) (k : ℕ) (sa : Sa)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (hF : ∀ x n, pnX (acdIDFixSt G k sa x) n = pnX x n)
    (rS rR : CKAParty → Option Sa) (sh : CKAGameSt Unit Unit) (T₀ : Msg) (X : ACDIDX Sa Msg Kt)
    (hR : ∀ p, 1 ≤ (X.1 p).er → ((X.1 p).er = k → rR p = some sa ∧ (rS p).isSome) ∧
      ((X.1 p).er ≠ k → rS p = rR p))
    (q : SMQuery W) (a : SMAns Sc Msg RK Sa Ct) :
    acdIDFixX G k sa (acdIDHdrXUpd G pnX rS sh T₀ X q a) =
      acdIDNormX (acdIDHdrXUpd G pnX rR sh T₀ (acdIDFixX G k sa X) q a) := by
  cases q with
  | ratchet p =>
    cases a <;> simp only [acdIDHdrXUpd, acdIDFixX, acdIDNormX] <;>
      refine Prod.ext (funext fun p' => ?_) rfl <;>
      by_cases hp : p' = p <;> simp [hp, acdIDFixSt, acdIDNormSt]
  | recv p =>
    simp only [acdIDHdrXUpd]
    split_ifs
    · refine Prod.ext (funext fun p' => ?_) rfl
      by_cases hp : p' = p
      · subst hp
        simpa [acdIDFixX, acdIDNormX, hF] using acdIDFixSt_recvXHdr G k sa (pnX (X.1 p') X.2)
          (X.1 p') (rS p') (rR p') (hR p') (T₀, X.2)
      · simp [acdIDFixX, acdIDNormX, hp, acdIDFixSt, acdIDNormSt]
    · refine Prod.ext (funext fun p' => ?_) rfl
      simp [acdIDFixX, acdIDNormX, acdIDFixSt, acdIDNormSt]
  | send p m =>
    cases a <;> simp only [acdIDHdrXUpd, acdIDFixX, acdIDNormX] <;>
      refine Prod.ext (funext fun p' => ?_) rfl <;>
      by_cases hp : p' = p <;> simp [hp, acdIDFixSt, acdIDNormSt]
  | chall p m =>
    cases a <;> simp only [acdIDHdrXUpd, acdIDFixX, acdIDNormX] <;>
      refine Prod.ext (funext fun p' => ?_) rfl <;>
      by_cases hp : p' = p <;> simp [hp, acdIDFixSt, acdIDNormSt]
  | corrupt p =>
    simp only [acdIDHdrXUpd, acdIDFixX, acdIDNormX]
    refine Prod.ext (funext fun p' => ?_) rfl
    simp [acdIDFixSt, acdIDNormSt]

/-- A skip check read through `pnX` on the bookkeeping does not see the base state. -/
theorem pnX_normSt {Sc RK : Type} (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      pnOk (x.withBase b) = pnX x) (b : SMPartySt Sc RK Sa) (x : ACDIDSt Unit Unit Sa Msg Kt)
    (n : ℕ) : pnX (acdIDNormSt x) n = pnX x n := by
  rw [← hpn (acdIDNormSt x) b, ← hpn x b]
  rfl

/-- The update of the bookkeeping of the header-aware construction does not see the base
states, for a skip check `pnX` that does not see them. -/
theorem acdIDHdrXUpd_normX {Sc RK Ct : Type} (G : PRGDef Sa (Kt × Sa))
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (hN : ∀ x n, pnX (acdIDNormSt x) n = pnX x n) (rcv : CKAParty → Option Sa)
    (sh : CKAGameSt Unit Unit) (T₀ : Msg) (X : ACDIDX Sa Msg Kt) (q : SMQuery W)
    (a : SMAns Sc Msg RK Sa Ct) :
    acdIDNormX (acdIDHdrXUpd G pnX rcv sh T₀ (acdIDNormX X) q a) =
      acdIDNormX (acdIDHdrXUpd G pnX rcv sh T₀ X q a) := by
  cases q with
  | recv p =>
    simp only [acdIDHdrXUpd]
    split_ifs
    · refine Prod.ext (funext fun p' => ?_) rfl
      by_cases hp : p' = p
      · subst hp
        simp only [acdIDNormX, Function.update_self, hN]
        rfl
      · simp [acdIDNormX, hp, acdIDNormSt]
    · rfl
  | ratchet p =>
    cases a <;> simp only [acdIDHdrXUpd, acdIDNormX] <;>
      refine Prod.ext (funext fun p' => ?_) rfl <;>
      by_cases hp : p' = p <;> simp [hp, acdIDNormSt]
  | send p m =>
    cases a <;> simp only [acdIDHdrXUpd, acdIDNormX] <;>
      refine Prod.ext (funext fun p' => ?_) rfl <;>
      by_cases hp : p' = p <;> simp [hp, acdIDNormSt]
  | chall p m =>
    cases a <;> simp only [acdIDHdrXUpd, acdIDNormX] <;>
      refine Prod.ext (funext fun p' => ?_) rfl <;>
      by_cases hp : p' = p <;> simp [hp, acdIDNormSt]
  | corrupt p => rfl

end FixKeys

/-! ## Deliveries of the header-aware construction with the chain of the epoch `k` held
elsewhere -/

section FixDeliver

variable {Msg Sa W Ct AD Kt : Type} [SampleableType W] [SampleableType Ct] [DecidableEq Msg]
  [DecidableEq W] [DecidableEq Ct]

omit [SampleableType Ct] in
/-- **The delivery of the header-aware construction with the chain of the epoch `k` held
elsewhere.** With the hypotheses of `acdIDRKey_fix` at party `p`, the delivery at the
bookkeeping `acdIDFixSt` with the receiving chains `rR` and at the bookkeeping with the
receiving chains `rS` have the same answer, the same bookkeeping of the game, the same success
at the epoch `k`, and party states that agree up to `acdIDNormSt` and `acdIDFixSt`. -/
theorem acdIDHdrDeliver_fix (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (maxSkip maxStored ΔFS ΔPCS k : ℕ) (sa : Sa)
    (rS rR : CKAParty → Option Sa) (sh : CKAGameSt Unit Unit)
    (X : CKAParty → ACDIDSt Unit Unit Sa Msg Kt) (x : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct)
    (p : CKAParty) (h : ACDHdr Msg) (ad : W) (c : Ct)
    (hR : 1 ≤ (X p).er → ((X p).er = k → rR p = some sa ∧ (rS p).isSome) ∧
      ((X p).er ≠ k → rS p = rR p))
    (hpub : ∀ q ∈ (X p).rpubs, 1 ≤ q.1) :
    (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k rR sh
        (fun q => acdIDFixSt G k sa (X q)) x p h ad c).1 =
      (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k rS sh X x p h ad c).1 ∧
    (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k rR sh
        (fun q => acdIDFixSt G k sa (X q)) x p h ad c).2.1.2 =
      (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k rS sh X x p h ad c).2.1.2 ∧
    (fun q => acdIDNormSt ((acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k rR sh
        (fun q => acdIDFixSt G k sa (X q)) x p h ad c).2.1.1 q)) =
      (fun q => acdIDFixSt G k sa
        ((acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k rS sh X x p h ad c).2.1.1 q)) ∧
    acdIDDlvHit G maxSkip maxStored ΔFS ΔPCS k rR sh (fun q => acdIDFixSt G k sa (X q)) x p h =
      acdIDDlvHit G maxSkip maxStored ΔFS ΔPCS k rS sh X x p h := by
  have hk := (acdIDRKey_fix G maxSkip maxStored k sa (X p) (rS p) (rR p) hR hpub h).1
  have hrs : acdIDRcvSt rR (fun q => acdIDFixSt G k sa (X q)) p =
      (acdIDFixSt G k sa (X p)).withBase ⟨(), (), none, rR p⟩ := rfl
  have hss : acdIDRcvSt rS X p = (X p).withBase ⟨(), (), none, rS p⟩ := rfl
  have hfix : ∀ q, acdIDNormSt (acdIDFixSt G k sa (X q)) = acdIDFixSt G k sa (X q) :=
    fun _ => rfl
  simp only [acdIDHdrDeliver, acdIDDlvHit, hrs, hss]
  cases he : x.epochOf sh p h.1 with
  | none => simp [hfix]
  | some e =>
    simp only
    by_cases hsafe : x.safe ΔFS ΔPCS p e h.2 = true
    · simp only [hsafe, ite_true, Bool.and_true]
      cases hR' : acdIDRKey G maxSkip maxStored ((acdIDFixSt G k sa (X p)).withBase
          ⟨(), (), none, rR p⟩) h with
      | none =>
        rw [hR'] at hk
        cases hS' : acdIDRKey G maxSkip maxStored ((X p).withBase ⟨(), (), none, rS p⟩) h with
        | none => simp [hfix]
        | some y => rw [hS'] at hk; simp at hk
      | some y =>
        rw [hR'] at hk
        cases hS' : acdIDRKey G maxSkip maxStored ((X p).withBase ⟨(), (), none, rS p⟩) h with
        | none => rw [hS'] at hk; simp at hk
        | some y' =>
          rw [hS'] at hk
          simp only [Option.map_some, Option.some.injEq] at hk
          refine ⟨rfl, ?_, ?_, rfl⟩
          · cases x.findEntry e h ad c <;> rfl
          · cases x.findEntry e h ad c
            · simp [hfix]
            · funext q
              by_cases hq : q = p
              · subst hq
                simp [hk]
              · simp [hq, hfix]
    · simp [hsafe, hfix]

omit [SampleableType Ct] in
/-- **The flag of a forgery of the header-aware construction with the chain of the epoch `k`
held elsewhere.** With the hypotheses of `acdIDHdrDeliver_fix`, and when the public values of
party `p` resolve to the epochs of the game, the flag of the delivery at the bookkeeping
`acdIDFixSt` with the receiving chains `rR` is raised exactly at a successful delivery into the
epoch `k` whose decryption under the key of the chain `sa`, at the associated data
`hdrAD ad h`, differs from the answer from the log. -/
theorem acdIDHdrDeliver_fix_flag (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (maxSkip maxStored ΔFS ΔPCS k : ℕ) (sa : Sa)
    (rS rR : CKAParty → Option Sa) (sh : CKAGameSt Unit Unit)
    (X : CKAParty → ACDIDSt Unit Unit Sa Msg Kt) (x : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct)
    (p : CKAParty) (h : ACDHdr Msg) (ad : W) (c : Ct)
    (hR : 1 ≤ (X p).er → ((X p).er = k → rR p = some sa ∧ (rS p).isSome) ∧
      ((X p).er ≠ k → rS p = rR p))
    (hpub : ∀ q ∈ (X p).rpubs, 1 ≤ q.1)
    (hep : ∀ q, (X p).rpubs.find? (fun q => decide (q.2 = h.1)) = some q →
      x.epochOf sh p h.1 = some q.1) :
    (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k rR sh
        (fun q => acdIDFixSt G k sa (X q)) x p h ad c).2.2 =
      (acdIDDlvHit G maxSkip maxStored ΔFS ΔPCS k rS sh X x p h &&
        (D.decrypt (chainKey G sa h.2) c (hdrAD ad h) !=
          (x.findEntry k h ad c).map SMIDLogEntry.pt)) := by
  rw [← (acdIDHdrDeliver_fix G D hdrAD maxSkip maxStored ΔFS ΔPCS k sa rS rR sh X x p h ad c hR
    hpub).2.2.2]
  have hkey := (acdIDRKey_fix G maxSkip maxStored k sa (X p) (rS p) (rR p) hR hpub h).2
  have hrs : acdIDRcvSt rR (fun q => acdIDFixSt G k sa (X q)) p =
      (acdIDFixSt G k sa (X p)).withBase ⟨(), (), none, rR p⟩ := rfl
  simp only [acdIDHdrDeliver, acdIDDlvHit, hrs]
  cases he : x.epochOf sh p h.1 with
  | none => rfl
  | some e =>
    simp only
    by_cases hsafe : x.safe ΔFS ΔPCS p e h.2 = true
    · simp only [hsafe, ite_true, Bool.and_true]
      cases hR' : acdIDRKey G maxSkip maxStored ((acdIDFixSt G k sa (X p)).withBase
          ⟨(), (), none, rR p⟩) h with
      | none => simp
      | some y =>
        by_cases hek : e = k
        · subst hek
          cases hf : (X p).rpubs.find? (fun q => decide (q.2 = h.1)) with
          | none =>
            exfalso
            simp [acdIDRKey, ACDIDSt.withBase, acdIDFixSt, hf] at hR'
          | some q =>
            have hq : q.1 = e := Option.some.inj ((hep q hf).symm.trans he)
            simp [hkey y hR' q hf hq]
        · simp [hek]
    · simp [hsafe]

omit [SampleableType Ct] in
/-- The delivery of the header-aware construction does not see the base states of the
bookkeeping. -/
theorem acdIDHdrDeliver_normX (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (rcv : CKAParty → Option Sa) (sh : CKAGameSt Unit Unit)
    (X : CKAParty → ACDIDSt Unit Unit Sa Msg Kt) (x : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct)
    (p : CKAParty) (h : ACDHdr Msg) (ad : W) (c : Ct) :
    (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k rcv sh (fun q => acdIDNormSt (X q))
        x p h ad c).1 =
      (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k rcv sh X x p h ad c).1 ∧
    (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k rcv sh (fun q => acdIDNormSt (X q))
        x p h ad c).2.1.2 =
      (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k rcv sh X x p h ad c).2.1.2 ∧
    (fun q => acdIDNormSt ((acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k rcv sh
        (fun q => acdIDNormSt (X q)) x p h ad c).2.1.1 q)) =
      (fun q => acdIDNormSt
        ((acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k rcv sh X x p h ad c).2.1.1 q)) ∧
    (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k rcv sh (fun q => acdIDNormSt (X q))
        x p h ad c).2.2 =
      (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k rcv sh X x p h ad c).2.2 := by
  have hr : acdIDRcvSt rcv (fun q => acdIDNormSt (X q)) p = acdIDRcvSt rcv X p := rfl
  simp only [acdIDHdrDeliver, hr]
  cases x.epochOf sh p h.1 with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some e =>
    simp only
    split_ifs
    · cases acdIDRKey G maxSkip maxStored (acdIDRcvSt rcv X p) h with
      | none => exact ⟨rfl, rfl, rfl, rfl⟩
      | some y =>
        cases x.findEntry e h ad c with
        | none => exact ⟨rfl, rfl, rfl, rfl⟩
        | some l =>
          refine ⟨rfl, rfl, funext fun q => ?_, rfl⟩
          by_cases hq : q = p <;> simp [hq, acdIDNormSt]
    · exact ⟨rfl, rfl, rfl, rfl⟩

end FixDeliver

/-! ## The hop oracle over `acdIDHdrSM` with the trivial base states -/

section NormHop

variable {Sc Msg Key Rand RK Sa W Ct AD Kt : Type} [Fintype Rand] [Nonempty Rand] [SampleableType W]
  [SampleableType Ct] [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct]

/-- **The hop oracle over `acdIDHdrSM` does not see the base states of the bookkeeping**, for a
skip check `pnX` that does not see them: its calls at a state and at the state with the trivial
base states agree up to `acdIDNormHop`. -/
theorem acdIDHdrHopOracle_normHop (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (hN : ∀ x n, pnX (acdIDNormSt x) n = pnX x n) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (root : RK → Key → PMF (RK × Sa)) (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt)
    (d : SMIDQuery W (ACDHdr Msg) Ct) :
    (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root s d).map
        (Prod.map id acdIDNormHop) =
      (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root (acdIDNormHop s)
        d).map (Prod.map id acdIDNormHop) := by
  have hcut : (Prod.map id acdIDNormHop ∘ acdIDCut ΔFS ΔPCS k :
      ACDIDAns Sc Msg RK Sa W Ct Kt × ACDIDHopSt Sc Msg RK Sa W Ct Kt → _) =
      acdIDCut ΔFS ΔPCS k ∘ Prod.map id acdIDNormHop := by
    funext y
    by_cases hy : y.2.1.2.epochSafe ΔFS ΔPCS k = false <;>
      simp [acdIDCut, hy, acdIDNormHop]
  simp only [acdIDHdrHopOracle, PMF.map_comp, hcut]
  rw [← PMF.map_comp, ← PMF.map_comp]
  congr 1
  obtain ⟨⟨⟨σ, X⟩, x⟩, b⟩ := s
  have hNh : acdIDNormHop ((((σ, X), x), b) : ACDIDHopSt Sc Msg RK Sa W Ct Kt) =
      (((σ, acdIDNormX X), x), b) := rfl
  rw [hNh]
  by_cases hs : x.epochSafe ΔFS ΔPCS k = true
  · simp only [hs, ite_true]
    cases d with
    | sm q =>
      by_cases hg : smIDGate x (ckaShadow σ.ck) q = true
      · simp only [acdIDHdrHopStep, hg, ite_true, PMF.map_comp]
        have hq : acdIDHdrBaseQuery hdrAD (acdIDNormX X) q = acdIDHdrBaseQuery hdrAD X q := by
          cases q <;> rfl
        rw [hq]
        congr 1
        funext y
        have hX : ∀ p, (acdIDNormX X).1 p = acdIDNormSt (X.1 p) := fun _ => rfl
        simp only [Function.comp_def, Prod.map, id, acdIDNormHop, acdIDHdrSmF, hX,
          acdIDAns_normSt, acdIDHdrXUpd_normX G pnX hN]
        rfl
      · simp [acdIDHdrHopStep, hg, PMF.pure_map, acdIDNormHop, acdIDNormX, acdIDNormSt]
    | deliver p h ad c =>
      obtain ⟨h1, h2, h3, h4⟩ := acdIDHdrDeliver_normX G D hdrAD maxSkip maxStored ΔFS ΔPCS k
        σ.loc.rcv (ckaShadow σ.ck) X.1 x p h ad c
      simp only [acdIDHdrHopStep, acdIDHdrDlvF, PMF.pure_map, Prod.map, id, acdIDNormHop,
        acdIDNormX]
      simp only [h1, h2, h4]
      rw [h3]
  · simp [hs, PMF.pure_map, acdIDNormHop, acdIDNormX, acdIDNormSt]

end NormHop

/-! ## The FS-AEAD integrity reduction over `acdIDHdrSM` -/

section IntRed

variable {Sc Msg Key Rand RK Sa W Ct AD Kt : Type} [Fintype Rand] [Nonempty Rand] [SampleableType W]
  [SampleableType Ct] [Fintype RK] [Nonempty RK] [Inhabited Msg] [DecidableEq Msg]
  [DecidableEq W] [DecidableEq Ct] [DecidableEq AD]

/-- The answer and the state of the simulator of the integrity hop over `acdIDHdrSM` after the
query `q` of the corruption game, answered by `y` by the simulator of the base. -/
def acdIDHdrFSSmF (G : PRGDef Sa (Kt × Sa)) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (sa₀ : Sa) (s : ACDIDFSSt Sc Msg RK Sa W Ct Kt) (q : SMQuery W)
    (y : SMAns Sc Msg RK Sa Ct × FSSim Sc Msg RK Sa) :
    ACDIDAns Sc Msg RK Sa W Ct Kt × ACDIDFSSt Sc Msg RK Sa W Ct Kt :=
  (.sm ((acdIDAns (s.1.1.2.1 q.party) y.1).withHdr (acdIDHdr s.1.1.2 q.party)),
    (((y.2, acdIDHdrXUpd G pnX (fsSimRcv sa₀ s.1.1.1) (ckaShadow s.1.1.1.s.ck)
        s.1.1.1.s.ck.msg s.1.1.2 q y.1),
      s.1.2.upd Prod.snd (ckaShadow s.1.1.1.s.ck) q
        ((acdIDAns (s.1.1.2.1 q.party) y.1).withHdr (acdIDHdr s.1.1.2 q.party))), s.2))

/-- **The simulator of the FS-AEAD integrity hop of the forgery event at the epoch `k`** over
`acdIDHdrSM`, with the challenge epoch `t`, the root key `rkS` of the epoch `k` and a value
`sa₀` in place of the chain of the epoch `k`. A query of the corruption game through the gate
is answered by the simulator `smAuthFSImplAt` of the base, against the FS-AEAD integrity game
of `G` and `D`, which holds the chain of the epoch `k`; a delivery into the epoch `k` with a
successful key lookup asks its decryption, with the associated data `hdrAD ad h`, to the `dec`
oracle and raises the flag of a forgery when the answer differs from the answer from the
log. -/
noncomputable def acdIDHdrFSImpl (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (rkS : RK) (sa₀ : Sa)
    (s : ACDIDFSSt Sc Msg RK Sa W Ct Kt) (d : SMIDQuery W (ACDHdr Msg) Ct) :
    OracleAdv (FSIntQuery W Ct AD) (FSIntAns Sa Ct W)
      (ACDIDAns Sc Msg RK Sa W Ct Kt × ACDIDFSSt Sc Msg RK Sa W Ct Kt) :=
  if s.1.2.epochSafe ΔFS ΔPCS k then
    match d with
    | .sm q =>
      if smIDGate s.1.2 (ckaShadow s.1.1.1.s.ck) q then
        (smAuthFSImplAt C R G D ΔFS ΔPCS t k rkS s.1.1.1
          (acdIDHdrBaseQuery hdrAD s.1.1.2 q)).bind fun y =>
            .ret (acdIDCut ΔFS ΔPCS k (acdIDHdrFSSmF G pnX sa₀ s q y))
      else .ret (.sm .none, s)
    | .deliver p h ad c =>
      if acdIDDlvHit G maxSkip maxStored ΔFS ΔPCS k (fsSimRcv sa₀ s.1.1.1)
          (ckaShadow s.1.1.1.s.ck) s.1.1.2.1 s.1.2 p h then
        .query (.dec h.2 (hdrAD ad h) c) fun a =>
          .ret (acdIDCut ΔFS ΔPCS k (acdIDFSDlvOf s (acdIDHdrDeliver G D hdrAD maxSkip maxStored
            ΔFS ΔPCS k (fsSimRcv sa₀ s.1.1.1) (ckaShadow s.1.1.1.s.ck) s.1.1.2.1 s.1.2 p h ad c)
            (fsIntDecOf a != (s.1.2.findEntry k h ad c).map SMIDLogEntry.pt)))
      else
        .ret (acdIDCut ΔFS ΔPCS k (acdIDFSDlvOf s (acdIDHdrDeliver G D hdrAD maxSkip maxStored
          ΔFS ΔPCS k (fsSimRcv sa₀ s.1.1.1) (ckaShadow s.1.1.1.s.ck) s.1.1.2.1 s.1.2 p h ad c)
          false))
  else .ret (.dec none, s)

/-- The initial state of the simulator of the integrity hop over `acdIDHdrSM` at the start
value `pub₀`. -/
def acdIDHdrFSInit (pub₀ : Msg → Msg) (i : Msg × Sc × Sc) (rk : RK) :
    ACDIDFSSt Sc Msg RK Sa W Ct Kt :=
  (((⟨smInit i rk, fun _ => false, fun _ => false, false⟩, acdIDHdrXInit pub₀ i.1),
    SMIDAux.init (i.1, 0)), false)

/-- The FS-AEAD integrity reduction of the forgery event at the epoch `k` over `acdIDHdrSM` as
an oracle tree: it draws the challenge epoch `t` from `tStar`, the CKA initialisation from
`initP`, a uniform root key and a uniform root key `rkS` of the epoch `k`, runs the adversary
against the simulator `acdIDHdrFSImpl` and outputs the flag of a forgery. -/
noncomputable def acdIDHdrFSTree (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (sa₀ : Sa) (initP : PMF (Msg × Sc × Sc)) (tStar : PMF ℕ)
    (play : ℕ → Msg × ℕ → OracleAdv (SMIDQuery W (ACDHdr Msg) Ct) (ACDIDAns Sc Msg RK Sa W Ct Kt)
      Bool) : OracleAdv (FSIntQuery W Ct AD) (FSIntAns Sa Ct W) Bool :=
  .rand tStar fun t => .rand initP fun i => .rand (PMF.uniformFintype RK) fun rk =>
    .rand (PMF.uniformFintype RK) fun rkS =>
      (OracleAdv.simulate
        (acdIDHdrFSImpl C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀)
        (play t (i.1, 0)) (acdIDHdrFSInit pub₀ i rk)).bind fun r => .ret r.2.2

/-- **The FS-AEAD integrity reduction of the forgery event at the epoch `k`** over
`acdIDHdrSM`: the tree `acdIDHdrFSTree` at the challenge-epoch distribution and the interaction
of `A`. -/
noncomputable def acdIDHdrFSRed [Nonempty Sa] (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (initP : PMF (Msg × Sc × Sc))
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt)) :
    OracleAdv (FSIntQuery W Ct AD) (FSIntAns Sa Ct W) Bool :=
  acdIDHdrFSTree C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k (Classical.arbitrary Sa)
    initP A.tStar A.play

/-- The state of the hop games over `acdIDHdrSM` that a state of the simulator of the
integrity hop and a state of the integrity game at associated data in `AD` stand for, with the
chain `sa` of the epoch `k`. -/
def acdIDHdrFSAbs (G : PRGDef Sa (Kt × Sa)) (k : ℕ) (rkS : RK) (sa : Sa)
    (z : ACDIDFSSt Sc Msg RK Sa W Ct Kt × FSIntSt Sa W Ct AD) : ACDIDHopSt Sc Msg RK Sa W Ct Kt :=
  (((fsIntAbs rkS z.1.1.1.1 z.2, acdIDFixX G k sa z.1.1.1.2), z.1.1.2), z.1.2)

/-- The bookkeeping of the game with immediate decryption as the bookkeeping of the
authenticity game, with the associated data `hdrAD ad h` of the base and the party and the epoch
counters of each answered corruption. -/
def smAuxOfIDAD (hdrAD : W → ACDHdr Msg → AD) (x : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct) :
    SMAuthAux W Ct AD :=
  ⟨x.log.map fun l => ⟨l.e, l.j, l.pt, hdrAD l.ad l.hdr, l.ct⟩,
    x.corrs.map fun c => (c.1, c.2.1)⟩

/-- The invariant of the simulation of the integrity hop over `acdIDHdrSM` at the epoch `k` with
the root key `rkS` and the chain `sa` of the epoch `k`: the invariant `AuthFSInv` of the
simulation of the base with the log of `smAuxOfIDAD`, a receiver of the epoch `k` one epoch
ahead holds the chain of the integrity game, and the invariant of the hop states at the
abstraction. -/
structure ACDIDHdrFSInv (C : CKADef Sc Msg Key) (J : Sc → Sc → Prop) (G : PRGDef Sa (Kt × Sa))
    (pub₀ : Msg → Msg) (hdrAD : W → ACDHdr Msg → AD) (k : ℕ) (rkS : RK) (sa : Sa)
    (z : ACDIDFSSt Sc Msg RK Sa W Ct Kt × FSIntSt Sa W Ct AD) : Prop where
  /-- The invariant of the simulation of the base. -/
  auth : AuthFSInv k sa (((z.1.1.1.1, smAuxOfIDAD hdrAD z.1.1.2), z.1.2), z.2)
  /-- A receiver of the epoch `k` one epoch ahead holds the chain of the integrity game. -/
  rcvk1 : ∀ p, p ≠ ckaSender k → z.1.1.1.1.s.ck.t p = k + 1 → 1 ≤ k → z.1.1.1.1.rcvX p = true
  /-- The invariant of the hop states. -/
  hop : ACDIDHdrHopInv C J G pub₀ (acdIDHdrFSAbs G k rkS sa z)

omit [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [DecidableEq Msg]
  [DecidableEq W] in
/-- **The receiving chains of the simulator over `acdIDHdrSM`.** On the states of the
invariant, the receiving chains of the simulator with `sa₀` and those of the abstraction agree
outside the receiving epoch `k`, and at the receiving epoch `k` from `1` the abstraction holds
the chain `sa`. -/
theorem ACDIDHdrFSInv.rcv_rel {C : CKADef Sc Msg Key} {J : Sc → Sc → Prop}
    {G : PRGDef Sa (Kt × Sa)} {pub₀ : Msg → Msg} {hdrAD : W → ACDHdr Msg → AD} {k : ℕ}
    {rkS : RK} {sa : Sa} {z : ACDIDFSSt Sc Msg RK Sa W Ct Kt × FSIntSt Sa W Ct AD}
    (hz : ACDIDHdrFSInv C J G pub₀ hdrAD k rkS sa z) (sa₀ : Sa) (p : CKAParty) :
    1 ≤ (z.1.1.1.2.1 p).er →
      ((z.1.1.1.2.1 p).er = k → fsSimRcv z.2.init z.1.1.1.1 p = some sa ∧
        (fsSimRcv sa₀ z.1.1.1.1 p).isSome) ∧
      ((z.1.1.1.2.1 p).er ≠ k → fsSimRcv sa₀ z.1.1.1.1 p = fsSimRcv z.2.init z.1.1.1.1 p) := by
  obtain ⟨⟨⟨⟨x, X⟩, xid⟩, f⟩, u⟩ := z
  obtain ⟨cut, hb⟩ := hz.hop.book
  have her : (X.1 p).er =
      if ckaSender (x.s.ck.t p) = p then x.s.ck.t p - 1 else x.s.ck.t p :=
    (hb.party p).er
  have hinit : u.init = sa := hz.auth.fs.init
  have hrk : x.rcvX p = true → (X.1 p).er = k := fun hr => by
    obtain ⟨h1, h2, h3⟩ := hz.auth.fs.rcv p hr
    have h2' : k ≤ x.s.ck.t p := h2
    have h3' : x.s.ck.t p ≤ k + 1 := h3
    rcases (by omega : x.s.ck.t p = k ∨ x.s.ck.t p = k + 1) with ht | ht
    · grind
    · have hs : ckaSender (k + 1) = p :=
        CKAParty.eq_of_ne_ne (ckaSender k) _ _ (ckaSender_succ_ne k).symm (Ne.symm h1)
      grind
  intro h1
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · have hr : x.rcvX p = true := by
      by_cases hs : ckaSender (x.s.ck.t p) = p
      · simp only [hs, ite_true] at her
        have ht : x.s.ck.t p = k + 1 := by grind
        rw [ht] at hs
        exact hz.rcvk1 p (fun h => ckaSender_succ_ne k (hs.trans h)) ht (by omega)
      · simp only [hs, ite_false] at her
        have ht : x.s.ck.t p = k := by grind
        rcases hz.auth.rcvk p (fun h => hs (ht ▸ h.symm)) ht with h | ⟨h0, -⟩
        · exact h
        · omega
    simp [fsSimRcv, hr, hinit]
  · have hr : x.rcvX p = false := by
      by_contra h
      exact hk (hrk (by simpa using h))
    simp [fsSimRcv, hr]

omit [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [DecidableEq W] in
/-- **The received epochs of the simulator over `acdIDHdrSM`.** On the states of the
invariant, the received epochs of a party are from `1`, and the epoch a party resolves a public
value to is the epoch of the game. -/
theorem ACDIDHdrFSInv.rpubs {C : CKADef Sc Msg Key} {J : Sc → Sc → Prop}
    {G : PRGDef Sa (Kt × Sa)} {pub₀ : Msg → Msg} {hdrAD : W → ACDHdr Msg → AD} {k : ℕ}
    {rkS : RK} {sa : Sa} {z : ACDIDFSSt Sc Msg RK Sa W Ct Kt × FSIntSt Sa W Ct AD}
    (hz : ACDIDHdrFSInv C J G pub₀ hdrAD k rkS sa z) (p : CKAParty) :
    (∀ q ∈ (z.1.1.1.2.1 p).rpubs, 1 ≤ q.1) ∧
      ∀ T q, (z.1.1.1.2.1 p).rpubs.find? (fun q => decide (q.2 = T)) = some q →
        z.1.1.2.epochOf (ckaShadow z.1.1.1.1.s.ck) p T = some q.1 := by
  obtain ⟨⟨⟨⟨x, X⟩, xid⟩, f⟩, u⟩ := z
  obtain ⟨cut, hb⟩ := hz.hop.book
  have hr : (X.1 p).rpubs = acdRPubs xid.pubs (x.s.ck.t p) p := (hb.party p).rpubs
  refine ⟨fun q hq => ?_, fun T q hq => ?_⟩
  · rw [hr] at hq
    simp only [acdRPubs, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2.1.1
  · rw [hr] at hq
    exact (acdRPubs_find_epochOf xid (ckaShadow x.s.ck) p T (ACDIDInvAt.pubs_sorted hb) q
      hq).1

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] [DecidableEq Msg] [DecidableEq W]
  [DecidableEq Ct] [DecidableEq AD] in
/-- A corruption answer of the secure-messaging oracle answers a corruption query, for the
AEAD `D` whose associated data have the type `AD`. -/
theorem smOracleOfAt_stateAD (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (ΔFS ΔPCS t k : ℕ) (ideal : Bool) (root : RK → Key → PMF (RK × Sa))
    (σ : SMSt Sc Msg RK Sa) (q : SMQuery W AD) :
    ∀ y ∈ (smOracleOfAt C R G D ΔFS ΔPCS t k ideal root σ q).support,
      ∀ γ rk snd rcv, y.1 = .state γ rk snd rcv → ∃ p, q = .corrupt p := by
  intro y hy γ rk snd rcv h
  cases q with
  | corrupt p => exact ⟨p, rfl⟩
  | ratchet p =>
    simp only [smOracleOfAt, smOracleOf] at hy
    split at hy
    · simp only [PMF.support_bind, Set.mem_iUnion, PMF.support_pure, Set.mem_singleton_iff]
        at hy
      obtain ⟨r, -, z, -, rfl⟩ := hy
      cases h
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      cases h
  | recv p =>
    simp only [smOracleOfAt, smOracleOf] at hy
    split at hy <;> simp only [PMF.support_pure, Set.mem_singleton_iff] at hy <;> subst hy <;>
      cases h
  | send p m =>
    simp only [smOracleOfAt, smOracleOf] at hy
    split at hy
    · split at hy <;> simp only [PMF.support_pure, Set.mem_singleton_iff] at hy <;> subst hy <;>
        cases h
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      cases h
  | chall p m =>
    simp only [smOracleOfAt, smOracleOf] at hy
    split at hy
    · split at hy
      · simp only [PMF.support_bind, Set.mem_iUnion, PMF.support_pure, Set.mem_singleton_iff]
          at hy
        obtain ⟨c, -, rfl⟩ := hy
        cases h
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        cases h
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      cases h

omit [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [Inhabited Msg]
  [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct] [DecidableEq AD] in
/-- **The answer of the simulator of the base over `acdIDHdrSM`, completed, is the completed
answer of the hop oracle at the abstraction**, up to `acdIDNormHop`, when the receiving chains
are related as in `ACDIDHdrFSInv.rcv_rel`, the skip check `pnX` does not see `acdIDFixSt`, and
the store of an answered corruption with the epoch `k` in no window holds no key of the epoch
`k`. -/
theorem acdIDHdrFSSmF_abs (G : PRGDef Sa (Kt × Sa)) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (ΔFS ΔPCS k : ℕ) (rkS : RK) (sa sa₀ : Sa)
    (hF : ∀ x n, pnX (acdIDFixSt G k sa x) n = pnX x n)
    (x : FSSim Sc Msg RK Sa) (X : ACDIDX Sa Msg Kt) (xid : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct)
    (f : Bool) (u u' : FSIntSt Sa W Ct AD) (q : SMQuery W)
    (y : SMAns Sc Msg RK Sa Ct × FSSim Sc Msg RK Sa)
    (hR : ∀ p, 1 ≤ (X.1 p).er → ((X.1 p).er = k → fsSimRcv u.init x p = some sa ∧
      (fsSimRcv sa₀ x p).isSome) ∧ ((X.1 p).er ≠ k → fsSimRcv sa₀ x p = fsSimRcv u.init x p))
    (hA : ∀ γ rk snd rcv, y.1 = .state γ rk snd rcv → ∃ p, q = .corrupt p ∧
      (ckaAllowCorr ΔFS ΔPCS k (ckaShadow x.s.ck) p = true → ∀ el ∈ (X.1 p).store, el.1 ≠ k)) :
    ((acdIDCut ΔFS ΔPCS k (acdIDHdrFSSmF G pnX sa₀ (((x, X), xid), f) q y)).1,
        acdIDHdrFSAbs G k rkS sa
          ((acdIDCut ΔFS ΔPCS k (acdIDHdrFSSmF G pnX sa₀ (((x, X), xid), f) q y)).2, u')) =
      Prod.map id acdIDNormHop (acdIDCut ΔFS ΔPCS k (acdIDHdrSmF G pnX
        (acdIDHdrFSAbs G k rkS sa ((((x, X), xid), f), u)) q
          (y.1, fsIntAbs rkS y.2 u'))) := by
  have hX := acdIDHdrXUpd_fixX G k sa pnX hF (fsSimRcv sa₀ x) (fsSimRcv u.init x)
    (ckaShadow x.s.ck) x.s.ck.msg X hR q y.1
  have hrcv : (fsIntAbs rkS x u).loc.rcv = fsSimRcv u.init x := by
    funext p
    simp [fsIntAbs, fsAbs, fsSimRcv, fsStOfInt]
  have hU := SMIDAux.upd_acdIDAns_fixSt G k sa xid (ckaShadow x.s.ck) q (X.1 q.party) y.1
    (acdIDHdr X q.party)
  have hans : (xid.upd Prod.snd (ckaShadow x.s.ck) q
      ((acdIDAns (X.1 q.party) y.1).withHdr (acdIDHdr X q.party))).epochSafe ΔFS ΔPCS k = true →
      acdIDAns (acdIDFixSt G k sa (X.1 q.party)) y.1 = acdIDAns (X.1 q.party) y.1 := by
    intro hsafe
    cases hy : y.1 with
    | state γ rk snd rcv =>
      obtain ⟨p, rfl, hst⟩ := hA γ rk snd rcv hy
      rw [hy] at hsafe
      simp only [acdIDAns, SMSchemeAns.withHdr, SMIDAux.upd, SMIDAux.epochSafe, List.all_cons,
        Bool.and_eq_true] at hsafe
      exact acdIDAns_fixSt G k sa _ (hst hsafe.1) _
    | _ => rfl
  have hck : (fsIntAbs rkS x u).ck = x.s.ck := rfl
  simp only [acdIDHdrFSSmF, acdIDHdrSmF, acdIDHdrFSAbs, acdIDCut, hrcv, hck]
  by_cases hsafe : (xid.upd Prod.snd (ckaShadow x.s.ck) q
      ((acdIDAns (X.1 q.party) y.1).withHdr (acdIDHdr X q.party))).epochSafe ΔFS ΔPCS k = true
  · have h1 : ∀ p, (acdIDFixX G k sa X).1 p = acdIDFixSt G k sa (X.1 p) := fun _ => rfl
    have h2 : ∀ p, acdIDHdr (acdIDFixX G k sa X) p = acdIDHdr X p := fun _ => rfl
    simp only [h1, h2, hans hsafe, hsafe, hX, Bool.true_eq_false, ite_false, Prod.map, id]
    rfl
  · have h1 : ∀ p, (acdIDFixX G k sa X).1 p = acdIDFixSt G k sa (X.1 p) := fun _ => rfl
    have h2 : ∀ p, acdIDHdr (acdIDFixX G k sa X) p = acdIDHdr X p := fun _ => rfl
    simp only [Bool.not_eq_true] at hsafe
    simp only [h1, h2, hU, hsafe, hX, ite_true, Prod.map, id]
    rfl

omit [SampleableType Ct] [Fintype RK] [Nonempty RK] [Inhabited Msg] [DecidableEq AD] in
/-- A query of the corruption game through the gate in the simulator of the integrity hop over
`acdIDHdrSM`, from a safe state, is the query of `smAuthFSImplAt` on the query of the base,
completed and cut. -/
theorem acdIDHdrFSImpl_simOracle (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (rkS : RK) (sa₀ : Sa) {U : Type}
    (O' : U → FSIntQuery W Ct AD → PMF (FSIntAns Sa Ct W × U))
    (s : ACDIDFSSt Sc Msg RK Sa W Ct Kt) (u : U) (q : SMQuery W)
    (hs : s.1.2.epochSafe ΔFS ΔPCS k = true)
    (hg : smIDGate s.1.2 (ckaShadow s.1.1.1.s.ck) q = true) :
    OracleAdv.simOracle
        (acdIDHdrFSImpl C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀) O'
        (s, u) (.sm q) =
      (OracleAdv.simOracle (smAuthFSImplAt C R G D ΔFS ΔPCS t k rkS) O'
        (s.1.1.1, u) (acdIDHdrBaseQuery hdrAD s.1.1.2 q)).map fun y =>
          ((acdIDCut ΔFS ΔPCS k (acdIDHdrFSSmF G pnX sa₀ s q (y.1, y.2.1))).1,
            ((acdIDCut ΔFS ΔPCS k (acdIDHdrFSSmF G pnX sa₀ s q (y.1, y.2.1))).2, y.2.2)) := by
  simp only [OracleAdv.simOracle, acdIDHdrFSImpl, hs, hg, ite_true, OracleAdv.run_bind,
    OracleAdv.run_ret, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

end IntRed

/-! ## The simulator of the integrity hop over `acdIDHdrSM` is the hop oracle -/

section IntStep

variable {Sc Msg Key Rand RK Sa W Ct AD Kt : Type} [Fintype Rand] [Nonempty Rand] [SampleableType W]
  [SampleableType Ct] [Inhabited Msg] [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct]
  [DecidableEq AD]

/-- **The simulator of the integrity hop over `acdIDHdrSM` is the hop oracle at the queries of
the corruption game.** With `2 ≤ ΔFS` and `1 ≤ ΔPCS`, on the states of the invariant and for a
skip check `pnX` that does not see `acdIDFixSt`, a query of the corruption game to the
simulator against the integrity game, real or ideal, carried by the abstraction, is the query
of the hop oracle with the root output `(rkS, sa)` at the epoch `k`, up to `acdIDNormHop`. -/
theorem acdIDHdrFS_step_sm (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored : ℕ)
    {J : Sc → Sc → Prop} {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS) (t k : ℕ) (rkS : RK)
    (sa sa₀ : Sa) (hF : ∀ x n, pnX (acdIDFixSt G k sa x) n = pnX x n) (b : Bool)
    (z : ACDIDFSSt Sc Msg RK Sa W Ct Kt × FSIntSt Sa W Ct AD)
    (hz : ACDIDHdrFSInv C J G pub₀ hdrAD k rkS sa z) (q : SMQuery W) :
    (OracleAdv.simOracle
        (acdIDHdrFSImpl C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀)
        (fsIntOracle G D b) z (.sm q)).map (Prod.map id (acdIDHdrFSAbs G k rkS sa)) =
      (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
        (constRoot (Key := Key) (rkS, sa)) (acdIDHdrFSAbs G k rkS sa z) (.sm q)).map
        (Prod.map id acdIDNormHop) := by
  have hrel := fun p => hz.rcv_rel sa₀ p
  obtain ⟨⟨⟨⟨x, X⟩, xid⟩, f⟩, u⟩ := z
  obtain ⟨cut, hb⟩ := hz.hop.book
  have hck : (fsIntAbs rkS x u).ck = x.s.ck := rfl
  by_cases hs : xid.epochSafe ΔFS ΔPCS k = true
  · by_cases hg : smIDGate xid (ckaShadow x.s.ck) q = true
    · rw [acdIDHdrFSImpl_simOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀ _ _ u
        q hs hg]
      have hstep : acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
          (constRoot (Key := Key) (rkS, sa)) (acdIDHdrFSAbs G k rkS sa ((((x, X), xid), f), u))
          (.sm q) =
          (smOracleOfAt C R G D ΔFS ΔPCS t k false
            (constRoot (Key := Key) (rkS, sa)) (fsIntAbs rkS x u)
            (acdIDHdrBaseQuery hdrAD X q)).map
            (fun y => acdIDCut ΔFS ΔPCS k
              (acdIDHdrSmF G pnX (acdIDHdrFSAbs G k rkS sa ((((x, X), xid), f), u)) q y)) := by
        simp only [acdIDHdrHopOracle, acdIDHdrFSAbs, hs, ite_true]
        rw [acdIDHdrHopStep_sm C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k _ _ q hg,
          PMF.map_comp]
        rfl
      rw [hstep]
      by_cases hbad : ∃ p, q = .corrupt p ∧ ckaAllowCorr ΔFS ΔPCS t x.s.ck p = true ∧
          ckaAllowCorr ΔFS ΔPCS k x.s.ck p = false
      · obtain ⟨p, rfl, h1, h2⟩ := hbad
        have h2' : ckaAllowCorr ΔFS ΔPCS k (ckaShadow x.s.ck) p = false := h2
        have hNF : acdIDNormX (acdIDFixX G k sa X) = acdIDFixX G k sa X := rfl
        simp [hNF, OracleAdv.simOracle, smAuthFSImplAt, OracleAdv.run_mapQueryAnswer, smFSCorr,
          h1, OracleAdv.run_ret, PMF.pure_map, acdIDHdrBaseQuery, smOracleOfAt, smOracleOf, hck,
          acdIDCut, acdIDHdrFSSmF, acdIDHdrSmF, SMIDAux.upd, SMIDAux.epochSafe, h2',
          acdIDHdrFSAbs, acdIDNormHop, acdIDHdrXUpd, acdIDAns, SMSchemeAns.withHdr]
      · have hq : ∀ p, acdIDHdrBaseQuery hdrAD X q = .corrupt p →
            ckaAllowCorr ΔFS ΔPCS t x.s.ck p = true →
              ckaAllowCorr ΔFS ΔPCS k x.s.ck p = true := by
          intro p hp h1
          have hp' : q = .corrupt p := by
            cases q <;> simp_all [acdIDHdrBaseQuery]
          by_contra h2
          exact hbad ⟨p, hp', h1, by simpa using h2⟩
        have hst := smAuthFSImplAt_step C R G D hFS hPCS t k rkS sa b x u hz.auth.fs _ hq
        rw [← hst, PMF.map_comp, PMF.map_comp, PMF.map_comp]
        simp only [PMF.map]
        refine PMF.bind_congr_support _ _ _ fun y hy => ?_
        simp only [Function.comp_apply, Prod.map_apply, id_eq]
        congr 1
        refine acdIDHdrFSSmF_abs G pnX ΔFS ΔPCS k rkS sa sa₀ hF x X xid f u y.2.2 q (y.1, y.2.1)
          hrel ?_
        intro γ rk snd rcv hy1
        have hy' : (y.1, fsIntAbs rkS y.2.1 y.2.2) ∈ (smOracleOfAt C R G D ΔFS
            ΔPCS t k false (constRoot (Key := Key) (rkS, sa)) (fsIntAbs rkS x u)
            (acdIDHdrBaseQuery hdrAD X q)).support := by
          rw [← hst, PMF.support_map]
          exact ⟨y, hy, rfl⟩
        obtain ⟨p, hp⟩ := smOracleOfAt_stateAD C R G D ΔFS ΔPCS t k false _ _ _ _ hy' γ rk snd
          rcv hy1
        have hp' : q = .corrupt p := by
          cases q <;> simp_all [acdIDHdrBaseQuery]
        refine ⟨p, hp', fun hk el hel => ?_⟩
        subst hp'
        have hc : xid.storeClear (ckaShadow x.s.ck) p = true := hg
        have := ACDIDHdrInv.store_ne_of_allowCorr hFS hPCS k hb p hc hk
          (acdIDFixEl G k sa el) (List.mem_map_of_mem hel)
        rwa [(acdIDFixEl_tag G k sa el).1] at this
    · simp [OracleAdv.simOracle, acdIDHdrFSImpl, hs, hg, PMF.pure_map, acdIDHdrHopOracle,
        acdIDHdrFSAbs, acdIDHdrHopStep, acdIDCut, hck, acdIDNormHop, acdIDFixX, acdIDNormX,
        acdIDNormSt, acdIDFixSt]
  · simp [OracleAdv.simOracle, acdIDHdrFSImpl, hs, PMF.pure_map, acdIDHdrHopOracle,
      acdIDHdrFSAbs, acdIDCut, acdIDNormHop, acdIDFixX, acdIDNormX, acdIDNormSt, acdIDFixSt]

/-- **The simulator of the integrity hop over `acdIDHdrSM` against the real integrity game is
the hop oracle at the deliveries.** On the states of the invariant, a delivery to the simulator
against the real integrity game, carried by the abstraction, is the delivery of the hop oracle
with the root output `(rkS, sa)` at the epoch `k`, up to `acdIDNormHop`. -/
theorem acdIDHdrFS_step_dlv (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored : ℕ)
    {J : Sc → Sc → Prop} (ΔFS ΔPCS t k : ℕ) (rkS : RK) (sa sa₀ : Sa)
    (z : ACDIDFSSt Sc Msg RK Sa W Ct Kt × FSIntSt Sa W Ct AD)
    (hz : ACDIDHdrFSInv C J G pub₀ hdrAD k rkS sa z) (p : CKAParty) (h : ACDHdr Msg) (ad : W)
    (c : Ct) :
    (OracleAdv.simOracle
        (acdIDHdrFSImpl C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀)
        (fsIntOracle G D false) z (.deliver p h ad c)).map
        (Prod.map id (acdIDHdrFSAbs G k rkS sa)) =
      (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
        (constRoot (Key := Key) (rkS, sa)) (acdIDHdrFSAbs G k rkS sa z)
        (.deliver p h ad c)).map (Prod.map id acdIDNormHop) := by
  have hR := hz.rcv_rel sa₀ p
  have hpub := (hz.rpubs p).1
  have hep := (hz.rpubs p).2 h.1
  obtain ⟨⟨⟨⟨x, X⟩, xid⟩, f⟩, u⟩ := z
  have hcorr : u.corr = false := hz.auth.fs.corr
  have hinit : u.init = sa := hz.auth.fs.init
  have hrcv : (fsIntAbs rkS x u).loc.rcv = fsSimRcv sa x := by
    funext p
    simp [fsIntAbs, fsAbs, fsSimRcv, fsStOfInt, hinit]
  have hR' : 1 ≤ (X.1 p).er → ((X.1 p).er = k → fsSimRcv sa x p = some sa ∧
      (fsSimRcv sa₀ x p).isSome) ∧ ((X.1 p).er ≠ k → fsSimRcv sa₀ x p = fsSimRcv sa x p) := by
    grind
  have hck : (fsIntAbs rkS x u).ck = x.s.ck := rfl
  have hfX : (acdIDFixX G k sa X).1 = fun q => acdIDFixSt G k sa (X.1 q) := rfl
  obtain ⟨h1, h2, h3, h4⟩ := acdIDHdrDeliver_fix G D hdrAD maxSkip maxStored ΔFS ΔPCS k sa
    (fsSimRcv sa₀ x) (fsSimRcv sa x) (ckaShadow x.s.ck) X.1 xid p h ad c hR' hpub
  have hfl := acdIDHdrDeliver_fix_flag G D hdrAD maxSkip maxStored ΔFS ΔPCS k sa
    (fsSimRcv sa₀ x) (fsSimRcv sa x) (ckaShadow x.s.ck) X.1 xid p h ad c hR' hpub hep
  by_cases hs : xid.epochSafe ΔFS ΔPCS k = true
  · simp only [acdIDHdrHopOracle, acdIDHdrFSAbs, hs, ite_true, acdIDHdrHopStep, acdIDHdrDlvF,
      hrcv, hck, hfX, PMF.pure_map]
    by_cases hhit : acdIDDlvHit G maxSkip maxStored ΔFS ΔPCS k (fsSimRcv sa₀ x)
        (ckaShadow x.s.ck) X.1 xid p h = true
    · simp only [OracleAdv.simOracle, acdIDHdrFSImpl, hs, hhit, ite_true, OracleAdv.run_query,
        fsIntOracle, PMF.pure_bind, OracleAdv.run_ret, PMF.pure_map, hcorr, Bool.false_eq_true,
        ite_false, fsIntDecOf, hinit]
      rw [hfl, hhit, Bool.true_and, h1, h2]
      simp only [acdIDCut, acdIDFSDlvOf]
      split_ifs with hc <;>
        simp [hc, Prod.map, acdIDHdrFSAbs, acdIDNormHop, acdIDNormX, acdIDFixX, h3]
    · simp only [Bool.not_eq_true] at hhit
      simp only [OracleAdv.simOracle, acdIDHdrFSImpl, hs, hhit, ite_true, Bool.false_eq_true,
        ite_false, OracleAdv.run_ret, PMF.pure_map]
      rw [hfl, hhit, Bool.false_and, h1, h2]
      simp only [acdIDCut, acdIDFSDlvOf]
      split_ifs with hc <;>
        simp [hc, Prod.map, acdIDHdrFSAbs, acdIDNormHop, acdIDNormX, acdIDFixX, h3]
  · simp [OracleAdv.simOracle, acdIDHdrFSImpl, hs, PMF.pure_map, acdIDHdrHopOracle,
      acdIDHdrFSAbs, acdIDCut, acdIDNormHop, acdIDFixX, acdIDNormX, acdIDNormSt, acdIDFixSt]

end IntStep

/-! ## The invariant along the simulation of the integrity hop over `acdIDHdrSM` -/

section IntInvRun

variable {Sc Msg Key Rand RK Sa W Ct AD Kt : Type} [Fintype Rand] [Nonempty Rand] [SampleableType W]
  [SampleableType Ct] [Fintype RK] [Nonempty RK] [Inhabited Msg] [DecidableEq Msg]
  [DecidableEq W] [DecidableEq Ct] [DecidableEq AD]

omit [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [DecidableEq Msg]
  [DecidableEq W] [DecidableEq Ct] in
/-- The invariant of the hop states over `acdIDHdrSM` does not read the flag nor the base states
of the bookkeeping. -/
theorem ACDIDHdrHopInv.normHop {C : CKADef Sc Msg Key} {J : Sc → Sc → Prop}
    {G : PRGDef Sa (Kt × Sa)} {pub₀ : Msg → Msg} {s : ACDIDHopSt Sc Msg RK Sa W Ct Kt}
    (h : ACDIDHdrHopInv C J G pub₀ s) (f : Bool) :
    ACDIDHdrHopInv C J G pub₀ ((acdIDNormHop s).1, f) :=
  ⟨h.base, h.book⟩

omit [SampleableType W] [SampleableType Ct] [Inhabited Msg] [DecidableEq Msg] [DecidableEq W]
  [DecidableEq Ct] [DecidableEq AD] [Fintype RK] [Nonempty RK] [Fintype Rand]
  [Nonempty Rand] in
/-- The positions of the log of `smAuxOfIDAD` are those of `acdCnt`. -/
theorem smAuxOfIDAD_nextIdx (hdrAD : W → ACDHdr Msg → AD)
    (xid : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct) (e : ℕ) :
    (smAuxOfIDAD hdrAD xid).nextIdx e = acdCnt xid.log e := by
  simp [SMAuthAux.nextIdx, smAuxOfIDAD, acdCnt, List.countP_map, acdTag, Function.comp_def]

omit [SampleableType W] [SampleableType Ct] [Inhabited Msg] [DecidableEq Msg] [DecidableEq W]
  [DecidableEq Ct] [DecidableEq AD] [Fintype RK] [Nonempty RK] [Fintype Rand]
  [Nonempty Rand] in
/-- **The log of `smAuxOfIDAD` after a query of the corruption game** is the log after the query
of the base, when a logged ciphertext has the next position of its epoch. -/
theorem smAuxOfIDAD_upd (hdrAD : W → ACDHdr Msg → AD)
    (xid : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct) (sh : CKAGameSt Unit Unit) (X : ACDIDX Sa Msg Kt)
    (q : SMQuery W) (a : SMAns Sc Msg RK Sa Ct)
    (hpos : ∀ c p m, (q = .send p m ∨ q = .chall p m) → a = .ct c →
      (acdIDHdr X p).2 = acdCnt xid.log (sh.t p)) :
    smAuxOfIDAD hdrAD (xid.upd Prod.snd sh q
        ((acdIDAns (X.1 q.party) a).withHdr (acdIDHdr X q.party))) =
      (smAuxOfIDAD hdrAD xid).upd sh (acdIDHdrBaseQuery hdrAD X q) a.toScheme := by
  have hidx := smAuxOfIDAD_nextIdx hdrAD xid
  simp only [smAuxOfIDAD, SMAuthAux.nextIdx] at hidx
  cases q <;> cases a <;>
    simp_all [SMIDAux.upd, SMAuthAux.upd, acdIDAns, SMSchemeAns.withHdr, SMAns.toScheme,
      acdIDHdrBaseQuery, SMIDAux.record, SMAuthAux.record, SMAuthAux.nextIdx, SMQuery.party,
      smAuxOfIDAD]

omit [SampleableType Ct] [Inhabited Msg] [DecidableEq AD] [Fintype RK] [Nonempty RK]
  [Fintype Rand] [Nonempty Rand] in
/-- A delivery of the header-aware construction keeps the log of `smAuxOfIDAD`. -/
theorem smAuxOfIDAD_deliver (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (rcv : CKAParty → Option Sa) (sh : CKAGameSt Unit Unit)
    (X : CKAParty → ACDIDSt Unit Unit Sa Msg Kt) (xid : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct)
    (p : CKAParty) (h : ACDHdr Msg) (ad : W) (c : Ct) :
    smAuxOfIDAD hdrAD
        (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k rcv sh X xid p h ad c).2.1.2 =
      smAuxOfIDAD hdrAD xid := by
  have hm : ∀ e, smAuxOfIDAD hdrAD (xid.mark e h ad c) = smAuxOfIDAD hdrAD xid := by
    intro e
    simp only [smAuxOfIDAD, SMIDAux.mark, List.map_map, SMAuthAux.mk.injEq, and_true]
    refine List.map_congr_left fun l _ => ?_
    simp only [Function.comp_apply]
    split <;> rfl
  unfold acdIDHdrDeliver
  split
  · rfl
  · split
    · split
      · rfl
      · split <;> simp [hm]
    · rfl

omit [SampleableType Ct] [Fintype RK] [Nonempty RK] [Inhabited Msg] in
/-- The states after a delivery to the simulator of the integrity hop over `acdIDHdrSM`, real or
ideal: the state of the integrity game is kept, and the state of the simulator, up to the flag,
is that of `acdIDHdrDeliver` with the receiving chains `fsSimRcv`. -/
theorem acdIDHdrFSImpl_dlv_support (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (rkS : RK) (sa₀ : Sa) (b : Bool)
    (s : ACDIDFSSt Sc Msg RK Sa W Ct Kt) (u : FSIntSt Sa W Ct AD)
    (p : CKAParty) (h : ACDHdr Msg) (ad : W) (c : Ct) (y)
    (hy : y ∈ (OracleAdv.simOracle
      (acdIDHdrFSImpl C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀)
      (fsIntOracle G D b) (s, u) (.deliver p h ad c)).support) :
    y.2.2 = u ∧ y.2.1.1 = if s.1.2.epochSafe ΔFS ΔPCS k then
      ((s.1.1.1, ((acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k (fsSimRcv sa₀ s.1.1.1)
        (ckaShadow s.1.1.1.s.ck) s.1.1.2.1 s.1.2 p h ad c).2.1.1, s.1.1.2.2)),
        (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k (fsSimRcv sa₀ s.1.1.1)
          (ckaShadow s.1.1.1.s.ck) s.1.1.2.1 s.1.2 p h ad c).2.1.2)
      else s.1 := by
  simp only [OracleAdv.simOracle, acdIDHdrFSImpl, PMF.support_map, Set.mem_image] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  split_ifs at hw with hs hhit <;>
    simp only [OracleAdv.run_query, fsIntOracle, PMF.pure_bind, OracleAdv.run_ret,
      PMF.support_pure, Set.mem_singleton_iff] at hw <;>
    subst hw <;> simp [hs, acdIDCut_snd, acdIDFSDlvOf]

set_option linter.unusedFintypeInType false in
/-- **The invariant of the simulation of the integrity hop over `acdIDHdrSM` is kept** by every
call of the simulator against the real and the ideal integrity game, when the CKA is correct
along `J`, `2 ≤ ΔFS`, `1 ≤ ΔPCS`, and the skip check `pnOk` is read through a check `pnX`
that does not see `acdIDFixSt`. -/
theorem acdIDHdrFS_inv (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg) (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      pnOk (x.withBase b) = pnX x) (maxSkip maxStored : ℕ)
    {J : Sc → Sc → Prop} (hJ : CKACorrect C J) {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS)
    (t k : ℕ) (rkS : RK) (sa sa₀ : Sa) (hF : ∀ x n, pnX (acdIDFixSt G k sa x) n = pnX x n)
    (b : Bool) (z : ACDIDFSSt Sc Msg RK Sa W Ct Kt × FSIntSt Sa W Ct AD)
    (hz : ACDIDHdrFSInv C J G pub₀ hdrAD k rkS sa z)
    (d : SMIDQuery W (ACDHdr Msg) Ct) (y)
    (hy : y ∈ (OracleAdv.simOracle
      (acdIDHdrFSImpl C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀)
      (fsIntOracle G D b) z d).support) :
    ACDIDHdrFSInv C J G pub₀ hdrAD k rkS sa y.2 := by
  cases d with
  | sm q =>
    have hhop : ACDIDHdrHopInv C J G pub₀ (acdIDHdrFSAbs G k rkS sa y.2) := by
      have hm : (y.1, acdIDHdrFSAbs G k rkS sa y.2) ∈ ((acdIDHdrHopOracle C R G D hdrAD pnX
          maxSkip maxStored ΔFS ΔPCS t k (constRoot (Key := Key) (rkS, sa))
          (acdIDHdrFSAbs G k rkS sa z) (.sm q)).map (Prod.map id acdIDNormHop)).support := by
        rw [← acdIDHdrFS_step_sm C R G D hdrAD pub₀ pnX maxSkip maxStored hFS hPCS t k rkS sa
          sa₀ hF b z hz q, PMF.support_map]
        exact ⟨y, hy, rfl⟩
      rw [PMF.support_map] at hm
      obtain ⟨w, hw, hwe⟩ := hm
      have hw' := acdIDHdrHopOracle_hopInv C R G D hdrAD pub₀ pnOk pnX hpn maxSkip maxStored hJ
        ΔFS ΔPCS t k _ _ hz.hop _ w hw
      have he : acdIDHdrFSAbs G k rkS sa y.2 = ((acdIDNormHop w.2).1, (acdIDNormHop w.2).2) :=
        (congrArg Prod.snd hwe).symm
      rw [he]
      exact hw'.normHop _
    obtain ⟨⟨⟨⟨x, X⟩, xid⟩, f⟩, u⟩ := z
    by_cases hs : xid.epochSafe ΔFS ΔPCS k = true
    · by_cases hg : smIDGate xid (ckaShadow x.s.ck) q = true
      · rw [acdIDHdrFSImpl_simOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀ _ _
          u q hs hg, PMF.support_map] at hy
        obtain ⟨w, hw, rfl⟩ := hy
        simp only [acdIDCut_snd] at hhop ⊢
        have hA := smAuthFSImplAt_inv C R G D ΔFS ΔPCS t k rkS sa b x
          (smAuxOfIDAD hdrAD xid) f u hz.auth (acdIDHdrBaseQuery hdrAD X q) w hw
        have hrk := smAuthFSImplAtAD_rcvk1 C R G D ΔFS ΔPCS t k rkS sa b x
          (smAuxOfIDAD hdrAD xid) f u hz.auth hz.rcvk1 _ w hw
        have he : smAuxOfIDAD hdrAD (xid.upd Prod.snd (ckaShadow x.s.ck) q
            ((acdIDAns (X.1 q.party) w.1).withHdr (acdIDHdr X q.party))) =
            (smAuxOfIDAD hdrAD xid).upd (ckaShadow x.s.ck)
              (acdIDHdrBaseQuery hdrAD X q) w.1.toScheme := by
          apply smAuxOfIDAD_upd
          intro c p' m hq hc
          obtain ⟨cut₁, hb₁⟩ := hhop.book
          obtain ⟨cut₀, hb₀⟩ := hz.hop.book
          have hn := hb₁.log_pos
          have hnd := hb₁.log_nodup
          have hold : ∀ e j, (e, j) ∈ xid.log.map acdTag ↔ j < acdCnt xid.log e :=
            hb₀.log_pos
          have hc' : w.1 = .ct c := hc
          rcases hq with rfl | rfl <;>
          · simp only [acdIDEmb, acdIDHdrFSAbs, acdIDHdrFSSmF, hc', acdIDAns, SMSchemeAns.withHdr,
              SMIDAux.upd, SMIDAux.record, SMQuery.party] at hn hnd
            exact acd_j_eq_cnt _ _ hn hold hnd
        refine ⟨?_, hrk, hhop⟩
        change AuthFSInv k sa (((w.2.1, smAuxOfIDAD hdrAD (xid.upd Prod.snd (ckaShadow x.s.ck)
          q ((acdIDAns (X.1 q.party) w.1).withHdr (acdIDHdr X q.party)))), _), w.2.2)
        rw [he]
        exact hA _
      · simp only [OracleAdv.simOracle, acdIDHdrFSImpl, hs, hg, ite_true, Bool.false_eq_true,
          ite_false, OracleAdv.run_ret, PMF.pure_map, PMF.support_pure,
          Set.mem_singleton_iff] at hy
        subst hy
        exact hz
    · simp only [OracleAdv.simOracle, acdIDHdrFSImpl, hs, Bool.false_eq_true, ite_false,
        OracleAdv.run_ret, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact hz
  | deliver p h ad c =>
    obtain ⟨y0, hy0⟩ := (OracleAdv.simOracle
      (acdIDHdrFSImpl C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀)
      (fsIntOracle G D false) z (.deliver p h ad c)).support_nonempty
    obtain ⟨hu, hs1⟩ := acdIDHdrFSImpl_dlv_support C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS
      t k rkS sa₀ b z.1 z.2 p h ad c y hy
    obtain ⟨hu0, hs0⟩ := acdIDHdrFSImpl_dlv_support C R G D hdrAD pnX maxSkip maxStored ΔFS
      ΔPCS t k rkS sa₀ false z.1 z.2 p h ad c y0 hy0
    have hhop : ACDIDHdrHopInv C J G pub₀ (acdIDHdrFSAbs G k rkS sa y.2) := by
      have hm : (y0.1, acdIDHdrFSAbs G k rkS sa y0.2) ∈ ((acdIDHdrHopOracle C R G D hdrAD pnX
          maxSkip maxStored ΔFS ΔPCS t k (constRoot (Key := Key) (rkS, sa))
          (acdIDHdrFSAbs G k rkS sa z) (.deliver p h ad c)).map
            (Prod.map id acdIDNormHop)).support := by
        rw [← acdIDHdrFS_step_dlv C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa
          sa₀ z hz p h ad c, PMF.support_map]
        exact ⟨y0, hy0, rfl⟩
      rw [PMF.support_map] at hm
      obtain ⟨w, hw, hwe⟩ := hm
      have hw' := acdIDHdrHopOracle_hopInv C R G D hdrAD pub₀ pnOk pnX hpn maxSkip maxStored hJ
        ΔFS ΔPCS t k _ _ hz.hop _ w hw
      have he0 : acdIDHdrFSAbs G k rkS sa y0.2 =
          ((acdIDNormHop w.2).1, (acdIDNormHop w.2).2) :=
        (congrArg Prod.snd hwe).symm
      have he : acdIDHdrFSAbs G k rkS sa y.2 = ((acdIDNormHop w.2).1, y.2.1.2) := by
        rw [← congrArg Prod.fst he0]
        simp only [acdIDHdrFSAbs, hu, hu0, hs1, hs0]
      rw [he]
      exact hw'.normHop _
    obtain ⟨⟨⟨⟨x, X⟩, xid⟩, f⟩, u⟩ := z
    by_cases hs : xid.epochSafe ΔFS ΔPCS k = true
    · simp only [hs, ite_true] at hs1
      refine ⟨?_, ?_, hhop⟩
      · rw [hs1, hu]
        change AuthFSInv k sa (((x, smAuxOfIDAD hdrAD (acdIDHdrDeliver G D hdrAD maxSkip
          maxStored ΔFS ΔPCS k (fsSimRcv sa₀ x) (ckaShadow x.s.ck) X.1 xid p h ad c).2.1.2), _),
            u)
        rw [smAuxOfIDAD_deliver]
        exact hz.auth.flag _
      · rw [hs1]
        exact hz.rcvk1
    · simp only [hs, Bool.false_eq_true, ite_false] at hs1
      refine ⟨?_, ?_, hhop⟩
      · rw [hs1, hu]
        exact hz.auth.flag _
      · rw [hs1]
        exact hz.rcvk1

omit [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [DecidableEq Msg]
  [DecidableEq W] in
/-- The invariant of the simulation over `acdIDHdrSM` holds at the initial state, for initial
CKA states related by `J`. -/
theorem acdIDHdrFSInv_init (C : CKADef Sc Msg Key) {J : Sc → Sc → Prop} (G : PRGDef Sa (Kt × Sa))
    (pub₀ : Msg → Msg) (hdrAD : W → ACDHdr Msg → AD) (k : ℕ) (rkS rk : RK) (i : Msg × Sc × Sc)
    (hi : J i.2.1 i.2.2) (sa : Sa) :
    ACDIDHdrFSInv C J G pub₀ hdrAD k rkS sa
      ((acdIDHdrFSInit pub₀ i rk : ACDIDFSSt Sc Msg RK Sa W Ct Kt),
        (⟨sa, sa, [], false⟩ : FSIntSt Sa W Ct AD)) := by
  have hR : PRGDef (RK × Key) (RK × Sa) := ⟨fun _ => (rk, sa)⟩
  refine ⟨authFSInv_init k rk i sa, ?_, ?_⟩
  · intro p _ ht _
    simp [acdIDHdrFSInit, smInit, CKAGameSt.init] at ht
  · have he : acdIDHdrFSAbs G k rkS sa ((acdIDHdrFSInit pub₀ i rk : ACDIDFSSt Sc Msg RK Sa W Ct Kt),
        (⟨sa, sa, [], false⟩ : FSIntSt Sa W Ct AD)) =
        (((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)), false) := by
      simp only [acdIDHdrFSAbs, acdIDHdrFSInit, fsIntAbs, fsStOfInt]
      rw [fsAbs_init]
      rfl
    rw [he]
    exact acdIDHdrHopInv_init C hR G pub₀ i hi rk

omit [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] in
/-- **Decryption from the log of the integrity game at a delivery into the epoch `k`.** On the
states of the invariant, for an injective `hdrAD`, at a delivery into the epoch `k` with a
successful key lookup, decryption from the log of the integrity game at the associated data
`hdrAD ad h` is the answer from the log of the game. -/
theorem ACDIDHdrFSInv.logDec_eq {C : CKADef Sc Msg Key} {J : Sc → Sc → Prop}
    {G : PRGDef Sa (Kt × Sa)} {pub₀ : Msg → Msg} {hdrAD : W → ACDHdr Msg → AD}
    (hinj : ∀ a h a' h', hdrAD a h = hdrAD a' h' → a = a' ∧ h = h')
    (maxSkip maxStored ΔFS ΔPCS : ℕ) {k : ℕ} {rkS : RK}
    {sa : Sa} (sa₀ : Sa) {z : ACDIDFSSt Sc Msg RK Sa W Ct Kt × FSIntSt Sa W Ct AD}
    (hz : ACDIDHdrFSInv C J G pub₀ hdrAD k rkS sa z) (p : CKAParty) (h : ACDHdr Msg) (ad : W)
    (c : Ct)
    (hhit : acdIDDlvHit G maxSkip maxStored ΔFS ΔPCS k (fsSimRcv sa₀ z.1.1.1.1)
      (ckaShadow z.1.1.1.1.s.ck) z.1.1.1.2.1 z.1.1.2 p h = true) :
    z.2.logDec h.2 (hdrAD ad h) c = (z.1.1.2.findEntry k h ad c).map SMIDLogEntry.pt := by
  have hR := hz.rcv_rel sa₀ p
  have hpub := (hz.rpubs p).1
  obtain ⟨⟨⟨⟨x, X⟩, xid⟩, f⟩, u⟩ := z
  obtain ⟨cut, hb⟩ := hz.hop.book
  have hinit : u.init = sa := hz.auth.fs.init
  have hR' : 1 ≤ (X.1 p).er → ((X.1 p).er = k → fsSimRcv sa x p = some sa ∧
      (fsSimRcv sa₀ x p).isSome) ∧ ((X.1 p).er ≠ k → fsSimRcv sa₀ x p = fsSimRcv sa x p) := by
    grind
  have hrcv : (fsIntAbs rkS x u).loc.rcv = fsSimRcv sa x := by
    funext p
    simp [fsIntAbs, fsAbs, fsSimRcv, fsStOfInt, hinit]
  simp only [acdIDDlvHit] at hhit
  cases he : xid.epochOf (ckaShadow x.s.ck) p h.1 with
  | none => simp [he] at hhit
  | some e =>
    simp only [he, Bool.and_eq_true, decide_eq_true_eq] at hhit
    obtain ⟨⟨rfl, -⟩, hk⟩ := hhit
    have hk' := (acdIDRKey_fix G maxSkip maxStored e sa (X.1 p) (fsSimRcv sa₀ x p)
      (fsSimRcv sa x p) hR' hpub h).1
    have hsome : (acdIDRKey G maxSkip maxStored
        ((acdIDFixSt G e sa (X.1 p)).withBase ⟨(), (), none, fsSimRcv sa x p⟩) h).isSome := by
      have := congrArg Option.isSome hk'
      simp only [Option.isSome_map] at this
      rw [this]
      exact hk
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
    have hb' := acdIDRKey_base_congr G maxSkip maxStored
      ((acdIDFixSt G e sa (X.1 p)).withBase ⟨(), (), none, fsSimRcv sa x p⟩)
      ((fsIntAbs rkS x u).toScheme.ck.st p) (by simp [SMSt.toScheme, hrcv, ACDIDSt.withBase]) h
    have hy' : acdIDRKey G maxSkip maxStored
        ((acdIDJoin (fsIntAbs rkS x u) (acdIDFixX G e sa X)).ck.st p) h =
        some (y.1.withBase ((fsIntAbs rkS x u).toScheme.ck.st p), y.2) := by
      have : (acdIDJoin (fsIntAbs rkS x u) (acdIDFixX G e sa X)).ck.st p =
          ((acdIDFixSt G e sa (X.1 p)).withBase ⟨(), (), none, fsSimRcv sa x p⟩).withBase
            ((fsIntAbs rkS x u).toScheme.ck.st p) := rfl
      rw [this, hb', hy]
      rfl
    obtain ⟨e', he', hund⟩ := ACDIDHdrInv.undelivered_of_rkey maxSkip maxStored hb p h _ hy'
    have hee : e' = e := Option.some.inj (he'.symm.trans he)
    subst hee
    have hlogj : ∀ l ∈ xid.log, l.j = l.hdr.2 := hb.log_j
    have hdecl := hz.auth.dec h.2 (hdrAD ad h) c
    simp only at hdecl
    rw [hdecl]
    simp only [SMAuthAux.logDec, smAuxOfIDAD, SMIDAux.findEntry, List.find?_map, Option.map_map]
    rw [List.find?_congr (l := xid.log) rfl (p₂ := SMIDLogEntry.isMatch e' h ad c) fun l hl => ?_]
    · rfl
    · simp only [Function.comp_apply, SMIDLogEntry.isMatch]
      by_cases hm : l.e = e' ∧ l.j = h.2 ∧ hdrAD l.ad l.hdr = hdrAD ad h ∧ l.ct = c
      · obtain ⟨h1, h2, h3, h4⟩ := hm
        have h3' := hinj _ _ _ _ h3
        have hd := hund l hl (by simp [acdTag, h1, h2])
        simp [h1, h2, h3'.1, h3'.2, h4, hd]
      · have : ¬ (l.delivered = false ∧ l.e = e' ∧ l.hdr = h ∧ l.ad = ad ∧ l.ct = c) := by
          rintro ⟨-, h1, h2, h3, h4⟩
          exact hm ⟨h1, by rw [hlogj l hl, h2], by rw [h2, h3], h4⟩
        simp only [decide_eq_false hm]
        grind

omit [Fintype RK] [Nonempty RK] [SampleableType Ct] in
/-- **The reduction over `acdIDHdrSM` raises no flag against the ideal integrity game.** On the
states of the invariant, for an injective `hdrAD`, from a state with the flag cleared, every
call of the simulator against the integrity game with decryption from its log leaves the flag
cleared. -/
theorem acdIDHdrFS_ideal_flag (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (hinj : ∀ a h a' h', hdrAD a h = hdrAD a' h' → a = a' ∧ h = h')
    (pub₀ : Msg → Msg) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored : ℕ)
    {J : Sc → Sc → Prop} (ΔFS ΔPCS t k : ℕ) (rkS : RK) (sa sa₀ : Sa)
    (z : ACDIDFSSt Sc Msg RK Sa W Ct Kt × FSIntSt Sa W Ct AD)
    (hz : ACDIDHdrFSInv C J G pub₀ hdrAD k rkS sa z)
    (hf : z.1.2 = false) (d : SMIDQuery W (ACDHdr Msg) Ct) (y)
    (hy : y ∈ (OracleAdv.simOracle
      (acdIDHdrFSImpl C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀)
      (fsIntOracle G D true) z d).support) :
    y.2.1.2 = false := by
  have hlog := fun p h ad c hhit =>
    hz.logDec_eq hinj maxSkip maxStored ΔFS ΔPCS sa₀ p h ad c hhit
  obtain ⟨⟨⟨⟨x, X⟩, xid⟩, f⟩, u⟩ := z
  simp only at hf
  subst hf
  have hcorr : u.corr = false := hz.auth.fs.corr
  by_cases hs : xid.epochSafe ΔFS ΔPCS k = true
  · cases d with
    | sm q =>
      by_cases hg : smIDGate xid (ckaShadow x.s.ck) q = true
      · rw [acdIDHdrFSImpl_simOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀ _ _
          u q hs hg, PMF.support_map] at hy
        obtain ⟨w, hw, rfl⟩ := hy
        simp [acdIDCut_snd, acdIDHdrFSSmF]
      · simp only [OracleAdv.simOracle, acdIDHdrFSImpl, hs, hg, ite_true, Bool.false_eq_true,
          ite_false, OracleAdv.run_ret, PMF.pure_map, PMF.support_pure,
          Set.mem_singleton_iff] at hy
        subst hy
        rfl
    | deliver p h ad c =>
      by_cases hhit : acdIDDlvHit G maxSkip maxStored ΔFS ΔPCS k (fsSimRcv sa₀ x)
          (ckaShadow x.s.ck) X.1 xid p h = true
      · have hl := hlog p h ad c hhit
        simp only [OracleAdv.simOracle, acdIDHdrFSImpl, hs, hhit, ite_true, OracleAdv.run_query,
          fsIntOracle, PMF.pure_bind, OracleAdv.run_ret, PMF.pure_map, PMF.support_pure,
          Set.mem_singleton_iff, hcorr, Bool.false_eq_true, ite_false] at hy
        subst hy
        simp only at hl
        simp [acdIDCut_snd, acdIDFSDlvOf, fsIntDecOf, hl]
      · simp only [Bool.not_eq_true] at hhit
        simp only [OracleAdv.simOracle, acdIDHdrFSImpl, hs, hhit, ite_true, Bool.false_eq_true,
          ite_false, OracleAdv.run_ret, PMF.pure_map, PMF.support_pure,
          Set.mem_singleton_iff] at hy
        subst hy
        simp [acdIDCut_snd, acdIDFSDlvOf]
  · simp only [OracleAdv.simOracle, acdIDHdrFSImpl, hs, Bool.false_eq_true, ite_false,
      OracleAdv.run_ret, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    rfl

end IntInvRun

/-! ## The FS-AEAD integrity hop over `acdIDHdrSM` and the integrity bound -/

section IntGame

variable {Sc Msg Key Rand RK Sa W Ct AD Kt : Type} [Fintype Rand] [Nonempty Rand] [SampleableType W]
  [SampleableType Ct] [Fintype RK] [Nonempty RK] [Inhabited Msg] [DecidableEq Msg]
  [DecidableEq W] [DecidableEq Ct] [DecidableEq AD]

omit [SampleableType Ct] [Inhabited Msg] [DecidableEq AD] in
/-- Running the FS-AEAD integrity reduction tree over `acdIDHdrSM` against an oracle is running
the adversary against the composed oracle from the drawn initial state, with the flag of a
forgery as output. -/
theorem acdIDHdrFSTree_run (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (sa₀ : Sa) (initP : PMF (Msg × Sc × Sc)) (tStar : PMF ℕ)
    (play : ℕ → Msg × ℕ → OracleAdv (SMIDQuery W (ACDHdr Msg) Ct) (ACDIDAns Sc Msg RK Sa W Ct Kt)
      Bool) {U : Type} (O' : U → FSIntQuery W Ct AD → PMF (FSIntAns Sa Ct W × U)) (u : U) :
    (OracleAdv.run O' (acdIDHdrFSTree C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k sa₀
        initP tStar play) u).map Prod.fst =
      tStar.bind fun t => initP.bind fun i => (PMF.uniformFintype RK).bind fun rk =>
        (PMF.uniformFintype RK).bind fun rkS =>
          (OracleAdv.run (OracleAdv.simOracle
            (acdIDHdrFSImpl C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀) O')
            (play t (i.1, 0)) (acdIDHdrFSInit pub₀ i rk, u)).map fun x => x.2.1.2 := by
  simp only [acdIDHdrFSTree, OracleAdv.run_rand, PMF.map_bind]
  refine congrArg _ (funext fun t => congrArg _ (funext fun i =>
    congrArg _ (funext fun rk => congrArg _ (funext fun rkS => ?_))))
  rw [OracleAdv.run_bind, OracleAdv.run_simulate]
  simp [PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map]
  rfl

omit [Fintype RK] [Nonempty RK] in
/-- **The simulator of the integrity hop over `acdIDHdrSM` against the real integrity game is
the hop oracle**, carried by the abstraction, up to `acdIDNormHop`, on the states of the
invariant. -/
theorem acdIDHdrFS_step (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored : ℕ)
    {J : Sc → Sc → Prop} {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS) (t k : ℕ) (rkS : RK)
    (sa sa₀ : Sa) (hF : ∀ x n, pnX (acdIDFixSt G k sa x) n = pnX x n)
    (z : ACDIDFSSt Sc Msg RK Sa W Ct Kt × FSIntSt Sa W Ct AD)
    (hz : ACDIDHdrFSInv C J G pub₀ hdrAD k rkS sa z) (d : SMIDQuery W (ACDHdr Msg) Ct) :
    (OracleAdv.simOracle
        (acdIDHdrFSImpl C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀)
        (fsIntOracle G D false) z d).map (Prod.map id (acdIDHdrFSAbs G k rkS sa)) =
      (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
        (constRoot (Key := Key) (rkS, sa)) (acdIDHdrFSAbs G k rkS sa z) d).map
        (Prod.map id acdIDNormHop) := by
  cases d with
  | sm q =>
    exact acdIDHdrFS_step_sm C R G D hdrAD pub₀ pnX maxSkip maxStored hFS hPCS t k rkS sa sa₀ hF
      false z hz q
  | deliver p h ad c =>
    exact acdIDHdrFS_step_dlv C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa sa₀ z
      hz p h ad c

variable [Fintype Sa] [Nonempty Sa]

/-- **The real side of the FS-AEAD integrity hop over `acdIDHdrSM`.** For a CKA correct along
`J`, an initialisation that is the lift of `initP` with initial states related by `J`,
`2 ≤ ΔFS`, `1 ≤ ΔPCS`, and a skip check `pnOk` read through a check `pnX` that does not see
`acdIDFixSt`, the real FS-AEAD integrity game of `G` and `D` at the reduction `acdIDHdrFSRed` is
the hop game with a uniform root output at the epoch `k`. -/
theorem acdIDHdrFS_real_eq (C : CKADef Sc Msg Key) [CKACoins C Rand] {J : Sc → Sc → Prop}
    (hJ : CKACorrect C J) (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg → AD)
    (pub₀ : Msg → Msg) (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      pnOk (x.withBase b) = pnX x) (maxSkip maxStored : ℕ)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS) (k : ℕ)
    (hF : ∀ sa x n, pnX (acdIDFixSt G k sa x) n = pnX x n)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt)) :
    fsaead_int_game G D false
        (acdIDHdrFSRed C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A) =
      acdIDHdrHopGame C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k unifRoot A := by
  rw [acdIDHdrHopGame_eq_liftPMF C initP hinit]
  unfold fsaead_int_game
  congr 1
  have h1 : ∀ sa : Sa,
      (OracleAdv.run (fsIntOracle G D false)
        (acdIDHdrFSRed C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A)
        ⟨sa, sa, [], false⟩).map Prod.fst =
      A.tStar.bind fun t => initP.bind fun i => (PMF.uniformFintype RK).bind fun rk =>
        (PMF.uniformFintype RK).bind fun rkS =>
          (OracleAdv.run (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
            (constRoot (Key := Key) (rkS, sa))) (A.play t (i.1, 0))
            (((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)), false)).map
              fun x => x.2.2 := by
    intro sa
    rw [acdIDHdrFSRed, acdIDHdrFSTree_run]
    refine congrArg _ (funext fun t => ?_)
    refine PMF.bind_congr_support _ _ _ fun i hi => congrArg _ (funext fun rk =>
      congrArg _ (funext fun rkS => ?_))
    have hN : ∀ x n, pnX (acdIDNormSt x) n = pnX x n :=
      pnX_normSt pnOk pnX hpn ⟨i.2.1, rk, none, none⟩
    have hsim := OracleAdv.run_map_state_of_inv _
      (fun s d => (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
        (constRoot (Key := Key) (rkS, sa)) s d).map (Prod.map id acdIDNormHop))
      (acdIDHdrFSAbs G k rkS sa) (ACDIDHdrFSInv C J G pub₀ hdrAD k rkS sa)
      (fun z d hz y hy => acdIDHdrFS_inv C R G D hdrAD pub₀ pnOk pnX hpn maxSkip maxStored hJ
        hFS hPCS t k rkS sa (Classical.arbitrary Sa) (hF sa) false z hz d y hy)
      (fun z d hz => acdIDHdrFS_step C R G D hdrAD pub₀ pnX maxSkip maxStored hFS hPCS t k rkS
        sa (Classical.arbitrary Sa) (hF sa) z hz d)
      (A.play t (i.1, 0)) (acdIDHdrFSInit pub₀ i rk, ⟨sa, sa, [], false⟩)
      (acdIDHdrFSInv_init C G pub₀ hdrAD k rkS rk i (hJi i hi) sa)
    have hreal := OracleAdv.run_map_state
      (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
        (constRoot (Key := Key) (rkS, sa)))
      (fun s d => (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
        (constRoot (Key := Key) (rkS, sa)) s d).map (Prod.map id acdIDNormHop))
      acdIDNormHop (fun s d => acdIDHdrHopOracle_normHop C R G D hdrAD pnX hN maxSkip maxStored
        ΔFS ΔPCS t k _ s d) (A.play t (i.1, 0))
      (((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)), false)
    have he : acdIDHdrFSAbs G k rkS sa ((acdIDHdrFSInit pub₀ i rk : ACDIDFSSt Sc Msg RK Sa W Ct Kt),
        (⟨sa, sa, [], false⟩ : FSIntSt Sa W Ct AD)) =
        (((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)), false) := by
      simp only [acdIDHdrFSAbs, acdIDHdrFSInit, fsIntAbs, fsStOfInt]
      rw [fsAbs_init]
      rfl
    have hNi : acdIDNormHop ((((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)),
        false) : ACDIDHopSt Sc Msg RK Sa W Ct Kt) =
        (((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)), false) := rfl
    rw [he] at hsim
    rw [hNi] at hreal
    have hs := congrArg (PMF.map fun x => x.2.2) hsim
    have hr := congrArg (PMF.map fun x => x.2.2) hreal
    rw [PMF.map_comp] at hs hr
    exact hs.trans hr.symm
  simp only [h1]
  have h2 : ∀ (t : ℕ) (i : Msg × Sc × Sc) (rk : RK),
      (OracleAdv.run (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
        unifRoot) (A.play t (i.1, 0))
        (((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)), false)).map
          (fun x => x.2.2) =
      (PMF.uniformFintype RK).bind fun rkS => (PMF.uniformFintype Sa).bind fun sa =>
        (OracleAdv.run (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
          (constRoot (Key := Key) (rkS, sa))) (A.play t (i.1, 0))
          (((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)), false)).map
            fun x => x.2.2 := by
    intro t i rk
    rw [acdIDHdrHop_run_eager_unif, PMF.map_bind, PMF.uniform_prod_eq_bind, PMF.bind_bind]
    refine congrArg _ (funext fun rkS => ?_)
    rw [PMF.bind_map]
    rfl
  simp only [h2, PMF.bind_comm (PMF.uniformFintype Sa)]

/-- **The ideal side of the FS-AEAD integrity hop over `acdIDHdrSM`.** For an injective
`hdrAD`, against the integrity game with decryption from its log, the reduction `acdIDHdrFSRed`
never outputs `true`. -/
theorem acdIDHdrFS_ideal_eq_zero (C : CKADef Sc Msg Key) [CKACoins C Rand] {J : Sc → Sc → Prop}
    (hJ : CKACorrect C J) (initP : PMF (Msg × Sc × Sc))
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg → AD)
    (hinj : ∀ a h a' h', hdrAD a h = hdrAD a' h' → a = a' ∧ h = h')
    (pub₀ : Msg → Msg) (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      pnOk (x.withBase b) = pnX x) (maxSkip maxStored : ℕ)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS) (k : ℕ)
    (hF : ∀ sa x n, pnX (acdIDFixSt G k sa x) n = pnX x n)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt)) :
    prTrue (fsaead_int_game G D true
      (acdIDHdrFSRed C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A))
        Heap.empty = 0 := by
  unfold fsaead_int_game
  rw [prTrue_liftPMF, PMF.apply_eq_zero_iff]
  simp only [PMF.support_bind, Set.mem_iUnion, not_exists]
  intro sa _
  rw [acdIDHdrFSRed, acdIDHdrFSTree_run]
  simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image, not_exists,
    not_and]
  intro t _ i hi rk _ rkS _ x hx
  have h := OracleAdv.run_support_inv _
    (fun z => ACDIDHdrFSInv C J G pub₀ hdrAD k rkS sa z ∧ z.1.2 = false)
    (fun z d y hz hy => ⟨acdIDHdrFS_inv C R G D hdrAD pub₀ pnOk pnX hpn maxSkip maxStored hJ hFS
      hPCS t k rkS sa (Classical.arbitrary Sa) (hF sa) true z hz.1 d y hy,
      acdIDHdrFS_ideal_flag C R G D hdrAD hinj pub₀ pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa
        (Classical.arbitrary Sa) z hz.1 hz.2 d y hy⟩)
    (A.play t (i.1, 0)) _
    ⟨acdIDHdrFSInv_init C G pub₀ hdrAD k rkS rk i (hJi i hi) sa, rfl⟩ x hx
  simp [h.2]

/-- **The FS-AEAD integrity hop of the forgery event at the epoch `k`** over `acdIDHdrSM`: for
an injective `hdrAD`, the probability of a forgery at the epoch `k` in the hop game with a
uniform root output at the epoch `k` is at most the FS-AEAD integrity advantage of `G` and `D`
at the reduction `acdIDHdrFSRed … k initP A`. -/
theorem acdIDHdrHopGame_le_fsint (C : CKADef Sc Msg Key) [CKACoins C Rand] {J : Sc → Sc → Prop}
    (hJ : CKACorrect C J) (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg → AD)
    (hinj : ∀ a h a' h', hdrAD a h = hdrAD a' h' → a = a' ∧ h = h')
    (pub₀ : Msg → Msg) (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      pnOk (x.withBase b) = pnX x) (maxSkip maxStored : ℕ)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS) (k : ℕ)
    (hF : ∀ sa x n, pnX (acdIDFixSt G k sa x) n = pnX x n)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt)) :
    prTrue (acdIDHdrHopGame C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k unifRoot A)
        Heap.empty ≤
      FSAEAD_Int_Advantage G D
        (acdIDHdrFSRed C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A) := by
  rw [← acdIDHdrFS_real_eq C hJ initP hinit hJi R G D hdrAD pub₀ pnOk pnX hpn maxSkip maxStored
    hFS hPCS k hF A]
  have h0 := acdIDHdrFS_ideal_eq_zero C hJ initP hJi R G D hdrAD hinj pub₀ pnOk pnX hpn maxSkip
    maxStored hFS hPCS k hF A
  unfold FSAEAD_Int_Advantage Advantage
  simp [h0]

variable [DecidableEq RK] [DecidableEq Key] [Fintype Key] [Nonempty Key]

/-- **Integrity of the header-aware ACD construction.** For a CKA correct along `J` with a sound
explicit-randomness sending algorithm, an initialisation that is the lift of `initP` with
initial states related by `J`, an injective `hdrAD`, a skip check `pnOk` read through a check
`pnX` on the bookkeeping that does not see `acdIDFixSt`, `2 ≤ ΔFS`, `1 ≤ ΔPCS`, and an
adversary `A` whose interactions ask at most `N` queries, the integrity advantage of `A` against
`acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored` is at most the sum over the epochs
`k < N` of the CKA corruption advantage of `acdIDHdrCKARed … k A`, the PRF-PRNG advantage of `R`
at `acdIDHdrRootRed … k initP A`, and the FS-AEAD integrity advantage of `G` and `D` at
`acdIDHdrFSRed … k initP A`. -/
theorem acdIDHdrSM_intAdvantage_le (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) {J : Sc → Sc → Prop} (hJ : CKACorrect C J)
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg → AD)
    (hinj : ∀ a h a' h', hdrAD a h = hdrAD a' h' → a = a' ∧ h = h')
    (pub₀ : Msg → Msg) (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      pnOk (x.withBase b) = pnX x)
    (hF : ∀ k sa x n, pnX (acdIDFixSt G k sa x) n = pnX x n) (maxSkip maxStored : ℕ)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS) (N : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt))
    (hA : ∀ t pub, (A.play t pub).IsQueryBound N) :
    (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored).intAdvantage ΔFS ΔPCS A ≤
      ∑ k ∈ Finset.range N,
        (CKA_Corrupt_Advantage C ΔFS ΔPCS
            (acdIDHdrCKARed R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k A) +
          PRFPRNG_Advantage R
            (acdIDHdrRootRed C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A) +
          FSAEAD_Int_Advantage G D
            (acdIDHdrFSRed C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A)) :=
  (acdIDHdrSM_intAdvantage_le_unifRoot C hS hJ initP hinit hJi R G D hdrAD pub₀ pnOk pnX hpn
    maxSkip maxStored ΔFS ΔPCS N A hA).trans (Finset.sum_le_sum fun k _ => add_le_add le_rfl
      (acdIDHdrHopGame_le_fsint C hJ initP hinit hJi R G D hdrAD hinj pub₀ pnOk pnX hpn maxSkip
        maxStored hFS hPCS k (hF k) A))

end IntGame

end CatCrypt.Crypto.Messaging

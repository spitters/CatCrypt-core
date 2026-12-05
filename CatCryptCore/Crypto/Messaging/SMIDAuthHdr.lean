/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SMIDAuth
import CatCryptCore.Tactics.AutoDispatchExt

/-!
# Integrity of the header-aware ACD construction: the CKA and root hops

The module is a proof step with no numbered counterpart in ACD19 (Alwen, Coretti and Dodis,
EUROCRYPT 2019).

The CKA hop and the root hop of each forgery event of the integrity game over the header-aware
ACD construction `acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored`, whose AEAD `D` has
associated data in a type `AD` and encrypts at `hdrAD ad h`. The forgery events and the bound
`SMIDScheme.intAdvantage_le_sum_logBad` of `CatCryptCore.Crypto.Messaging.SMIDAuth` are generic
in the scheme and apply at `acdIDHdrSM` as they stand.

## The hop games beside the base

A state of the game over `acdIDHdrSM` is joined (`acdIDJoin`) from a state of the
secure-messaging game of the base with the AEAD `D` and the bookkeeping `ACDIDX` of the parties.
A query of the game reaches the base as `acdIDHdrBaseQuery hdrAD X q`, whose associated data are
`hdrAD ad h` at the header `h` of the next ciphertext of the party (`acdIDHdrSM_scheme_step`).
The skip check `pnOk` of a receipt is read through a check `pnX` on the bookkeeping, with
`pnOk (x.withBase b) = pnX x`: the bookkeeping update `acdIDHdrXUpd` stores the skipped keys of
the closed receiving chain when `pnX` holds. The hop game `acdIDHdrHopGame … k root A` runs the
oracle of the game with decryption from the log over these states, with the root step `root` at
the opening of the epoch `k`; at the real root step it is the truncated forgery game
(`acdIDHdrSM_logTruncGame_eq_hop`).

## The CKA and root hops

The CKA reduction `acdIDHdrCKARed` sets the CKA challenge at the epoch `k` and simulates the hop
game through `smCKAImplAt` at the AEAD `D`; its CKA games are the hop games with the root steps
`ckaHopRoot R idealK` (`acdIDHdrHopGame_eq_cka`). The PRF-PRNG reduction `acdIDHdrRootRed` asks
the root step at the opening of the epoch `k` to the `prf` oracle through `smRootImplAt`; its
PRF-PRNG games are the hop games with the root KDF on a uniform key and with a uniform root
output (`acdIDHdrRoot_real_eq`, `acdIDHdrRoot_ideal_eq`). Hence
(`acdIDHdrSM_intAdvantage_le_unifRoot`)

  `Adv_int(A) ≤ ∑_{k < N} (Adv_CKA(acdIDHdrCKARed k A) + Adv_PRF-PRNG(acdIDHdrRootRed k A) +
    Pr[acdIDHdrHopGame k unifRoot A])`.

## Main definitions

* `acdIDHdrBaseQuery`, `acdIDHdrXInit`, `ACDIDSt.recvXHdr`, `acdIDHdrXUpd` — the bookkeeping
  beside the base
* `acdIDHdrDeliver` — the delivery beside the base
* `acdIDHdrSmF`, `acdIDHdrDlvF`, `acdIDHdrHopStep`, `acdIDHdrHopOracle`, `acdIDHdrHopGame` — the
  hop games
* `acdIDHdrCKAFwd`, `acdIDHdrCKAImpl`, `acdIDHdrCKATree`, `acdIDHdrCKARed` — the CKA reduction
* `acdIDHdrRootImpl`, `acdIDHdrRootTree`, `acdIDHdrRootRed` — the PRF-PRNG reduction

## Main results

* `acdIDHdrSM_scheme_step`, `acdIDHdrDeliver_join` — the oracle over `acdIDHdrSM` beside the
  base
* `acdIDHdrSM_logTruncGame_eq_hop` — the truncated forgery game is the hop game at the real root
* `acdIDHdrHopGame_eq_cka`, `acdIDHdrSM_logTruncGame_le_cka` — the CKA hop
* `acdIDHdrRoot_real_eq`, `acdIDHdrRoot_ideal_eq`, `acdIDHdrHopGame_le_root` — the root hop
* `acdIDHdrSM_intAdvantage_le_unifRoot` — the bound above
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open scoped ENNReal

/-! ## The bookkeeping of the header-aware construction beside the base -/

section Join

variable {Sc Msg Key Rand RK Sa W Ct AD Kt : Type}

/-- The query of the base for the query `q` of the game with the bookkeeping `X`: the
associated data `hdrAD ad h` of the AEAD at the header `h` of the next ciphertext of the
party. -/
def acdIDHdrBaseQuery (hdrAD : W → ACDHdr Msg → AD) (X : ACDIDX Sa Msg Kt) :
    SMQuery W → SMQuery W AD
  | .ratchet p => .ratchet p
  | .recv p => .recv p
  | .send p m => .send p (m.1, hdrAD m.2 (acdIDHdr X p))
  | .chall p m => .chall p (m.1, hdrAD m.2 (acdIDHdr X p))
  | .corrupt p => .corrupt p

/-- The initial bookkeeping of the header-aware construction at the public value `T` of the
initialisation: both parties start with the public value `(pub₀ T, 0)` of their sending
epoch. -/
def acdIDHdrXInit (pub₀ : Msg → Msg) (T : Msg) : ACDIDX Sa Msg Kt :=
  (fun _ => ⟨⟨(), (), none, none⟩, (pub₀ T, 0), 0, 0, 0, 0, [], []⟩, 0)

/-- The bookkeeping of party `p` after receiving the public value `(T, PN)` with the receiving
chain `rcv` of its closed receiving epoch, when the skip check has the result `ok`. -/
def ACDIDSt.recvXHdr (G : PRGDef Sa (Kt × Sa)) (ok : Bool) (x : ACDIDSt Sc RK Sa Msg Kt)
    (rcv : Option Sa) (T : Msg × ℕ) : ACDIDSt Sc RK Sa Msg Kt :=
  ⟨x.base, x.pubS, x.ns, x.ep + 1, x.ep + 1, 0, (x.ep + 1, T) :: x.rpubs,
    (if x.er = 0 then [] else bif ok then
      (rcv.map fun sa => ACDIDSt.skipKeys G x.er sa x.nr (T.2 - x.nr)).getD [] else []) ++
      x.store⟩

/-- The bookkeeping of the header-aware construction after the query `q` with the answer `a` of
the game over the base, from the skip check `pnX` on the bookkeeping, the receiving chains `rcv`,
the epoch counters `sh` and the CKA message `T₀` in transit. -/
def acdIDHdrXUpd (G : PRGDef Sa (Kt × Sa)) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (rcv : CKAParty → Option Sa) (sh : CKAGameSt Unit Unit) (T₀ : Msg) (X : ACDIDX Sa Msg Kt) :
    SMQuery W → SMAns Sc Msg RK Sa Ct → ACDIDX Sa Msg Kt
  | .ratchet p, .msg T => (Function.update X.1 p
      ⟨(X.1 p).base, (T, (X.1 p).ns), 0, (X.1 p).ep + 1, (X.1 p).er, (X.1 p).nr, (X.1 p).rpubs,
        (X.1 p).store⟩, (X.1 p).ns)
  | .recv p, _ => if sh.canRecv p then
      (Function.update X.1 p ((X.1 p).recvXHdr G (pnX (X.1 p) X.2) (rcv p) (T₀, X.2)), X.2)
      else X
  | .send p _, .ct _ => (Function.update X.1 p { X.1 p with ns := (X.1 p).ns + 1 }, X.2)
  | .chall p _, .ct _ => (Function.update X.1 p { X.1 p with ns := (X.1 p).ns + 1 }, X.2)
  | _, _ => X

variable [Fintype Rand] [Nonempty Rand] [SampleableType W] [SampleableType Ct]
  [SampleableType Kt] [Fintype RK] [Nonempty RK] [Inhabited Msg] [DecidableEq Msg]

omit [SampleableType Kt] in
/-- **The oracle over `acdIDHdrSM` from the oracle over the base.** Under the invariant `ACDInv`
and for a skip check `pnOk` read through the check `pnX` on the bookkeeping, each call of the
corruption-game oracle over `acdIDHdrSM` at a joined state is the call of `smOracleOf` at the
real root step over the base with the AEAD `D`, on the query `acdIDHdrBaseQuery hdrAD X q`, with
the answer and the bookkeeping completed. -/
theorem acdIDHdrSM_scheme_step (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      pnOk (x.withBase b) = pnX x) (maxSkip maxStored : ℕ)
    (J : Sc → Sc → Prop) (ΔFS ΔPCS t : ℕ) (ideal : Bool) (σ : SMSt Sc Msg RK Sa)
    (X : ACDIDX Sa Msg Kt) (hs : ACDInv C R J σ) (q : SMQuery W) :
    smSchemeOracle (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored).toSMScheme ΔFS ΔPCS t
        ideal (acdIDJoin σ X) q =
      (smOracleOf C R G D ΔFS ΔPCS t ideal (realRoot R) σ (acdIDHdrBaseQuery hdrAD X q)).map
        fun y => (acdIDAns (X.1 q.party) y.1,
          acdIDJoin y.2 (acdIDHdrXUpd G pnX σ.loc.rcv (ckaShadow σ.ck) σ.ck.msg X q y.1)) := by
  cases q with
  | ratchet p =>
    simp only [smSchemeOracle, smOracleOf, realRoot, ite_self, PMF.pure_bind, acdIDHdrBaseQuery]
    by_cases hc : σ.ck.canSend p = true
    · have hc' : (acdIDJoin σ X).ck.canSend p = true := hc
      simp only [hc, hc', ite_true, PMF.map_bind, PMF.pure_map]
      refine congrArg _ (funext fun r => ?_)
      simp only [acdIDAns, acdIDHdrXUpd, acdIDJoin, acdIDHdrSM, acdIDHdrBase, acdSMAD,
        CKAGameSt.sent]
      refine congrArg PMF.pure (Prod.ext rfl ?_)
      simp only [SMSchemeSt.mk.injEq, CKAGameSt.mk.injEq]
      refine ⟨⟨funext fun q => ?_, trivial, rfl⟩, rfl⟩
      by_cases hq : q = p
      · subst hq
        simp [SMSt.toScheme, ACDIDSt.withBase, SMLoc.opened]
      · simp [SMSt.toScheme, ACDIDSt.withBase, SMLoc.opened, Function.update_of_ne hq]
    · have hc' : (acdIDJoin σ X).ck.canSend p = false := Bool.eq_false_iff.mpr hc
      simp only [hc', Bool.false_eq_true, ite_false, PMF.pure_map, hc]
      rfl
  | recv p =>
    simp only [smSchemeOracle, smOracleOf, acdIDHdrBaseQuery]
    by_cases hc : σ.ck.canRecv p = true
    · have hc' : (acdIDJoin σ X).ck.canRecv p = true := hc
      have hok : ∀ (b : SMPartySt Sc RK Sa) (n : ℕ),
          pnOk ⟨b, (X.1 p).pubS, (X.1 p).ns, (X.1 p).ep, (X.1 p).er, (X.1 p).nr, (X.1 p).rpubs,
            (X.1 p).store⟩ n = pnX (X.1 p) n := fun b n => congrFun (hpn (X.1 p) b) n
      simp only [hc, hc', ite_true, PMF.pure_map, SMLoc.received, (hs.recv p hc).1]
      refine congrArg PMF.pure (Prod.ext rfl (SMSchemeSt.ext_of ?_ rfl
        (by simp [acdIDHdrXUpd, hc, acdIDJoin, CKAGameSt.recvd]) rfl))
      funext q
      by_cases hq : q = p
      · subst hq
        simp [acdIDHdrXUpd, hc, acdIDJoin, acdIDHdrSM, acdIDHdrBase, acdSMAD, CKAGameSt.recvd,
          SMLoc.recvY, SMSt.toScheme, ACDIDSt.withBase, ACDIDSt.recvXHdr, hok]
      · simp [acdIDHdrXUpd, hc, acdIDJoin, CKAGameSt.recvd, SMLoc.recvY,
          SMSt.toScheme, ACDIDSt.withBase, Function.update_of_ne hq]
    · have hc' : (acdIDJoin σ X).ck.canRecv p = false := Bool.eq_false_iff.mpr hc
      simp only [hc, hc', Bool.false_eq_true, ite_false, PMF.pure_map, acdIDHdrXUpd,
        ckaShadow_canRecv]
      rfl
  | send p m =>
    have ht : (acdIDJoin σ X).ck.t = σ.ck.t := rfl
    simp only [smSchemeOracle, smOracleOf, acdIDHdrBaseQuery, SMQuery.party, ht]
    cases hsnd : σ.loc.snd p with
    | none =>
      have h0 : (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored).send
          ((acdIDJoin σ X).ck.st p) m = none := by
        simp [acdIDHdrSM, acdIDHdrBase, acdSMAD, acdIDJoin, SMSt.toScheme, ACDIDSt.withBase,
          hsnd]
      simp only [h0, PMF.pure_map]
      split_ifs <;> rfl
    | some sa =>
      by_cases hc : (ckaSender (σ.ck.t p) == p) = true
      · simp only [hc, ite_true, PMF.pure_map]
        have h1 : (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored).send
            ((acdIDJoin σ X).ck.st p) m =
            some (⟨⟨σ.ck.st p, σ.loc.rk p, some (G.stretch sa).2, σ.loc.rcv p⟩, (X.1 p).pubS,
              (X.1 p).ns + 1, (X.1 p).ep, (X.1 p).er, (X.1 p).nr, (X.1 p).rpubs, (X.1 p).store⟩,
              D.encrypt (G.stretch sa).1 m.1 (hdrAD m.2 (acdIDHdr X p))) := by
          simp [acdIDHdrSM, acdIDHdrBase, acdSMAD, acdIDJoin, SMSt.toScheme, ACDIDSt.withBase,
            hsnd, acdIDHdr]
        simp only [h1]
        refine congrArg PMF.pure (Prod.ext rfl (SMSchemeSt.ext_of ?_ rfl rfl rfl))
        funext q
        by_cases hq : q = p
        · subst hq
          simp [acdIDHdrXUpd, acdIDJoin, SMSchemeSt.upd, SMLoc.advanced, SMSt.toScheme,
            ACDIDSt.withBase]
        · simp [acdIDHdrXUpd, acdIDJoin, SMSchemeSt.upd, SMLoc.advanced, SMSt.toScheme,
            ACDIDSt.withBase, Function.update_of_ne hq]
      · simp only [hc, Bool.false_eq_true, ite_false, PMF.pure_map]
        rfl
  | chall p m =>
    have ht : (acdIDJoin σ X).ck.t = σ.ck.t := rfl
    have hd : (acdIDJoin σ X).done = σ.loc.done := rfl
    simp only [smSchemeOracle, smOracleOf, acdIDHdrBaseQuery, SMQuery.party, ht, hd, challOk]
    cases hsnd : σ.loc.snd p with
    | none =>
      have h0 : (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored).send
          ((acdIDJoin σ X).ck.st p) m = none := by
        simp [acdIDHdrSM, acdIDHdrBase, acdSMAD, acdIDJoin, SMSt.toScheme, ACDIDSt.withBase,
          hsnd]
      simp only [h0, PMF.pure_map]
      split_ifs <;> rfl
    | some sa =>
      by_cases hc : (!σ.loc.done && (ckaSender (σ.ck.t p) == p) && (σ.ck.t p == t)) = true
      · simp only [hc, ite_true, PMF.map_bind, PMF.pure_map]
        have h1 : (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored).send
            ((acdIDJoin σ X).ck.st p) m =
            some (⟨⟨σ.ck.st p, σ.loc.rk p, some (G.stretch sa).2, σ.loc.rcv p⟩, (X.1 p).pubS,
              (X.1 p).ns + 1, (X.1 p).ep, (X.1 p).er, (X.1 p).nr, (X.1 p).rpubs, (X.1 p).store⟩,
              D.encrypt (G.stretch sa).1 m.1 (hdrAD m.2 (acdIDHdr X p))) := by
          simp [acdIDHdrSM, acdIDHdrBase, acdSMAD, acdIDJoin, SMSt.toScheme, ACDIDSt.withBase,
            hsnd, acdIDHdr]
        simp only [h1]
        cases ideal
        · simp only [challCt, Bool.false_eq_true, ite_false, PMF.pure_bind]
          refine congrArg PMF.pure (Prod.ext rfl (SMSchemeSt.ext_of ?_ rfl rfl rfl))
          funext q
          by_cases hq : q = p
          · subst hq
            simp [acdIDHdrXUpd, acdIDJoin, SMSchemeSt.upd, SMLoc.advanced, SMSt.toScheme,
              ACDIDSt.withBase]
          · simp [acdIDHdrXUpd, acdIDJoin, SMSchemeSt.upd, SMLoc.advanced, SMSt.toScheme,
              ACDIDSt.withBase, Function.update_of_ne hq]
        · simp only [challCt, ite_true, acdIDHdrSM, acdIDHdrBase, acdSMAD]
          refine congrArg _ (funext fun c => ?_)
          refine congrArg PMF.pure (Prod.ext rfl (SMSchemeSt.ext_of ?_ rfl rfl rfl))
          funext q
          by_cases hq : q = p
          · subst hq
            simp [acdIDHdrXUpd, acdIDJoin, SMSchemeSt.upd, SMLoc.advanced, SMSt.toScheme,
              ACDIDSt.withBase]
          · simp [acdIDHdrXUpd, acdIDJoin, SMSchemeSt.upd, SMLoc.advanced, SMSt.toScheme,
              ACDIDSt.withBase, Function.update_of_ne hq]
      · simp only [hc, Bool.false_eq_true, ite_false, PMF.pure_map]
        rfl
  | corrupt p =>
    have hcor : ckaAllowCorr ΔFS ΔPCS t (acdIDJoin σ X).ck p = ckaAllowCorr ΔFS ΔPCS t σ.ck p :=
      rfl
    simp only [smSchemeOracle, smOracleOf, acdIDHdrBaseQuery, PMF.pure_map, hcor]
    cases ckaAllowCorr ΔFS ΔPCS t σ.ck p
    · rfl
    · rfl

end Join

/-! ## Deliveries beside the base -/

section Deliver

variable {Sc Msg Key Rand RK Sa W Ct AD Kt : Type} [SampleableType W] [SampleableType Ct]
  [SampleableType Kt]
  [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct]

/-- **The delivery of the game with decryption from the log beside the base** for the
header-aware construction, with the receiving chains `rcv` and the epoch counters `sh`: the
answer from the log, the bookkeeping of the parties and of the game after it, and the flag of a
forgery at the epoch `k`, whose decryption is at the associated data `hdrAD ad h`. -/
def acdIDHdrDeliver (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD)
    (maxSkip maxStored ΔFS ΔPCS k : ℕ) (rcv : CKAParty → Option Sa) (sh : CKAGameSt Unit Unit)
    (X : CKAParty → ACDIDSt Unit Unit Sa Msg Kt) (x : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct)
    (p : CKAParty) (h : ACDHdr Msg) (ad : W) (c : Ct) :
    Option W ×
      ((CKAParty → ACDIDSt Unit Unit Sa Msg Kt) × SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct) × Bool :=
  match x.epochOf sh p h.1 with
  | none => (none, (X, x), false)
  | some e =>
    if x.safe ΔFS ΔPCS p e h.2 then
      match acdIDRKey G maxSkip maxStored (acdIDRcvSt rcv X p) h with
      | none => (none, (X, x), false)
      | some y =>
        ((x.findEntry e h ad c).map SMIDLogEntry.pt,
          (match x.findEntry e h ad c with
            | some _ => (Function.update X p y.1, x.mark e h ad c)
            | none => (X, x)),
          decide (e = k) &&
            (D.decrypt y.2 c (hdrAD ad h) != (x.findEntry e h ad c).map SMIDLogEntry.pt))
    else (none, (X, x), false)

omit [SampleableType Ct] [SampleableType Kt] in
/-- A delivery of the header-aware construction keeps the answered corruptions. -/
theorem acdIDHdrDeliver_epochSafe (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (maxSkip maxStored ΔFS ΔPCS k k' : ℕ)
    (rcv : CKAParty → Option Sa) (sh : CKAGameSt Unit Unit)
    (X : CKAParty → ACDIDSt Unit Unit Sa Msg Kt) (x : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct)
    (p : CKAParty) (h : ACDHdr Msg) (ad : W) (c : Ct) :
    (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k rcv sh X x p h ad c).2.1.2.epochSafe
      ΔFS ΔPCS k' = x.epochSafe ΔFS ΔPCS k' := by
  unfold acdIDHdrDeliver
  split
  · rfl
  · split_ifs
    · split
      · rfl
      · split <;> rfl
    · rfl

variable [Fintype Rand] [Nonempty Rand] [Fintype RK] [Nonempty RK] [Inhabited Msg]

omit [Fintype Rand] [Nonempty Rand] in
omit [SampleableType Kt] in
/-- **The delivery over `acdIDHdrSM` beside the base.** The delivery with decryption from the
log at a joined state, and the forgery event at the epoch `k`, are those of `acdIDHdrDeliver` at
the receiving chains and the epoch counters of the base. -/
theorem acdIDHdrDeliver_join (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS k : ℕ) (σ : SMSt Sc Msg RK Sa) (X : ACDIDX Sa Msg Kt)
    (x : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct) (p : CKAParty) (h : ACDHdr Msg) (ad : W)
    (c : Ct) :
    smIDDeliver (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored) ΔFS ΔPCS (fun _ => true)
        (acdIDJoin σ X, x) p h ad c =
      ((acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k σ.loc.rcv (ckaShadow σ.ck) X.1 x
          p h ad c).1,
        (acdIDJoin σ ((acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k σ.loc.rcv
          (ckaShadow σ.ck) X.1 x p h ad c).2.1.1, X.2),
          (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k σ.loc.rcv (ckaShadow σ.ck)
            X.1 x p h ad c).2.1.2)) ∧
    smIDBadAt (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored) ΔFS ΔPCS k
        (acdIDJoin σ X, x) (.deliver p h ad c) =
      (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k σ.loc.rcv (ckaShadow σ.ck) X.1 x
        p h ad c).2.2 := by
  have hst : (acdIDJoin σ X).ck.st p =
      (acdIDRcvSt σ.loc.rcv X.1 p).withBase (σ.toScheme.ck.st p) := rfl
  have hk : (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored).rkey
      ((acdIDJoin σ X).ck.st p) h =
      (acdIDRKey G maxSkip maxStored (acdIDRcvSt σ.loc.rcv X.1 p) h).map
        fun y => (y.1.withBase (σ.toScheme.ck.st p), y.2) := by
    rw [hst]
    exact acdIDRKey_base_congr G maxSkip maxStored (acdIDRcvSt σ.loc.rcv X.1 p)
      (σ.toScheme.ck.st p) rfl h
  have hsh : ckaShadow (acdIDJoin σ X).ck = ckaShadow σ.ck := rfl
  simp only [smIDDeliver, smIDBadAt, acdIDHdrDeliver, hk, hsh]
  have hpub : (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored).hdrPub h = h.1 := rfl
  have hpos : (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored).hdrPos h = h.2 := rfl
  simp only [hpub, hpos]
  cases he : x.epochOf (ckaShadow σ.ck) p h.1 with
  | none => exact ⟨rfl, rfl⟩
  | some e =>
    by_cases hsafe : x.safe ΔFS ΔPCS p e h.2 = true
    · simp only [hsafe, ite_true]
      cases hr : acdIDRKey G maxSkip maxStored (acdIDRcvSt σ.loc.rcv X.1 p) h with
      | none => exact ⟨rfl, by simp⟩
      | some y =>
        cases hf : x.findEntry e h ad c with
        | none =>
          refine ⟨rfl, ?_⟩
          simp only [Bool.and_true, Option.map_some, Option.map_none]
          rfl
        | some l =>
          refine ⟨?_, ?_⟩
          rotate_left
          · simp only [Bool.and_true, Option.map_some]
            rfl
          simp only [Option.map_some, Prod.mk.injEq, true_and, and_true]
          refine SMSchemeSt.ext_of (funext fun q => ?_) rfl rfl rfl
          by_cases hq : q = p
          · subst hq
            simp [SMSchemeSt.upd, acdIDJoin]
          · simp [SMSchemeSt.upd, acdIDJoin, Function.update_of_ne hq]
    · simp [hsafe]

end Deliver

/-! ## The truncated forgery game beside the base -/

section Hop

variable {Sc Msg Key Rand RK Sa W Ct AD Kt : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [SampleableType Kt] [Fintype RK] [Nonempty RK]
  [Inhabited Msg] [DecidableEq Msg]
  [DecidableEq W] [DecidableEq Ct]

/-- The answer and the state of the hop games over `acdIDHdrSM` after the query `q` of the
corruption game, answered by `y` over the base. -/
def acdIDHdrSmF (G : PRGDef Sa (Kt × Sa)) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt) (q : SMQuery W)
    (y : SMAns Sc Msg RK Sa Ct × SMSt Sc Msg RK Sa) :
    ACDIDAns Sc Msg RK Sa W Ct Kt × ACDIDHopSt Sc Msg RK Sa W Ct Kt :=
  (.sm ((acdIDAns (s.1.1.2.1 q.party) y.1).withHdr (acdIDHdr s.1.1.2 q.party)),
    (((y.2, acdIDHdrXUpd G pnX s.1.1.1.loc.rcv (ckaShadow s.1.1.1.ck) s.1.1.1.ck.msg s.1.1.2 q
        y.1),
      s.1.2.upd Prod.snd (ckaShadow s.1.1.1.ck) q
        ((acdIDAns (s.1.1.2.1 q.party) y.1).withHdr (acdIDHdr s.1.1.2 q.party))), s.2))

/-- The answer and the state of the hop games over `acdIDHdrSM` after a delivery. -/
def acdIDHdrDlvF (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD)
    (maxSkip maxStored ΔFS ΔPCS k : ℕ) (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt) (p : CKAParty)
    (h : ACDHdr Msg) (ad : W) (c : Ct) :
    ACDIDAns Sc Msg RK Sa W Ct Kt × ACDIDHopSt Sc Msg RK Sa W Ct Kt :=
  (.dec (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k s.1.1.1.loc.rcv
      (ckaShadow s.1.1.1.ck) s.1.1.2.1 s.1.2 p h ad c).1,
    (((s.1.1.1, ((acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k s.1.1.1.loc.rcv
        (ckaShadow s.1.1.1.ck) s.1.1.2.1 s.1.2 p h ad c).2.1.1, s.1.1.2.2)),
      (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k s.1.1.1.loc.rcv
        (ckaShadow s.1.1.1.ck) s.1.1.2.1 s.1.2 p h ad c).2.1.2),
      s.2 || (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k s.1.1.1.loc.rcv
        (ckaShadow s.1.1.1.ck) s.1.1.2.1 s.1.2 p h ad c).2.2))

/-- The flagged oracle of the game with decryption from the log over `acdIDHdrSM`, on the
states of the secure-messaging game of the base with the root step `root` at the opening of the
epoch `k` and the challenge and corruption gates of the challenge epoch `t`. -/
noncomputable def acdIDHdrHopStep (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (root : RK → Key → PMF (RK × Sa))
    (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt) :
    SMIDQuery W (ACDHdr Msg) Ct →
      PMF (ACDIDAns Sc Msg RK Sa W Ct Kt × ACDIDHopSt Sc Msg RK Sa W Ct Kt)
  | .sm q =>
    if smIDGate s.1.2 (ckaShadow s.1.1.1.ck) q then
      (smOracleOfAt C R G D ΔFS ΔPCS t k false root s.1.1.1
        (acdIDHdrBaseQuery hdrAD s.1.1.2 q)).map (acdIDHdrSmF G pnX s q)
    else PMF.pure (.sm .none, s)
  | .deliver p h ad c => PMF.pure (acdIDHdrDlvF G D hdrAD maxSkip maxStored ΔFS ΔPCS k s p h ad c)

/-- **The truncated hybrid over `acdIDHdrSM` with the root step `root` at the epoch `k`**:
`acdIDHdrHopStep` until the first answered corruption with the epoch `k` in its window, which is
answered by a rejection, and a rejection of every later query. -/
noncomputable def acdIDHdrHopOracle (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (root : RK → Key → PMF (RK × Sa))
    (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt) (d : SMIDQuery W (ACDHdr Msg) Ct) :
    PMF (ACDIDAns Sc Msg RK Sa W Ct Kt × ACDIDHopSt Sc Msg RK Sa W Ct Kt) :=
  (if s.1.2.epochSafe ΔFS ΔPCS k then
      acdIDHdrHopStep C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root s d
    else PMF.pure (.dec none, s)).map (acdIDCut ΔFS ΔPCS k)

/-- **The forgery game at the epoch `k` over `acdIDHdrSM` with the root step `root` at the epoch
`k`**: the run of `A` against `acdIDHdrHopOracle` from the initial state, with the flag of a
forgery as output. At the real root step it is the truncated forgery game with decryption from
the log (`acdIDHdrSM_logTruncGame_eq_hop`). -/
noncomputable def acdIDHdrHopGame (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (root : RK → Key → PMF (RK × Sa))
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt)) : SPComp Bool :=
  SPComp.bind (liftPMF A.tStar) fun t => SPComp.bind C.init fun i =>
    SPComp.bind (SPComp.sample RK) fun rk =>
      liftPMF ((OracleAdv.run
        (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root)
        (A.play t (i.1, 0))
        (((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)), false)).map
          fun x => x.2.2)

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- A query of the corruption game through the gate in the hop step over `acdIDHdrSM`. -/
theorem acdIDHdrHopStep_sm (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (root : RK → Key → PMF (RK × Sa))
    (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt) (q : SMQuery W)
    (hg : smIDGate s.1.2 (ckaShadow s.1.1.1.ck) q = true) :
    acdIDHdrHopStep C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root s (.sm q) =
      (smOracleOfAt C R G D ΔFS ΔPCS t k false root s.1.1.1
        (acdIDHdrBaseQuery hdrAD s.1.1.2 q)).map (acdIDHdrSmF G pnX s q) := by
  simp only [acdIDHdrHopStep, hg, ite_true]

omit [SampleableType Kt] in
/-- **The hop oracle over `acdIDHdrSM` at the real root step is the truncated oracle.** Under
the invariant `ACDInv`, each call of `acdIDHdrHopOracle` at the real root step, carried to the
states of the game over `acdIDHdrSM`, is the call of `smIDTruncOracle` with decryption from the
log, with the transitions into a corruption of the epoch `k` answered by a rejection. -/
theorem acdIDHdrHop_step (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      pnOk (x.withBase b) = pnX x) (maxSkip maxStored : ℕ)
    (J : Sc → Sc → Prop) (ΔFS ΔPCS t k : ℕ) (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt)
    (hs : ACDInv C R J s.1.1.1) (d : SMIDQuery W (ACDHdr Msg) Ct) :
    (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k (realRoot R) s d).map
        (Prod.map id acdIDEmb) =
      (smIDTruncOracle (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored) ΔFS ΔPCS t false
        (fun _ => true) k (acdIDEmb s) d).map (acdIDCut ΔFS ΔPCS k) := by
  obtain ⟨⟨⟨σ, X⟩, x⟩, b⟩ := s
  have hc : (Prod.map id acdIDEmb ∘ acdIDCut ΔFS ΔPCS k) =
      (acdIDCut ΔFS ΔPCS k ∘ Prod.map id acdIDEmb :
        ACDIDAns Sc Msg RK Sa W Ct Kt × ACDIDHopSt Sc Msg RK Sa W Ct Kt → _) := by
    funext y
    obtain ⟨a, ⟨⟨⟨σ', X'⟩, x'⟩, b'⟩⟩ := y
    by_cases h : x'.epochSafe ΔFS ΔPCS k = false <;> simp [acdIDCut, acdIDEmb, h]
  rw [acdIDHdrHopOracle, PMF.map_comp, hc, ← PMF.map_comp]
  congr 1
  simp only [smIDTruncOracle, acdIDEmb]
  by_cases hx : x.epochSafe ΔFS ΔPCS k = true
  · simp only [hx, ite_true]
    cases d with
    | sm q =>
      simp only [acdIDHdrHopStep, smIDFlagOracle, smIDOracleAt, smIDBadAt, Bool.or_false]
      have hg : smIDGate x (ckaShadow (acdIDJoin σ X).ck) q = smIDGate x (ckaShadow σ.ck) q :=
        rfl
      rw [hg]
      split_ifs with hgate
      · rw [smOracleOfAt_realRoot, acdIDHdrSM_scheme_step C R G D hdrAD pub₀ pnOk pnX hpn
          maxSkip maxStored J ΔFS ΔPCS t false σ X hs q, PMF.map_comp, PMF.map_comp,
          PMF.map_comp]
        rfl
      · simp only [PMF.pure_map]
        rfl
    | deliver p h ad c =>
      obtain ⟨h1, h2⟩ := acdIDHdrDeliver_join C R G D hdrAD pub₀ pnOk maxSkip maxStored ΔFS ΔPCS
        k σ X x p h ad c
      simp only [acdIDHdrHopStep, acdIDHdrDlvF, smIDFlagOracle, smIDOracleAt, PMF.pure_map, h1,
        h2]
      rfl
  · simp only [hx, Bool.false_eq_true, ite_false, PMF.pure_map]
    rfl

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- The hop oracle over `acdIDHdrSM` at the real root step keeps the invariant `ACDInv`, when
the CKA is correct along `J`. -/
theorem acdIDHdrHop_acdInv (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored : ℕ) {J : Sc → Sc → Prop} (hJ : CKACorrect C J) (ΔFS ΔPCS t k : ℕ)
    (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt) (hs : ACDInv C R J s.1.1.1)
    (d : SMIDQuery W (ACDHdr Msg) Ct) :
    ∀ y ∈ (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k (realRoot R) s
      d).support, ACDInv C R J y.2.1.1.1 := by
  intro y hy
  simp only [acdIDHdrHopOracle, PMF.support_map, Set.mem_image] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hz2 : (acdIDCut ΔFS ΔPCS k z).2 = z.2 := by
    unfold acdIDCut
    split <;> rfl
  rw [hz2]
  split at hz
  · cases d with
    | sm q =>
      simp only [acdIDHdrHopStep] at hz
      split at hz
      · simp only [PMF.support_map, Set.mem_image] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        rw [smOracleOfAt_realRoot] at hw
        exact acdInv_step C R G D hJ ΔFS ΔPCS t false _ hs _ w hw
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hs
    | deliver p h ad c =>
      simp only [acdIDHdrHopStep, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hs
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hs

omit [SampleableType Kt] in
/-- **The truncated forgery game over `acdIDHdrSM` with decryption from the log is the hop game
at the real root step.** For a CKA correct along `J`, with an initialisation that is the lift of
`initP` and initial states related by `J`, and a skip check `pnOk` read through `pnX`. -/
theorem acdIDHdrSM_logTruncGame_eq_hop (C : CKADef Sc Msg Key) [CKACoins C Rand]
    {J : Sc → Sc → Prop} (hJ : CKACorrect C J) (initP : PMF (Msg × Sc × Sc))
    (hinit : C.init = liftPMF initP) (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2)
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      pnOk (x.withBase b) = pnX x) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt)) :
    smIDLogTruncGame (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored) ΔFS ΔPCS k A =
      acdIDHdrHopGame C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k (realRoot R) A := by
  have hI : (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored).init =
      SPComp.bind C.init fun i => SPComp.bind (SPComp.sample RK) fun rk =>
        SPComp.pure ((i.1, 0),
          (⟨⟨i.2.1, rk, none, none⟩, (pub₀ i.1, 0), 0, 0, 0, 0, [], []⟩ :
            ACDIDSt Sc RK Sa Msg Kt),
          (⟨⟨i.2.2, rk, none, none⟩, (pub₀ i.1, 0), 0, 0, 0, 0, [], []⟩ :
            ACDIDSt Sc RK Sa Msg Kt)) := by
    simp only [acdIDHdrSM, acdIDHdrBase, acdSMAD, SPComp.bind_assoc, SPComp.pure_bind]
  simp only [smIDLogTruncGame, acdIDHdrHopGame, hI, hinit, sample_eq_liftPMF, SPComp.bind_assoc,
    SPComp.pure_bind, liftPMF_bind_liftPMF]
  refine congrArg _ (congrArg _ (funext fun t => ?_))
  refine PMF.bind_congr_support _ _ _ fun i hi => congrArg _ (funext fun rk => ?_)
  have hfr : ∀ (s : (SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt) (Msg × ℕ) ×
      SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct) × Bool) d,
      s.1.2.epochSafe ΔFS ΔPCS k = false → ∀ x ∈ (smIDTruncOracle
        (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored) ΔFS ΔPCS t false
          (fun _ => true) k s d).support, x.2.1.2.epochSafe ΔFS ΔPCS k = false ∧ x.2.2 = s.2 := by
    intro s d hs x hx
    simp only [smIDTruncOracle, hs, Bool.false_eq_true, ite_false, PMF.support_pure,
      Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨hs, rfl⟩
  refine Eq.trans (OracleAdv.run_map_eq_of_cut _
    (fun s : (SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt) (Msg × ℕ) ×
      SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct) × Bool => s.1.2.epochSafe ΔFS ΔPCS k = false)
    (fun s => s.2) (SMIDAns.dec none) hfr _ _).symm ?_
  have he : acdIDEmb (((smInit i rk, acdIDHdrXInit pub₀ i.1),
      (SMIDAux.init (i.1, 0) : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct)), false) =
      ((SMSchemeSt.init ((i.1, 0),
        (⟨⟨i.2.1, rk, none, none⟩, (pub₀ i.1, 0), 0, 0, 0, 0, [], []⟩ :
          ACDIDSt Sc RK Sa Msg Kt),
        (⟨⟨i.2.2, rk, none, none⟩, (pub₀ i.1, 0), 0, 0, 0, 0, [], []⟩ :
          ACDIDSt Sc RK Sa Msg Kt)), SMIDAux.init (i.1, 0)), false) := by
    simp only [acdIDEmb, Prod.mk.injEq, and_true]
    refine SMSchemeSt.ext_of (funext fun q => ?_) rfl rfl rfl
    cases q <;> rfl
  rw [← he]
  have h := OracleAdv.run_map_state_of_inv _
    (fun s d => (smIDTruncOracle (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored) ΔFS ΔPCS
      t false (fun _ => true) k s d).map (acdIDCut ΔFS ΔPCS k))
    acdIDEmb (fun s => ACDInv C R J s.1.1.1)
    (fun s d hs => acdIDHdrHop_acdInv C R G D hdrAD pnX maxSkip maxStored hJ ΔFS ΔPCS t k s hs d)
    (fun s d hs => acdIDHdrHop_step C R G D hdrAD pub₀ pnOk pnX hpn maxSkip maxStored J ΔFS
      ΔPCS t k s hs d)
    (A.play t (i.1, 0)) (((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)), false)
    (acdInv_smInit C R i (hJi i hi) rk)
  refine Eq.trans (congrArg (PMF.map fun x => x.2.2) h.symm) ?_
  rw [PMF.map_comp]
  rfl

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] [DecidableEq Msg] [DecidableEq W]
  [DecidableEq Ct] in
omit [SampleableType Kt] in
/-- The CKA message in transit after a call of `smOracleOfAt` on the query of the base of the
header-aware construction. -/
theorem smOracleOfAt_msgHdr (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (X : ACDIDX Sa Msg Kt) (ΔFS ΔPCS t k : ℕ) (ideal : Bool)
    (root : RK → Key → PMF (RK × Sa)) (s : SMSt Sc Msg RK Sa) (q : SMQuery W) :
    ∀ y ∈ (smOracleOfAt C R G D ΔFS ΔPCS t k ideal root s
        (acdIDHdrBaseQuery hdrAD X q)).support,
      y.2.ck.msg = acdIDMsgUpd s.ck.msg q y.1 := by
  intro y hy
  cases q with
  | ratchet p =>
    simp only [acdIDHdrBaseQuery, smOracleOfAt, smOracleOf] at hy
    split at hy
    · simp only [PMF.support_bind, Set.mem_iUnion, PMF.support_pure, Set.mem_singleton_iff]
        at hy
      obtain ⟨r, -, z, -, rfl⟩ := hy
      rfl
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
  | recv p =>
    simp only [acdIDHdrBaseQuery, smOracleOfAt, smOracleOf] at hy
    split at hy <;> simp only [PMF.support_pure, Set.mem_singleton_iff] at hy <;> subst hy <;> rfl
  | send p m =>
    simp only [acdIDHdrBaseQuery, smOracleOfAt, smOracleOf] at hy
    split at hy
    · split at hy <;> simp only [PMF.support_pure, Set.mem_singleton_iff] at hy <;> subst hy <;>
        rfl
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
  | chall p m =>
    simp only [acdIDHdrBaseQuery, smOracleOfAt, smOracleOf] at hy
    split at hy
    · split at hy
      · simp only [PMF.support_bind, Set.mem_iUnion, PMF.support_pure, Set.mem_singleton_iff]
          at hy
        obtain ⟨c, -, rfl⟩ := hy
        rfl
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        rfl
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rfl
  | corrupt p =>
    simp only [acdIDHdrBaseQuery, smOracleOfAt, smOracleOf, PMF.support_pure,
      Set.mem_singleton_iff] at hy
    subst hy
    rfl

end Hop

/-! ## The CKA hop -/

section CKAHop

variable {Sc Msg Key Rand RK Sa W Ct AD Kt : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [SampleableType Kt] [Fintype RK] [Nonempty RK]
  [Inhabited Msg] [DecidableEq Msg]
  [DecidableEq W] [DecidableEq Ct]

/-- A query of the corruption game forwarded to `smCKAImplAt` at the AEAD `D` and completed as
in `acdIDHdrHopStep`. -/
noncomputable def acdIDHdrCKAFwd (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa))
    (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg → AD)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (ΔFS ΔPCS t k : ℕ)
    (σ : ACDIDCKASt Msg RK Sa W Ct Kt) (q : SMQuery W) :
    OracleAdv CKAQuery (CKAAns Sc Msg Key Rand)
      (ACDIDAns Sc Msg RK Sa W Ct Kt × ACDIDCKASt Msg RK Sa W Ct Kt) :=
  (smCKAImplAt R G D ΔFS ΔPCS t k false σ.1.1.1 (acdIDHdrBaseQuery hdrAD σ.1.1.2.1 q)).bind
    fun r =>
    .ret (.sm ((acdIDAns (σ.1.1.2.1.1 q.party) r.1).withHdr (acdIDHdr σ.1.1.2.1 q.party)),
      (((r.2, (acdIDHdrXUpd G pnX σ.1.1.1.1.rcv σ.1.1.1.2 σ.1.1.2.2 σ.1.1.2.1 q r.1,
          acdIDMsgUpd σ.1.1.2.2 q r.1)),
        σ.1.2.upd Prod.snd σ.1.1.1.2 q
          ((acdIDAns (σ.1.1.2.1.1 q.party) r.1).withHdr (acdIDHdr σ.1.1.2.1 q.party))), σ.2))

/-- **The simulator of the CKA reduction of the forgery event at the epoch `k`** over
`acdIDHdrSM`: queries of the corruption game that pass the gate are forwarded by
`acdIDHdrCKAFwd`, deliveries are answered by `acdIDHdrDeliver` from the receiving chains of the
simulator, and a corruption with the epoch `k` in its window stops the simulation. -/
noncomputable def acdIDHdrCKAImpl (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa))
    (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg → AD)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (σ : ACDIDCKASt Msg RK Sa W Ct Kt) (d : SMIDQuery W (ACDHdr Msg) Ct) :
    OracleAdv CKAQuery (CKAAns Sc Msg Key Rand)
      (ACDIDAns Sc Msg RK Sa W Ct Kt × ACDIDCKASt Msg RK Sa W Ct Kt) :=
  if σ.1.2.epochSafe ΔFS ΔPCS k then
    match d with
    | .sm q =>
      if smIDGate σ.1.2 σ.1.1.1.2 q then
        match q with
        | .ratchet p => acdIDHdrCKAFwd R G D hdrAD pnX ΔFS ΔPCS t k σ (.ratchet p)
        | .recv p => acdIDHdrCKAFwd R G D hdrAD pnX ΔFS ΔPCS t k σ (.recv p)
        | .send p m => acdIDHdrCKAFwd R G D hdrAD pnX ΔFS ΔPCS t k σ (.send p m)
        | .chall p m => acdIDHdrCKAFwd R G D hdrAD pnX ΔFS ΔPCS t k σ (.chall p m)
        | .corrupt p =>
          if ckaAllowCorr ΔFS ΔPCS t σ.1.1.1.2 p && !ckaAllowCorr ΔFS ΔPCS k σ.1.1.1.2 p then
            .ret (.dec none, ((σ.1.1, { σ.1.2 with
              corrs := (p, σ.1.1.1.2, σ.1.2.pending σ.1.1.1.2 p) :: σ.1.2.corrs }), σ.2))
          else acdIDHdrCKAFwd R G D hdrAD pnX ΔFS ΔPCS t k σ (.corrupt p)
      else .ret (.sm .none, σ)
    | .deliver p h ad c =>
      .ret (.dec (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k σ.1.1.1.1.rcv σ.1.1.1.2
          σ.1.1.2.1.1 σ.1.2 p h ad c).1,
        (((σ.1.1.1, (((acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k σ.1.1.1.1.rcv
            σ.1.1.1.2 σ.1.1.2.1.1 σ.1.2 p h ad c).2.1.1, σ.1.1.2.1.2), σ.1.1.2.2)),
          (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k σ.1.1.1.1.rcv σ.1.1.1.2
            σ.1.1.2.1.1 σ.1.2 p h ad c).2.1.2),
          σ.2 || (acdIDHdrDeliver G D hdrAD maxSkip maxStored ΔFS ΔPCS k σ.1.1.1.1.rcv σ.1.1.1.2
            σ.1.1.2.1.1 σ.1.2 p h ad c).2.2))
  else .ret (.dec none, σ)

/-- The CKA reduction of the forgery event at the epoch `k` over `acdIDHdrSM` as an oracle
tree: on the CKA challenge epoch `k` and the public value `pub`, it draws the challenge epoch `t`
of the adversary from `tStar` and a uniform root key, runs the adversary against
`acdIDHdrCKAImpl` and outputs the flag of a forgery. -/
noncomputable def acdIDHdrCKATree (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa))
    (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS : ℕ)
    (tStar : PMF ℕ)
    (play : ℕ → Msg × ℕ → OracleAdv (SMIDQuery W (ACDHdr Msg) Ct)
      (ACDIDAns Sc Msg RK Sa W Ct Kt) Bool) (k : ℕ) (pub : Msg) :
    OracleAdv CKAQuery (CKAAns Sc Msg Key Rand) Bool :=
  .rand tStar fun t => .rand (PMF.uniformFintype RK) fun rk =>
    (OracleAdv.simulate (acdIDHdrCKAImpl R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k)
      (play t (pub, 0)) ((((SMLoc.init rk, CKAGameSt.init () () ()),
        (acdIDHdrXInit pub₀ pub, pub)), SMIDAux.init (pub, 0)), false)).bind fun r => .ret r.2.2

/-- **The CKA reduction of the forgery event at the epoch `k`** over `acdIDHdrSM`: the CKA
adversary with the challenge epoch `k` that plays the tree `acdIDHdrCKATree`. -/
noncomputable def acdIDHdrCKARed (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa))
    (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt)) :
    CKACorruptAdv Sc Msg Key Rand Bool where
  tStar := PMF.pure k
  play := acdIDHdrCKATree R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS A.tStar A.play

variable [Fintype Key] [Nonempty Key]

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- A forwarded query of the hop oracle over `acdIDHdrSM` with the root step
`ckaHopRoot R idealK` at the epoch `k`, from a state with the epoch `k` safe, through the gate
and other than a corruption with the epoch `k` in its window, is the forwarding simulator
`acdIDHdrCKAFwd` against the CKA oracle. -/
theorem acdIDHdrHop_fwd (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (idealK : Bool) (σ : SMSt Sc Msg RK Sa)
    (X : ACDIDX Sa Msg Kt) (x : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct) (b : Bool) (q : SMQuery W)
    (hx : x.epochSafe ΔFS ΔPCS k = true) (hg : smIDGate x (ckaShadow σ.ck) q = true)
    (hq : ∀ p, q = .corrupt p → ckaAllowCorr ΔFS ΔPCS t σ.ck p = true →
      ckaAllowCorr ΔFS ΔPCS k σ.ck p = true) :
    (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k (ckaHopRoot R idealK)
        (((σ, X), x), b) (.sm q)).map (Prod.map id acdIDCKAEmb) =
      OracleAdv.simOracle (acdIDHdrCKAFwd R G D hdrAD pnX ΔFS ΔPCS t k)
        (ckaOracleP C ΔFS ΔPCS k idealK) (acdIDCKAEmb (((σ, X), x), b)) q := by
  have hq' : ∀ p, acdIDHdrBaseQuery hdrAD X q = .corrupt p →
      ckaAllowCorr ΔFS ΔPCS t σ.ck p = true → ckaAllowCorr ΔFS ΔPCS k σ.ck p = true := by
    intro p h1 h2
    cases q with
    | corrupt p' =>
      simp only [acdIDHdrBaseQuery, SMQuery.corrupt.injEq] at h1
      subst h1
      exact hq _ rfl h2
    | _ => simp [acdIDHdrBaseQuery] at h1
  have hsafe : ∀ y ∈ (smOracleOfAt C R G D ΔFS ΔPCS t k false
      (ckaHopRoot R idealK) σ (acdIDHdrBaseQuery hdrAD X q)).support,
      (x.upd Prod.snd (ckaShadow σ.ck) q
        ((acdIDAns (X.1 q.party) y.1).withHdr (acdIDHdr X q.party))).epochSafe ΔFS ΔPCS k =
        true := by
    intro y hy
    refine SMIDAux.epochSafe_upd_of_true ΔFS ΔPCS k _ x _ q _ hx fun p l hqp hl => ?_
    subst hqp
    simp only [acdIDHdrBaseQuery, smOracleOfAt, smOracleOf, PMF.support_pure,
      Set.mem_singleton_iff] at hy
    subst hy
    by_cases h : ckaAllowCorr ΔFS ΔPCS t σ.ck p = true
    · exact hq p rfl h
    · simp [h, acdIDAns, SMSchemeAns.withHdr] at hl
  have hR : OracleAdv.simOracle (acdIDHdrCKAFwd R G D hdrAD pnX ΔFS ΔPCS t k)
      (ckaOracleP C ΔFS ΔPCS k idealK) (acdIDCKAEmb (((σ, X), x), b)) q =
      (OracleAdv.simOracle (smCKAImplAt R G D ΔFS ΔPCS t k false)
        (ckaOracleP C ΔFS ΔPCS k idealK) (smCKAEmb σ) (acdIDHdrBaseQuery hdrAD X q)).map
        fun z =>
          (SMIDAns.sm ((acdIDAns (X.1 q.party) z.1).withHdr (acdIDHdr X q.party)),
            ((((z.2.1, (acdIDHdrXUpd G pnX σ.loc.rcv (ckaShadow σ.ck) σ.ck.msg X q z.1,
                acdIDMsgUpd σ.ck.msg q z.1)),
              x.upd Prod.snd (ckaShadow σ.ck) q
                ((acdIDAns (X.1 q.party) z.1).withHdr (acdIDHdr X q.party))), b), z.2.2)) := by
    simp only [OracleAdv.simOracle, acdIDHdrCKAFwd, acdIDCKAEmb, smCKAEmb, OracleAdv.run_bind,
      OracleAdv.run_ret, PMF.map]
    simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
  rw [hR, ← smCKAImplAt_step C R G D ΔFS ΔPCS t k false idealK σ _ hq',
    PMF.map_comp, acdIDHdrHopOracle, ite_eq_left_of_eq_true _ _ (eq_true hx), acdIDHdrHopStep,
    ite_eq_left_of_eq_true _ _ (eq_true hg), PMF.map_comp, PMF.map_comp]
  simp only [PMF.map]
  refine PMF.bind_congr_support _ _ _ fun y hy => ?_
  have hm := smOracleOfAt_msgHdr C R G D hdrAD X ΔFS ΔPCS t k false _ σ q y hy
  simp only [Function.comp_apply, acdIDHdrSmF, acdIDCut, hsafe y hy, Bool.true_eq_false,
    ite_false, Prod.map, id_eq, acdIDCKAEmb, smCKAEmb, hm]

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- **The CKA simulator of the forgery event over `acdIDHdrSM` is the hop oracle.** Each call
of the hop oracle with the root step `ckaHopRoot R idealK` at the epoch `k`, mapped to the
states of the reduction and of the CKA game, is the call of `acdIDHdrCKAImpl` against the CKA
oracle with the challenge epoch `k` and the challenge mode `idealK`. -/
theorem acdIDHdrHop_cka_step (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (idealK : Bool) (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt)
    (d : SMIDQuery W (ACDHdr Msg) Ct) :
    (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k (ckaHopRoot R idealK) s
        d).map (Prod.map id acdIDCKAEmb) =
      OracleAdv.simOracle (acdIDHdrCKAImpl R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k)
        (ckaOracleP C ΔFS ΔPCS k idealK) (acdIDCKAEmb s) d := by
  obtain ⟨⟨⟨σ, X⟩, x⟩, b⟩ := s
  have hsh : ∀ e p, ckaAllowCorr ΔFS ΔPCS e (ckaShadow σ.ck) p = ckaAllowCorr ΔFS ΔPCS e σ.ck p :=
    fun _ _ => rfl
  by_cases hx : x.epochSafe ΔFS ΔPCS k = true
  · cases d with
    | sm q =>
      by_cases hg : smIDGate x (ckaShadow σ.ck) q = true
      · cases q with
        | ratchet p =>
          rw [acdIDHdrHop_fwd C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k idealK σ X x b _ hx
            hg (by simp)]
          simp only [OracleAdv.simOracle, acdIDHdrCKAImpl, acdIDCKAEmb, hx, hg, ite_true]
        | recv p =>
          rw [acdIDHdrHop_fwd C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k idealK σ X x b _ hx
            hg (by simp)]
          simp only [OracleAdv.simOracle, acdIDHdrCKAImpl, acdIDCKAEmb, hx, hg, ite_true]
        | send p m =>
          rw [acdIDHdrHop_fwd C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k idealK σ X x b _ hx
            hg (by simp)]
          simp only [OracleAdv.simOracle, acdIDHdrCKAImpl, acdIDCKAEmb, hx, hg, ite_true]
        | chall p m =>
          rw [acdIDHdrHop_fwd C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k idealK σ X x b _ hx
            hg (by simp)]
          simp only [OracleAdv.simOracle, acdIDHdrCKAImpl, acdIDCKAEmb, hx, hg, ite_true]
        | corrupt p =>
          by_cases hs : ckaAllowCorr ΔFS ΔPCS t σ.ck p = true ∧
              ckaAllowCorr ΔFS ΔPCS k σ.ck p = false
          · have hx' : (x.corrs.all fun c => ckaAllowCorr ΔFS ΔPCS k c.2.1 c.1) = true := hx
            simp [acdIDHdrHopOracle, acdIDHdrHopStep, acdIDHdrSmF, smOracleOfAt, smOracleOf,
              acdIDCut, acdIDHdrCKAImpl, acdIDCKAEmb, OracleAdv.simOracle, hx', hg, hs, hsh,
              acdIDAns, SMSchemeAns.withHdr, SMIDAux.upd, SMIDAux.epochSafe, PMF.pure_map,
              acdIDHdrXUpd, acdIDHdrBaseQuery, List.all_cons]
          · rw [acdIDHdrHop_fwd C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k idealK σ X x b _
              hx hg (fun p' h h1 => by cases h; grind)]
            simp only [not_and, Bool.not_eq_false] at hs
            simp [OracleAdv.simOracle, acdIDHdrCKAImpl, acdIDCKAEmb, hx, hg, hsh]
            grind
      · simp [acdIDHdrHopOracle, acdIDHdrHopStep, acdIDCut, acdIDHdrCKAImpl, acdIDCKAEmb,
          OracleAdv.simOracle, hx, hg, PMF.pure_map]
    | deliver p h ad c =>
      have he := acdIDHdrDeliver_epochSafe G D hdrAD maxSkip maxStored ΔFS ΔPCS k k σ.loc.rcv
        (ckaShadow σ.ck) X.1 x p h ad c
      simp only [acdIDHdrHopOracle, acdIDHdrHopStep, acdIDHdrDlvF, hx, ite_true, PMF.pure_map,
        acdIDCut, he, Bool.true_eq_false, ite_false, acdIDHdrCKAImpl, OracleAdv.simOracle,
        OracleAdv.run_ret, acdIDCKAEmb]
      rfl
  · simp [acdIDHdrHopOracle, acdIDCut, acdIDHdrCKAImpl, acdIDCKAEmb, OracleAdv.simOracle, hx,
      PMF.pure_map]

omit [Inhabited Msg] in
omit [SampleableType Kt] in
/-- **The CKA hop of the forgery event over `acdIDHdrSM`.** The CKA game with challenge mode
`idealK` of the reduction `acdIDHdrCKARed` at the epoch `k` is the hop game with the root step
`ckaHopRoot R idealK` at the epoch `k`. -/
theorem acdIDHdrHopGame_eq_cka (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (idealK : Bool) (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt)) :
    cka_corrupt_game C ΔFS ΔPCS idealK
        (acdIDHdrCKARed R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k A) =
      acdIDHdrHopGame C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k (ckaHopRoot R idealK)
        A := by
  rw [cka_corrupt_game_eq_liftPMF C hS initP hinit]
  simp only [acdIDHdrHopGame, hinit, sample_eq_liftPMF, liftPMF_bind_liftPMF]
  congr 1
  simp only [acdIDHdrCKARed, PMF.pure_bind, acdIDHdrCKATree, OracleAdv.run_rand, PMF.map_bind]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun t => congrArg _ (funext fun i =>
    congrArg _ (funext fun rk => ?_)))
  rw [OracleAdv.run_bind, OracleAdv.run_simulate]
  have he : acdIDCKAEmb (((smInit (Sa := Sa) i rk,
      (acdIDHdrXInit pub₀ i.1 : ACDIDX Sa Msg Kt)),
      (SMIDAux.init (i.1, 0) : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct)), false) =
      (((((SMLoc.init rk, CKAGameSt.init () () ()), (acdIDHdrXInit pub₀ i.1, i.1)),
        SMIDAux.init (i.1, 0)), false), CKAGameSt.init i.1 i.2.1 i.2.2) := by
    simp only [acdIDCKAEmb, smInit, ckaShadow_init]
    rfl
  rw [← he, ← OracleAdv.run_map_state _ _ acdIDCKAEmb
    (acdIDHdrHop_cka_step C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k idealK)]
  simp [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, PMF.pure_map]
  rfl

omit [SampleableType Kt] in
/-- **The CKA hop of the forgery event at the epoch `k` over `acdIDHdrSM`.** For a CKA correct
along `J` with a sound explicit-randomness sending algorithm, an initialisation that is the lift
of `initP`, initial states related by `J` and a skip check `pnOk` read through `pnX`, the
probability of a forgery at the epoch `k` in the truncated game with decryption from the log is
at most the CKA corruption advantage of `acdIDHdrCKARed … k A` plus the probability of a forgery
in the hop game whose root step at the epoch `k` takes a uniform key in place of the CKA key. -/
theorem acdIDHdrSM_logTruncGame_le_cka (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) {J : Sc → Sc → Prop} (hJ : CKACorrect C J)
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg → AD)
    (pub₀ : Msg → Msg) (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      pnOk (x.withBase b) = pnX x) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt)) :
    prTrue (smIDLogTruncGame (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored) ΔFS ΔPCS k
        A) Heap.empty ≤
      CKA_Corrupt_Advantage C ΔFS ΔPCS
          (acdIDHdrCKARed R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k A) +
        prTrue (acdIDHdrHopGame C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k
          (unifKeyRoot R) A) Heap.empty := by
  have h0 : smIDLogTruncGame (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored) ΔFS ΔPCS k
      A = cka_corrupt_game C ΔFS ΔPCS false
        (acdIDHdrCKARed R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k A) := by
    rw [acdIDHdrSM_logTruncGame_eq_hop C hJ initP hinit hJi R G D hdrAD pub₀ pnOk pnX hpn,
      acdIDHdrHopGame_eq_cka C hS initP hinit]
    simp only [ckaHopRoot, Bool.false_eq_true, ite_false]
  have h1 : acdIDHdrHopGame C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k
      (unifKeyRoot R) A = cka_corrupt_game C ΔFS ΔPCS true
        (acdIDHdrCKARed R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k A) := by
    rw [acdIDHdrHopGame_eq_cka C hS initP hinit]
    simp only [ckaHopRoot, ite_true]
  rw [h0, h1]
  unfold CKA_Corrupt_Advantage Advantage
  exact le_tsub_add.trans (add_le_add le_sup_left le_rfl)

end CKAHop

/-! ## The root hop -/

section RootHop

variable {Sc Msg Key Rand RK Sa W Ct AD Kt : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [SampleableType Kt] [Fintype RK] [Nonempty RK]
  [Inhabited Msg] [DecidableEq Msg]
  [DecidableEq W] [DecidableEq Ct]

/-- **The simulator of the root hop of the forgery event at the epoch `k`** over `acdIDHdrSM`:
its state is the state of the hop games; a query of the corruption game through the gate is
answered by `smRootImplAt`, which asks the root step at the opening of the epoch `k` to the
`prf` oracle of the PRF-PRNG game; a delivery is answered as in the hop games. -/
noncomputable def acdIDHdrRootImpl (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt)
    (d : SMIDQuery W (ACDHdr Msg) Ct) :
    OracleAdv (PPQuery RK Key) (RK × Sa)
      (ACDIDAns Sc Msg RK Sa W Ct Kt × ACDIDHopSt Sc Msg RK Sa W Ct Kt) :=
  if s.1.2.epochSafe ΔFS ΔPCS k then
    match d with
    | .sm q =>
      if smIDGate s.1.2 (ckaShadow s.1.1.1.ck) q then
        (smRootImplAt C R G D ΔFS ΔPCS t k s.1.1.1 (acdIDHdrBaseQuery hdrAD s.1.1.2 q)).bind
          fun y => .ret (acdIDCut ΔFS ΔPCS k (acdIDHdrSmF G pnX s q y))
      else .ret (.sm .none, s)
    | .deliver p h ad c =>
      .ret (acdIDCut ΔFS ΔPCS k (acdIDHdrDlvF G D hdrAD maxSkip maxStored ΔFS ΔPCS k s p h ad c))
  else .ret (.dec none, s)

/-- The PRF-PRNG reduction of the forgery event at the epoch `k` over `acdIDHdrSM` as an oracle
tree: it draws the challenge epoch `t` of the adversary from `tStar`, the CKA initialisation
from `initP` and a uniform root key, runs the adversary against `acdIDHdrRootImpl` and outputs
the flag of a forgery. -/
noncomputable def acdIDHdrRootTree (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (initP : PMF (Msg × Sc × Sc)) (tStar : PMF ℕ)
    (play : ℕ → Msg × ℕ → OracleAdv (SMIDQuery W (ACDHdr Msg) Ct)
      (ACDIDAns Sc Msg RK Sa W Ct Kt) Bool) : OracleAdv (PPQuery RK Key) (RK × Sa) Bool :=
  .rand tStar fun t => .rand initP fun i => .rand (PMF.uniformFintype RK) fun rk =>
    (OracleAdv.simulate (acdIDHdrRootImpl C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k)
      (play t (i.1, 0))
      (((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)), false)).bind
        fun r => .ret r.2.2

/-- **The PRF-PRNG reduction of the forgery event at the epoch `k`** over `acdIDHdrSM`: the
tree `acdIDHdrRootTree` at the challenge-epoch distribution and the interaction of `A`. -/
noncomputable def acdIDHdrRootRed (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (initP : PMF (Msg × Sc × Sc))
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt)) :
    OracleAdv (PPQuery RK Key) (RK × Sa) Bool :=
  acdIDHdrRootTree C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A.tStar A.play

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- A query of the corruption game through the gate in the simulator of the root hop over
`acdIDHdrSM`, from a safe state, is the query of `smRootImplAt`, completed and cut. -/
theorem acdIDHdrRootImpl_simOracle (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) {U : Type}
    (O' : U → PPQuery RK Key → PMF ((RK × Sa) × U))
    (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt) (u : U)
    (q : SMQuery W) (hs : s.1.2.epochSafe ΔFS ΔPCS k = true)
    (hg : smIDGate s.1.2 (ckaShadow s.1.1.1.ck) q = true) :
    OracleAdv.simOracle (acdIDHdrRootImpl C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k) O'
        (s, u) (.sm q) =
      (OracleAdv.simOracle (smRootImplAt C R G D ΔFS ΔPCS t k) O' (s.1.1.1, u)
        (acdIDHdrBaseQuery hdrAD s.1.1.2 q)).map fun y =>
          ((acdIDCut ΔFS ΔPCS k (acdIDHdrSmF G pnX s q (y.1, y.2.1))).1,
            ((acdIDCut ΔFS ΔPCS k (acdIDHdrSmF G pnX s q (y.1, y.2.1))).2, y.2.2)) := by
  simp only [OracleAdv.simOracle, acdIDHdrRootImpl, hs, hg, ite_true, OracleAdv.run_bind,
    OracleAdv.run_ret, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

omit [Fintype Rand] [Nonempty Rand] [SampleableType W] [SampleableType Ct] [SampleableType Kt]
  [Fintype RK]
  [Nonempty RK] [Inhabited Msg] [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct] in
/-- The opening of an epoch by the query of the base is the opening by the query. -/
theorem smCrit_acdIDHdrBaseQuery (hdrAD : W → ACDHdr Msg → AD) (X : ACDIDX Sa Msg Kt) (k : ℕ)
    (s : SMSt Sc Msg RK Sa) (q : SMQuery W) :
    smCrit k s (acdIDHdrBaseQuery hdrAD X q) = smCrit k s q := by
  cases q <;> rfl

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- The base states reached by a call of the hop oracle over `acdIDHdrSM`: the base state of
the call, at a delivery, outside the gate or with the epoch `k` outside the safe epochs, or a
state reached by `smOracleOfAt`. -/
theorem acdIDHdrHopOracle_support (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (root : RK → Key → PMF (RK × Sa))
    (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt) (d : SMIDQuery W (ACDHdr Msg) Ct) (x)
    (hx : x ∈ (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root s
      d).support) :
    (x.2.1.1.1 = s.1.1.1 ∧ ∀ q, d = .sm q →
        (s.1.2.epochSafe ΔFS ΔPCS k = false ∨ smIDGate s.1.2 (ckaShadow s.1.1.1.ck) q = false)) ∨
      ∃ q y, d = .sm q ∧ s.1.2.epochSafe ΔFS ΔPCS k = true ∧
        smIDGate s.1.2 (ckaShadow s.1.1.1.ck) q = true ∧
        y ∈ (smOracleOfAt C R G D ΔFS ΔPCS t k false root s.1.1.1
          (acdIDHdrBaseQuery hdrAD s.1.1.2 q)).support ∧ x.2.1.1.1 = y.2 := by
  simp only [acdIDHdrHopOracle, PMF.support_map, Set.mem_image] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hz2 : (acdIDCut ΔFS ΔPCS k z).2 = z.2 := by
    unfold acdIDCut
    split <;> rfl
  rw [hz2]
  split at hz
  · rename_i hs
    cases d with
    | sm q =>
      by_cases hg : smIDGate s.1.2 (ckaShadow s.1.1.1.ck) q = true
      · rw [acdIDHdrHopStep_sm C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root s q hg,
          PMF.support_map] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact Or.inr ⟨q, w, rfl, hs, hg, hw, rfl⟩
      · simp only [acdIDHdrHopStep, hg, Bool.false_eq_true, ite_false, PMF.support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        exact Or.inl ⟨rfl, fun q' h => by cases h; exact Or.inr (by simpa using hg)⟩
    | deliver p h ad c =>
      simp only [acdIDHdrHopStep, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact Or.inl ⟨rfl, fun q h => nomatch h⟩
  · rename_i hs
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl ⟨rfl, fun _ _ => Or.inl (by simpa using hs)⟩

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- Every call of the hop oracle over `acdIDHdrSM` keeps the epoch `k` opened. -/
theorem acdIDHdrHopOracle_opened (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (root : RK → Key → PMF (RK × Sa))
    (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt) (d : SMIDQuery W (ACDHdr Msg) Ct)
    (hs : smOpened k s.1.1.1) (x)
    (hx : x ∈ (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root s
      d).support) :
    smOpened k x.2.1.1.1 := by
  rcases acdIDHdrHopOracle_support C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root s d x
    hx with ⟨h, -⟩ | ⟨q, y, -, -, -, hy, h⟩
  · rw [h]; exact hs
  · rw [h]
    exact smOracleOfAt_opened C R G D ΔFS ΔPCS t k false root s.1.1.1 _ hs y hy

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- The opening of the epoch `k` in the hop oracle over `acdIDHdrSM` leads to a state with the
epoch `k` opened. -/
theorem acdIDHdrHopOracle_opened_of_crit (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (root : RK → Key → PMF (RK × Sa))
    (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt) (d : SMIDQuery W (ACDHdr Msg) Ct)
    (hc : acdIDRootCrit ΔFS ΔPCS k s d = true) (x)
    (hx : x ∈ (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root s
      d).support) :
    smOpened k x.2.1.1.1 := by
  rcases acdIDHdrHopOracle_support C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root s d x
    hx with ⟨-, h⟩ | ⟨q, y, rfl, -, -, hy, h⟩
  · cases d with
    | sm q =>
      simp only [acdIDRootCrit, Bool.and_eq_true] at hc
      rcases h q rfl with h' | h' <;> simp [h'] at hc
    | deliver p h ad c => simp [acdIDRootCrit] at hc
  · simp only [acdIDRootCrit, Bool.and_eq_true] at hc
    rw [h]
    cases q with
    | ratchet p =>
      exact smOracleOf_opened_of_crit C R G D ΔFS ΔPCS k false root s.1.1.1
        (.ratchet p) hc.2 y hy
    | _ => simp [smCrit] at hc

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- Away from the opening of the epoch `k`, the hop oracle over `acdIDHdrSM` does not depend
on the root step at the epoch `k`. -/
theorem acdIDHdrHopOracle_root_congr (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (root root' : RK → Key → PMF (RK × Sa))
    (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt) (d : SMIDQuery W (ACDHdr Msg) Ct)
    (hc : acdIDRootCrit ΔFS ΔPCS k s d = false) :
    acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root s d =
      acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root' s d := by
  by_cases hs : s.1.2.epochSafe ΔFS ΔPCS k = true
  · cases d with
    | sm q =>
      by_cases hg : smIDGate s.1.2 (ckaShadow s.1.1.1.ck) q = true
      · have hq : smCrit k s.1.1.1 q = false := by simpa [acdIDRootCrit, hs, hg] using hc
        have he : smOracleOfAt C R G D ΔFS ΔPCS t k false root s.1.1.1
            (acdIDHdrBaseQuery hdrAD s.1.1.2 q) = smOracleOfAt C R G D ΔFS ΔPCS
              t k false root' s.1.1.1 (acdIDHdrBaseQuery hdrAD s.1.1.2 q) := by
          cases q with
          | ratchet p =>
            exact smOracleOf_root_congr C R G D ΔFS ΔPCS k false root root'
              s.1.1.1 (.ratchet p) hq
          | _ => rfl
        simp only [acdIDHdrHopOracle, hs, ite_true,
          acdIDHdrHopStep_sm C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k _ s q hg, he]
      · simp [acdIDHdrHopOracle, hs, acdIDHdrHopStep, hg]
    | deliver p h ad c => rfl
  · simp only [acdIDHdrHopOracle, hs, Bool.false_eq_true, ite_false]

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- Away from the opening of the epoch `k`, the simulator of the root hop over `acdIDHdrSM`
asks no query and answers as the hop oracle with any root step at the epoch `k`. -/
theorem acdIDHdrRoot_step_noncrit (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (root : RK → Key → PMF (RK × Sa)) {U : Type}
    (O' : U → PPQuery RK Key → PMF ((RK × Sa) × U))
    (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt) (u : U)
    (d : SMIDQuery W (ACDHdr Msg) Ct) (hc : acdIDRootCrit ΔFS ΔPCS k s d = false) :
    OracleAdv.simOracle (acdIDHdrRootImpl C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k) O'
        (s, u) d =
      (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root s d).map
        fun z => (z.1, (z.2, u)) := by
  by_cases hs : s.1.2.epochSafe ΔFS ΔPCS k = true
  · cases d with
    | sm q =>
      by_cases hg : smIDGate s.1.2 (ckaShadow s.1.1.1.ck) q = true
      · have hq : smCrit k s.1.1.1 (acdIDHdrBaseQuery hdrAD s.1.1.2 q) = false := by
          rw [smCrit_acdIDHdrBaseQuery]
          simpa [acdIDRootCrit, hs, hg] using hc
        rw [acdIDHdrRootImpl_simOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k O' s u q
            hs hg,
          smRootImplAt_step_noncrit C R G D ΔFS ΔPCS t k root O' s.1.1.1 u _ hq]
        simp only [acdIDHdrHopOracle, hs, ite_true,
          acdIDHdrHopStep_sm C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root s q hg,
          PMF.map_comp]
        rfl
      · simp [OracleAdv.simOracle, acdIDHdrRootImpl, acdIDHdrHopOracle, acdIDHdrHopStep, hs, hg,
          PMF.pure_map, acdIDCut]
    | deliver p h ad c =>
      simp [OracleAdv.simOracle, acdIDHdrRootImpl, acdIDHdrHopOracle, acdIDHdrHopStep, hs,
        PMF.pure_map]
  · simp [OracleAdv.simOracle, acdIDHdrRootImpl, acdIDHdrHopOracle, hs, PMF.pure_map, acdIDCut]

variable [Fintype Sa] [Nonempty Sa] [DecidableEq RK] [DecidableEq Key]

omit [Inhabited Msg] in
omit [SampleableType Kt] in
/-- **The simulator of the root hop over `acdIDHdrSM` against the real PRF-PRNG game.** With
the hidden input `key`, each call of the hop oracle with the root step `fixedKeyRoot R key` at
the epoch `k`, with the PRF-PRNG state attached, is the call of `acdIDHdrRootImpl` against the
real PRF-PRNG oracle. -/
theorem acdIDHdrRoot_step_real (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (rk' : RK) (key : Key)
    (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt) (d : SMIDQuery W (ACDHdr Msg) Ct) :
    (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k (fixedKeyRoot R key) s
        d).map (Prod.map id fun s => (s, (⟨rk', key, [], []⟩ : PPSt RK Key (RK × Sa)))) =
      OracleAdv.simOracle (acdIDHdrRootImpl C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k)
        (ppOracle (rootFn R) false false) (s, ⟨rk', key, [], []⟩) d := by
  by_cases hs : s.1.2.epochSafe ΔFS ΔPCS k = true
  · cases d with
    | sm q =>
      by_cases hg : smIDGate s.1.2 (ckaShadow s.1.1.1.ck) q = true
      · rw [acdIDHdrRootImpl_simOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k _ s _ q
            hs hg, ← smRootImplAt_step_real C R G D ΔFS ΔPCS t k rk' key s.1.1.1 _]
        simp only [acdIDHdrHopOracle, hs, ite_true,
          acdIDHdrHopStep_sm C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k _ s q hg,
          PMF.map_comp]
        rfl
      · simp [OracleAdv.simOracle, acdIDHdrRootImpl, acdIDHdrHopOracle, acdIDHdrHopStep, hs, hg,
          PMF.pure_map, acdIDCut]
    | deliver p h ad c =>
      simp [OracleAdv.simOracle, acdIDHdrRootImpl, acdIDHdrHopOracle, acdIDHdrHopStep, hs,
        PMF.pure_map]
      rfl
  · simp [OracleAdv.simOracle, acdIDHdrRootImpl, acdIDHdrHopOracle, hs, PMF.pure_map, acdIDCut]

omit [Inhabited Msg] in
omit [SampleableType Kt] in
/-- **The simulator of the root hop over `acdIDHdrSM` against the ideal PRF-PRNG game.** From
a state whose table of the `prf` oracle is empty unless the epoch `k` has been opened, each call
of `acdIDHdrRootImpl` against the ideal PRF-PRNG oracle, with the PRF-PRNG state dropped, is the
call of the hop oracle with a uniform root output at the epoch `k`. -/
theorem acdIDHdrRoot_step_ideal (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt)
    (u : PPSt RK Key (RK × Sa)) (hu : u.tR = [] ∨ smOpened k s.1.1.1)
    (d : SMIDQuery W (ACDHdr Msg) Ct) :
    (OracleAdv.simOracle (acdIDHdrRootImpl C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k)
        (ppOracle (rootFn R) true true) (s, u) d).map (Prod.map id Prod.fst) =
      acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k unifRoot s d := by
  by_cases hs : s.1.2.epochSafe ΔFS ΔPCS k = true
  · cases d with
    | sm q =>
      by_cases hg : smIDGate s.1.2 (ckaShadow s.1.1.1.ck) q = true
      · rw [acdIDHdrRootImpl_simOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k _ s u q
            hs hg, PMF.map_comp]
        simp only [acdIDHdrHopOracle, hs, ite_true,
          acdIDHdrHopStep_sm C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k _ s q hg]
        rw [← smRootImplAt_step_ideal C R G D ΔFS ΔPCS t k s.1.1.1 u hu _]
        simp only [PMF.map_comp]
        rfl
      · simp [OracleAdv.simOracle, acdIDHdrRootImpl, acdIDHdrHopOracle, acdIDHdrHopStep, hs, hg,
          PMF.pure_map, acdIDCut]
    | deliver p h ad c =>
      simp [OracleAdv.simOracle, acdIDHdrRootImpl, acdIDHdrHopOracle, acdIDHdrHopStep, hs,
        PMF.pure_map]
  · simp [OracleAdv.simOracle, acdIDHdrRootImpl, acdIDHdrHopOracle, hs, PMF.pure_map, acdIDCut]

omit [Inhabited Msg] in
omit [SampleableType Kt] in
/-- The simulator of the root hop over `acdIDHdrSM` against the ideal PRF-PRNG game keeps the
invariant of `acdIDHdrRoot_step_ideal`. -/
theorem acdIDHdrRoot_inv_ideal (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt)
    (u : PPSt RK Key (RK × Sa)) (hu : u.tR = [] ∨ smOpened k s.1.1.1)
    (d : SMIDQuery W (ACDHdr Msg) Ct) :
    ∀ y ∈ (OracleAdv.simOracle
        (acdIDHdrRootImpl C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k)
        (ppOracle (rootFn R) true true) (s, u) d).support,
      y.2.2.tR = [] ∨ smOpened k y.2.1.1.1.1 := by
  intro y hy
  by_cases hc : acdIDRootCrit ΔFS ΔPCS k s d = true
  · have hm : (y.1, y.2.1) ∈ (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t
        k unifRoot s d).support := by
      rw [← acdIDHdrRoot_step_ideal C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k s u hu d,
        PMF.support_map]
      exact ⟨y, hy, rfl⟩
    exact Or.inr (acdIDHdrHopOracle_opened_of_crit C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS
      t k unifRoot s d hc _ hm)
  · rw [acdIDHdrRoot_step_noncrit C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k unifRoot _ s
      u d (by simpa using hc)] at hy
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rcases hu with h | h
    · exact Or.inl h
    · exact Or.inr (acdIDHdrHopOracle_opened C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
        unifRoot s d h z hz)

variable [Fintype Key] [Nonempty Key]

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] [Fintype Sa] [Nonempty Sa] [DecidableEq RK]
  [DecidableEq Key] in
omit [SampleableType Kt] in
/-- **Eager sampling of the key of the root step at the epoch `k`** in the hop oracle over
`acdIDHdrSM`. -/
theorem acdIDHdrHop_run_eager (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) {α : Type}
    (A : OracleAdv (SMIDQuery W (ACDHdr Msg) Ct) (ACDIDAns Sc Msg RK Sa W Ct Kt) α)
    (s : ACDIDHopSt Sc Msg RK Sa W Ct Kt) :
    OracleAdv.run (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
        (unifKeyRoot R)) A s =
      (PMF.uniformFintype Key).bind fun key =>
        OracleAdv.run (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
          (fixedKeyRoot R key)) A s := by
  refine OracleAdv.run_eq_bind_eager _ _ (PMF.uniformFintype Key) (acdIDRootCrit ΔFS ΔPCS k)
    ?_ ?_ (fun s => smOpened k s.1.1.1) ?_ ?_ ?_ A s
  · intro s d hc
    cases d with
    | sm q =>
      simp only [acdIDRootCrit, Bool.and_eq_true] at hc
      obtain ⟨⟨hs, hg⟩, hq⟩ := hc
      cases q with
      | ratchet p =>
        have hroot : ∀ rk I, unifKeyRoot R rk I =
            (PMF.uniformFintype Key).bind fun v => fixedKeyRoot R v rk I := fun _ _ => rfl
        simp only [smCrit, Bool.and_eq_true] at hq
        have h : smOracleOfAt C R G D ΔFS ΔPCS t k false (unifKeyRoot R)
            s.1.1.1 (acdIDHdrBaseQuery hdrAD s.1.1.2 (.ratchet p)) =
            (PMF.uniformFintype Key).bind fun v =>
              smOracleOfAt C R G D ΔFS ΔPCS t k false (fixedKeyRoot R v)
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

omit [Fintype Key] [Nonempty Key] [Fintype Sa] [Nonempty Sa] [DecidableEq RK]
  [DecidableEq Key] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- Running the PRF-PRNG reduction of the forgery event over `acdIDHdrSM` against an oracle is
running the adversary against the composed oracle from the drawn initial state, with the flag
of a forgery as output. -/
theorem acdIDHdrRootRed_run (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (initP : PMF (Msg × Sc × Sc))
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt)) {U : Type}
    (O' : U → PPQuery RK Key → PMF ((RK × Sa) × U)) (u : U) :
    (OracleAdv.run O'
        (acdIDHdrRootRed C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A) u).map
        Prod.fst =
      A.tStar.bind fun t => initP.bind fun i => (PMF.uniformFintype RK).bind fun rk =>
        (OracleAdv.run (OracleAdv.simOracle
          (acdIDHdrRootImpl C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k) O')
          (A.play t (i.1, 0)) ((((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)),
            false), u)).map fun x => x.2.1.2 := by
  simp only [acdIDHdrRootRed, acdIDHdrRootTree, OracleAdv.run_rand, PMF.map_bind]
  refine congrArg _ (funext fun t => congrArg _ (funext fun i =>
    congrArg _ (funext fun rk => ?_)))
  rw [OracleAdv.run_bind, OracleAdv.run_simulate]
  simp [PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map]
  rfl

omit [Fintype Key] [Nonempty Key] [Fintype Sa] [Nonempty Sa] [DecidableEq RK]
  [DecidableEq Key] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- The hop game over `acdIDHdrSM` as the lift of a distribution: the challenge epoch, the CKA
initialisation, the root key and the run. -/
theorem acdIDHdrHopGame_eq_liftPMF (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (root : RK → Key → PMF (RK × Sa))
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt)) :
    acdIDHdrHopGame C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k root A =
      liftPMF (A.tStar.bind fun t => initP.bind fun i => (PMF.uniformFintype RK).bind fun rk =>
        (OracleAdv.run (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k root)
          (A.play t (i.1, 0))
          (((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)), false)).map
            fun x => x.2.2) := by
  simp only [acdIDHdrHopGame, hinit, sample_eq_liftPMF, liftPMF_bind_liftPMF]

omit [Inhabited Msg] in
omit [SampleableType Kt] in
/-- **The real side of the root hop** over `acdIDHdrSM`: the real PRF-PRNG game of
`acdIDHdrRootRed` is the hop game with the root KDF on a uniform key at the epoch `k`. -/
theorem acdIDHdrRoot_real_eq (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt)) :
    pp_game (rootFn R) false false
        (acdIDHdrRootRed C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A) =
      acdIDHdrHopGame C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k (unifKeyRoot R) A := by
  rw [acdIDHdrHopGame_eq_liftPMF C initP hinit]
  unfold pp_game
  congr 1
  have h1 : ∀ (rk' : RK) (key : Key),
      (OracleAdv.run (ppOracle (rootFn R) false false)
        (acdIDHdrRootRed C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A)
          ⟨rk', key, [], []⟩).map Prod.fst =
      A.tStar.bind fun t => initP.bind fun i => (PMF.uniformFintype RK).bind fun rk =>
        (OracleAdv.run (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
          (fixedKeyRoot R key)) (A.play t (i.1, 0))
            (((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)), false)).map
              fun x => x.2.2 := by
    intro rk' key
    rw [acdIDHdrRootRed_run]
    refine congrArg _ (funext fun t => congrArg _ (funext fun i =>
      congrArg _ (funext fun rk => ?_)))
    rw [← OracleAdv.run_map_state _ _ (fun s => (s, (⟨rk', key, [], []⟩ : PPSt RK Key (RK × Sa))))
      (acdIDHdrRoot_step_real C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k rk' key),
      PMF.map_comp]
    rfl
  simp only [h1, PMF.bind_const]
  have h2 : ∀ (t : ℕ) (i : Msg × Sc × Sc) (rk : RK),
      (OracleAdv.run (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
        (unifKeyRoot R)) (A.play t (i.1, 0))
          (((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)), false)).map
            (fun x => x.2.2) =
      (PMF.uniformFintype Key).bind fun key =>
        (OracleAdv.run (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
          (fixedKeyRoot R key)) (A.play t (i.1, 0))
            (((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)), false)).map
              fun x => x.2.2 := by
    intro t i rk
    rw [acdIDHdrHop_run_eager, PMF.map_bind]
  simp only [h2, PMF.bind_comm (PMF.uniformFintype Key)]

omit [Inhabited Msg] in
omit [SampleableType Kt] in
/-- **The ideal side of the root hop** over `acdIDHdrSM`: the ideal PRF-PRNG game of
`acdIDHdrRootRed` is the hop game with a uniform root output at the epoch `k`. -/
theorem acdIDHdrRoot_ideal_eq (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt)) :
    pp_game (rootFn R) true true
        (acdIDHdrRootRed C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A) =
      acdIDHdrHopGame C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k unifRoot A := by
  rw [acdIDHdrHopGame_eq_liftPMF C initP hinit]
  unfold pp_game
  congr 1
  have h1 : ∀ (rk' : RK) (key : Key),
      (OracleAdv.run (ppOracle (rootFn R) true true)
        (acdIDHdrRootRed C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A)
          ⟨rk', key, [], []⟩).map Prod.fst =
      A.tStar.bind fun t => initP.bind fun i => (PMF.uniformFintype RK).bind fun rk =>
        (OracleAdv.run (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
          unifRoot) (A.play t (i.1, 0))
          (((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)), false)).map
            fun x => x.2.2 := by
    intro rk' key
    rw [acdIDHdrRootRed_run]
    refine congrArg _ (funext fun t => congrArg _ (funext fun i =>
      congrArg _ (funext fun rk => ?_)))
    have h := OracleAdv.run_map_state_of_inv _
      (acdIDHdrHopOracle C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k unifRoot)
      Prod.fst (fun x => x.2.tR = [] ∨ smOpened k x.1.1.1.1)
      (fun x d hx => acdIDHdrRoot_inv_ideal C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k x.1
        x.2 hx d)
      (fun x d hx => acdIDHdrRoot_step_ideal C R G D hdrAD pnX maxSkip maxStored ΔFS ΔPCS t k
        x.1 x.2 hx d) (A.play t (i.1, 0))
      ((((smInit i rk, acdIDHdrXInit pub₀ i.1), SMIDAux.init (i.1, 0)), false),
        (⟨rk', key, [], []⟩ : PPSt RK Key (RK × Sa))) (Or.inl rfl)
    refine Eq.trans ?_ (congrArg (PMF.map fun x => x.2.2) h)
    rw [PMF.map_comp]
    rfl
  simp only [h1, PMF.bind_const]

omit [Inhabited Msg] in
omit [SampleableType Kt] in
/-- **The root hop of the forgery event at the epoch `k`** over `acdIDHdrSM`: the probability of
a forgery at the epoch `k` in the hop game with the root KDF on a uniform key at the epoch `k`
is at most the PRF-PRNG advantage of `R` at `acdIDHdrRootRed … k initP A` plus the probability
of a forgery in the hop game with a uniform root output at the epoch `k`. -/
theorem acdIDHdrHopGame_le_root (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt)) :
    prTrue (acdIDHdrHopGame C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k (unifKeyRoot R)
        A) Heap.empty ≤
      PRFPRNG_Advantage R
          (acdIDHdrRootRed C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A) +
        prTrue (acdIDHdrHopGame C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k unifRoot A)
          Heap.empty := by
  rw [← acdIDHdrRoot_real_eq C initP hinit, ← acdIDHdrRoot_ideal_eq C initP hinit]
  unfold PRFPRNG_Advantage Advantage
  exact le_tsub_add.trans (add_le_add le_sup_left le_rfl)

end RootHop

/-! ## Integrity up to the hop game with a uniform root output -/

section Assembly

variable {Sc Msg Key Rand RK Sa W Ct AD Kt : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [SampleableType Kt] [Fintype RK] [Nonempty RK]
  [Inhabited Msg] [DecidableEq Msg]
  [DecidableEq W] [DecidableEq Ct] [Fintype Sa] [Nonempty Sa] [DecidableEq RK] [DecidableEq Key]
  [Fintype Key] [Nonempty Key]

omit [SampleableType Kt] in
/-- **Integrity of the header-aware ACD construction up to the hop games with a uniform root
output.** For a CKA correct along `J` with a sound explicit-randomness sending algorithm, an
initialisation that is the lift of `initP`, initial states related by `J`, a skip check `pnOk`
read through the check `pnX` on the bookkeeping, and an adversary `A` whose interactions ask at
most `N` queries, the integrity advantage of `A` against
`acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored` is at most the sum over the epochs
`k < N` of the CKA corruption advantage of `acdIDHdrCKARed … k A`, the PRF-PRNG advantage of `R`
at `acdIDHdrRootRed … k initP A`, and the probability of a forgery at the epoch `k` in the hop
game whose root step at the opening of the epoch `k` outputs a uniform root key and chain. -/
theorem acdIDHdrSM_intAdvantage_le_unifRoot (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) {J : Sc → Sc → Prop} (hJ : CKACorrect C J)
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg → AD)
    (pub₀ : Msg → Msg) (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      pnOk (x.withBase b) = pnX x) (maxSkip maxStored ΔFS ΔPCS N : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg) Ct (ACDIDLeak Sc RK Sa Msg Kt))
    (hA : ∀ t pub, (A.play t pub).IsQueryBound N) :
    (acdIDHdrSM C R G D hdrAD pub₀ pnOk maxSkip maxStored).intAdvantage ΔFS ΔPCS A ≤
      ∑ k ∈ Finset.range N,
        (CKA_Corrupt_Advantage C ΔFS ΔPCS
            (acdIDHdrCKARed R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k A) +
          PRFPRNG_Advantage R
            (acdIDHdrRootRed C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A) +
          prTrue (acdIDHdrHopGame C R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k unifRoot
            A) Heap.empty) := by
  refine (SMIDScheme.intAdvantage_le_sum_logBad _ ΔFS ΔPCS N A hA).trans
    (Finset.sum_le_sum fun k _ => ?_)
  rw [← smIDLogTruncGame_eq, add_assoc]
  exact (acdIDHdrSM_logTruncGame_le_cka C hS hJ initP hinit hJi R G D hdrAD pub₀ pnOk pnX hpn
    maxSkip maxStored ΔFS ΔPCS k A).trans (add_le_add le_rfl
      (acdIDHdrHopGame_le_root C initP hinit R G D hdrAD pub₀ pnX maxSkip maxStored ΔFS ΔPCS k
        A))

end Assembly

end CatCrypt.Crypto.Messaging

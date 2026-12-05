/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SMIDHdrSide
public import CatCryptCore.Crypto.Messaging.TripleRatchetDeployedSide
public import CatCryptCore.Crypto.Messaging.SMIDAuthHdrFS
import CatCryptCore.Tactics.AutoDispatchExt

/-!
# Integrity of the header-aware ACD construction with a sidecar

The module is a proof step with no numbered counterpart in ACD19 (Alwen, Coretti and Dodis,
EUROCRYPT 2019).

The integrity bound of
`acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip maxStored` at
the AEAD key type `Kt`, by the four hops of each forgery event of `SMIDAuthHdr` and `SMIDAuthHdrFS`
with the sidecar states of both parties carried beside the bookkeeping.

## The hop games with a sidecar

A state of the hop games (`ACDIDSideGenSt B`) holds a state `B` of the base, the bookkeeping
`ACDIDX` of the ACD construction, the sidecar states of both parties, the bookkeeping of the game
with immediate decryption and the flag of a forgery. A query of the corruption game reaches the
base as `acdIDSideBaseQuery`, whose associated data are those of `acdIDHdrBaseQuery` at the
header layout `sideHdrAD hdrAD P y` of the sidecar state `y` of the party, and its answer moves
that sidecar by `sideStep` (`acdIDSideSmOf`). A delivery (`acdIDSideHopDlv`) runs the key lookup
of the ACD construction and the lookup `P.rkey` of the receiver's sidecar, answers from the log,
commits both on success, and raises the flag of a forgery at the epoch `k` when real decryption
at the associated data `hdrAD ad (h, hp, s)`, with the salt `s` of the receiver's sidecar,
differs from the answer from the log.

## The hops

The CKA reduction `acdIDSideCKARed`, the PRF-PRNG reduction `acdIDSideRootRed` and the FS-AEAD
integrity reduction `acdIDSideFSRed` simulate the hop games with the root step at the opening of
the epoch `k` replaced in turn. The FS-AEAD integrity reduction asks the decryption of a delivery
into the epoch `k` to the `dec` oracle at the associated data with the receiver's salt. Against
the integrity game with decryption from its log, the flag is raised exactly when that decryption
differs from the answer from the log: for an injective `hdrAD`, when an honest ciphertext is
delivered under a receiver salt other than the sender's. That probability is kept as an explicit
term of the bound. Hence (`acdIDHdrSideSM_intAdvantage_le`)

  `Adv_int(A) ≤ ∑_{k < N} (Adv_CKA(acdIDSideCKARed k A) + Adv_PRF-PRNG(acdIDSideRootRed k A) +
    Adv_FS-INT(acdIDSideFSRed k A) + Pr[fsaead_int_game ideal (acdIDSideFSRed k A)])`.

## Main definitions

* `ACDIDSideGenSt`, `acdIDSideBaseQuery`, `acdIDSideSmOf`, `acdIDSideHopDlv` — the hop states
* `acdIDSideHopStep`, `acdIDSideHopOracle`, `acdIDSideHopGame` — the hop games
* `acdIDSideCKAImpl`, `acdIDSideCKARed` — the CKA reduction
* `acdIDSideRootImpl`, `acdIDSideRootRed` — the PRF-PRNG reduction
* `acdIDSideFSImpl`, `acdIDSideFSRed` — the FS-AEAD integrity reduction
* `acdIDSideIntBound` — the integrity bound
* `ACDIDSideHopInv`, `acdIDSideFSAbs`, `ACDIDSideFSInv` — the invariants and the abstraction of
  the simulations

## Main results

* `acdIDHdrSideSM_logTruncGame_eq_hop`, `acdIDSideHopGame_le_cka`, `acdIDSideHopGame_le_root`,
  `acdIDSideFS_real_eq`, `acdIDSideHopGame_le_fsint` — the four hops
* `acdIDHdrSideSM_intAdvantage_le` — the integrity bound above
* `acdIDHdrSideSM_idAdvantage_le_prim_int`, `acdIDHdrSideSM_idAdvantage_le_salt_int`,
  `tripleRatchetDeployedSide_idAdvantage_le_prim_int` — the bounds of immediate decryption with
  the integrity term bounded
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open scoped ENNReal

/-! ## The hop states -/

section HopSt

variable {Sc Msg RK Sa W Ct AD PSt PHdr S Kt : Type}

/-- The states of the hop games over the construction with a sidecar, over a state `B` of the
base: the base state, the bookkeeping of the ACD construction, the sidecar states of the
parties, the bookkeeping of the game with immediate decryption and the flag of a forgery. -/
abbrev ACDIDSideGenSt (B Msg Sa W Ct PSt PHdr Kt : Type) :=
  (((B × ACDIDX Sa Msg Kt) × (CKAParty → PSt)) × ACDIDSideAux W Msg Ct PHdr) × Bool

/-- The answers of the game with immediate decryption over the construction with a sidecar at
the key type `Kt`. -/
abbrev ACDIDSideAnsT (Sc Msg RK Sa W Ct PSt PHdr Kt : Type) :=
  SMIDAns (Msg × ℕ) (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt) W

/-- The query of the base for the query `q` of the game: the query of `acdIDHdrBaseQuery` at the
header layout `sideHdrAD hdrAD P y` of the sidecar state `y` of the party of `q`. -/
def acdIDSideBaseQuery (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (X : ACDIDX Sa Msg Kt) (ys : CKAParty → PSt) (q : SMQuery W) : SMQuery W AD :=
  acdIDHdrBaseQuery (sideHdrAD hdrAD P (ys q.party)) X q

/-- The answer of the game over the construction with a sidecar for party `p` with the
bookkeeping `X` and the sidecar state `y`, from the answer `a` of the base: the answer of
`acdIDAns` with the sidecar state beside the leakage, and the header with the sidecar header. -/
def acdIDSideAnsOf (P : SidecarDef PSt PHdr S) (X : ACDIDX Sa Msg Kt) (y : PSt) (p : CKAParty)
    (a : SMAns Sc Msg RK Sa Ct) :
    SMSchemeAns (Msg × ℕ) ((ACDHdr Msg × PHdr) × Ct) (ACDIDLeak Sc RK Sa Msg Kt × PSt) :=
  ((acdIDAns (X.1 p) a).map id id fun l => (l, y)).withHdr (acdIDHdr X p, P.hdr y)

/-- The answer and the state of the hop games after the query `q` of the corruption game,
answered by `a` over the base with the next base state `b`, from the receiving chains `rcv`,
the epoch counters `sh` and the CKA message `T₀` in transit: the bookkeeping steps by
`acdIDHdrXUpd`, the sidecar of the party by `sideStep`, and the answer is logged. -/
def acdIDSideSmOf {B : Type} (G : PRGDef Sa (Kt × Sa))
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (P : SidecarDef PSt PHdr S)
    (rcv : CKAParty → Option Sa) (sh : CKAGameSt Unit Unit) (T₀ : Msg)
    (s : ACDIDSideGenSt B Msg Sa W Ct PSt PHdr Kt) (q : SMQuery W) (a : SMAns Sc Msg RK Sa Ct)
    (b : B) :
    ACDIDSideAnsT Sc Msg RK Sa W Ct PSt PHdr Kt × ACDIDSideGenSt B Msg Sa W Ct PSt PHdr Kt :=
  (.sm (acdIDSideAnsOf P s.1.1.1.2 (s.1.1.2 q.party) q.party a),
    ((((b, acdIDHdrXUpd G pnX rcv sh T₀ s.1.1.1.2 q a),
        Function.update s.1.1.2 q.party
          (sideStep P (s.1.1.2 q.party) (acdIDAns (s.1.1.1.2.1 q.party) a))),
      s.1.2.upd (fun h => h.1.2) sh q (acdIDSideAnsOf P s.1.1.1.2 (s.1.1.2 q.party) q.party a)),
      s.2))

variable [SampleableType W] [SampleableType Kt] [DecidableEq Msg] [DecidableEq W]
  [DecidableEq Ct] [DecidableEq PHdr]

/-- **The delivery of the game with decryption from the log beside the base** over the
construction with a sidecar, with the receiving chains `rcv` and the epoch counters `sh`: when
the epoch of the header is safe and both the key lookup of the ACD construction and the lookup
`P.rkey` of the receiver's sidecar succeed, the answer from the log, the bookkeeping and the
sidecars committed on a log hit, and the flag of a forgery at the epoch `k`, whose decryption is
at the associated data `hdrAD ad (h, hp, s)` with the salt `s` of the receiver's sidecar. -/
def acdIDSideHopDlv {B : Type} (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (maxSkip maxStored ΔFS ΔPCS k : ℕ) (rcv : CKAParty → Option Sa) (sh : CKAGameSt Unit Unit)
    (s : ACDIDSideGenSt B Msg Sa W Ct PSt PHdr Kt) (p : CKAParty) (h : ACDHdr Msg × PHdr) (ad : W)
    (c : Ct) :
    Option W × (((CKAParty → ACDIDSt Unit Unit Sa Msg Kt) × (CKAParty → PSt)) ×
      ACDIDSideAux W Msg Ct PHdr) × Bool :=
  match s.1.2.epochOf sh p h.1.1 with
  | none => (none, ((s.1.1.1.2.1, s.1.1.2), s.1.2), false)
  | some e =>
    if s.1.2.safe ΔFS ΔPCS p e h.1.2 then
      match acdIDRKey G maxSkip maxStored (acdIDRcvSt rcv s.1.1.1.2.1 p) h.1,
          P.rkey (s.1.1.2 p) h.2 with
      | some y, some z =>
        ((s.1.2.findEntry e h ad c).map SMIDLogEntry.pt,
          (match s.1.2.findEntry e h ad c with
            | some _ => ((Function.update s.1.1.1.2.1 p y.1, Function.update s.1.1.2 p z.1),
                s.1.2.mark e h ad c)
            | none => ((s.1.1.1.2.1, s.1.1.2), s.1.2)),
          decide (e = k) && (D.decrypt y.2 c (hdrAD ad (h.1, h.2, z.2)) !=
            (s.1.2.findEntry e h ad c).map SMIDLogEntry.pt))
      | _, _ => (none, ((s.1.1.1.2.1, s.1.1.2), s.1.2), false)
    else (none, ((s.1.1.1.2.1, s.1.1.2), s.1.2), false)

/-- The query to the `dec` oracle of the FS-AEAD integrity game for a delivery into the epoch
`k` whose epoch is safe and whose two key lookups succeed: the decryption at the position of
the header and the associated data `hdrAD ad (h, hp, s)` with the salt `s` of the receiver's
sidecar. -/
def acdIDSideDlvQuery {B : Type} (G : PRGDef Sa (Kt × Sa))
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (maxSkip maxStored ΔFS ΔPCS k : ℕ) (rcv : CKAParty → Option Sa) (sh : CKAGameSt Unit Unit)
    (s : ACDIDSideGenSt B Msg Sa W Ct PSt PHdr Kt) (p : CKAParty) (h : ACDHdr Msg × PHdr) (ad : W)
    (c : Ct) : Option (FSIntQuery W Ct AD) :=
  match s.1.2.epochOf sh p h.1.1 with
  | none => none
  | some e =>
    if decide (e = k) && s.1.2.safe ΔFS ΔPCS p e h.1.2 then
      match acdIDRKey G maxSkip maxStored (acdIDRcvSt rcv s.1.1.1.2.1 p) h.1,
          P.rkey (s.1.1.2 p) h.2 with
      | some _, some z => some (.dec h.1.2 (hdrAD ad (h.1, h.2, z.2)) c)
      | _, _ => none
    else none

/-- The answer and the state of the hop games after a delivery with the outcome `r` of
`acdIDSideHopDlv` and the flag `b` of a forgery. -/
def acdIDSideDlvOf {B : Type} (s : ACDIDSideGenSt B Msg Sa W Ct PSt PHdr Kt)
    (r : Option W × (((CKAParty → ACDIDSt Unit Unit Sa Msg Kt) × (CKAParty → PSt)) ×
      ACDIDSideAux W Msg Ct PHdr) × Bool) (b : Bool) :
    ACDIDSideAnsT Sc Msg RK Sa W Ct PSt PHdr Kt × ACDIDSideGenSt B Msg Sa W Ct PSt PHdr Kt :=
  (.dec r.1, ((((s.1.1.1.1, (r.2.1.1.1, s.1.1.1.2.2)), r.2.1.1.2), r.2.1.2), s.2 || b))

end HopSt

/-! ## The hop games -/

section Hop

variable {Sc Msg Key Rand RK Sa W Ct AD PSt PHdr S Kt : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [SampleableType Kt] [Fintype RK] [Nonempty RK]
  [Inhabited Msg]
  [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr]

/-- The states of the hop games over the construction with a sidecar. -/
abbrev ACDIDSideHopSt (Sc Msg RK Sa W Ct PSt PHdr Kt : Type) :=
  ACDIDSideGenSt (SMSt Sc Msg RK Sa) Msg Sa W Ct PSt PHdr Kt

/-- The flagged oracle of the game with decryption from the log over the construction with a
sidecar, on the states of the secure-messaging game of the base with the root step `root` at
the opening of the epoch `k` and the challenge and corruption gates of the challenge epoch
`t`. -/
noncomputable def acdIDSideHopStep (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (root : RK → Key → PMF (RK × Sa)) (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) :
    SMIDQuery W (ACDHdr Msg × PHdr) Ct →
      PMF (ACDIDSideAnsT Sc Msg RK Sa W Ct PSt PHdr Kt ×
        ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt)
  | .sm q =>
    if smIDGate s.1.2 (ckaShadow s.1.1.1.1.ck) q then
      (smOracleOfAt C R G D ΔFS ΔPCS t k false root s.1.1.1.1
        (acdIDSideBaseQuery hdrAD P s.1.1.1.2 s.1.1.2 q)).map fun y =>
          acdIDSideSmOf G pnX P s.1.1.1.1.loc.rcv (ckaShadow s.1.1.1.1.ck) s.1.1.1.1.ck.msg s q
            y.1 y.2
    else PMF.pure (.sm .none, s)
  | .deliver p h ad c =>
    PMF.pure (acdIDSideDlvOf s (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k
      s.1.1.1.1.loc.rcv (ckaShadow s.1.1.1.1.ck) s p h ad c)
      (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k s.1.1.1.1.loc.rcv
        (ckaShadow s.1.1.1.1.ck) s p h ad c).2.2)

/-- **The truncated hybrid over the construction with a sidecar with the root step `root` at the
epoch `k`**: `acdIDSideHopStep` until the first answered corruption with the epoch `k` in its
window, which is answered by a rejection, and a rejection of every later query. -/
noncomputable def acdIDSideHopOracle (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (root : RK → Key → PMF (RK × Sa)) (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt)
    (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) :
    PMF (ACDIDSideAnsT Sc Msg RK Sa W Ct PSt PHdr Kt ×
      ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) :=
  (if s.1.2.epochSafe ΔFS ΔPCS k then
      acdIDSideHopStep C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root s d
    else PMF.pure (.dec none, s)).map (acdIDCut ΔFS ΔPCS k)

/-- The initial state of the hop games at the CKA initialisation `i` and the root key `rk`. -/
def acdIDSideHopInit (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg) (i : Msg × Sc × Sc)
    (rk : RK) : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt :=
  ((((smInit i rk, acdIDHdrXInit pub₀ i.1), sideInit P), SMIDAux.init (i.1, 0)), false)

/-- **The forgery game at the epoch `k` over the construction with a sidecar with the root step
`root` at the epoch `k`**: the run of `A` against `acdIDSideHopOracle` from the initial state,
with the flag of a forgery as output. -/
noncomputable def acdIDSideHopGame (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (root : RK → Key → PMF (RK × Sa))
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) :
    SPComp Bool :=
  SPComp.bind (liftPMF A.tStar) fun t => SPComp.bind C.init fun i =>
    SPComp.bind (SPComp.sample RK) fun rk =>
      liftPMF ((OracleAdv.run
        (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root)
        (A.play t (i.1, 0)) (acdIDSideHopInit P pub₀ i rk)).map fun x => x.2.2)

end Hop

/-! ## The reductions -/

section Red

variable {Sc Msg Key Rand RK Sa W Ct AD PSt PHdr S Kt : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [SampleableType Kt] [Fintype RK] [Nonempty RK]
  [Inhabited Msg]
  [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr]

/-- The states of the simulator of the CKA hop: the part `SMLoc` of the secure-messaging state,
the epoch counters and the CKA message in transit as the base state of `ACDIDSideGenSt`. -/
abbrev ACDIDSideCKASt (Msg RK Sa W Ct PSt PHdr Kt : Type) :=
  ACDIDSideGenSt ((SMLoc RK Sa × CKAGameSt Unit Unit) × Msg) Msg Sa W Ct PSt PHdr Kt

/-- A query of the corruption game forwarded to `smCKAImplAt` at the AEAD `D` and completed as
in `acdIDSideHopStep`. -/
noncomputable def acdIDSideCKAFwd (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa))
    (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (ΔFS ΔPCS t k : ℕ)
    (σ : ACDIDSideCKASt Msg RK Sa W Ct PSt PHdr Kt) (q : SMQuery W) :
    OracleAdv CKAQuery (CKAAns Sc Msg Key Rand)
      (ACDIDSideAnsT Sc Msg RK Sa W Ct PSt PHdr Kt × ACDIDSideCKASt Msg RK Sa W Ct PSt PHdr Kt) :=
  (smCKAImplAt R G D ΔFS ΔPCS t k false σ.1.1.1.1.1
    (acdIDSideBaseQuery hdrAD P σ.1.1.1.2 σ.1.1.2 q)).bind fun r =>
    .ret (acdIDSideSmOf G pnX P σ.1.1.1.1.1.1.rcv σ.1.1.1.1.1.2 σ.1.1.1.1.2 σ q r.1
      (r.2, acdIDMsgUpd σ.1.1.1.1.2 q r.1))

/-- **The simulator of the CKA reduction of the forgery event at the epoch `k`** over the
construction with a sidecar: queries of the corruption game that pass the gate are forwarded by
`acdIDSideCKAFwd`, deliveries are answered by `acdIDSideHopDlv` from the receiving chains of
the simulator, and a corruption with the epoch `k` in its window stops the simulation. -/
noncomputable def acdIDSideCKAImpl (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa))
    (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (σ : ACDIDSideCKASt Msg RK Sa W Ct PSt PHdr Kt) (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) :
    OracleAdv CKAQuery (CKAAns Sc Msg Key Rand)
      (ACDIDSideAnsT Sc Msg RK Sa W Ct PSt PHdr Kt × ACDIDSideCKASt Msg RK Sa W Ct PSt PHdr Kt) :=
  if σ.1.2.epochSafe ΔFS ΔPCS k then
    match d with
    | .sm q =>
      if smIDGate σ.1.2 σ.1.1.1.1.1.2 q then
        match q with
        | .corrupt p =>
          if ckaAllowCorr ΔFS ΔPCS t σ.1.1.1.1.1.2 p &&
              !ckaAllowCorr ΔFS ΔPCS k σ.1.1.1.1.1.2 p then
            .ret (.dec none, ((σ.1.1, { σ.1.2 with
              corrs := (p, σ.1.1.1.1.1.2, σ.1.2.pending σ.1.1.1.1.1.2 p) :: σ.1.2.corrs }), σ.2))
          else acdIDSideCKAFwd R G D hdrAD P pnX ΔFS ΔPCS t k σ (.corrupt p)
        | q => acdIDSideCKAFwd R G D hdrAD P pnX ΔFS ΔPCS t k σ q
      else .ret (.sm .none, σ)
    | .deliver p h ad c =>
      .ret (acdIDSideDlvOf σ (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k
        σ.1.1.1.1.1.1.rcv σ.1.1.1.1.1.2 σ p h ad c)
        (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k σ.1.1.1.1.1.1.rcv
          σ.1.1.1.1.1.2 σ p h ad c).2.2)
  else .ret (.dec none, σ)

/-- **The CKA reduction of the forgery event at the epoch `k`** over the construction with a
sidecar: the CKA adversary with the challenge epoch `k` that draws the challenge epoch `t` of
`A` and a uniform root key, runs `A` against `acdIDSideCKAImpl` and outputs the flag of a
forgery. -/
noncomputable def acdIDSideCKARed (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa))
    (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pub₀ : Msg → Msg) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) :
    CKACorruptAdv Sc Msg Key Rand Bool where
  tStar := PMF.pure k
  play k' pub := .rand A.tStar fun t => .rand (PMF.uniformFintype RK) fun rk =>
    (OracleAdv.simulate (acdIDSideCKAImpl R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k')
      (A.play t (pub, 0)) (((((((SMLoc.init rk, CKAGameSt.init () () ()), pub),
        acdIDHdrXInit pub₀ pub), sideInit P), SMIDAux.init (pub, 0)), false))).bind
      fun r => .ret r.2.2

/-- **The simulator of the root hop of the forgery event at the epoch `k`** over the
construction with a sidecar: a query of the corruption game through the gate is answered by
`smRootImplAt`, which asks the root step at the opening of the epoch `k` to the `prf` oracle of
the PRF-PRNG game; a delivery is answered as in the hop games. -/
noncomputable def acdIDSideRootImpl (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) :
    OracleAdv (PPQuery RK Key) (RK × Sa)
      (ACDIDSideAnsT Sc Msg RK Sa W Ct PSt PHdr Kt ×
        ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) :=
  if s.1.2.epochSafe ΔFS ΔPCS k then
    match d with
    | .sm q =>
      if smIDGate s.1.2 (ckaShadow s.1.1.1.1.ck) q then
        (smRootImplAt C R G D ΔFS ΔPCS t k s.1.1.1.1
          (acdIDSideBaseQuery hdrAD P s.1.1.1.2 s.1.1.2 q)).bind fun y =>
            .ret (acdIDCut ΔFS ΔPCS k (acdIDSideSmOf G pnX P s.1.1.1.1.loc.rcv
              (ckaShadow s.1.1.1.1.ck) s.1.1.1.1.ck.msg s q y.1 y.2))
      else .ret (.sm .none, s)
    | .deliver p h ad c =>
      .ret (acdIDCut ΔFS ΔPCS k (acdIDSideDlvOf s (acdIDSideHopDlv G D hdrAD P maxSkip maxStored
        ΔFS ΔPCS k s.1.1.1.1.loc.rcv (ckaShadow s.1.1.1.1.ck) s p h ad c)
        (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k s.1.1.1.1.loc.rcv
          (ckaShadow s.1.1.1.1.ck) s p h ad c).2.2))
  else .ret (.dec none, s)

/-- **The PRF-PRNG reduction of the forgery event at the epoch `k`** over the construction with
a sidecar: it draws the challenge epoch `t` of `A`, the CKA initialisation from `initP` and a
uniform root key, runs `A` against `acdIDSideRootImpl` and outputs the flag of a forgery. -/
noncomputable def acdIDSideRootRed (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (initP : PMF (Msg × Sc × Sc))
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) :
    OracleAdv (PPQuery RK Key) (RK × Sa) Bool :=
  .rand A.tStar fun t => .rand initP fun i => .rand (PMF.uniformFintype RK) fun rk =>
    (OracleAdv.simulate (acdIDSideRootImpl C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k)
      (A.play t (i.1, 0)) (acdIDSideHopInit P pub₀ i rk)).bind fun r => .ret r.2.2

/-- The states of the simulator of the integrity hop over the construction with a sidecar. -/
abbrev ACDIDSideFSSt (Sc Msg RK Sa W Ct PSt PHdr Kt : Type) :=
  ACDIDSideGenSt (FSSim Sc Msg RK Sa) Msg Sa W Ct PSt PHdr Kt

/-- **The simulator of the FS-AEAD integrity hop of the forgery event at the epoch `k`** over the
construction with a sidecar, with the challenge epoch `t`, the root key `rkS` of the epoch `k`
and a value `sa₀` in place of the chain of the epoch `k`. A query of the corruption game through
the gate is answered by the simulator `smAuthFSImplAt` of the base; a delivery into the epoch
`k` with both key lookups successful asks its decryption, with the associated data of the
receiver's salt (`acdIDSideDlvQuery`), to the `dec` oracle and raises the flag of a forgery
when the answer differs from the answer from the log. -/
noncomputable def acdIDSideFSImpl (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (rkS : RK) (sa₀ : Sa) (s : ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt)
    (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) :
    OracleAdv (FSIntQuery W Ct AD) (FSIntAns Sa Ct W)
      (ACDIDSideAnsT Sc Msg RK Sa W Ct PSt PHdr Kt × ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt) :=
  if s.1.2.epochSafe ΔFS ΔPCS k then
    match d with
    | .sm q =>
      if smIDGate s.1.2 (ckaShadow s.1.1.1.1.s.ck) q then
        (smAuthFSImplAt C R G D ΔFS ΔPCS t k rkS s.1.1.1.1
          (acdIDSideBaseQuery hdrAD P s.1.1.1.2 s.1.1.2 q)).bind fun y =>
            .ret (acdIDCut ΔFS ΔPCS k (acdIDSideSmOf G pnX P (fsSimRcv sa₀ s.1.1.1.1)
              (ckaShadow s.1.1.1.1.s.ck) s.1.1.1.1.s.ck.msg s q y.1 y.2))
      else .ret (.sm .none, s)
    | .deliver p h ad c =>
      match acdIDSideDlvQuery G hdrAD P maxSkip maxStored ΔFS ΔPCS k (fsSimRcv sa₀ s.1.1.1.1)
          (ckaShadow s.1.1.1.1.s.ck) s p h ad c with
      | some fq =>
        .query fq fun a =>
          .ret (acdIDCut ΔFS ΔPCS k (acdIDSideDlvOf s (acdIDSideHopDlv G D hdrAD P maxSkip
            maxStored ΔFS ΔPCS k (fsSimRcv sa₀ s.1.1.1.1) (ckaShadow s.1.1.1.1.s.ck) s p h ad c)
            (fsIntDecOf a != (s.1.2.findEntry k h ad c).map SMIDLogEntry.pt)))
      | none =>
        .ret (acdIDCut ΔFS ΔPCS k (acdIDSideDlvOf s (acdIDSideHopDlv G D hdrAD P maxSkip
          maxStored ΔFS ΔPCS k (fsSimRcv sa₀ s.1.1.1.1) (ckaShadow s.1.1.1.1.s.ck) s p h ad c)
          false))
  else .ret (.dec none, s)

/-- The initial state of the simulator of the integrity hop over the construction with a
sidecar. -/
def acdIDSideFSInit (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg) (i : Msg × Sc × Sc)
    (rk : RK) : ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt :=
  ((((⟨smInit i rk, fun _ => false, fun _ => false, false⟩, acdIDHdrXInit pub₀ i.1),
    sideInit P), SMIDAux.init (i.1, 0)), false)

/-- **The FS-AEAD integrity reduction of the forgery event at the epoch `k`** over the
construction with a sidecar: it draws the challenge epoch `t` of `A`, the CKA initialisation
from `initP`, a uniform root key and a uniform root key `rkS` of the epoch `k`, runs `A`
against `acdIDSideFSImpl` and outputs the flag of a forgery. -/
noncomputable def acdIDSideFSRed [Nonempty Sa] (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (initP : PMF (Msg × Sc × Sc))
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) :
    OracleAdv (FSIntQuery W Ct AD) (FSIntAns Sa Ct W) Bool :=
  .rand A.tStar fun t => .rand initP fun i => .rand (PMF.uniformFintype RK) fun rk =>
    .rand (PMF.uniformFintype RK) fun rkS =>
      (OracleAdv.simulate (acdIDSideFSImpl C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
        rkS (Classical.arbitrary Sa)) (A.play t (i.1, 0)) (acdIDSideFSInit P pub₀ i rk)).bind
        fun r => .ret r.2.2

variable [Fintype Key] [Nonempty Key] [Fintype Sa] [Nonempty Sa] [DecidableEq RK] [DecidableEq Key]
  [DecidableEq AD]

/-- **The integrity bound of the construction with a sidecar**: the sum over the epochs `k < N`
of the CKA corruption advantage of `acdIDSideCKARed`, the PRF-PRNG advantage of `R` at
`acdIDSideRootRed`, the FS-AEAD integrity advantage of `G` and `D` at `acdIDSideFSRed`, and the
probability that the integrity game of `G` and `D` with decryption from its log against
`acdIDSideFSRed` raises the flag of a forgery. -/
noncomputable def acdIDSideIntBound (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS : ℕ)
    (initP : PMF (Msg × Sc × Sc)) (N : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range N,
    (CKA_Corrupt_Advantage C ΔFS ΔPCS
        (acdIDSideCKARed R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k A) +
      PRFPRNG_Advantage R
        (acdIDSideRootRed C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A) +
      FSAEAD_Int_Advantage G D
        (acdIDSideFSRed C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A) +
      prTrue (fsaead_int_game G D true
        (acdIDSideFSRed C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A))
        Heap.empty)

end Red

/-! ## The CKA simulator is the hop oracle -/

section CKAStep

variable {Sc Msg Key Rand RK Sa W Ct AD PSt PHdr S Kt : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [SampleableType Kt] [Fintype RK] [Nonempty RK]
  [Inhabited Msg]
  [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr] [Fintype Key]
  [Nonempty Key]

/-- The state of the CKA reduction and of the CKA game that a state of the hop games over the
construction with a sidecar corresponds to. -/
def acdIDSideCKAEmb (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) :
    ACDIDSideCKASt Msg RK Sa W Ct PSt PHdr Kt × CKAGameSt Sc Msg :=
  (((((((s.1.1.1.1.loc, ckaShadow s.1.1.1.1.ck), s.1.1.1.1.ck.msg), s.1.1.1.2), s.1.1.2),
    s.1.2), s.2), s.1.1.1.1.ck)

omit [Fintype Rand] [Nonempty Rand] [SampleableType Ct] [Fintype RK] [Nonempty RK]
  [Inhabited Msg] in
omit [SampleableType Kt] in
/-- A delivery over the construction with a sidecar keeps the answered corruptions. -/
theorem acdIDSideHopDlv_epochSafe {B : Type} (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (maxSkip maxStored ΔFS ΔPCS k k' : ℕ) (rcv : CKAParty → Option Sa)
    (sh : CKAGameSt Unit Unit) (s : ACDIDSideGenSt B Msg Sa W Ct PSt PHdr Kt) (p : CKAParty)
    (h : ACDHdr Msg × PHdr) (ad : W) (c : Ct) :
    (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rcv sh s p h ad c).2.1.2.epochSafe
      ΔFS ΔPCS k' = s.1.2.epochSafe ΔFS ΔPCS k' := by
  unfold acdIDSideHopDlv
  split
  · rfl
  · split_ifs
    · split
      · split <;> rfl
      · rfl
    · rfl

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- A forwarded query of the hop oracle over the construction with a sidecar with the root step
`ckaHopRoot R idealK` at the epoch `k`, from a state with the epoch `k` safe, through the gate
and other than a corruption with the epoch `k` in its window, is the forwarding simulator
`acdIDSideCKAFwd` against the CKA oracle. -/
theorem acdIDSideHop_fwd (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (idealK : Bool) (σ : SMSt Sc Msg RK Sa) (X : ACDIDX Sa Msg Kt) (ys : CKAParty → PSt)
    (x : ACDIDSideAux W Msg Ct PHdr) (b : Bool) (q : SMQuery W)
    (hx : x.epochSafe ΔFS ΔPCS k = true) (hg : smIDGate x (ckaShadow σ.ck) q = true)
    (hq : ∀ p, q = .corrupt p → ckaAllowCorr ΔFS ΔPCS t σ.ck p = true →
      ckaAllowCorr ΔFS ΔPCS k σ.ck p = true) :
    (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
        (ckaHopRoot R idealK) ((((σ, X), ys), x), b) (.sm q)).map
        (Prod.map id acdIDSideCKAEmb) =
      OracleAdv.simOracle (acdIDSideCKAFwd R G D hdrAD P pnX ΔFS ΔPCS t k)
        (ckaOracleP C ΔFS ΔPCS k idealK) (acdIDSideCKAEmb ((((σ, X), ys), x), b)) q := by
  have hq' : ∀ p, acdIDSideBaseQuery hdrAD P X ys q = .corrupt p →
      ckaAllowCorr ΔFS ΔPCS t σ.ck p = true → ckaAllowCorr ΔFS ΔPCS k σ.ck p = true := by
    intro p h1 h2
    cases q with
    | corrupt p' =>
      simp only [acdIDSideBaseQuery, acdIDHdrBaseQuery, SMQuery.corrupt.injEq] at h1
      subst h1
      exact hq _ rfl h2
    | _ => simp [acdIDSideBaseQuery, acdIDHdrBaseQuery] at h1
  have hsafe : ∀ y ∈ (smOracleOfAt C R G D ΔFS ΔPCS t k false (ckaHopRoot R idealK) σ
      (acdIDSideBaseQuery hdrAD P X ys q)).support,
      (x.upd (fun h => h.1.2) (ckaShadow σ.ck) q
        (acdIDSideAnsOf P X (ys q.party) q.party y.1)).epochSafe ΔFS ΔPCS k = true := by
    intro y hy
    refine SMIDAux.epochSafe_upd_of_true ΔFS ΔPCS k _ x _ q _ hx fun p l hqp hl => ?_
    subst hqp
    simp only [acdIDSideBaseQuery, acdIDHdrBaseQuery, smOracleOfAt, smOracleOf,
      PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    by_cases h : ckaAllowCorr ΔFS ΔPCS t σ.ck p = true
    · exact hq p rfl h
    · simp [h, acdIDSideAnsOf, acdIDAns, SMSchemeAns.withHdr, SMSchemeAns.map] at hl
  have hR : OracleAdv.simOracle (acdIDSideCKAFwd R G D hdrAD P pnX ΔFS ΔPCS t k)
      (ckaOracleP C ΔFS ΔPCS k idealK) (acdIDSideCKAEmb ((((σ, X), ys), x), b)) q =
      (OracleAdv.simOracle (smCKAImplAt R G D ΔFS ΔPCS t k false)
        (ckaOracleP C ΔFS ΔPCS k idealK) (smCKAEmb σ) (acdIDSideBaseQuery hdrAD P X ys q)).map
        fun z => ((acdIDSideSmOf G pnX P σ.loc.rcv (ckaShadow σ.ck) σ.ck.msg
            (((((((σ.loc, ckaShadow σ.ck), σ.ck.msg), X), ys), x), b) :
              ACDIDSideCKASt Msg RK Sa W Ct PSt PHdr Kt) q z.1
            (z.2.1, acdIDMsgUpd σ.ck.msg q z.1)).1,
          ((acdIDSideSmOf G pnX P σ.loc.rcv (ckaShadow σ.ck) σ.ck.msg
            (((((((σ.loc, ckaShadow σ.ck), σ.ck.msg), X), ys), x), b) :
              ACDIDSideCKASt Msg RK Sa W Ct PSt PHdr Kt) q z.1
            (z.2.1, acdIDMsgUpd σ.ck.msg q z.1)).2, z.2.2)) := by
    simp only [OracleAdv.simOracle, acdIDSideCKAFwd, acdIDSideCKAEmb, smCKAEmb,
      OracleAdv.run_bind, OracleAdv.run_ret, PMF.map]
    simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_apply]
  rw [hR, ← smCKAImplAt_step C R G D ΔFS ΔPCS t k false idealK σ _ hq',
    PMF.map_comp, acdIDSideHopOracle, ite_eq_left_of_eq_true _ _ (eq_true hx), acdIDSideHopStep,
    ite_eq_left_of_eq_true _ _ (eq_true hg), PMF.map_comp, PMF.map_comp]
  simp only [PMF.map]
  refine PMF.bind_congr_support _ _ _ fun y hy => ?_
  have hm := smOracleOfAt_msgHdr C R G D (sideHdrAD hdrAD P (ys q.party)) X ΔFS ΔPCS t k false _
    σ q y hy
  simp only [Function.comp_apply, acdIDSideSmOf, acdIDCut, hsafe y hy, Bool.true_eq_false,
    ite_false, Prod.map, id_eq, acdIDSideCKAEmb, smCKAEmb, hm]

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- **The CKA simulator over the construction with a sidecar is the hop oracle.** Each call of
the hop oracle with the root step `ckaHopRoot R idealK` at the epoch `k`, mapped to the states
of the reduction and of the CKA game, is the call of `acdIDSideCKAImpl` against the CKA oracle
with the challenge epoch `k` and the challenge mode `idealK`. -/
theorem acdIDSideHop_cka_step (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (idealK : Bool) (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt)
    (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) :
    (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
        (ckaHopRoot R idealK) s d).map (Prod.map id acdIDSideCKAEmb) =
      OracleAdv.simOracle (acdIDSideCKAImpl R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k)
        (ckaOracleP C ΔFS ΔPCS k idealK) (acdIDSideCKAEmb s) d := by
  obtain ⟨⟨⟨⟨σ, X⟩, ys⟩, x⟩, b⟩ := s
  have hsh : ∀ e p, ckaAllowCorr ΔFS ΔPCS e (ckaShadow σ.ck) p =
      ckaAllowCorr ΔFS ΔPCS e σ.ck p := fun _ _ => rfl
  by_cases hx : x.epochSafe ΔFS ΔPCS k = true
  · cases d with
    | sm q =>
      by_cases hg : smIDGate x (ckaShadow σ.ck) q = true
      · cases q with
        | ratchet p =>
          rw [acdIDSideHop_fwd C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k idealK σ X ys x
            b _ hx hg (by simp)]
          simp only [OracleAdv.simOracle, acdIDSideCKAImpl, acdIDSideCKAEmb, hx, hg, ite_true]
        | recv p =>
          rw [acdIDSideHop_fwd C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k idealK σ X ys x
            b _ hx hg (by simp)]
          simp only [OracleAdv.simOracle, acdIDSideCKAImpl, acdIDSideCKAEmb, hx, hg, ite_true]
        | send p m =>
          rw [acdIDSideHop_fwd C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k idealK σ X ys x
            b _ hx hg (by simp)]
          simp only [OracleAdv.simOracle, acdIDSideCKAImpl, acdIDSideCKAEmb, hx, hg, ite_true]
        | chall p m =>
          rw [acdIDSideHop_fwd C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k idealK σ X ys x
            b _ hx hg (by simp)]
          simp only [OracleAdv.simOracle, acdIDSideCKAImpl, acdIDSideCKAEmb, hx, hg, ite_true]
        | corrupt p =>
          by_cases hs : ckaAllowCorr ΔFS ΔPCS t σ.ck p = true ∧
              ckaAllowCorr ΔFS ΔPCS k σ.ck p = false
          · have hx' : (x.corrs.all fun c => ckaAllowCorr ΔFS ΔPCS k c.2.1 c.1) = true := hx
            simp [acdIDSideHopOracle, acdIDSideHopStep, acdIDSideSmOf, smOracleOfAt, smOracleOf,
              acdIDCut, acdIDSideCKAImpl, acdIDSideCKAEmb, OracleAdv.simOracle, hx', hg, hs, hsh,
              acdIDSideAnsOf, acdIDAns, SMSchemeAns.withHdr, SMSchemeAns.map, SMIDAux.upd,
              SMIDAux.epochSafe, PMF.pure_map, acdIDHdrXUpd, acdIDSideBaseQuery,
              acdIDHdrBaseQuery, List.all_cons, sideStep]
          · rw [acdIDSideHop_fwd C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k idealK σ X ys
              x b _ hx hg (fun p' h h1 => by cases h; grind)]
            simp only [not_and, Bool.not_eq_false] at hs
            simp [OracleAdv.simOracle, acdIDSideCKAImpl, acdIDSideCKAEmb, hx, hg, hsh]
            grind
      · simp [acdIDSideHopOracle, acdIDSideHopStep, acdIDCut, acdIDSideCKAImpl, acdIDSideCKAEmb,
          OracleAdv.simOracle, hx, hg, PMF.pure_map]
    | deliver p h ad c =>
      have he := acdIDSideHopDlv_epochSafe G D hdrAD P maxSkip maxStored ΔFS ΔPCS k k σ.loc.rcv
        (ckaShadow σ.ck) ((((σ, X), ys), x), b) p h ad c
      simp only [acdIDSideHopOracle, acdIDSideHopStep, acdIDSideDlvOf, hx, ite_true,
        PMF.pure_map, acdIDCut, he, Bool.true_eq_false, ite_false, acdIDSideCKAImpl,
        OracleAdv.simOracle, OracleAdv.run_ret, acdIDSideCKAEmb]
      rfl
  · simp [acdIDSideHopOracle, acdIDCut, acdIDSideCKAImpl, acdIDSideCKAEmb, OracleAdv.simOracle,
      hx, PMF.pure_map]

end CKAStep

/-! ## The truncated game is the hop game at the real root step -/

section TruncStep

variable {Sc Msg Key Rand RK Sa W Ct AD PSt PHdr S Kt : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [SampleableType Kt] [Fintype RK] [Nonempty RK]
  [Inhabited Msg]
  [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr]

/-- The state of the game over the construction with a sidecar with the party states of `s` and
the sidecar states `ys`. -/
def acdIDSideLift {St Pub : Type} (ys : CKAParty → PSt) (s : SMSchemeSt St Pub) :
    SMSchemeSt (St × PSt) Pub :=
  ⟨⟨fun p => (s.ck.st p, ys p), s.ck.t, s.ck.msg⟩, s.done⟩

omit [Fintype Rand] [Nonempty Rand] [SampleableType W] [SampleableType Ct] [Fintype RK]
  [Nonempty RK] [Inhabited Msg] [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct]
  [DecidableEq PHdr] in
/-- Pairing an updated family of party states with an updated family of sidecar states is
updating the pairs. -/
theorem update_pair_update {St : Type} (f : CKAParty → St) (ys : CKAParty → PSt) (p : CKAParty)
    (x : St) (y : PSt) :
    (fun r => (Function.update f p x r, Function.update ys p y r)) =
      Function.update (fun r => (f r, ys r)) p (x, y) := by
  funext r
  by_cases hr : r = p
  · subst hr
    simp
  · simp [Function.update_of_ne hr]

omit [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr] in
omit [SampleableType Kt] in
/-- **The oracle over the construction with a sidecar on lifted states.** Each call of the
oracle over `acdIDHdrSideSM` at the states of the ACD construction paired with the sidecar
states `ys` is the call of the oracle over `acdIDHdrSM` at the header layout of the sidecar
state of the party of the query, with the sidecar state beside the corruption answer and the
sidecar of the party stepped by the answer. -/
theorem smSchemeOracle_acdIDHdrSideSM_lift (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg)
    (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t : ℕ)
    (ideal : Bool) (ys : CKAParty → PSt) (s : SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt) (Msg × ℕ))
    (q : SMQuery W) :
    smSchemeOracle (acdIDHdrSideSM C R G D hdrAD P pub₀ pnOk maxSkip maxStored).toSMScheme
        ΔFS ΔPCS t ideal (acdIDSideLift ys s) q =
      (smSchemeOracle (acdIDHdrSM C R G D (sideHdrAD hdrAD P (ys q.party)) pub₀ pnOk maxSkip
          maxStored).toSMScheme ΔFS ΔPCS t ideal s q).map fun y =>
        (y.1.map id id fun l => (l, ys q.party),
          acdIDSideLift (Function.update ys q.party (sideStep P (ys q.party) y.1)) y.2) := by
  have hu := update_pair_update (PSt := PSt) (St := ACDIDSt Sc RK Sa Msg Kt)
  cases q with
  | ratchet p =>
    have hc : (acdIDSideLift ys s).ck.canSend p = s.ck.canSend p := rfl
    simp only [smSchemeOracle, SMQuery.party, hc]
    split
    · simp only [PMF.map_bind, PMF.pure_map]
      refine congrArg _ (funext fun r => ?_)
      simp [SMSchemeAns.map, CKAGameSt.sent, acdIDSideLift, acdIDHdrSideSM, sideStep, ← hu]
    · simp [PMF.pure_map, SMSchemeAns.map, sideStep]
  | recv p =>
    have hc : (acdIDSideLift ys s).ck.canRecv p = s.ck.canRecv p := rfl
    simp only [smSchemeOracle, SMQuery.party, hc]
    split
    · simp [PMF.pure_map, SMSchemeAns.map, CKAGameSt.recvd, acdIDSideLift, acdIDHdrSideSM,
        sideStep, ← hu]
    · simp [PMF.pure_map, SMSchemeAns.map, sideStep]
  | send p m =>
    have ht : (acdIDSideLift ys s).ck.t = s.ck.t := rfl
    simp only [smSchemeOracle, SMQuery.party, ht]
    split_ifs with hc
    · cases hx : (acdIDHdrSM C R G D (sideHdrAD hdrAD P (ys p)) pub₀ pnOk maxSkip
          maxStored).send (s.ck.st p) m <;>
        simp [hx, PMF.pure_map, SMSchemeAns.map, SMSchemeSt.upd, acdIDSideLift, acdIDHdrSideSM,
          sideStep, ← hu]
    · simp [PMF.pure_map, SMSchemeAns.map, sideStep]
  | chall p m =>
    have ht : (acdIDSideLift ys s).ck.t = s.ck.t := rfl
    have hd : (acdIDSideLift ys s).done = s.done := rfl
    simp only [smSchemeOracle, SMQuery.party, ht, hd]
    by_cases hc : (!s.done && ckaSender (s.ck.t p) == p && s.ck.t p == t) = true
    · rw [ite_eq_left hc, ite_eq_left (show _ from hc)]
      have hid : (acdIDHdrSM C R G D (sideHdrAD hdrAD P (ys p)) pub₀ pnOk maxSkip
          maxStored).idealCt = PMF.uniformFintype Ct := rfl
      cases hx : (acdIDHdrSM C R G D (sideHdrAD hdrAD P (ys p)) pub₀ pnOk maxSkip
          maxStored).send (s.ck.st p) m <;> cases ideal <;>
        simp [hx, hid, PMF.pure_map, PMF.map_bind, SMSchemeAns.map, SMSchemeSt.upd,
          acdIDSideLift, acdIDHdrSideSM, sideStep, ← hu]
    · rw [ite_eq_right hc, ite_eq_right (show ¬ _ from hc)]
      simp [PMF.pure_map, SMSchemeAns.map, sideStep]
  | corrupt p =>
    have hc : ckaAllowCorr ΔFS ΔPCS t (acdIDSideLift ys s).ck p =
        ckaAllowCorr ΔFS ΔPCS t s.ck p := rfl
    simp only [smSchemeOracle, SMQuery.party, PMF.pure_map, hc]
    cases ckaAllowCorr ΔFS ΔPCS t s.ck p <;>
      simp [SMSchemeAns.map, acdIDHdrSideSM, sideStep, acdIDSideLift]

omit [Fintype Rand] [Nonempty Rand] in
omit [SampleableType Kt] in
/-- **The delivery over the construction with a sidecar beside the base.** The delivery with
decryption from the log at a lifted joined state, and the forgery event at the epoch `k`, are
those of `acdIDSideHopDlv` at the receiving chains and the epoch counters of the base. -/
theorem acdIDSideHopDlv_join (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg)
    (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (σ : SMSt Sc Msg RK Sa) (X : ACDIDX Sa Msg Kt) (ys : CKAParty → PSt)
    (x : ACDIDSideAux W Msg Ct PHdr) (b : Bool) (p : CKAParty) (h : ACDHdr Msg × PHdr) (ad : W)
    (c : Ct) :
    smIDDeliver (acdIDHdrSideSM C R G D hdrAD P pub₀ pnOk maxSkip maxStored) ΔFS ΔPCS
        (fun _ => true) (acdIDSideLift ys (acdIDJoin σ X), x) p h ad c =
      ((acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k σ.loc.rcv (ckaShadow σ.ck)
          ((((σ, X), ys), x), b) p h ad c).1,
        (acdIDSideLift (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k σ.loc.rcv
            (ckaShadow σ.ck) ((((σ, X), ys), x), b) p h ad c).2.1.1.2
          (acdIDJoin σ ((acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k σ.loc.rcv
            (ckaShadow σ.ck) ((((σ, X), ys), x), b) p h ad c).2.1.1.1, X.2)),
          (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k σ.loc.rcv (ckaShadow σ.ck)
            ((((σ, X), ys), x), b) p h ad c).2.1.2)) ∧
    smIDBadAt (acdIDHdrSideSM C R G D hdrAD P pub₀ pnOk maxSkip maxStored) ΔFS ΔPCS k
        (acdIDSideLift ys (acdIDJoin σ X), x) (.deliver p h ad c) =
      (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k σ.loc.rcv (ckaShadow σ.ck)
        ((((σ, X), ys), x), b) p h ad c).2.2 := by
  have hst : (acdIDSideLift ys (acdIDJoin σ X)).ck.st p =
      ((acdIDRcvSt σ.loc.rcv X.1 p).withBase (σ.toScheme.ck.st p), ys p) := rfl
  have hk0 := acdIDRKey_base_congr G maxSkip maxStored (acdIDRcvSt σ.loc.rcv X.1 p)
    (σ.toScheme.ck.st p) rfl h.1
  have hsh : ckaShadow (acdIDSideLift ys (acdIDJoin σ X)).ck = ckaShadow σ.ck := rfl
  have hpub : (acdIDHdrSideSM C R G D hdrAD P pub₀ pnOk maxSkip maxStored).hdrPub h = h.1.1 :=
    rfl
  have hpos : (acdIDHdrSideSM C R G D hdrAD P pub₀ pnOk maxSkip maxStored).hdrPos h = h.1.2 :=
    rfl
  simp only [smIDDeliver, smIDBadAt, acdIDSideHopDlv, hsh, hpub, hpos, hst]
  simp only [acdIDHdrSideSM, hk0]
  cases he : x.epochOf (ckaShadow σ.ck) p h.1.1 with
  | none => exact ⟨rfl, rfl⟩
  | some e =>
    by_cases hsafe : x.safe ΔFS ΔPCS p e h.1.2 = true
    · simp only [hsafe, ite_true]
      cases hr : acdIDRKey G maxSkip maxStored (acdIDRcvSt σ.loc.rcv X.1 p) h.1 with
      | none => exact ⟨rfl, by simp⟩
      | some y =>
        cases hz : P.rkey (ys p) h.2 with
        | none => exact ⟨rfl, by simp⟩
        | some z =>
          cases hf : x.findEntry e h ad c with
          | none =>
            refine ⟨rfl, ?_⟩
            simp
          | some l =>
            refine ⟨?_, by simp⟩
            simp only [Option.map_some, Prod.mk.injEq, true_and, and_true]
            refine SMSchemeSt.ext_of (funext fun q => ?_) rfl rfl rfl
            by_cases hq : q = p
            · subst hq
              simp [SMSchemeSt.upd, acdIDJoin, acdIDSideLift]
            · simp [SMSchemeSt.upd, acdIDJoin, acdIDSideLift, Function.update_of_ne hq]
    · simp [hsafe]

/-- The state of the game over the construction with a sidecar, with its bookkeeping and flag,
that a state of the hop games stands for. -/
def acdIDSideHopEmb (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) :
    (SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt × PSt) (Msg × ℕ) × ACDIDSideAux W Msg Ct PHdr) × Bool :=
  ((acdIDSideLift s.1.1.2 (acdIDJoin s.1.1.1.1 s.1.1.1.2), s.1.2), s.2)

omit [SampleableType Kt] in
/-- **The hop oracle over the construction with a sidecar at the real root step is the truncated
oracle.** Under the invariant `ACDInv`, each call of `acdIDSideHopOracle` at the real root step,
carried to the states of the game over `acdIDHdrSideSM`, is the call of `smIDTruncOracle` with
decryption from the log, with the transitions into a corruption of the epoch `k` answered by a
rejection. -/
theorem acdIDSideHop_step (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg)
    (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      pnOk (x.withBase b) = pnX x) (maxSkip maxStored : ℕ)
    (J : Sc → Sc → Prop) (ΔFS ΔPCS t k : ℕ) (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt)
    (hs : ACDInv C R J s.1.1.1.1) (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) :
    (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k (realRoot R) s
        d).map (Prod.map id acdIDSideHopEmb) =
      (smIDTruncOracle (acdIDHdrSideSM C R G D hdrAD P pub₀ pnOk maxSkip maxStored) ΔFS ΔPCS t
        false (fun _ => true) k (acdIDSideHopEmb s) d).map (acdIDCut ΔFS ΔPCS k) := by
  obtain ⟨⟨⟨⟨σ, X⟩, ys⟩, x⟩, b⟩ := s
  have hc : (Prod.map id acdIDSideHopEmb ∘ acdIDCut ΔFS ΔPCS k) =
      (acdIDCut ΔFS ΔPCS k ∘ Prod.map id acdIDSideHopEmb :
        ACDIDSideAnsT Sc Msg RK Sa W Ct PSt PHdr Kt × ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt →
          _) := by
    funext y
    obtain ⟨a, ⟨⟨⟨⟨σ', X'⟩, ys'⟩, x'⟩, b'⟩⟩ := y
    by_cases h : x'.epochSafe ΔFS ΔPCS k = false <;> simp [acdIDCut, acdIDSideHopEmb, h]
  rw [acdIDSideHopOracle, PMF.map_comp, hc, ← PMF.map_comp]
  congr 1
  simp only [smIDTruncOracle, acdIDSideHopEmb]
  by_cases hx : x.epochSafe ΔFS ΔPCS k = true
  · simp only [hx, ite_true]
    cases d with
    | sm q =>
      simp only [acdIDSideHopStep, smIDFlagOracle, smIDOracleAt, smIDBadAt, Bool.or_false]
      have hg : smIDGate x (ckaShadow (acdIDSideLift ys (acdIDJoin σ X)).ck) q =
          smIDGate x (ckaShadow σ.ck) q := rfl
      rw [hg]
      split_ifs with hgate
      · rw [smOracleOfAt_realRoot, smSchemeOracle_acdIDHdrSideSM_lift,
          acdIDHdrSM_scheme_step C R G D (sideHdrAD hdrAD P (ys q.party)) pub₀ pnOk pnX hpn
            maxSkip maxStored J ΔFS ΔPCS t false σ X hs q, PMF.map_comp, PMF.map_comp,
          PMF.map_comp, PMF.map_comp]
        rfl
      · simp only [PMF.pure_map]
        rfl
    | deliver p h ad c =>
      obtain ⟨h1, h2⟩ := acdIDSideHopDlv_join C R G D hdrAD P pub₀ pnOk maxSkip maxStored ΔFS
        ΔPCS k σ X ys x b p h ad c
      simp only [acdIDSideHopStep, acdIDSideDlvOf, smIDFlagOracle, smIDOracleAt, PMF.pure_map,
        h1, h2]
      rfl
  · simp only [hx, Bool.false_eq_true, ite_false, PMF.pure_map]
    rfl

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- The hop oracle over the construction with a sidecar at the real root step keeps the
invariant `ACDInv`, when the CKA is correct along `J`. -/
theorem acdIDSideHop_acdInv (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored : ℕ)
    {J : Sc → Sc → Prop} (hJ : CKACorrect C J) (ΔFS ΔPCS t k : ℕ)
    (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) (hs : ACDInv C R J s.1.1.1.1)
    (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) :
    ∀ y ∈ (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k (realRoot R) s
      d).support, ACDInv C R J y.2.1.1.1.1 := by
  intro y hy
  simp only [acdIDSideHopOracle, PMF.support_map, Set.mem_image] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  have hz2 : (acdIDCut ΔFS ΔPCS k z).2 = z.2 := by
    unfold acdIDCut
    split <;> rfl
  rw [hz2]
  split at hz
  · cases d with
    | sm q =>
      simp only [acdIDSideHopStep] at hz
      split at hz
      · simp only [PMF.support_map, Set.mem_image] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        rw [smOracleOfAt_realRoot] at hw
        exact acdInv_step C R G D hJ ΔFS ΔPCS t false _ hs _ w hw
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hs
    | deliver p h ad c =>
      simp only [acdIDSideHopStep, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hs
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hs

end TruncStep

/-! ## The root hop -/

section RootStep

variable {Sc Msg Key Rand RK Sa W Ct AD PSt PHdr S Kt : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [SampleableType Kt] [Fintype RK] [Nonempty RK]
  [Inhabited Msg]
  [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr]

/-- The query `d` from the hop state `s` opens the epoch `k`: a query of the corruption game
through the gate, from a state with the epoch `k` safe, that opens the epoch `k` in the base. -/
def acdIDSideRootCrit (ΔFS ΔPCS k : ℕ) (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) :
    SMIDQuery W (ACDHdr Msg × PHdr) Ct → Bool
  | .sm q => s.1.2.epochSafe ΔFS ΔPCS k && smIDGate s.1.2 (ckaShadow s.1.1.1.1.ck) q &&
      smCrit k s.1.1.1.1 q
  | .deliver _ _ _ _ => false

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- A query of the corruption game through the gate in the hop step over the constructionwith
a sidecar. -/
theorem acdIDSideHopStep_sm (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (root : RK → Key → PMF (RK × Sa)) (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt)
    (q : SMQuery W) (hg : smIDGate s.1.2 (ckaShadow s.1.1.1.1.ck) q = true) :
    acdIDSideHopStep C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root s (.sm q) =
      (smOracleOfAt C R G D ΔFS ΔPCS t k false root s.1.1.1.1
        (acdIDSideBaseQuery hdrAD P s.1.1.1.2 s.1.1.2 q)).map fun y =>
          acdIDSideSmOf G pnX P s.1.1.1.1.loc.rcv (ckaShadow s.1.1.1.1.ck) s.1.1.1.1.ck.msg s q
            y.1 y.2 := by
  simp only [acdIDSideHopStep, hg, ite_true]

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- A query of the corruption game through the gate in the simulator of the root hop overthe
construction with a sidecar, from a safe state, is the query of `smRootImplAt`, completed and
cut. -/
theorem acdIDSideRootImpl_simOracle (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    {U : Type} (O' : U → PPQuery RK Key → PMF ((RK × Sa) × U))
    (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) (u : U) (q : SMQuery W)
    (hs : s.1.2.epochSafe ΔFS ΔPCS k = true)
    (hg : smIDGate s.1.2 (ckaShadow s.1.1.1.1.ck) q = true) :
    OracleAdv.simOracle (acdIDSideRootImpl C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k)
        O' (s, u) (.sm q) =
      (OracleAdv.simOracle (smRootImplAt C R G D ΔFS ΔPCS t k) O' (s.1.1.1.1, u)
        (acdIDSideBaseQuery hdrAD P s.1.1.1.2 s.1.1.2 q)).map fun y =>
          ((acdIDCut ΔFS ΔPCS k (acdIDSideSmOf G pnX P s.1.1.1.1.loc.rcv
              (ckaShadow s.1.1.1.1.ck) s.1.1.1.1.ck.msg s q y.1 y.2.1)).1,
            ((acdIDCut ΔFS ΔPCS k (acdIDSideSmOf G pnX P s.1.1.1.1.loc.rcv
              (ckaShadow s.1.1.1.1.ck) s.1.1.1.1.ck.msg s q y.1 y.2.1)).2, y.2.2)) := by
  simp only [OracleAdv.simOracle, acdIDSideRootImpl, hs, hg, ite_true, OracleAdv.run_bind,
    OracleAdv.run_ret, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- The base states reached by a call of the hop oracle over the construction with a sidecar:
the base state of the call, at a delivery, outside the gate or with the epoch `k` outside the
safe epochs, or a state reached by `smOracleOfAt`. -/
theorem acdIDSideHopOracle_support (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (root : RK → Key → PMF (RK × Sa)) (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt)
    (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) (x)
    (hx : x ∈ (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root s
      d).support) :
    (x.2.1.1.1.1 = s.1.1.1.1 ∧ ∀ q, d = .sm q →
        (s.1.2.epochSafe ΔFS ΔPCS k = false ∨
          smIDGate s.1.2 (ckaShadow s.1.1.1.1.ck) q = false)) ∨
      ∃ q y, d = .sm q ∧ s.1.2.epochSafe ΔFS ΔPCS k = true ∧
        smIDGate s.1.2 (ckaShadow s.1.1.1.1.ck) q = true ∧
        y ∈ (smOracleOfAt C R G D ΔFS ΔPCS t k false root s.1.1.1.1
          (acdIDSideBaseQuery hdrAD P s.1.1.1.2 s.1.1.2 q)).support ∧ x.2.1.1.1.1 = y.2 := by
  simp only [acdIDSideHopOracle, PMF.support_map, Set.mem_image] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hz2 : (acdIDCut ΔFS ΔPCS k z).2 = z.2 := by
    unfold acdIDCut
    split <;> rfl
  rw [hz2]
  split at hz
  · rename_i hs
    cases d with
    | sm q =>
      by_cases hg : smIDGate s.1.2 (ckaShadow s.1.1.1.1.ck) q = true
      · rw [acdIDSideHopStep_sm C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root s q hg,
          PMF.support_map] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact Or.inr ⟨q, w, rfl, hs, hg, hw, rfl⟩
      · simp only [acdIDSideHopStep, hg, Bool.false_eq_true, ite_false, PMF.support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        exact Or.inl ⟨rfl, fun q' h => by cases h; exact Or.inr (by simpa using hg)⟩
    | deliver p h ad c =>
      simp only [acdIDSideHopStep, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact Or.inl ⟨rfl, fun q h => nomatch h⟩
  · rename_i hs
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl ⟨rfl, fun _ _ => Or.inl (by simpa using hs)⟩

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- Every call of the hop oracle over the construction with a sidecar keeps the epoch `k`
opened. -/
theorem acdIDSideHopOracle_opened (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (root : RK → Key → PMF (RK × Sa)) (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt)
    (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) (hs : smOpened k s.1.1.1.1) (x)
    (hx : x ∈ (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root s
      d).support) :
    smOpened k x.2.1.1.1.1 := by
  rcases acdIDSideHopOracle_support C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root s d
    x hx with ⟨h, -⟩ | ⟨q, y, -, -, -, hy, h⟩
  · rw [h]; exact hs
  · rw [h]
    exact smOracleOfAt_opened C R G D ΔFS ΔPCS t k false root s.1.1.1.1 _ hs y hy

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- The opening of the epoch `k` in the hop oracle over the construction with a sidecar leads
to a state with the epoch `k` opened. -/
theorem acdIDSideHopOracle_opened_of_crit (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (root : RK → Key → PMF (RK × Sa)) (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt)
    (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) (hc : acdIDSideRootCrit ΔFS ΔPCS k s d = true) (x)
    (hx : x ∈ (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root s
      d).support) :
    smOpened k x.2.1.1.1.1 := by
  rcases acdIDSideHopOracle_support C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root s d
    x hx with ⟨-, h⟩ | ⟨q, y, rfl, -, -, hy, h⟩
  · cases d with
    | sm q =>
      simp only [acdIDSideRootCrit, Bool.and_eq_true] at hc
      rcases h q rfl with h' | h' <;> simp [h'] at hc
    | deliver p h ad c => simp [acdIDSideRootCrit] at hc
  · simp only [acdIDSideRootCrit, Bool.and_eq_true] at hc
    rw [h]
    cases q with
    | ratchet p =>
      exact smOracleOf_opened_of_crit C R G D ΔFS ΔPCS k false root s.1.1.1.1
        (.ratchet p) hc.2 y hy
    | _ => simp [smCrit] at hc

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- Away from the opening of the epoch `k`, the hop oracle over the construction with a sidecar
does not depend on the root step at the epoch `k`. -/
theorem acdIDSideHopOracle_root_congr (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (root root' : RK → Key → PMF (RK × Sa)) (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt)
    (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) (hc : acdIDSideRootCrit ΔFS ΔPCS k s d = false) :
    acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root s d =
      acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root' s d := by
  by_cases hs : s.1.2.epochSafe ΔFS ΔPCS k = true
  · cases d with
    | sm q =>
      by_cases hg : smIDGate s.1.2 (ckaShadow s.1.1.1.1.ck) q = true
      · have hq : smCrit k s.1.1.1.1 q = false := by
          simpa [acdIDSideRootCrit, hs, hg] using hc
        have he : smOracleOfAt C R G D ΔFS ΔPCS t k false root s.1.1.1.1
            (acdIDSideBaseQuery hdrAD P s.1.1.1.2 s.1.1.2 q) = smOracleOfAt C R G D ΔFS ΔPCS
              t k false root' s.1.1.1.1 (acdIDSideBaseQuery hdrAD P s.1.1.1.2 s.1.1.2 q) := by
          cases q with
          | ratchet p =>
            exact smOracleOf_root_congr C R G D ΔFS ΔPCS k false root root'
              s.1.1.1.1 (.ratchet p) hq
          | _ => rfl
        simp only [acdIDSideHopOracle, hs, ite_true,
          acdIDSideHopStep_sm C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k _ s q hg, he]
      · simp [acdIDSideHopOracle, hs, acdIDSideHopStep, hg]
    | deliver p h ad c => rfl
  · simp only [acdIDSideHopOracle, hs, Bool.false_eq_true, ite_false]

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- Away from the opening of the epoch `k`, the simulator of the root hop over the construction
with a sidecar asks no query and answers as the hop oracle with any root step at the epoch
`k`. -/
theorem acdIDSideRoot_step_noncrit (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (root : RK → Key → PMF (RK × Sa)) {U : Type} (O' : U → PPQuery RK Key → PMF ((RK × Sa) × U))
    (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) (u : U)
    (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) (hc : acdIDSideRootCrit ΔFS ΔPCS k s d = false) :
    OracleAdv.simOracle (acdIDSideRootImpl C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k)
        O' (s, u) d =
      (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root s d).map
        fun z => (z.1, (z.2, u)) := by
  by_cases hs : s.1.2.epochSafe ΔFS ΔPCS k = true
  · cases d with
    | sm q =>
      by_cases hg : smIDGate s.1.2 (ckaShadow s.1.1.1.1.ck) q = true
      · have hq : smCrit k s.1.1.1.1 (acdIDSideBaseQuery hdrAD P s.1.1.1.2 s.1.1.2 q) =
            false := by
          rw [acdIDSideBaseQuery, smCrit_acdIDHdrBaseQuery]
          simpa [acdIDSideRootCrit, hs, hg] using hc
        rw [acdIDSideRootImpl_simOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k O' s
            u q hs hg,
          smRootImplAt_step_noncrit C R G D ΔFS ΔPCS t k root O' s.1.1.1.1 u _ hq]
        simp only [acdIDSideHopOracle, hs, ite_true,
          acdIDSideHopStep_sm C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root s q hg,
          PMF.map_comp]
        rfl
      · simp [OracleAdv.simOracle, acdIDSideRootImpl, acdIDSideHopOracle, acdIDSideHopStep, hs,
          hg, PMF.pure_map, acdIDCut]
    | deliver p h ad c =>
      simp [OracleAdv.simOracle, acdIDSideRootImpl, acdIDSideHopOracle, acdIDSideHopStep, hs,
        PMF.pure_map]
  · simp [OracleAdv.simOracle, acdIDSideRootImpl, acdIDSideHopOracle, hs, PMF.pure_map, acdIDCut]

variable [Fintype Sa] [Nonempty Sa] [DecidableEq RK] [DecidableEq Key]

omit [Inhabited Msg] in
omit [SampleableType Kt] in
/-- **The simulator of the root hop over the construction with a sidecar against the real
PRF-PRNG game.** With the hidden input `key`, each call of the hop oracle with the root step
`fixedKeyRoot R key` at the epoch `k`, with the PRF-PRNG state attached, is the call of
`acdIDSideRootImpl` against the real PRF-PRNG oracle. -/
theorem acdIDSideRoot_step_real (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (rk' : RK) (key : Key) (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt)
    (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) :
    (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k (fixedKeyRoot R key)
        s d).map (Prod.map id fun s => (s, (⟨rk', key, [], []⟩ : PPSt RK Key (RK × Sa)))) =
      OracleAdv.simOracle (acdIDSideRootImpl C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k)
        (ppOracle (rootFn R) false false) (s, ⟨rk', key, [], []⟩) d := by
  by_cases hs : s.1.2.epochSafe ΔFS ΔPCS k = true
  · cases d with
    | sm q =>
      by_cases hg : smIDGate s.1.2 (ckaShadow s.1.1.1.1.ck) q = true
      · rw [acdIDSideRootImpl_simOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k _ s _
            q hs hg, ← smRootImplAt_step_real C R G D ΔFS ΔPCS t k rk' key s.1.1.1.1 _]
        simp only [acdIDSideHopOracle, hs, ite_true,
          acdIDSideHopStep_sm C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k _ s q hg,
          PMF.map_comp]
        rfl
      · simp [OracleAdv.simOracle, acdIDSideRootImpl, acdIDSideHopOracle, acdIDSideHopStep, hs,
          hg, PMF.pure_map, acdIDCut]
    | deliver p h ad c =>
      simp [OracleAdv.simOracle, acdIDSideRootImpl, acdIDSideHopOracle, acdIDSideHopStep, hs,
        PMF.pure_map]
      rfl
  · simp [OracleAdv.simOracle, acdIDSideRootImpl, acdIDSideHopOracle, hs, PMF.pure_map, acdIDCut]

omit [Inhabited Msg] in
omit [SampleableType Kt] in
/-- **The simulator of the root hop over the construction with a sidecar against the ideal
PRF-PRNG game.** From a state whose table of the `prf` oracle is empty unless the epoch `k` has
been opened, each call of `acdIDSideRootImpl` against the ideal PRF-PRNG oracle, with the
PRF-PRNG state dropped, is the call of the hop oracle with a uniform root output at the epoch
`k`. -/
theorem acdIDSideRoot_step_ideal (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) (u : PPSt RK Key (RK × Sa))
    (hu : u.tR = [] ∨ smOpened k s.1.1.1.1) (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) :
    (OracleAdv.simOracle (acdIDSideRootImpl C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k)
        (ppOracle (rootFn R) true true) (s, u) d).map (Prod.map id Prod.fst) =
      acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k unifRoot s d := by
  by_cases hs : s.1.2.epochSafe ΔFS ΔPCS k = true
  · cases d with
    | sm q =>
      by_cases hg : smIDGate s.1.2 (ckaShadow s.1.1.1.1.ck) q = true
      · rw [acdIDSideRootImpl_simOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k _ s u
            q hs hg, PMF.map_comp]
        simp only [acdIDSideHopOracle, hs, ite_true,
          acdIDSideHopStep_sm C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k _ s q hg]
        rw [← smRootImplAt_step_ideal C R G D ΔFS ΔPCS t k s.1.1.1.1 u hu _]
        simp only [PMF.map_comp]
        rfl
      · simp [OracleAdv.simOracle, acdIDSideRootImpl, acdIDSideHopOracle, acdIDSideHopStep, hs,
          hg, PMF.pure_map, acdIDCut]
    | deliver p h ad c =>
      simp [OracleAdv.simOracle, acdIDSideRootImpl, acdIDSideHopOracle, acdIDSideHopStep, hs,
        PMF.pure_map]
  · simp [OracleAdv.simOracle, acdIDSideRootImpl, acdIDSideHopOracle, hs, PMF.pure_map, acdIDCut]

omit [Inhabited Msg] in
omit [SampleableType Kt] in
/-- The simulator of the root hop over the construction with a sidecar against the ideal
PRF-PRNG game keeps the invariant of `acdIDSideRoot_step_ideal`. -/
theorem acdIDSideRoot_inv_ideal (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) (u : PPSt RK Key (RK × Sa))
    (hu : u.tR = [] ∨ smOpened k s.1.1.1.1) (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) :
    ∀ y ∈ (OracleAdv.simOracle
        (acdIDSideRootImpl C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k)
        (ppOracle (rootFn R) true true) (s, u) d).support,
      y.2.2.tR = [] ∨ smOpened k y.2.1.1.1.1.1 := by
  intro y hy
  by_cases hc : acdIDSideRootCrit ΔFS ΔPCS k s d = true
  · have hm : (y.1, y.2.1) ∈ (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS
        t k unifRoot s d).support := by
      rw [← acdIDSideRoot_step_ideal C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k s u hu d,
        PMF.support_map]
      exact ⟨y, hy, rfl⟩
    exact Or.inr (acdIDSideHopOracle_opened_of_crit C R G D hdrAD P pnX maxSkip maxStored ΔFS
      ΔPCS t k unifRoot s d hc _ hm)
  · rw [acdIDSideRoot_step_noncrit C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k unifRoot _
      s u d (by simpa using hc)] at hy
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rcases hu with h | h
    · exact Or.inl h
    · exact Or.inr (acdIDSideHopOracle_opened C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
        unifRoot s d h z hz)

variable [Fintype Key] [Nonempty Key]

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] [Fintype Sa] [Nonempty Sa] [DecidableEq RK]
  [DecidableEq Key] in
omit [SampleableType Kt] in
/-- **Eager sampling of the key of the root step at the epoch `k`** in the hop oracle over the
construction with a sidecar. -/
theorem acdIDSideHop_run_eager (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    {α : Type}
    (A : OracleAdv (SMIDQuery W (ACDHdr Msg × PHdr) Ct)
      (ACDIDSideAnsT Sc Msg RK Sa W Ct PSt PHdr Kt) α)
    (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) :
    OracleAdv.run (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
        (unifKeyRoot R)) A s =
      (PMF.uniformFintype Key).bind fun key =>
        OracleAdv.run (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
          (fixedKeyRoot R key)) A s := by
  refine OracleAdv.run_eq_bind_eager _ _ (PMF.uniformFintype Key) (acdIDSideRootCrit ΔFS ΔPCS k)
    ?_ ?_ (fun s => smOpened k s.1.1.1.1) ?_ ?_ ?_ A s
  · intro s d hc
    cases d with
    | sm q =>
      simp only [acdIDSideRootCrit, Bool.and_eq_true] at hc
      obtain ⟨⟨hs, hg⟩, hq⟩ := hc
      cases q with
      | ratchet p =>
        have hroot : ∀ rk I, unifKeyRoot R rk I =
            (PMF.uniformFintype Key).bind fun v => fixedKeyRoot R v rk I := fun _ _ => rfl
        simp only [smCrit, Bool.and_eq_true] at hq
        have h : smOracleOfAt C R G D ΔFS ΔPCS t k false (unifKeyRoot R)
            s.1.1.1.1 (acdIDSideBaseQuery hdrAD P s.1.1.1.2 s.1.1.2 (.ratchet p)) =
            (PMF.uniformFintype Key).bind fun v =>
              smOracleOfAt C R G D ΔFS ΔPCS t k false (fixedKeyRoot R v)
                s.1.1.1.1 (acdIDSideBaseQuery hdrAD P s.1.1.1.2 s.1.1.2 (.ratchet p)) := by
          simp only [acdIDSideBaseQuery, acdIDHdrBaseQuery, smOracleOfAt, smOracleOf, hq.1, hq.2,
            ite_true, hroot, PMF.bind_bind]
          exact PMF.bind_comm _ _ _
        simp only [acdIDSideHopOracle, hs, ite_true,
          acdIDSideHopStep_sm C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k _ s _ hg, h,
          PMF.map_bind]
      | _ => simp [smCrit] at hq
    | deliver p h ad c => simp [acdIDSideRootCrit] at hc
  · intro v s d hc
    exact acdIDSideHopOracle_root_congr C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k _ _ s
      d hc
  · intro v s d hc x hx
    exact acdIDSideHopOracle_opened_of_crit C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k _
      s d hc x hx
  · intro s d hs x hx
    exact acdIDSideHopOracle_opened C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k _ s d hs x
      hx
  · intro s d hs
    cases d with
    | sm q => simp [acdIDSideRootCrit, smCrit_of_opened k s.1.1.1.1 hs q]
    | deliver p h ad c => rfl

omit [Fintype Key] [Nonempty Key] [Fintype Sa] [Nonempty Sa] [DecidableEq RK]
  [DecidableEq Key] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- Running the PRF-PRNG reduction over the construction with a sidecar against an oracleis
running the adversary against the composed oracle from the drawn initial state, with the flag
of a forgery as output. -/
theorem acdIDSideRootRed_run (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (initP : PMF (Msg × Sc × Sc))
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt))
    {U : Type} (O' : U → PPQuery RK Key → PMF ((RK × Sa) × U)) (u : U) :
    (OracleAdv.run O'
        (acdIDSideRootRed C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A) u).map
        Prod.fst =
      A.tStar.bind fun t => initP.bind fun i => (PMF.uniformFintype RK).bind fun rk =>
        (OracleAdv.run (OracleAdv.simOracle
          (acdIDSideRootImpl C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k) O')
          (A.play t (i.1, 0)) (acdIDSideHopInit P pub₀ i rk, u)).map fun x => x.2.1.2 := by
  simp only [acdIDSideRootRed, OracleAdv.run_rand, PMF.map_bind]
  refine congrArg _ (funext fun t => congrArg _ (funext fun i =>
    congrArg _ (funext fun rk => ?_)))
  rw [OracleAdv.run_bind, OracleAdv.run_simulate]
  simp [PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map]
  rfl

omit [Fintype Key] [Nonempty Key] [Fintype Sa] [Nonempty Sa] [DecidableEq RK]
  [DecidableEq Key] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- The hop game over the construction with a sidecar as the lift of a distribution: the
challenge epoch, the CKA initialisation, the root key and the run. -/
theorem acdIDSideHopGame_eq_liftPMF (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (root : RK → Key → PMF (RK × Sa))
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) :
    acdIDSideHopGame C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k root A =
      liftPMF (A.tStar.bind fun t => initP.bind fun i => (PMF.uniformFintype RK).bind fun rk =>
        (OracleAdv.run
          (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root)
          (A.play t (i.1, 0)) (acdIDSideHopInit P pub₀ i rk)).map fun x => x.2.2) := by
  simp only [acdIDSideHopGame, hinit, sample_eq_liftPMF, liftPMF_bind_liftPMF]

end RootStep

/-! ## Deliveries with the chain of the epoch `k` held elsewhere -/

section FixDeliver

variable {Msg Sa W Ct AD PSt PHdr S Kt : Type} [SampleableType W] [SampleableType Kt]
  [DecidableEq Msg]
  [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr]

omit [SampleableType Kt] in
/-- **The delivery over the construction with a sidecar with the chain of the epoch `k` held
elsewhere.** With the hypotheses of `acdIDRKey_fix` at party `p`, the delivery at the
bookkeeping `acdIDFixSt` with the receiving chains `rR` and at the bookkeeping with the
receiving chains `rS` have the same answer, the same bookkeeping of the game and sidecar states,
party states that agree up to `acdIDNormSt` and `acdIDFixSt`, and the same query to the `dec`
oracle. -/
theorem acdIDSideHopDlv_fix {B₁ B₂ : Type} (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (maxSkip maxStored ΔFS ΔPCS k : ℕ) (sa : Sa) (rS rR : CKAParty → Option Sa)
    (sh : CKAGameSt Unit Unit) (b₁ : B₁) (b₂ : B₂) (X : CKAParty → ACDIDSt Unit Unit Sa Msg Kt)
    (n : ℕ) (ys : CKAParty → PSt) (x : ACDIDSideAux W Msg Ct PHdr) (f₁ f₂ : Bool) (p : CKAParty)
    (h : ACDHdr Msg × PHdr) (ad : W) (c : Ct)
    (hR : 1 ≤ (X p).er → ((X p).er = k → rR p = some sa ∧ (rS p).isSome) ∧
      ((X p).er ≠ k → rS p = rR p))
    (hpub : ∀ q ∈ (X p).rpubs, 1 ≤ q.1) :
    (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rR sh
        ((((b₁, (fun q => acdIDFixSt G k sa (X q), n)), ys), x), f₁) p h ad c).1 =
      (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rS sh
        ((((b₂, (X, n)), ys), x), f₂) p h ad c).1 ∧
    (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rR sh
        ((((b₁, (fun q => acdIDFixSt G k sa (X q), n)), ys), x), f₁) p h ad c).2.1.2 =
      (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rS sh
        ((((b₂, (X, n)), ys), x), f₂) p h ad c).2.1.2 ∧
    (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rR sh
        ((((b₁, (fun q => acdIDFixSt G k sa (X q), n)), ys), x), f₁) p h ad c).2.1.1.2 =
      (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rS sh
        ((((b₂, (X, n)), ys), x), f₂) p h ad c).2.1.1.2 ∧
    (fun q => acdIDNormSt ((acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rR sh
        ((((b₁, (fun q => acdIDFixSt G k sa (X q), n)), ys), x), f₁) p h ad c).2.1.1.1 q)) =
      (fun q => acdIDFixSt G k sa ((acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rS
        sh ((((b₂, (X, n)), ys), x), f₂) p h ad c).2.1.1.1 q)) ∧
    acdIDSideDlvQuery G hdrAD P maxSkip maxStored ΔFS ΔPCS k rR sh
        ((((b₁, (fun q => acdIDFixSt G k sa (X q), n)), ys), x), f₁) p h ad c =
      acdIDSideDlvQuery G hdrAD P maxSkip maxStored ΔFS ΔPCS k rS sh
        ((((b₂, (X, n)), ys), x), f₂) p h ad c := by
  have hk := (acdIDRKey_fix G maxSkip maxStored k sa (X p) (rS p) (rR p) hR hpub h.1).1
  have hrs : acdIDRcvSt rR (fun q => acdIDFixSt G k sa (X q)) p =
      (acdIDFixSt G k sa (X p)).withBase ⟨(), (), none, rR p⟩ := rfl
  have hss : acdIDRcvSt rS X p = (X p).withBase ⟨(), (), none, rS p⟩ := rfl
  have hfix : ∀ q, acdIDNormSt (acdIDFixSt G k sa (X q)) = acdIDFixSt G k sa (X q) :=
    fun _ => rfl
  simp only [acdIDSideHopDlv, acdIDSideDlvQuery, hrs, hss]
  cases he : x.epochOf sh p h.1.1 with
  | none => simp [hfix]
  | some e =>
    simp only
    by_cases hsafe : x.safe ΔFS ΔPCS p e h.1.2 = true
    · simp only [hsafe, ite_true, Bool.and_true]
      cases hR' : acdIDRKey G maxSkip maxStored ((acdIDFixSt G k sa (X p)).withBase
          ⟨(), (), none, rR p⟩) h.1 with
      | none =>
        rw [hR'] at hk
        cases hS' : acdIDRKey G maxSkip maxStored ((X p).withBase ⟨(), (), none, rS p⟩) h.1 with
        | none => simp [hfix]
        | some y => rw [hS'] at hk; simp at hk
      | some y =>
        rw [hR'] at hk
        cases hS' : acdIDRKey G maxSkip maxStored ((X p).withBase ⟨(), (), none, rS p⟩) h.1 with
        | none => rw [hS'] at hk; simp at hk
        | some y' =>
          rw [hS'] at hk
          simp only [Option.map_some, Option.some.injEq] at hk
          cases hz : P.rkey (ys p) h.2 with
          | none => simp [hfix]
          | some z =>
            refine ⟨rfl, ?_, ?_, ?_, rfl⟩
            · cases x.findEntry e h ad c <;> rfl
            · cases x.findEntry e h ad c <;> rfl
            · cases x.findEntry e h ad c
              · simp [hfix]
              · funext q
                by_cases hq : q = p
                · subst hq
                  simp [hk]
                · simp [hq, hfix]
    · simp [hsafe, hfix]

omit [SampleableType W] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr] in
omit [SampleableType Kt] in
/-- The queries of a delivery to the `dec` oracle are decryptions of the delivered ciphertext at
the position of its header. -/
theorem acdIDSideDlvQuery_dec {B : Type} (G : PRGDef Sa (Kt × Sa))
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (maxSkip maxStored ΔFS ΔPCS k : ℕ) (rcv : CKAParty → Option Sa) (sh : CKAGameSt Unit Unit)
    (s : ACDIDSideGenSt B Msg Sa W Ct PSt PHdr Kt) (p : CKAParty) (h : ACDHdr Msg × PHdr) (ad : W)
    (c : Ct) (fq : FSIntQuery W Ct AD)
    (hq : acdIDSideDlvQuery G hdrAD P maxSkip maxStored ΔFS ΔPCS k rcv sh s p h ad c = some fq) :
    ∃ z, P.rkey (s.1.1.2 p) h.2 = some z ∧ fq = .dec h.1.2 (hdrAD ad (h.1, h.2, z.2)) c := by
  simp only [acdIDSideDlvQuery] at hq
  split at hq
  · simp at hq
  · split_ifs at hq
    · split at hq
      · rename_i z hr hz
        exact ⟨z, hz, (Option.some.inj hq).symm⟩
      · simp at hq

omit [SampleableType Kt] in
/-- **The flag of a forgery over the construction with a sidecar with the chain of the epoch
`k` held elsewhere.** With the hypotheses of `acdIDSideHopDlv_fix`, and when the public values
of party `p` resolve to the epochs of the game, the flag of the delivery at the bookkeeping
`acdIDFixSt` with the receiving chains `rR` is raised exactly when the delivery asks a query to
the `dec` oracle whose decryption under the key of the chain `sa` differs from the answer from
the log. -/
theorem acdIDSideHopDlv_fix_flag {B₁ B₂ : Type} (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (maxSkip maxStored ΔFS ΔPCS k : ℕ) (sa : Sa) (rS rR : CKAParty → Option Sa)
    (sh : CKAGameSt Unit Unit) (b₁ : B₁) (b₂ : B₂) (X : CKAParty → ACDIDSt Unit Unit Sa Msg Kt)
    (n : ℕ) (ys : CKAParty → PSt) (x : ACDIDSideAux W Msg Ct PHdr) (f₁ f₂ : Bool) (p : CKAParty)
    (h : ACDHdr Msg × PHdr) (ad : W) (c : Ct)
    (hR : 1 ≤ (X p).er → ((X p).er = k → rR p = some sa ∧ (rS p).isSome) ∧
      ((X p).er ≠ k → rS p = rR p))
    (hpub : ∀ q ∈ (X p).rpubs, 1 ≤ q.1)
    (hep : ∀ q, (X p).rpubs.find? (fun q => decide (q.2 = h.1.1)) = some q →
      x.epochOf sh p h.1.1 = some q.1) :
    (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rR sh
        ((((b₁, (fun q => acdIDFixSt G k sa (X q), n)), ys), x), f₁) p h ad c).2.2 =
      match acdIDSideDlvQuery G hdrAD P maxSkip maxStored ΔFS ΔPCS k rS sh
          ((((b₂, (X, n)), ys), x), f₂) p h ad c with
      | some (.dec j a' c') =>
        D.decrypt (chainKey G sa j) c' a' != (x.findEntry k h ad c).map SMIDLogEntry.pt
      | _ => false := by
  rw [← (acdIDSideHopDlv_fix G D hdrAD P maxSkip maxStored ΔFS ΔPCS k sa rS rR sh b₁ b₂ X n ys x
    f₁ f₂ p h ad c hR hpub).2.2.2.2]
  have hkey := (acdIDRKey_fix G maxSkip maxStored k sa (X p) (rS p) (rR p) hR hpub h.1).2
  have hrs : acdIDRcvSt rR (fun q => acdIDFixSt G k sa (X q)) p =
      (acdIDFixSt G k sa (X p)).withBase ⟨(), (), none, rR p⟩ := rfl
  simp only [acdIDSideHopDlv, acdIDSideDlvQuery, hrs]
  cases he : x.epochOf sh p h.1.1 with
  | none => rfl
  | some e =>
    simp only
    by_cases hsafe : x.safe ΔFS ΔPCS p e h.1.2 = true
    · simp only [hsafe, ite_true, Bool.and_true]
      cases hR' : acdIDRKey G maxSkip maxStored ((acdIDFixSt G k sa (X p)).withBase
          ⟨(), (), none, rR p⟩) h.1 with
      | none => simp
      | some y =>
        cases hz : P.rkey (ys p) h.2 with
        | none => simp
        | some z =>
          by_cases hek : e = k
          · subst hek
            cases hf : (X p).rpubs.find? (fun q => decide (q.2 = h.1.1)) with
            | none =>
              exfalso
              simp [acdIDRKey, ACDIDSt.withBase, acdIDFixSt, hf] at hR'
            | some q =>
              have hq : q.1 = e := Option.some.inj ((hep q hf).symm.trans he)
              simp [hkey y hR' q hf hq]
          · simp [hek]
    · simp [hsafe]

omit [SampleableType Kt] in
/-- The delivery over the construction with a sidecar does not see the base states of the
bookkeeping. -/
theorem acdIDSideHopDlv_normX {B : Type} (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (maxSkip maxStored ΔFS ΔPCS k : ℕ) (rcv : CKAParty → Option Sa) (sh : CKAGameSt Unit Unit)
    (b : B) (X : ACDIDX Sa Msg Kt) (ys : CKAParty → PSt) (x : ACDIDSideAux W Msg Ct PHdr)
    (f : Bool) (p : CKAParty) (h : ACDHdr Msg × PHdr) (ad : W) (c : Ct) :
    (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rcv sh
        ((((b, acdIDNormX X), ys), x), f) p h ad c).1 =
      (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rcv sh
        ((((b, X), ys), x), f) p h ad c).1 ∧
    (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rcv sh
        ((((b, acdIDNormX X), ys), x), f) p h ad c).2.1.2 =
      (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rcv sh
        ((((b, X), ys), x), f) p h ad c).2.1.2 ∧
    (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rcv sh
        ((((b, acdIDNormX X), ys), x), f) p h ad c).2.1.1.2 =
      (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rcv sh
        ((((b, X), ys), x), f) p h ad c).2.1.1.2 ∧
    (fun q => acdIDNormSt ((acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rcv sh
        ((((b, acdIDNormX X), ys), x), f) p h ad c).2.1.1.1 q)) =
      (fun q => acdIDNormSt ((acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rcv sh
        ((((b, X), ys), x), f) p h ad c).2.1.1.1 q)) ∧
    (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rcv sh
        ((((b, acdIDNormX X), ys), x), f) p h ad c).2.2 =
      (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k rcv sh
        ((((b, X), ys), x), f) p h ad c).2.2 := by
  have hr : acdIDRcvSt rcv (acdIDNormX X).1 p = acdIDRcvSt rcv X.1 p := rfl
  simp only [acdIDSideHopDlv, hr]
  cases x.epochOf sh p h.1.1 with
  | none => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | some e =>
    simp only
    split_ifs
    · cases acdIDRKey G maxSkip maxStored (acdIDRcvSt rcv X.1 p) h.1 with
      | none => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | some y =>
        cases P.rkey (ys p) h.2 with
        | none => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        | some z =>
          cases x.findEntry e h ad c with
          | none => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          | some l =>
            refine ⟨rfl, rfl, rfl, funext fun q => ?_, rfl⟩
            by_cases hq : q = p <;> simp [hq, acdIDNormSt, acdIDNormX]
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end FixDeliver

/-! ## The invariant of the hop states -/

section HopInv

variable {Sc Msg Key Rand RK Sa W Ct AD PSt PHdr S Kt : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [SampleableType Kt] [Fintype RK] [Nonempty RK]
  [Inhabited Msg]
  [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr]

/-- The hop state with the trivial base states in the bookkeeping. -/
def acdIDSideNormHop (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) :
    ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt :=
  ((((s.1.1.1.1, acdIDNormX s.1.1.1.2), s.1.1.2), s.1.2), s.2)

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- **The hop oracle over the construction with a sidecar does not see the base states of the
bookkeeping**, for a skip check `pnX` that does not see them. -/
theorem acdIDSideHopOracle_normHop (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (hN : ∀ x n, pnX (acdIDNormSt x) n = pnX x n)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (root : RK → Key → PMF (RK × Sa))
    (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) :
    (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root s d).map
        (Prod.map id acdIDSideNormHop) =
      (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root
        (acdIDSideNormHop s) d).map (Prod.map id acdIDSideNormHop) := by
  have hcut : (Prod.map id acdIDSideNormHop ∘ acdIDCut ΔFS ΔPCS k :
      ACDIDSideAnsT Sc Msg RK Sa W Ct PSt PHdr Kt × ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt →
        _) = acdIDCut ΔFS ΔPCS k ∘ Prod.map id acdIDSideNormHop := by
    funext y
    by_cases hy : y.2.1.2.epochSafe ΔFS ΔPCS k = false <;>
      simp [acdIDCut, hy, acdIDSideNormHop]
  simp only [acdIDSideHopOracle, PMF.map_comp, hcut]
  rw [← PMF.map_comp, ← PMF.map_comp]
  congr 1
  obtain ⟨⟨⟨⟨σ, X⟩, ys⟩, x⟩, b⟩ := s
  have hNh : acdIDSideNormHop ((((σ, X), ys), x), b) = ((((σ, acdIDNormX X), ys), x), b) := rfl
  rw [hNh]
  by_cases hs : x.epochSafe ΔFS ΔPCS k = true
  · simp only [hs, ite_true]
    cases d with
    | sm q =>
      by_cases hg : smIDGate x (ckaShadow σ.ck) q = true
      · simp only [acdIDSideHopStep, hg, ite_true, PMF.map_comp]
        have hq : acdIDSideBaseQuery hdrAD P (acdIDNormX X) ys q =
            acdIDSideBaseQuery hdrAD P X ys q := by
          cases q <;> rfl
        rw [hq]
        congr 1
        funext y
        have hX : ∀ p, (acdIDNormX X).1 p = acdIDNormSt (X.1 p) := fun _ => rfl
        simp only [Function.comp_def, Prod.map, id, acdIDSideNormHop, acdIDSideSmOf,
          acdIDSideAnsOf, hX, acdIDAns_normSt, acdIDHdrXUpd_normX G pnX hN]
        rfl
      · simp [acdIDSideHopStep, hg, PMF.pure_map, acdIDSideNormHop, acdIDNormX, acdIDNormSt]
    | deliver p h ad c =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := acdIDSideHopDlv_normX G D hdrAD P maxSkip maxStored ΔFS
        ΔPCS k σ.loc.rcv (ckaShadow σ.ck) σ X ys x b p h ad c
      simp only [acdIDSideHopStep, acdIDSideDlvOf, PMF.pure_map, Prod.map, id,
        acdIDSideNormHop]
      rw [h1, h2, h3, h5]
      simp only [acdIDNormX] at h4 ⊢
      rw [h4]
  · simp [hs, PMF.pure_map, acdIDSideNormHop, acdIDNormX, acdIDNormSt]

omit [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- **A step of a hop game over the construction with a sidecar at any root step is a step of
the hop game at the real root step of some root KDF** keeping the invariant `ACDInv` of the base
state. -/
theorem acdIDSideHopOracle_support_real (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R R₀ : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored : ℕ) {J : Sc → Sc → Prop}
    (ΔFS ΔPCS t k : ℕ) (root : RK → Key → PMF (RK × Sa))
    (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) (hσ : ACDInv C R₀ J s.1.1.1.1)
    (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct)
    (z : ACDIDSideAnsT Sc Msg RK Sa W Ct PSt PHdr Kt × ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt)
    (hz : z ∈ (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root s
      d).support) :
    ∃ R' : PRGDef (RK × Key) (RK × Sa), ACDInv C R' J s.1.1.1.1 ∧
      z ∈ (acdIDSideHopOracle C R' G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k (realRoot R')
        s d).support := by
  simp only [acdIDSideHopOracle, PMF.support_map, Set.mem_image] at hz ⊢
  obtain ⟨w, hw, rfl⟩ := hz
  by_cases hs : s.1.2.epochSafe ΔFS ΔPCS k = true
  · simp only [hs, ite_true] at hw ⊢
    cases d with
    | sm q =>
      by_cases hg : smIDGate s.1.2 (ckaShadow s.1.1.1.1.ck) q = true
      · simp only [acdIDSideHopStep, hg, ite_true, PMF.support_map, Set.mem_image] at hw ⊢
        obtain ⟨v, hv, rfl⟩ := hw
        obtain ⟨R', hR', hv'⟩ := smOracleOfAt_support_realAD C R R₀ G D ΔFS ΔPCS t k root
          s.1.1.1.1 hσ _ v hv
        exact ⟨R', hR', _, ⟨v, hv', rfl⟩, rfl⟩
      · exact ⟨R₀, hσ, w, by simpa [acdIDSideHopStep, hg] using hw, rfl⟩
    | deliver p h ad c => exact ⟨R₀, hσ, w, by simpa [acdIDSideHopStep] using hw, rfl⟩
  · exact ⟨R₀, hσ, w, by simpa [hs] using hw, rfl⟩

/-- The invariant of the states of the hop games over the construction with a sidecar: the
invariant `ACDInv` of the base state at some root KDF, and the invariant `ACDIDSideInv` of the
state of the game it stands for at some cuts. -/
structure ACDIDSideHopInv (C : CKADef Sc Msg Key) (J : Sc → Sc → Prop) (G : PRGDef Sa (Kt × Sa))
    (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) : Prop where
  /-- The invariant of the base state at some root KDF. -/
  base : ∃ R : PRGDef (RK × Key) (RK × Sa), ACDInv C R J s.1.1.1.1
  /-- The invariant of the state of the game at some cuts. -/
  book : ∃ cut : CKAParty → ℕ → Option ℕ, ACDIDSideInv G ((acdIDSideHopEmb s).1, cut)

omit [SampleableType Kt] in
/-- The truncated oracle with decryption from the log over the construction with a sidecar keeps
the invariant `ACDIDSideInv`, at some cuts. -/
theorem acdIDSide_inv_trunc (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (maxSkip maxStored ΔFS ΔPCS t k : ℕ) (cut : CKAParty → ℕ → Option ℕ)
    (s : (SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt × PSt) (Msg × ℕ) × ACDIDSideAux W Msg Ct PHdr) ×
      Bool) (hs : ACDIDSideInv G (s.1, cut)) (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) (w)
    (hw : w ∈ (smIDTruncOracle (acdIDHdrSideSM C R G D hdrAD P id
      (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip maxStored) ΔFS ΔPCS t false
      (fun _ => true) k s d).support) :
    ∃ cut' : CKAParty → ℕ → Option ℕ, ACDIDSideInv G (w.2.1, cut') := by
  simp only [smIDTruncOracle] at hw
  split at hw
  · simp only [smIDFlagOracle, PMF.support_map, Set.mem_image] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    refine ⟨acdIDSideCutStep maxSkip maxStored s.1.2 (ckaShadow s.1.1.ck) d cut, ?_⟩
    refine acdIDSide_inv_step C R G D hdrAD P maxSkip maxStored ΔFS ΔPCS t false (s.1, cut) d hs
      (y.1, (y.2, acdIDSideCutStep maxSkip maxStored s.1.2 (ckaShadow s.1.1.ck) d cut)) ?_
    simp only [acdIDSideOracleG, PMF.support_map, Set.mem_image]
    exact ⟨y, hy, rfl⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨cut, hs⟩

set_option linter.unusedFintypeInType false in
omit [SampleableType Kt] in
/-- **The hop oracle over the construction with a sidecar at any root step keeps the invariant
of the hop states**, when the CKA is correct along `J` and the skip check
`ACDIDSt.recvSkipOk` is read through `pnX`. -/
theorem acdIDSideHopOracle_hopInv (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored : ℕ)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      ACDIDSt.recvSkipOk maxSkip maxStored (x.withBase b) = pnX x) {J : Sc → Sc → Prop}
    (hJ : CKACorrect C J) (ΔFS ΔPCS t k : ℕ) (root : RK → Key → PMF (RK × Sa))
    (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) (hs : ACDIDSideHopInv C J G s)
    (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) :
    ∀ z ∈ (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k root s
      d).support, ACDIDSideHopInv C J G z.2 := by
  intro z hz
  obtain ⟨R₀, h₀⟩ := hs.base
  obtain ⟨cut, hc⟩ := hs.book
  obtain ⟨R', hR', hz'⟩ := acdIDSideHopOracle_support_real C R R₀ G D hdrAD P pnX maxSkip
    maxStored ΔFS ΔPCS t k root s h₀ d z hz
  refine ⟨⟨R', acdIDSideHop_acdInv C R' G D hdrAD P pnX maxSkip maxStored hJ ΔFS ΔPCS t k s hR'
    d z hz'⟩, ?_⟩
  have hm : Prod.map id acdIDSideHopEmb z ∈ ((smIDTruncOracle (acdIDHdrSideSM C R' G D hdrAD P id
      (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip maxStored) ΔFS ΔPCS t false (fun _ => true)
      k (acdIDSideHopEmb s) d).map (acdIDCut ΔFS ΔPCS k)).support := by
    rw [← acdIDSideHop_step C R' G D hdrAD P id _ pnX hpn maxSkip maxStored J ΔFS ΔPCS t k s hR'
      d, PMF.support_map]
    exact ⟨z, hz', rfl⟩
  rw [PMF.support_map] at hm
  obtain ⟨w, hw, hwz⟩ := hm
  have h2 : (acdIDCut ΔFS ΔPCS k w).2 = w.2 := acdIDCut_snd ΔFS ΔPCS k w
  have he : acdIDSideHopEmb z.2 = w.2 := by
    rw [← h2, hwz]
    rfl
  rw [he]
  exact acdIDSide_inv_trunc C R' G D hdrAD P maxSkip maxStored ΔFS ΔPCS t k cut _ hc d w hw

omit [Fintype Rand] [Nonempty Rand] [SampleableType W] [SampleableType Ct] [Fintype RK]
  [Nonempty RK] [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr] in
omit [SampleableType Kt] in
/-- The invariant of the hop states over the construction with a sidecar holds at the initial
state, for initial CKA states related by `J`. -/
theorem acdIDSideHopInv_init (C : CKADef Sc Msg Key) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (P : SidecarDef PSt PHdr S) {J : Sc → Sc → Prop}
    (i : Msg × Sc × Sc) (hi : J i.2.1 i.2.2) (rk : RK) :
    ACDIDSideHopInv C J G (acdIDSideHopInit (Sa := Sa) (W := W) (Ct := Ct) P id i rk) := by
  refine ⟨⟨R, acdInv_smInit C R i hi rk⟩, ⟨fun _ _ => none, ?_⟩⟩
  have h := acdIDHdr_inv_init (W := W) (Ct := Ct) G id (fun _ _ => none)
    (i.1, (⟨i.2.1, rk, none, none⟩ : SMPartySt Sc RK Sa),
      (⟨i.2.2, rk, none, none⟩ : SMPartySt Sc RK Sa))
  convert h using 2
  · simp only [acdIDSideProj, acdIDSideHopEmb, acdIDSideHopInit, acdIDSideLift, acdIDJoin,
      SMSchemeSt.init, SMSchemeSt.mk.injEq]
    refine ⟨?_, rfl⟩
    simp only [CKAGameSt.init, CKAGameSt.mk.injEq]
    refine ⟨funext fun p => ?_, rfl, rfl⟩
    cases p <;> rfl
  · simp [acdIDSideProj, acdIDSideHopEmb, acdIDSideHopInit, sideAuxProj]

variable [Fintype Sa] [Nonempty Sa]

omit [Inhabited Msg] in
omit [SampleableType Kt] in
/-- **Eager sampling of the root output at the epoch `k`** in the hop oracle over the
construction with a sidecar. -/
theorem acdIDSideHop_run_eager_unif (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    {α : Type}
    (A : OracleAdv (SMIDQuery W (ACDHdr Msg × PHdr) Ct)
      (ACDIDSideAnsT Sc Msg RK Sa W Ct PSt PHdr Kt) α)
    (s : ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt) :
    OracleAdv.run (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
        unifRoot) A s =
      (PMF.uniformFintype (RK × Sa)).bind fun y =>
        OracleAdv.run (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
          (constRoot (Key := Key) y)) A s := by
  refine OracleAdv.run_eq_bind_eager _ _ (PMF.uniformFintype (RK × Sa))
    (acdIDSideRootCrit ΔFS ΔPCS k) ?_ ?_ (fun s => smOpened k s.1.1.1.1) ?_ ?_ ?_ A s
  · intro s d hc
    cases d with
    | sm q =>
      simp only [acdIDSideRootCrit, Bool.and_eq_true] at hc
      obtain ⟨⟨hs, hg⟩, hq⟩ := hc
      cases q with
      | ratchet p =>
        have hroot : ∀ rk I, (unifRoot rk I : PMF (RK × Sa)) =
            (PMF.uniformFintype (RK × Sa)).bind fun v => constRoot (Key := Key) v rk I :=
          fun _ _ => (PMF.bind_pure _).symm
        simp only [smCrit, Bool.and_eq_true] at hq
        have h : smOracleOfAt C R G D ΔFS ΔPCS t k false unifRoot
            s.1.1.1.1 (acdIDSideBaseQuery hdrAD P s.1.1.1.2 s.1.1.2 (.ratchet p)) =
            (PMF.uniformFintype (RK × Sa)).bind fun v =>
              smOracleOfAt C R G D ΔFS ΔPCS t k false (constRoot v)
                s.1.1.1.1 (acdIDSideBaseQuery hdrAD P s.1.1.1.2 s.1.1.2 (.ratchet p)) := by
          simp only [acdIDSideBaseQuery, acdIDHdrBaseQuery, smOracleOfAt, smOracleOf, hq.1, hq.2,
            ite_true, hroot, PMF.bind_bind]
          exact PMF.bind_comm _ _ _
        simp only [acdIDSideHopOracle, hs, ite_true,
          acdIDSideHopStep_sm C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k _ s _ hg, h,
          PMF.map_bind]
      | _ => simp [smCrit] at hq
    | deliver p h ad c => simp [acdIDSideRootCrit] at hc
  · intro v s d hc
    exact acdIDSideHopOracle_root_congr C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k _ _ s
      d hc
  · intro v s d hc x hx
    exact acdIDSideHopOracle_opened_of_crit C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k _
      s d hc x hx
  · intro s d hs x hx
    exact acdIDSideHopOracle_opened C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k _ s d hs x
      hx
  · intro s d hs
    cases d with
    | sm q => simp [acdIDSideRootCrit, smCrit_of_opened k s.1.1.1.1 hs q]
    | deliver p h ad c => rfl

end HopInv

/-! ## The simulation of the FS-AEAD integrity hop -/

section FSSim

variable {Sc Msg Key Rand RK Sa W Ct AD PSt PHdr S Kt : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [SampleableType Kt] [Fintype RK] [Nonempty RK]
  [Inhabited Msg]
  [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr] [DecidableEq AD]

/-- The state of the hop games over the construction with a sidecar that a state of the
simulator of the integrity hop and a state of the integrity game stand for, with the chain `sa`
of the epoch `k`. -/
def acdIDSideFSAbs (G : PRGDef Sa (Kt × Sa)) (k : ℕ) (rkS : RK) (sa : Sa)
    (z : ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt × FSIntSt Sa W Ct AD) :
    ACDIDSideHopSt Sc Msg RK Sa W Ct PSt PHdr Kt :=
  ((((fsIntAbs rkS z.1.1.1.1.1 z.2, acdIDFixX G k sa z.1.1.1.1.2), z.1.1.1.2), z.1.1.2), z.1.2)

/-- The invariant of the simulation of the integrity hop over the construction with a sidecar
at the epoch `k` with the root key `rkS` and the chain `sa` of the epoch `k`: the invariant
`AuthFSInv` of the simulation of the base at some log of honest ciphertexts, a receiver of the
epoch `k` one epoch ahead holds the chain of the integrity game, and the invariant of the hop
states at the abstraction. -/
structure ACDIDSideFSInv (C : CKADef Sc Msg Key) (J : Sc → Sc → Prop) (G : PRGDef Sa (Kt × Sa))
    (k : ℕ) (rkS : RK) (sa : Sa)
    (z : ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt × FSIntSt Sa W Ct AD) : Prop where
  /-- The invariant of the simulation of the base at some log. -/
  auth : ∃ aux : SMAuthAux W Ct AD, AuthFSInv k sa (((z.1.1.1.1.1, aux), z.1.2), z.2)
  /-- A receiver of the epoch `k` one epoch ahead holds the chain of the integrity game. -/
  rcvk1 : ∀ p, p ≠ ckaSender k → z.1.1.1.1.1.s.ck.t p = k + 1 → 1 ≤ k →
    z.1.1.1.1.1.rcvX p = true
  /-- The invariant of the hop states. -/
  hop : ACDIDSideHopInv C J G (acdIDSideFSAbs G k rkS sa z)

omit [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [DecidableEq Msg]
  [DecidableEq W] [DecidableEq PHdr] in
omit [SampleableType Kt] in
/-- **The receiving chains of the simulator over the construction with a sidecar.** On the
states of the invariant, the receiving chains of the simulator with `sa₀` and those of the
abstraction agree outside the receiving epoch `k`, and at the receiving epoch `k` from `1` the
abstraction holds the chain `sa`. -/
theorem ACDIDSideFSInv.rcv_rel {C : CKADef Sc Msg Key} {J : Sc → Sc → Prop}
    {G : PRGDef Sa (Kt × Sa)} {k : ℕ} {rkS : RK} {sa : Sa}
    {z : ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt × FSIntSt Sa W Ct AD}
    (hz : ACDIDSideFSInv C J G k rkS sa z) (sa₀ : Sa) (p : CKAParty) :
    1 ≤ (z.1.1.1.1.2.1 p).er →
      ((z.1.1.1.1.2.1 p).er = k → fsSimRcv z.2.init z.1.1.1.1.1 p = some sa ∧
        (fsSimRcv sa₀ z.1.1.1.1.1 p).isSome) ∧
      ((z.1.1.1.1.2.1 p).er ≠ k → fsSimRcv sa₀ z.1.1.1.1.1 p =
        fsSimRcv z.2.init z.1.1.1.1.1 p) := by
  obtain ⟨⟨⟨⟨⟨x, X⟩, ys⟩, xid⟩, f⟩, u⟩ := z
  obtain ⟨cut, hb⟩ := hz.hop.book
  obtain ⟨aux, ha⟩ := hz.auth
  have her : (X.1 p).er =
      if ckaSender (x.s.ck.t p) = p then x.s.ck.t p - 1 else x.s.ck.t p :=
    (hb.party p).er
  have hinit : u.init = sa := ha.fs.init
  have hrk : x.rcvX p = true → (X.1 p).er = k := fun hr => by
    obtain ⟨h1, h2, h3⟩ := ha.fs.rcv p hr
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
        rcases ha.rcvk p (fun h => hs (ht ▸ h.symm)) ht with h | ⟨h0, -⟩
        · exact h
        · omega
    simp [fsSimRcv, hr, hinit]
  · have hr : x.rcvX p = false := by
      by_contra h
      exact hk (hrk (by simpa using h))
    simp [fsSimRcv, hr]

omit [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [DecidableEq W]
  [DecidableEq PHdr] in
omit [SampleableType Kt] in
/-- **The received epochs of the simulator over the construction with a sidecar.** On the
states of the invariant, the received epochs of a party are from `1`, and the epoch a party
resolves a public value to is the epoch of the game. -/
theorem ACDIDSideFSInv.rpubs {C : CKADef Sc Msg Key} {J : Sc → Sc → Prop}
    {G : PRGDef Sa (Kt × Sa)} {k : ℕ} {rkS : RK} {sa : Sa}
    {z : ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt × FSIntSt Sa W Ct AD}
    (hz : ACDIDSideFSInv C J G k rkS sa z) (p : CKAParty) :
    (∀ q ∈ (z.1.1.1.1.2.1 p).rpubs, 1 ≤ q.1) ∧
      ∀ T q, (z.1.1.1.1.2.1 p).rpubs.find? (fun q => decide (q.2 = T)) = some q →
        z.1.1.2.epochOf (ckaShadow z.1.1.1.1.1.s.ck) p T = some q.1 := by
  obtain ⟨⟨⟨⟨⟨x, X⟩, ys⟩, xid⟩, f⟩, u⟩ := z
  obtain ⟨cut, hb⟩ := hz.hop.book
  have hr : (X.1 p).rpubs = acdRPubs (sideAuxProj xid).pubs (x.s.ck.t p) p := (hb.party p).rpubs
  refine ⟨fun q hq => ?_, fun T q hq => ?_⟩
  · rw [hr] at hq
    simp only [acdRPubs, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2.1.1
  · rw [hr] at hq
    have h := (acdRPubs_find_epochOf (sideAuxProj xid) (ckaShadow x.s.ck) p T
      (ACDIDInvAt.pubs_sorted hb) q hq).1
    rwa [sideAuxProj, SMIDAux.epochOf_map id Prod.fst id xid _ p _ _ (fun _ => Iff.rfl)] at h

omit [Fintype Rand] [Nonempty Rand] [SampleableType W] [SampleableType Ct] [Fintype RK]
  [Nonempty RK] [Inhabited Msg] [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct]
  [DecidableEq PHdr] [DecidableEq AD] in
omit [SampleableType Kt] in
/-- The bookkeeping of the game after an answer does not see `acdIDFixSt` at the party. -/
theorem acdIDSideAux_upd_fixSt (G : PRGDef Sa (Kt × Sa)) (k : ℕ) (sa : Sa)
    (P : SidecarDef PSt PHdr S) (xid : ACDIDSideAux W Msg Ct PHdr) (sh : CKAGameSt Unit Unit)
    (q : SMQuery W) (X : ACDIDX Sa Msg Kt) (y : PSt) (a : SMAns Sc Msg RK Sa Ct) :
    xid.upd (fun h => h.1.2) sh q (acdIDSideAnsOf P (acdIDFixX G k sa X) y q.party a) =
      xid.upd (fun h => h.1.2) sh q (acdIDSideAnsOf P X y q.party a) := by
  cases a with
  | state γ rk snd rcv => cases q <;> rfl
  | _ => rfl

omit [Fintype Rand] [Nonempty Rand] [SampleableType W] [SampleableType Ct] [Fintype RK]
  [Nonempty RK] [Inhabited Msg] [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct]
  [DecidableEq PHdr] [DecidableEq AD] in
omit [SampleableType Kt] in
/-- The step of a sidecar by an answer does not see the bookkeeping of the party. -/
theorem sideStep_acdIDAns (P : SidecarDef PSt PHdr S) (y : PSt) (x x' : ACDIDSt Unit Unit Sa Msg Kt)
    (a : SMAns Sc Msg RK Sa Ct) : sideStep P y (acdIDAns x a) = sideStep P y (acdIDAns x' a) := by
  cases a <;> rfl

omit [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [Inhabited Msg]
  [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr] [DecidableEq AD]
  [Fintype Rand] [Nonempty Rand] in
omit [SampleableType Kt] in
/-- **The answer of the simulator of the base over the construction with a sidecar, completed,
is the completed answer of the hop oracle at the abstraction**, up to `acdIDSideNormHop`, when
the receiving chains are related as in `ACDIDSideFSInv.rcv_rel`, the skip check `pnX` does not
see `acdIDFixSt`, and the store of an answered corruption with the epoch `k` in no window holds
no key of the epoch `k`. -/
theorem acdIDSideFSSmOf_abs (G : PRGDef Sa (Kt × Sa))
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (P : SidecarDef PSt PHdr S)
    (ΔFS ΔPCS k : ℕ) (rkS : RK) (sa sa₀ : Sa)
    (hF : ∀ x n, pnX (acdIDFixSt G k sa x) n = pnX x n)
    (x : FSSim Sc Msg RK Sa) (X : ACDIDX Sa Msg Kt) (ys : CKAParty → PSt)
    (xid : ACDIDSideAux W Msg Ct PHdr) (f : Bool) (u u' : FSIntSt Sa W Ct AD) (q : SMQuery W)
    (y : SMAns Sc Msg RK Sa Ct × FSSim Sc Msg RK Sa)
    (hR : ∀ p, 1 ≤ (X.1 p).er → ((X.1 p).er = k → fsSimRcv u.init x p = some sa ∧
      (fsSimRcv sa₀ x p).isSome) ∧ ((X.1 p).er ≠ k → fsSimRcv sa₀ x p = fsSimRcv u.init x p))
    (hA : ∀ γ rk snd rcv, y.1 = .state γ rk snd rcv → ∃ p, q = .corrupt p ∧
      (ckaAllowCorr ΔFS ΔPCS k (ckaShadow x.s.ck) p = true → ∀ el ∈ (X.1 p).store, el.1 ≠ k)) :
    ((acdIDCut ΔFS ΔPCS k (acdIDSideSmOf G pnX P (fsSimRcv sa₀ x) (ckaShadow x.s.ck) x.s.ck.msg
        (((((x, X), ys), xid), f) : ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt) q y.1 y.2)).1,
        acdIDSideFSAbs G k rkS sa
          ((acdIDCut ΔFS ΔPCS k (acdIDSideSmOf G pnX P (fsSimRcv sa₀ x) (ckaShadow x.s.ck)
            x.s.ck.msg (((((x, X), ys), xid), f) : ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt) q
            y.1 y.2)).2, u')) =
      Prod.map id acdIDSideNormHop (acdIDCut ΔFS ΔPCS k (acdIDSideSmOf G pnX P
        (fsIntAbs rkS x u).loc.rcv (ckaShadow (fsIntAbs rkS x u).ck) (fsIntAbs rkS x u).ck.msg
        (acdIDSideFSAbs G k rkS sa ((((((x, X), ys), xid), f)), u)) q y.1
        (fsIntAbs rkS y.2 u'))) := by
  have hX := acdIDHdrXUpd_fixX G k sa pnX hF (fsSimRcv sa₀ x) (fsSimRcv u.init x)
    (ckaShadow x.s.ck) x.s.ck.msg X hR q y.1
  have hrcv : (fsIntAbs rkS x u).loc.rcv = fsSimRcv u.init x := by
    funext p
    simp [fsIntAbs, fsAbs, fsSimRcv, fsStOfInt]
  have hU := acdIDSideAux_upd_fixSt G k sa P xid (ckaShadow x.s.ck) q X (ys q.party) y.1
  have hans : (xid.upd (fun h => h.1.2) (ckaShadow x.s.ck) q
      (acdIDSideAnsOf P X (ys q.party) q.party y.1)).epochSafe ΔFS ΔPCS k = true →
      acdIDSideAnsOf P (acdIDFixX G k sa X) (ys q.party) q.party y.1 =
        acdIDSideAnsOf P X (ys q.party) q.party y.1 := by
    intro hsafe
    cases hy : y.1 with
    | state γ rk snd rcv =>
      obtain ⟨p, rfl, hst⟩ := hA γ rk snd rcv hy
      rw [hy] at hsafe
      simp only [acdIDSideAnsOf, acdIDAns, SMSchemeAns.map, SMSchemeAns.withHdr, SMIDAux.upd,
        SMIDAux.epochSafe, List.all_cons, Bool.and_eq_true] at hsafe
      have hfa := acdIDAns_fixSt (Sc := Sc) (RK := RK) (Ct := Ct) G k sa (X.1 p) (hst hsafe.1)
        (SMAns.state γ rk snd rcv)
      simp only [acdIDSideAnsOf, SMQuery.party, acdIDFixX]
      rw [hfa]
      rfl
    | _ => rfl
  have hck : (fsIntAbs rkS x u).ck = x.s.ck := rfl
  have hst : sideStep P (ys q.party) (acdIDAns ((acdIDFixX G k sa X).1 q.party) y.1) =
      sideStep P (ys q.party) (acdIDAns (X.1 q.party) y.1) := sideStep_acdIDAns P _ _ _ _
  simp only [acdIDSideSmOf, acdIDSideFSAbs, acdIDCut, hrcv, hck, hst]
  by_cases hsafe : (xid.upd (fun h => h.1.2) (ckaShadow x.s.ck) q
      (acdIDSideAnsOf P X (ys q.party) q.party y.1)).epochSafe ΔFS ΔPCS k = true
  · simp only [hans hsafe, hsafe, hX, Bool.true_eq_false, ite_false, Prod.map, id]
    rfl
  · simp only [Bool.not_eq_true] at hsafe
    simp only [hU, hsafe, hX, ite_true, Prod.map, id]
    rfl

omit [SampleableType Ct] [Fintype RK] [Nonempty RK] [Inhabited Msg] [DecidableEq AD] in
omit [SampleableType Kt] in
/-- A query of the corruption game through the gate in the simulator of the integrity hopover
the construction with a sidecar, from a safe state, is the query of `smAuthFSImplAt` on the
query of the base, completed and cut. -/
theorem acdIDSideFSImpl_simOracle (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (rkS : RK) (sa₀ : Sa) {U : Type} (O' : U → FSIntQuery W Ct AD → PMF (FSIntAns Sa Ct W × U))
    (s : ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt) (u : U) (q : SMQuery W)
    (hs : s.1.2.epochSafe ΔFS ΔPCS k = true)
    (hg : smIDGate s.1.2 (ckaShadow s.1.1.1.1.s.ck) q = true) :
    OracleAdv.simOracle
        (acdIDSideFSImpl C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀) O'
        (s, u) (.sm q) =
      (OracleAdv.simOracle (smAuthFSImplAt C R G D ΔFS ΔPCS t k rkS) O'
        (s.1.1.1.1, u) (acdIDSideBaseQuery hdrAD P s.1.1.1.2 s.1.1.2 q)).map fun y =>
          ((acdIDCut ΔFS ΔPCS k (acdIDSideSmOf G pnX P (fsSimRcv sa₀ s.1.1.1.1)
              (ckaShadow s.1.1.1.1.s.ck) s.1.1.1.1.s.ck.msg s q y.1 y.2.1)).1,
            ((acdIDCut ΔFS ΔPCS k (acdIDSideSmOf G pnX P (fsSimRcv sa₀ s.1.1.1.1)
              (ckaShadow s.1.1.1.1.s.ck) s.1.1.1.1.s.ck.msg s q y.1 y.2.1)).2, y.2.2)) := by
  simp only [OracleAdv.simOracle, acdIDSideFSImpl, hs, hg, ite_true, OracleAdv.run_bind,
    OracleAdv.run_ret, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

omit [Fintype RK] [Nonempty RK] in
omit [SampleableType Kt] in
/-- **The simulator of the integrity hop over the construction with a sidecar is the hop oracle
at the queries of the corruption game**, with `2 ≤ ΔFS` and `1 ≤ ΔPCS`, on the states of the
invariant and for a skip check `pnX` that does not see `acdIDFixSt`, up to
`acdIDSideNormHop`. -/
theorem acdIDSideFS_step_sm (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored : ℕ)
    {J : Sc → Sc → Prop} {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS) (t k : ℕ) (rkS : RK)
    (sa sa₀ : Sa) (hF : ∀ x n, pnX (acdIDFixSt G k sa x) n = pnX x n) (b : Bool)
    (z : ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt × FSIntSt Sa W Ct AD)
    (hz : ACDIDSideFSInv C J G k rkS sa z) (q : SMQuery W) :
    (OracleAdv.simOracle
        (acdIDSideFSImpl C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀)
        (fsIntOracle G D b) z (.sm q)).map (Prod.map id (acdIDSideFSAbs G k rkS sa)) =
      (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
        (constRoot (Key := Key) (rkS, sa)) (acdIDSideFSAbs G k rkS sa z) (.sm q)).map
        (Prod.map id acdIDSideNormHop) := by
  have hrel := fun p => hz.rcv_rel sa₀ p
  obtain ⟨⟨⟨⟨⟨x, X⟩, ys⟩, xid⟩, f⟩, u⟩ := z
  obtain ⟨cut, hb⟩ := hz.hop.book
  obtain ⟨aux, ha⟩ := hz.auth
  have hck : (fsIntAbs rkS x u).ck = x.s.ck := rfl
  by_cases hs : xid.epochSafe ΔFS ΔPCS k = true
  · by_cases hg : smIDGate xid (ckaShadow x.s.ck) q = true
    · rw [acdIDSideFSImpl_simOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀ _ _
        u q hs hg]
      have hstep : acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
          (constRoot (Key := Key) (rkS, sa)) (acdIDSideFSAbs G k rkS sa (((((x, X), ys), xid), f),
            u)) (.sm q) =
          (smOracleOfAt C R G D ΔFS ΔPCS t k false
            (constRoot (Key := Key) (rkS, sa)) (fsIntAbs rkS x u)
            (acdIDSideBaseQuery hdrAD P X ys q)).map
            (fun y => acdIDCut ΔFS ΔPCS k (acdIDSideSmOf G pnX P (fsIntAbs rkS x u).loc.rcv
              (ckaShadow (fsIntAbs rkS x u).ck) (fsIntAbs rkS x u).ck.msg
              (acdIDSideFSAbs G k rkS sa (((((x, X), ys), xid), f), u)) q y.1 y.2)) := by
        simp only [acdIDSideHopOracle, acdIDSideFSAbs, hs, ite_true]
        rw [acdIDSideHopStep_sm C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k _ _ q hg,
          PMF.map_comp]
        rfl
      rw [hstep]
      by_cases hbad : ∃ p, q = .corrupt p ∧ ckaAllowCorr ΔFS ΔPCS t x.s.ck p = true ∧
          ckaAllowCorr ΔFS ΔPCS k x.s.ck p = false
      · obtain ⟨p, rfl, h1, h2⟩ := hbad
        have h2' : ckaAllowCorr ΔFS ΔPCS k (ckaShadow x.s.ck) p = false := h2
        have hNF : acdIDNormX (acdIDFixX G k sa X) = acdIDFixX G k sa X := rfl
        simp [hNF, OracleAdv.simOracle, smAuthFSImplAt, OracleAdv.run_mapQueryAnswer, smFSCorr,
          h1, OracleAdv.run_ret, PMF.pure_map, acdIDSideBaseQuery, acdIDHdrBaseQuery,
          smOracleOfAt, smOracleOf, hck, acdIDCut, acdIDSideSmOf, SMIDAux.upd,
          SMIDAux.epochSafe, h2', acdIDSideFSAbs, acdIDSideNormHop, acdIDHdrXUpd, acdIDAns,
          acdIDSideAnsOf, SMSchemeAns.withHdr, SMSchemeAns.map, sideStep]
      · have hq : ∀ p, acdIDSideBaseQuery hdrAD P X ys q = .corrupt p →
            ckaAllowCorr ΔFS ΔPCS t x.s.ck p = true →
              ckaAllowCorr ΔFS ΔPCS k x.s.ck p = true := by
          intro p hp h1
          have hp' : q = .corrupt p := by
            cases q <;> simp_all [acdIDSideBaseQuery, acdIDHdrBaseQuery]
          by_contra h2
          exact hbad ⟨p, hp', h1, by simpa using h2⟩
        have hst := smAuthFSImplAt_step C R G D hFS hPCS t k rkS sa b x u ha.fs _ hq
        rw [← hst, PMF.map_comp, PMF.map_comp, PMF.map_comp]
        simp only [PMF.map]
        refine PMF.bind_congr_support _ _ _ fun y hy => ?_
        simp only [Function.comp_apply, Prod.map_apply, id_eq]
        congr 1
        refine acdIDSideFSSmOf_abs G pnX P ΔFS ΔPCS k rkS sa sa₀ hF x X ys xid f u y.2.2 q
          (y.1, y.2.1) hrel ?_
        intro γ rk snd rcv hy1
        have hy' : (y.1, fsIntAbs rkS y.2.1 y.2.2) ∈ (smOracleOfAt C R G D ΔFS
            ΔPCS t k false (constRoot (Key := Key) (rkS, sa)) (fsIntAbs rkS x u)
            (acdIDSideBaseQuery hdrAD P X ys q)).support := by
          rw [← hst, PMF.support_map]
          exact ⟨y, hy, rfl⟩
        obtain ⟨p, hp⟩ := smOracleOfAt_stateAD C R G D ΔFS ΔPCS t k false _ _ _ _ hy' γ rk snd
          rcv hy1
        have hp' : q = .corrupt p := by
          cases q <;> simp_all [acdIDSideBaseQuery, acdIDHdrBaseQuery]
        refine ⟨p, hp', fun hk el hel => ?_⟩
        subst hp'
        have hc : (sideAuxProj xid).storeClear (ckaShadow x.s.ck) p = true := by
          have h := smIDGate_sideAuxProj xid (ckaShadow x.s.ck) (.corrupt p)
          rw [← h] at hg
          exact hg
        have := ACDIDHdrInv.store_ne_of_allowCorr hFS hPCS k hb p hc hk
          (acdIDFixEl G k sa el) (List.mem_map_of_mem hel)
        rwa [(acdIDFixEl_tag G k sa el).1] at this
    · simp [OracleAdv.simOracle, acdIDSideFSImpl, hs, hg, PMF.pure_map, acdIDSideHopOracle,
        acdIDSideFSAbs, acdIDSideHopStep, acdIDCut, hck, acdIDSideNormHop, acdIDFixX, acdIDNormX,
        acdIDNormSt, acdIDFixSt]
  · simp [OracleAdv.simOracle, acdIDSideFSImpl, hs, PMF.pure_map, acdIDSideHopOracle,
      acdIDSideFSAbs, acdIDCut, acdIDSideNormHop, acdIDFixX, acdIDNormX, acdIDNormSt, acdIDFixSt]

omit [Fintype RK] [Nonempty RK] in
omit [SampleableType Kt] in
/-- **The simulator of the integrity hop over the construction with a sidecar against the real
integrity game is the hop oracle at the deliveries**, on the states of the invariant, up to
`acdIDSideNormHop`. -/
theorem acdIDSideFS_step_dlv (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored : ℕ)
    {J : Sc → Sc → Prop} (ΔFS ΔPCS t k : ℕ) (rkS : RK) (sa sa₀ : Sa)
    (z : ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt × FSIntSt Sa W Ct AD)
    (hz : ACDIDSideFSInv C J G k rkS sa z) (p : CKAParty) (h : ACDHdr Msg × PHdr) (ad : W)
    (c : Ct) :
    (OracleAdv.simOracle
        (acdIDSideFSImpl C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀)
        (fsIntOracle G D false) z (.deliver p h ad c)).map
        (Prod.map id (acdIDSideFSAbs G k rkS sa)) =
      (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
        (constRoot (Key := Key) (rkS, sa)) (acdIDSideFSAbs G k rkS sa z)
        (.deliver p h ad c)).map (Prod.map id acdIDSideNormHop) := by
  have hR := hz.rcv_rel sa₀ p
  have hpub := (hz.rpubs p).1
  have hep := (hz.rpubs p).2 h.1.1
  obtain ⟨⟨⟨⟨⟨x, X⟩, ys⟩, xid⟩, f⟩, u⟩ := z
  obtain ⟨aux, ha⟩ := hz.auth
  have hcorr : u.corr = false := ha.fs.corr
  have hinit : u.init = sa := ha.fs.init
  have hrcv : (fsIntAbs rkS x u).loc.rcv = fsSimRcv sa x := by
    funext p
    simp [fsIntAbs, fsAbs, fsSimRcv, fsStOfInt, hinit]
  have hR' : 1 ≤ (X.1 p).er → ((X.1 p).er = k → fsSimRcv sa x p = some sa ∧
      (fsSimRcv sa₀ x p).isSome) ∧ ((X.1 p).er ≠ k → fsSimRcv sa₀ x p = fsSimRcv sa x p) := by
    grind
  have hck : (fsIntAbs rkS x u).ck = x.s.ck := rfl
  have hfX : acdIDFixX G k sa X = (fun q => acdIDFixSt G k sa (X.1 q), X.2) := rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := acdIDSideHopDlv_fix G D hdrAD P maxSkip maxStored ΔFS ΔPCS k
    sa (fsSimRcv sa₀ x) (fsSimRcv sa x) (ckaShadow x.s.ck) (fsIntAbs rkS x u) x X.1 X.2 ys xid f
    f p h ad c hR' hpub
  have hfl := acdIDSideHopDlv_fix_flag G D hdrAD P maxSkip maxStored ΔFS ΔPCS k sa
    (fsSimRcv sa₀ x) (fsSimRcv sa x) (ckaShadow x.s.ck) (fsIntAbs rkS x u) x X.1 X.2 ys xid f f p
    h ad c hR' hpub hep
  by_cases hs : xid.epochSafe ΔFS ΔPCS k = true
  · simp only [acdIDSideHopOracle, acdIDSideFSAbs, hs, ite_true, acdIDSideHopStep, hrcv, hck,
      hfX, PMF.pure_map]
    cases hq : acdIDSideDlvQuery G hdrAD P maxSkip maxStored ΔFS ΔPCS k (fsSimRcv sa₀ x)
        (ckaShadow x.s.ck) (((((x, X), ys), xid), f) : ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt)
        p h ad c with
    | none =>
      rw [hq] at hfl
      simp only [OracleAdv.simOracle, acdIDSideFSImpl, hs, hq, ite_true, OracleAdv.run_ret,
        PMF.pure_map]
      rw [hfl]
      simp only [acdIDCut, acdIDSideDlvOf, h1, h2, h3]
      split_ifs with hc <;>
        simp [hc, Prod.map, acdIDSideFSAbs, acdIDSideNormHop, acdIDNormX, acdIDFixX, h4]
    | some fq =>
      obtain ⟨zz, hzz, rfl⟩ := acdIDSideDlvQuery_dec G hdrAD P maxSkip maxStored ΔFS ΔPCS k
        (fsSimRcv sa₀ x) (ckaShadow x.s.ck) _ p h ad c fq hq
      rw [hq] at hfl
      simp only [OracleAdv.simOracle, acdIDSideFSImpl, hs, hq, ite_true, OracleAdv.run_query,
        fsIntOracle, PMF.pure_bind, OracleAdv.run_ret, PMF.pure_map, hcorr, Bool.false_eq_true,
        ite_false, fsIntDecOf, hinit]
      rw [hfl]
      simp only [acdIDCut, acdIDSideDlvOf, h1, h2, h3]
      split_ifs with hc <;>
        simp [hc, Prod.map, acdIDSideFSAbs, acdIDSideNormHop, acdIDNormX, acdIDFixX, h4]
  · simp [OracleAdv.simOracle, acdIDSideFSImpl, hs, PMF.pure_map, acdIDSideHopOracle,
      acdIDSideFSAbs, acdIDCut, acdIDSideNormHop, acdIDFixX, acdIDNormX, acdIDNormSt, acdIDFixSt]

omit [SampleableType Ct] [Fintype RK] [Nonempty RK] [Inhabited Msg] in
omit [SampleableType Kt] in
/-- The states after a delivery to the simulator of the integrity hop over the construction with
a sidecar, real or ideal: the state of the integrity game is kept, and the state of the
simulator, up to the flag, is that of `acdIDSideHopDlv` with the receiving chains
`fsSimRcv`. -/
theorem acdIDSideFSImpl_dlv_support (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS t k : ℕ)
    (rkS : RK) (sa₀ : Sa) (b : Bool) (s : ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt)
    (u : FSIntSt Sa W Ct AD) (p : CKAParty) (h : ACDHdr Msg × PHdr) (ad : W) (c : Ct) (y)
    (hy : y ∈ (OracleAdv.simOracle
      (acdIDSideFSImpl C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀)
      (fsIntOracle G D b) (s, u) (.deliver p h ad c)).support) :
    y.2.2 = u ∧ y.2.1.1 = if s.1.2.epochSafe ΔFS ΔPCS k then
      (((s.1.1.1.1, ((acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k
          (fsSimRcv sa₀ s.1.1.1.1) (ckaShadow s.1.1.1.1.s.ck) s p h ad c).2.1.1.1, s.1.1.1.2.2)),
        (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k (fsSimRcv sa₀ s.1.1.1.1)
          (ckaShadow s.1.1.1.1.s.ck) s p h ad c).2.1.1.2),
        (acdIDSideHopDlv G D hdrAD P maxSkip maxStored ΔFS ΔPCS k (fsSimRcv sa₀ s.1.1.1.1)
          (ckaShadow s.1.1.1.1.s.ck) s p h ad c).2.1.2)
      else s.1 := by
  simp only [OracleAdv.simOracle, acdIDSideFSImpl, PMF.support_map, Set.mem_image] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  split_ifs at hw with hs
  · split at hw
    · rename_i fq hq
      obtain ⟨zz, -, rfl⟩ := acdIDSideDlvQuery_dec G hdrAD P maxSkip maxStored ΔFS ΔPCS k _ _ s p h
        ad c fq hq
      simp only [OracleAdv.run_query, fsIntOracle, PMF.pure_bind, OracleAdv.run_ret,
        PMF.support_pure, Set.mem_singleton_iff] at hw
      subst hw
      simp [hs, acdIDCut_snd, acdIDSideDlvOf]
    · simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hw
      subst hw
      simp [hs, acdIDCut_snd, acdIDSideDlvOf]
  · simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hw
    subst hw
    simp [hs]

set_option linter.unusedFintypeInType false in
omit [SampleableType Kt] in
/-- **The invariant of the simulation of the integrity hop over the construction with a sidecar
is kept** by every call of the simulator against the real and the ideal integrity game, when
the CKA is correct along `J`, `2 ≤ ΔFS`, `1 ≤ ΔPCS`, and the skip check `ACDIDSt.recvSkipOk` is
read through a check `pnX` that does not see `acdIDFixSt`. -/
theorem acdIDSideFS_inv (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored : ℕ)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      ACDIDSt.recvSkipOk maxSkip maxStored (x.withBase b) = pnX x)
    {J : Sc → Sc → Prop} (hJ : CKACorrect C J) {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS)
    (t k : ℕ) (rkS : RK) (sa sa₀ : Sa) (hF : ∀ x n, pnX (acdIDFixSt G k sa x) n = pnX x n)
    (b : Bool) (z : ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt × FSIntSt Sa W Ct AD)
    (hz : ACDIDSideFSInv C J G k rkS sa z) (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) (y)
    (hy : y ∈ (OracleAdv.simOracle
      (acdIDSideFSImpl C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀)
      (fsIntOracle G D b) z d).support) :
    ACDIDSideFSInv C J G k rkS sa y.2 := by
  cases d with
  | sm q =>
    have hhop : ACDIDSideHopInv C J G (acdIDSideFSAbs G k rkS sa y.2) := by
      have hm : (y.1, acdIDSideFSAbs G k rkS sa y.2) ∈ ((acdIDSideHopOracle C R G D hdrAD P pnX
          maxSkip maxStored ΔFS ΔPCS t k (constRoot (Key := Key) (rkS, sa))
          (acdIDSideFSAbs G k rkS sa z) (.sm q)).map (Prod.map id acdIDSideNormHop)).support := by
        rw [← acdIDSideFS_step_sm C R G D hdrAD P pnX maxSkip maxStored hFS hPCS t k rkS sa sa₀
          hF b z hz q, PMF.support_map]
        exact ⟨y, hy, rfl⟩
      rw [PMF.support_map] at hm
      obtain ⟨w, hw, hwe⟩ := hm
      have hw' := acdIDSideHopOracle_hopInv C R G D hdrAD P pnX maxSkip maxStored hpn hJ ΔFS ΔPCS
        t k _ _ hz.hop _ w hw
      have he : acdIDSideFSAbs G k rkS sa y.2 = acdIDSideNormHop w.2 :=
        (congrArg Prod.snd hwe).symm
      rw [he]
      exact ⟨hw'.base, hw'.book⟩
    obtain ⟨⟨⟨⟨⟨x, X⟩, ys⟩, xid⟩, f⟩, u⟩ := z
    obtain ⟨aux, ha⟩ := hz.auth
    by_cases hs : xid.epochSafe ΔFS ΔPCS k = true
    · by_cases hg : smIDGate xid (ckaShadow x.s.ck) q = true
      · rw [acdIDSideFSImpl_simOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀ _
          _ u q hs hg, PMF.support_map] at hy
        obtain ⟨w, hw, rfl⟩ := hy
        simp only [acdIDCut_snd] at hhop ⊢
        have hA := smAuthFSImplAt_inv C R G D ΔFS ΔPCS t k rkS sa b x aux f u ha
          (acdIDSideBaseQuery hdrAD P X ys q) w hw
        have hrk := smAuthFSImplAtAD_rcvk1 C R G D ΔFS ΔPCS t k rkS sa b x aux f u ha hz.rcvk1 _
          w hw
        exact ⟨⟨_, hA _⟩, hrk, hhop⟩
      · simp only [OracleAdv.simOracle, acdIDSideFSImpl, hs, hg, ite_true, Bool.false_eq_true,
          ite_false, OracleAdv.run_ret, PMF.pure_map, PMF.support_pure,
          Set.mem_singleton_iff] at hy
        subst hy
        exact hz
    · simp only [OracleAdv.simOracle, acdIDSideFSImpl, hs, Bool.false_eq_true, ite_false,
        OracleAdv.run_ret, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact hz
  | deliver p h ad c =>
    obtain ⟨y0, hy0⟩ := (OracleAdv.simOracle
      (acdIDSideFSImpl C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀)
      (fsIntOracle G D false) z (.deliver p h ad c)).support_nonempty
    obtain ⟨hu, hs1⟩ := acdIDSideFSImpl_dlv_support C R G D hdrAD P pnX maxSkip maxStored ΔFS
      ΔPCS t k rkS sa₀ b z.1 z.2 p h ad c y hy
    obtain ⟨hu0, hs0⟩ := acdIDSideFSImpl_dlv_support C R G D hdrAD P pnX maxSkip maxStored ΔFS
      ΔPCS t k rkS sa₀ false z.1 z.2 p h ad c y0 hy0
    have hhop : ACDIDSideHopInv C J G (acdIDSideFSAbs G k rkS sa y.2) := by
      have hm : (y0.1, acdIDSideFSAbs G k rkS sa y0.2) ∈ ((acdIDSideHopOracle C R G D hdrAD P
          pnX maxSkip maxStored ΔFS ΔPCS t k (constRoot (Key := Key) (rkS, sa))
          (acdIDSideFSAbs G k rkS sa z) (.deliver p h ad c)).map
            (Prod.map id acdIDSideNormHop)).support := by
        rw [← acdIDSideFS_step_dlv C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa
          sa₀ z hz p h ad c, PMF.support_map]
        exact ⟨y0, hy0, rfl⟩
      rw [PMF.support_map] at hm
      obtain ⟨w, hw, hwe⟩ := hm
      have hw' := acdIDSideHopOracle_hopInv C R G D hdrAD P pnX maxSkip maxStored hpn hJ ΔFS ΔPCS
        t k _ _ hz.hop _ w hw
      have he0 : acdIDSideFSAbs G k rkS sa y0.2 = acdIDSideNormHop w.2 :=
        (congrArg Prod.snd hwe).symm
      have he : acdIDSideFSAbs G k rkS sa y.2 = ((acdIDSideNormHop w.2).1, y.2.1.2) := by
        rw [← he0]
        simp only [acdIDSideFSAbs, hu, hu0, hs1, hs0]
      rw [he]
      exact ⟨hw'.base, hw'.book⟩
    obtain ⟨⟨⟨⟨⟨x, X⟩, ys⟩, xid⟩, f⟩, u⟩ := z
    obtain ⟨aux, ha⟩ := hz.auth
    have hx : y.2.1.1.1.1.1 = x := by
      rw [hs1]
      split_ifs <;> rfl
    refine ⟨⟨aux, ?_⟩, ?_, hhop⟩
    · rw [hx, hu]
      exact ha.flag _
    · rw [hx]
      exact hz.rcvk1

omit [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [DecidableEq Msg]
  [DecidableEq W] [DecidableEq PHdr] in
omit [SampleableType Kt] in
/-- The invariant of the simulation over the construction with a sidecar holds at the initial
state, for initial CKA states related by `J`. -/
theorem acdIDSideFSInv_init (C : CKADef Sc Msg Key) {J : Sc → Sc → Prop} (G : PRGDef Sa (Kt × Sa))
    (P : SidecarDef PSt PHdr S) (k : ℕ) (rkS rk : RK) (i : Msg × Sc × Sc) (hi : J i.2.1 i.2.2)
    (sa : Sa) :
    ACDIDSideFSInv C J G k rkS sa
      ((acdIDSideFSInit P id i rk : ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt),
        (⟨sa, sa, [], false⟩ : FSIntSt Sa W Ct AD)) := by
  have hR : PRGDef (RK × Key) (RK × Sa) := ⟨fun _ => (rk, sa)⟩
  refine ⟨⟨_, authFSInv_init k rk i sa⟩, ?_, ?_⟩
  · intro p _ ht _
    simp [acdIDSideFSInit, smInit, CKAGameSt.init] at ht
  · have he : acdIDSideFSAbs G k rkS sa ((acdIDSideFSInit P id i rk :
        ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt), (⟨sa, sa, [], false⟩ : FSIntSt Sa W Ct AD)) =
        acdIDSideHopInit P id i rk := by
      simp only [acdIDSideFSAbs, acdIDSideFSInit, fsIntAbs, fsStOfInt]
      rw [fsAbs_init]
      rfl
    rw [he]
    exact acdIDSideHopInv_init C hR G P i hi rk

omit [SampleableType Ct] [Inhabited Msg] [DecidableEq AD] in
omit [SampleableType Kt] in
/-- Running the FS-AEAD integrity reduction over the construction with a sidecar against an
oracle is running the adversary against the composed oracle from the drawn initial state, with
the flag of a forgery as output. -/
theorem acdIDSideFSRed_run [Nonempty Sa] (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (initP : PMF (Msg × Sc × Sc))
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt))
    {U : Type} (O' : U → FSIntQuery W Ct AD → PMF (FSIntAns Sa Ct W × U)) (u : U) :
    (OracleAdv.run O'
        (acdIDSideFSRed C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A) u).map
        Prod.fst =
      A.tStar.bind fun t => initP.bind fun i => (PMF.uniformFintype RK).bind fun rk =>
        (PMF.uniformFintype RK).bind fun rkS =>
          (OracleAdv.run (OracleAdv.simOracle
            (acdIDSideFSImpl C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k rkS
              (Classical.arbitrary Sa)) O')
            (A.play t (i.1, 0)) (acdIDSideFSInit P pub₀ i rk, u)).map fun x => x.2.1.2 := by
  simp only [acdIDSideFSRed, OracleAdv.run_rand, PMF.map_bind]
  refine congrArg _ (funext fun t => congrArg _ (funext fun i =>
    congrArg _ (funext fun rk => congrArg _ (funext fun rkS => ?_))))
  rw [OracleAdv.run_bind, OracleAdv.run_simulate]
  simp [PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map]
  rfl

omit [Fintype RK] [Nonempty RK] in
omit [SampleableType Kt] in
/-- **The simulator of the integrity hop over the construction with a sidecar against the real
integrity game is the hop oracle**, carried by the abstraction, up to `acdIDSideNormHop`, on the
states of the invariant. -/
theorem acdIDSideFS_step (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored : ℕ)
    {J : Sc → Sc → Prop} {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS) (t k : ℕ) (rkS : RK)
    (sa sa₀ : Sa) (hF : ∀ x n, pnX (acdIDFixSt G k sa x) n = pnX x n)
    (z : ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt × FSIntSt Sa W Ct AD)
    (hz : ACDIDSideFSInv C J G k rkS sa z) (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) :
    (OracleAdv.simOracle
        (acdIDSideFSImpl C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa₀)
        (fsIntOracle G D false) z d).map (Prod.map id (acdIDSideFSAbs G k rkS sa)) =
      (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
        (constRoot (Key := Key) (rkS, sa)) (acdIDSideFSAbs G k rkS sa z) d).map
        (Prod.map id acdIDSideNormHop) := by
  cases d with
  | sm q =>
    exact acdIDSideFS_step_sm C R G D hdrAD P pnX maxSkip maxStored hFS hPCS t k rkS sa sa₀ hF
      false z hz q
  | deliver p h ad c =>
    exact acdIDSideFS_step_dlv C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k rkS sa sa₀ z
      hz p h ad c

end FSSim

/-! ## The hops -/

section Hops

variable {Sc Msg Key Rand RK Sa W Ct AD PSt PHdr S Kt : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [SampleableType Kt] [Fintype RK] [Nonempty RK]
  [Inhabited Msg]
  [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr] [Fintype Key]
  [Nonempty Key] [Fintype Sa] [Nonempty Sa] [DecidableEq RK] [DecidableEq Key] [DecidableEq AD]

omit [Fintype Key] [Nonempty Key] [Fintype Sa] [Nonempty Sa] [DecidableEq RK] [DecidableEq Key]
  [DecidableEq AD] in
omit [SampleableType Kt] in
/-- **The truncated forgery game over the construction with a sidecar with decryption from the
log is the hop game at the real root step.** For a CKA correct along `J`, with an
initialisation that is the lift of `initP` and initial states related by `J`, and a skip check
`pnOk` read through `pnX`. -/
theorem acdIDHdrSideSM_logTruncGame_eq_hop (C : CKADef Sc Msg Key) [CKACoins C Rand]
    {J : Sc → Sc → Prop} (hJ : CKACorrect C J) (initP : PMF (Msg × Sc × Sc))
    (hinit : C.init = liftPMF initP) (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2)
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg)
    (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      pnOk (x.withBase b) = pnX x) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) :
    smIDLogTruncGame (acdIDHdrSideSM C R G D hdrAD P pub₀ pnOk maxSkip maxStored) ΔFS ΔPCS k A =
      acdIDSideHopGame C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k (realRoot R) A := by
  have hI : (acdIDHdrSideSM C R G D hdrAD P pub₀ pnOk maxSkip maxStored).init =
      SPComp.bind C.init fun i => SPComp.bind (SPComp.sample RK) fun rk =>
        SPComp.pure ((i.1, 0),
          ((⟨⟨i.2.1, rk, none, none⟩, (pub₀ i.1, 0), 0, 0, 0, 0, [], []⟩ :
            ACDIDSt Sc RK Sa Msg Kt), P.init.1),
          ((⟨⟨i.2.2, rk, none, none⟩, (pub₀ i.1, 0), 0, 0, 0, 0, [], []⟩ :
            ACDIDSt Sc RK Sa Msg Kt), P.init.2)) := rfl
  simp only [smIDLogTruncGame, acdIDSideHopGame, hI, hinit, sample_eq_liftPMF, SPComp.bind_assoc,
    SPComp.pure_bind, liftPMF_bind_liftPMF]
  refine congrArg _ (congrArg _ (funext fun t => ?_))
  refine PMF.bind_congr_support _ _ _ fun i hi => congrArg _ (funext fun rk => ?_)
  have hfr : ∀ (s : (SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt × PSt) (Msg × ℕ) ×
      ACDIDSideAux W Msg Ct PHdr) × Bool) d,
      s.1.2.epochSafe ΔFS ΔPCS k = false → ∀ x ∈ (smIDTruncOracle
        (acdIDHdrSideSM C R G D hdrAD P pub₀ pnOk maxSkip maxStored) ΔFS ΔPCS t false
          (fun _ => true) k s d).support, x.2.1.2.epochSafe ΔFS ΔPCS k = false ∧ x.2.2 = s.2 := by
    intro s d hs x hx
    simp only [smIDTruncOracle, hs, Bool.false_eq_true, ite_false, PMF.support_pure,
      Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨hs, rfl⟩
  refine Eq.trans (OracleAdv.run_map_eq_of_cut _
    (fun s : (SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt × PSt) (Msg × ℕ) ×
      ACDIDSideAux W Msg Ct PHdr) × Bool => s.1.2.epochSafe ΔFS ΔPCS k = false)
    (fun s => s.2) (SMIDAns.dec none) hfr _ _).symm ?_
  have he : acdIDSideHopEmb (acdIDSideHopInit (Sa := Sa) (W := W) (Ct := Ct) P pub₀ i rk) =
      ((SMSchemeSt.init ((i.1, 0),
        ((⟨⟨i.2.1, rk, none, none⟩, (pub₀ i.1, 0), 0, 0, 0, 0, [], []⟩ :
          ACDIDSt Sc RK Sa Msg Kt), P.init.1),
        ((⟨⟨i.2.2, rk, none, none⟩, (pub₀ i.1, 0), 0, 0, 0, 0, [], []⟩ :
          ACDIDSt Sc RK Sa Msg Kt), P.init.2)),
        (SMIDAux.init (i.1, 0) : ACDIDSideAux W Msg Ct PHdr)), false) := by
    simp only [acdIDSideHopEmb, acdIDSideHopInit, Prod.mk.injEq, and_true]
    refine SMSchemeSt.ext_of (funext fun q => ?_) rfl rfl rfl
    cases q <;> rfl
  rw [← he]
  have h := OracleAdv.run_map_state_of_inv _
    (fun s d => (smIDTruncOracle (acdIDHdrSideSM C R G D hdrAD P pub₀ pnOk maxSkip maxStored)
      ΔFS ΔPCS t false (fun _ => true) k s d).map (acdIDCut ΔFS ΔPCS k))
    acdIDSideHopEmb (fun s => ACDInv C R J s.1.1.1.1)
    (fun s d hs => acdIDSideHop_acdInv C R G D hdrAD P pnX maxSkip maxStored hJ ΔFS ΔPCS t k s
      hs d)
    (fun s d hs => acdIDSideHop_step C R G D hdrAD P pub₀ pnOk pnX hpn maxSkip maxStored J ΔFS
      ΔPCS t k s hs d)
    (A.play t (i.1, 0)) (acdIDSideHopInit P pub₀ i rk) (acdInv_smInit C R i (hJi i hi) rk)
  refine Eq.trans (congrArg (PMF.map fun x => x.2.2) h.symm) ?_
  rw [PMF.map_comp]
  rfl

omit [Inhabited Msg] [Fintype Sa] [Nonempty Sa] [DecidableEq RK] [DecidableEq Key]
  [DecidableEq AD] in
omit [SampleableType Kt] in
/-- **The CKA hop of the forgery event over the construction with a sidecar.** The CKA game
with challenge mode `idealK` of the reduction `acdIDSideCKARed` at the epoch `k` is the hop game
with the root step `ckaHopRoot R idealK` at the epoch `k`. -/
theorem acdIDSideHopGame_eq_cka (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (idealK : Bool)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) :
    cka_corrupt_game C ΔFS ΔPCS idealK
        (acdIDSideCKARed R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k A) =
      acdIDSideHopGame C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k
        (ckaHopRoot R idealK) A := by
  rw [cka_corrupt_game_eq_liftPMF C hS initP hinit]
  simp only [acdIDSideHopGame, hinit, sample_eq_liftPMF, liftPMF_bind_liftPMF]
  congr 1
  simp only [acdIDSideCKARed, PMF.pure_bind, OracleAdv.run_rand, PMF.map_bind]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun t => congrArg _ (funext fun i =>
    congrArg _ (funext fun rk => ?_)))
  rw [OracleAdv.run_bind, OracleAdv.run_simulate]
  have he : acdIDSideCKAEmb
      (acdIDSideHopInit (Sa := Sa) (W := W) (Ct := Ct) (Kt := Kt) P pub₀ i rk) =
      (((((((SMLoc.init rk, CKAGameSt.init () () ()), i.1), acdIDHdrXInit pub₀ i.1),
        sideInit P), SMIDAux.init (i.1, 0)), false), CKAGameSt.init i.1 i.2.1 i.2.2) := by
    simp only [acdIDSideCKAEmb, acdIDSideHopInit, smInit, ckaShadow_init]
    rfl
  rw [← he, ← OracleAdv.run_map_state _ _ acdIDSideCKAEmb
    (acdIDSideHop_cka_step C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k idealK)]
  simp [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, PMF.pure_map]
  rfl

omit [Inhabited Msg] [Fintype Sa] [Nonempty Sa] [DecidableEq RK] [DecidableEq Key]
  [DecidableEq AD] in
omit [SampleableType Kt] in
/-- **The CKA hop of the forgery event at the epoch `k`** over the construction with a sidecar:
the probability of a forgery in the hop game at the real root step is at most the CKA
corruption advantage of `acdIDSideCKARed … k A` plus the probability of a forgery in the hop
game whose root step at the epoch `k` takes a uniform key in place of the CKA key. -/
theorem acdIDSideHopGame_le_cka (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) :
    prTrue (acdIDSideHopGame C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k (realRoot R)
        A) Heap.empty ≤
      CKA_Corrupt_Advantage C ΔFS ΔPCS
          (acdIDSideCKARed R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k A) +
        prTrue (acdIDSideHopGame C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k
          (unifKeyRoot R) A) Heap.empty := by
  have h0 := acdIDSideHopGame_eq_cka C hS initP hinit R G D hdrAD P pub₀ pnX maxSkip maxStored
    ΔFS ΔPCS k false A
  have h1 := acdIDSideHopGame_eq_cka C hS initP hinit R G D hdrAD P pub₀ pnX maxSkip maxStored
    ΔFS ΔPCS k true A
  simp only [ckaHopRoot, Bool.false_eq_true, ite_false, ite_true] at h0 h1
  rw [← h0, ← h1]
  unfold CKA_Corrupt_Advantage Advantage
  exact le_tsub_add.trans (add_le_add le_sup_left le_rfl)

omit [Inhabited Msg] [DecidableEq AD] in
omit [SampleableType Kt] in
/-- **The real side of the root hop** over the construction with a sidecar: the real PRF-PRNG
game of `acdIDSideRootRed` is the hop game with the root KDF on a uniform key at the epoch
`k`. -/
theorem acdIDSideRoot_real_eq (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) :
    pp_game (rootFn R) false false
        (acdIDSideRootRed C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A) =
      acdIDSideHopGame C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k (unifKeyRoot R)
        A := by
  rw [acdIDSideHopGame_eq_liftPMF C initP hinit]
  unfold pp_game
  congr 1
  have h1 : ∀ (rk' : RK) (key : Key),
      (OracleAdv.run (ppOracle (rootFn R) false false)
        (acdIDSideRootRed C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A)
          ⟨rk', key, [], []⟩).map Prod.fst =
      A.tStar.bind fun t => initP.bind fun i => (PMF.uniformFintype RK).bind fun rk =>
        (OracleAdv.run (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
          (fixedKeyRoot R key)) (A.play t (i.1, 0)) (acdIDSideHopInit P pub₀ i rk)).map
            fun x => x.2.2 := by
    intro rk' key
    rw [acdIDSideRootRed_run]
    refine congrArg _ (funext fun t => congrArg _ (funext fun i =>
      congrArg _ (funext fun rk => ?_)))
    rw [← OracleAdv.run_map_state _ _ (fun s => (s, (⟨rk', key, [], []⟩ : PPSt RK Key (RK × Sa))))
      (acdIDSideRoot_step_real C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k rk' key),
      PMF.map_comp]
    rfl
  simp only [h1, PMF.bind_const]
  have h2 : ∀ (t : ℕ) (i : Msg × Sc × Sc) (rk : RK),
      (OracleAdv.run (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
        (unifKeyRoot R)) (A.play t (i.1, 0)) (acdIDSideHopInit P pub₀ i rk)).map
          (fun x => x.2.2) =
      (PMF.uniformFintype Key).bind fun key =>
        (OracleAdv.run (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
          (fixedKeyRoot R key)) (A.play t (i.1, 0)) (acdIDSideHopInit P pub₀ i rk)).map
            fun x => x.2.2 := by
    intro t i rk
    rw [acdIDSideHop_run_eager, PMF.map_bind]
  simp only [h2, PMF.bind_comm (PMF.uniformFintype Key)]

omit [Inhabited Msg] [DecidableEq AD] in
omit [SampleableType Kt] in
/-- **The ideal side of the root hop** over the construction with a sidecar: the ideal PRF-PRNG
game of `acdIDSideRootRed` is the hop game with a uniform root output at the epoch `k`. -/
theorem acdIDSideRoot_ideal_eq (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) :
    pp_game (rootFn R) true true
        (acdIDSideRootRed C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A) =
      acdIDSideHopGame C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k unifRoot A := by
  rw [acdIDSideHopGame_eq_liftPMF C initP hinit]
  unfold pp_game
  congr 1
  have h1 : ∀ (rk' : RK) (key : Key),
      (OracleAdv.run (ppOracle (rootFn R) true true)
        (acdIDSideRootRed C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A)
          ⟨rk', key, [], []⟩).map Prod.fst =
      A.tStar.bind fun t => initP.bind fun i => (PMF.uniformFintype RK).bind fun rk =>
        (OracleAdv.run (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
          unifRoot) (A.play t (i.1, 0)) (acdIDSideHopInit P pub₀ i rk)).map fun x => x.2.2 := by
    intro rk' key
    rw [acdIDSideRootRed_run]
    refine congrArg _ (funext fun t => congrArg _ (funext fun i =>
      congrArg _ (funext fun rk => ?_)))
    have h := OracleAdv.run_map_state_of_inv _
      (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k unifRoot)
      Prod.fst (fun x => x.2.tR = [] ∨ smOpened k x.1.1.1.1.1)
      (fun x d hx => acdIDSideRoot_inv_ideal C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
        x.1 x.2 hx d)
      (fun x d hx => acdIDSideRoot_step_ideal C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
        x.1 x.2 hx d) (A.play t (i.1, 0))
      (acdIDSideHopInit P pub₀ i rk, (⟨rk', key, [], []⟩ : PPSt RK Key (RK × Sa))) (Or.inl rfl)
    refine Eq.trans ?_ (congrArg (PMF.map fun x => x.2.2) h)
    rw [PMF.map_comp]
    rfl
  simp only [h1, PMF.bind_const]

omit [Inhabited Msg] [DecidableEq AD] in
omit [SampleableType Kt] in
/-- **The root hop of the forgery event at the epoch `k`** over the construction with a
sidecar: the probability of a forgery in the hop game with the root KDF on a uniform key is at
most the PRF-PRNG advantage of `R` at `acdIDSideRootRed … k initP A` plus the probability of a
forgery in the hop game with a uniform root output. -/
theorem acdIDSideHopGame_le_root (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored ΔFS ΔPCS k : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) :
    prTrue (acdIDSideHopGame C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k
        (unifKeyRoot R) A) Heap.empty ≤
      PRFPRNG_Advantage R
          (acdIDSideRootRed C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k initP A) +
        prTrue (acdIDSideHopGame C R G D hdrAD P pub₀ pnX maxSkip maxStored ΔFS ΔPCS k unifRoot
          A) Heap.empty := by
  rw [← acdIDSideRoot_real_eq C initP hinit, ← acdIDSideRoot_ideal_eq C initP hinit]
  unfold PRFPRNG_Advantage Advantage
  exact le_tsub_add.trans (add_le_add le_sup_left le_rfl)

omit [Fintype Key] [Nonempty Key] [DecidableEq RK] [DecidableEq Key] in
omit [SampleableType Kt] in
/-- **The real side of the FS-AEAD integrity hop** over the construction with a sidecar. For a
CKA correct along `J`, an initialisation that is the lift of `initP` with initial states related
by `J`, `2 ≤ ΔFS`, `1 ≤ ΔPCS`, the public values `id` and the skip check `ACDIDSt.recvSkipOk`
read through a check `pnX` that does not see `acdIDFixSt`, the real FS-AEAD integrity game of
`G` and `D` at the reduction `acdIDSideFSRed` is the hop game with a uniform root output at the
epoch `k`. -/
theorem acdIDSideFS_real_eq (C : CKADef Sc Msg Key) [CKACoins C Rand] {J : Sc → Sc → Prop}
    (hJ : CKACorrect C J) (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg × PHdr × S → AD)
    (P : SidecarDef PSt PHdr S) (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool)
    (maxSkip maxStored : ℕ)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      ACDIDSt.recvSkipOk maxSkip maxStored (x.withBase b) = pnX x)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS) (k : ℕ)
    (hF : ∀ sa x n, pnX (acdIDFixSt G k sa x) n = pnX x n)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) :
    fsaead_int_game G D false
        (acdIDSideFSRed C R G D hdrAD P id pnX maxSkip maxStored ΔFS ΔPCS k initP A) =
      acdIDSideHopGame C R G D hdrAD P id pnX maxSkip maxStored ΔFS ΔPCS k unifRoot A := by
  rw [acdIDSideHopGame_eq_liftPMF C initP hinit]
  unfold fsaead_int_game
  congr 1
  have h1 : ∀ sa : Sa,
      (OracleAdv.run (fsIntOracle G D false)
        (acdIDSideFSRed C R G D hdrAD P id pnX maxSkip maxStored ΔFS ΔPCS k initP A)
        ⟨sa, sa, [], false⟩).map Prod.fst =
      A.tStar.bind fun t => initP.bind fun i => (PMF.uniformFintype RK).bind fun rk =>
        (PMF.uniformFintype RK).bind fun rkS =>
          (OracleAdv.run (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
            (constRoot (Key := Key) (rkS, sa))) (A.play t (i.1, 0))
            (acdIDSideHopInit P id i rk)).map fun x => x.2.2 := by
    intro sa
    rw [acdIDSideFSRed_run]
    refine congrArg _ (funext fun t => ?_)
    refine PMF.bind_congr_support _ _ _ fun i hi => congrArg _ (funext fun rk =>
      congrArg _ (funext fun rkS => ?_))
    have hN : ∀ x n, pnX (acdIDNormSt x) n = pnX x n :=
      pnX_normSt (ACDIDSt.recvSkipOk maxSkip maxStored) pnX hpn ⟨i.2.1, rk, none, none⟩
    have hsim := OracleAdv.run_map_state_of_inv _
      (fun s d => (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
        (constRoot (Key := Key) (rkS, sa)) s d).map (Prod.map id acdIDSideNormHop))
      (acdIDSideFSAbs G k rkS sa) (ACDIDSideFSInv C J G k rkS sa)
      (fun z d hz y hy => acdIDSideFS_inv C R G D hdrAD P pnX maxSkip maxStored hpn hJ hFS hPCS t
        k rkS sa (Classical.arbitrary Sa) (hF sa) false z hz d y hy)
      (fun z d hz => acdIDSideFS_step C R G D hdrAD P pnX maxSkip maxStored hFS hPCS t k rkS sa
        (Classical.arbitrary Sa) (hF sa) z hz d)
      (A.play t (i.1, 0)) (acdIDSideFSInit P id i rk, ⟨sa, sa, [], false⟩)
      (acdIDSideFSInv_init C G P k rkS rk i (hJi i hi) sa)
    have hreal := OracleAdv.run_map_state
      (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
        (constRoot (Key := Key) (rkS, sa)))
      (fun s d => (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
        (constRoot (Key := Key) (rkS, sa)) s d).map (Prod.map id acdIDSideNormHop))
      acdIDSideNormHop (fun s d => acdIDSideHopOracle_normHop C R G D hdrAD P pnX hN maxSkip
        maxStored ΔFS ΔPCS t k _ s d) (A.play t (i.1, 0)) (acdIDSideHopInit P id i rk)
    have he : acdIDSideFSAbs G k rkS sa ((acdIDSideFSInit P id i rk :
        ACDIDSideFSSt Sc Msg RK Sa W Ct PSt PHdr Kt), (⟨sa, sa, [], false⟩ : FSIntSt Sa W Ct AD)) =
        acdIDSideHopInit P id i rk := by
      simp only [acdIDSideFSAbs, acdIDSideFSInit, fsIntAbs, fsStOfInt]
      rw [fsAbs_init]
      rfl
    have hNi : acdIDSideNormHop
        (acdIDSideHopInit (Sa := Sa) (W := W) (Ct := Ct) (Kt := Kt) P id i rk) =
        acdIDSideHopInit P id i rk := rfl
    rw [he] at hsim
    rw [hNi] at hreal
    have hs := congrArg (PMF.map fun x => x.2.2) hsim
    have hr := congrArg (PMF.map fun x => x.2.2) hreal
    rw [PMF.map_comp] at hs hr
    exact hs.trans hr.symm
  simp only [h1]
  have h2 : ∀ (t : ℕ) (i : Msg × Sc × Sc) (rk : RK),
      (OracleAdv.run (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
        unifRoot) (A.play t (i.1, 0)) (acdIDSideHopInit P id i rk)).map (fun x => x.2.2) =
      (PMF.uniformFintype RK).bind fun rkS => (PMF.uniformFintype Sa).bind fun sa =>
        (OracleAdv.run (acdIDSideHopOracle C R G D hdrAD P pnX maxSkip maxStored ΔFS ΔPCS t k
          (constRoot (Key := Key) (rkS, sa))) (A.play t (i.1, 0))
          (acdIDSideHopInit P id i rk)).map fun x => x.2.2 := by
    intro t i rk
    rw [acdIDSideHop_run_eager_unif, PMF.map_bind, PMF.uniform_prod_eq_bind, PMF.bind_bind]
    refine congrArg _ (funext fun rkS => ?_)
    rw [PMF.bind_map]
    rfl
  simp only [h2, PMF.bind_comm (PMF.uniformFintype Sa)]

omit [Fintype Key] [Nonempty Key] [DecidableEq RK] [DecidableEq Key] in
omit [SampleableType Kt] in
/-- **The FS-AEAD integrity hop of the forgery event at the epoch `k`** over the construction
with a sidecar: under the hypotheses of `acdIDSideFS_real_eq`, the probability of a forgery in
the hop game with a uniform root output is at most the FS-AEAD integrity advantage of `G` and
`D` at `acdIDSideFSRed … k initP A` plus the probability that the integrity game with
decryption from its log raises the flag against that reduction. -/
theorem acdIDSideHopGame_le_fsint (C : CKADef Sc Msg Key) [CKACoins C Rand]
    {J : Sc → Sc → Prop} (hJ : CKACorrect C J) (initP : PMF (Msg × Sc × Sc))
    (hinit : C.init = liftPMF initP) (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2)
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (pnX : ACDIDSt Unit Unit Sa Msg Kt → ℕ → Bool) (maxSkip maxStored : ℕ)
    (hpn : ∀ (x : ACDIDSt Unit Unit Sa Msg Kt) (b : SMPartySt Sc RK Sa),
      ACDIDSt.recvSkipOk maxSkip maxStored (x.withBase b) = pnX x)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS) (k : ℕ)
    (hF : ∀ sa x n, pnX (acdIDFixSt G k sa x) n = pnX x n)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) :
    prTrue (acdIDSideHopGame C R G D hdrAD P id pnX maxSkip maxStored ΔFS ΔPCS k unifRoot A)
        Heap.empty ≤
      FSAEAD_Int_Advantage G D
          (acdIDSideFSRed C R G D hdrAD P id pnX maxSkip maxStored ΔFS ΔPCS k initP A) +
        prTrue (fsaead_int_game G D true
          (acdIDSideFSRed C R G D hdrAD P id pnX maxSkip maxStored ΔFS ΔPCS k initP A))
          Heap.empty := by
  rw [← acdIDSideFS_real_eq C hJ initP hinit hJi R G D hdrAD P pnX maxSkip maxStored hpn hFS
    hPCS k hF A]
  unfold FSAEAD_Int_Advantage Advantage
  exact le_tsub_add.trans (add_le_add le_sup_left le_rfl)

end Hops

/-! ## The integrity bound -/

section Bound

variable {Sc Msg Key Rand RK Sa W Ct AD PSt PHdr S Kt : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [SampleableType Kt] [Fintype RK] [Nonempty RK]
  [Inhabited Msg]
  [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr] [Fintype Key]
  [Nonempty Key] [Fintype Sa] [Nonempty Sa] [DecidableEq RK] [DecidableEq Key] [DecidableEq AD]

omit [Fintype Rand] [Nonempty Rand] [SampleableType W] [SampleableType Ct] [Fintype RK]
  [Nonempty RK] [Inhabited Msg] [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct]
  [DecidableEq PHdr] [Fintype Key] [Nonempty Key] [Fintype Sa] [Nonempty Sa] [DecidableEq RK]
  [DecidableEq Key] [DecidableEq AD] in
omit [SampleableType Kt] in
/-- The skip check `ACDIDSt.recvSkipOk` does not see `acdIDFixSt`. -/
theorem recvSkipOk_acdIDFixSt (G : PRGDef Sa (Kt × Sa)) (maxSkip maxStored k : ℕ) (sa : Sa)
    (x : ACDIDSt Unit Unit Sa Msg Kt) (n : ℕ) :
    ACDIDSt.recvSkipOk maxSkip maxStored (acdIDFixSt G k sa x) n =
      ACDIDSt.recvSkipOk maxSkip maxStored x n := by
  simp only [ACDIDSt.recvSkipOk, acdIDFixSt, List.length_map]

omit [SampleableType Kt] in
/-- **Integrity of the header-aware ACD construction with a sidecar.** For a CKA correct along
`J` with a sound explicit-randomness sending algorithm, an initialisation that is the lift of
`initP` with initial states related by `J`, every sidecar `P`, `2 ≤ ΔFS`, `1 ≤ ΔPCS`, and an
adversary `A` whose interactions ask at most `N` queries, the integrity advantage of `A` against
`acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip maxStored` is
at most `acdIDSideIntBound`: the sum over the epochs `k < N` of the CKA, PRF-PRNG and FS-AEAD
integrity advantages at the reductions of the epoch `k`, and the probability that the integrity
game with decryption from its log raises the flag against the FS-AEAD integrity reduction. -/
theorem acdIDHdrSideSM_intAdvantage_le (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) {J : Sc → Sc → Prop} (hJ : CKACorrect C J)
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg × PHdr × S → AD)
    (P : SidecarDef PSt PHdr S) (maxSkip maxStored : ℕ) {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS)
    (hPCS : 1 ≤ ΔPCS) (N : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt))
    (hA : ∀ t pub, (A.play t pub).IsQueryBound N) :
    (acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip
        maxStored).intAdvantage ΔFS ΔPCS A ≤
      acdIDSideIntBound C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip
        maxStored ΔFS ΔPCS initP N A := by
  refine (SMIDScheme.intAdvantage_le_sum_logBad _ ΔFS ΔPCS N A hA).trans
    (Finset.sum_le_sum fun k _ => ?_)
  rw [← smIDLogTruncGame_eq, acdIDHdrSideSM_logTruncGame_eq_hop C hJ initP hinit hJi R G D hdrAD
    P id (ACDIDSt.recvSkipOk maxSkip maxStored) (ACDIDSt.recvSkipOk maxSkip maxStored)
    (fun _ _ => rfl) maxSkip maxStored ΔFS ΔPCS k A]
  calc _ ≤ _ := acdIDSideHopGame_le_cka C hS initP hinit R G D hdrAD P id _ maxSkip maxStored
        ΔFS ΔPCS k A
    _ ≤ _ := add_le_add le_rfl ((acdIDSideHopGame_le_root C initP hinit R G D hdrAD P id _
        maxSkip maxStored ΔFS ΔPCS k A).trans (add_le_add le_rfl
          (acdIDSideHopGame_le_fsint C hJ initP hinit hJi R G D hdrAD P
            (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip maxStored (fun _ _ => rfl) hFS hPCS
            k (recvSkipOk_acdIDFixSt G maxSkip maxStored k) A)))
    _ = _ := by simp only [add_assoc]

/-- **Immediate decryption of the construction with a sidecar from the primitives, with the
integrity term bounded.** Under the hypotheses of `acdIDHdrSideSM_idAdvantage_le_prim` at the
key type `Kt`, the advantage against `acdIDHdrSideSM` is at most `acdIDSideIntBound` at the skip
check `ACDIDSt.recvSkipOk` plus the CKA, PRF-PRNG, PRG and AEAD terms of
`acdIDHdrSideSM_idAdvantage_le_prim`. -/
theorem acdIDHdrSideSM_idAdvantage_le_prim_int (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) {J : Sc → Sc → Prop} (hJ : CKACorrect C J)
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg × PHdr × S → AD)
    (P : SidecarDef PSt PHdr S) (maxSkip maxStored : ℕ) {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS)
    (hPCS : 1 ≤ ΔPCS)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) (q : ℕ)
    (hA : ∀ t T, (A.play t T).IsQueryBound q) :
    (acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip
        maxStored).idAdvantage ΔFS ΔPCS A ≤
      acdIDSideIntBound C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip
          maxStored ΔFS ΔPCS initP q A +
        (∑ b : Bool, CKA_Corrupt_Advantage C ΔFS ΔPCS
            (smcCKARed R G D b (acdIDSideRed G hdrAD P maxSkip maxStored ΔFS ΔPCS A)) +
          ∑ b : Bool, PRFPRNG_Advantage R (smcRootRed C R G D ΔFS ΔPCS b initP
            (acdIDSideRed G hdrAD P maxSkip maxStored ΔFS ΔPCS A)) +
          (∑ i ∈ Finset.range q, PRG_Advantage G (fsCorrPRGRed G D false i
              (smcFSRed C R G D ΔFS ΔPCS initP
                (acdIDSideRed G hdrAD P maxSkip maxStored ΔFS ΔPCS A))) +
            ∑ i ∈ Finset.range q, PRG_Advantage G (fsCorrPRGRed G D true i
              (smcFSRed C R G D ΔFS ΔPCS initP
                (acdIDSideRed G hdrAD P maxSkip maxStored ΔFS ΔPCS A))) +
            AEAD_CCA_Advantage D (fsCorrAEADRed G D (smcFSRed C R G D ΔFS ΔPCS initP
              (acdIDSideRed G hdrAD P maxSkip maxStored ΔFS ΔPCS A))))) :=
  (acdIDHdrSideSM_idAdvantage_le_prim C hS hJ initP hinit hJi R G D hdrAD P maxSkip maxStored
    hFS hPCS A q hA).trans (add_le_add (acdIDHdrSideSM_intAdvantage_le C hS hJ initP hinit hJi R
      G D hdrAD P maxSkip maxStored hFS hPCS q A hA) le_rfl)

/-- **Immediate decryption of the construction with a sidecar under a salted key, with the
integrity term bounded.** Under the hypotheses of `acdIDHdrSideSM_idAdvantage_le_salt` at the
key type `Kt`, the advantage against `acdIDHdrSideSM` at `saltedAEAD D₀ F` is at most
`acdIDSideIntBound` plus the terms of `acdIDHdrSideSM_idAdvantage_le_salt`. -/
theorem acdIDHdrSideSM_idAdvantage_le_salt_int {AD₀ : Type} [DecidableEq S] [DecidableEq AD₀]
    (C : CKADef Sc Msg Key) [CKACoins C Rand] (hS : CKACoins.Sound C) {J : Sc → Sc → Prop}
    (hJ : CKACorrect C J) (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D₀ : AEADDef W Ct AD₀ Kt) (F : Kt → S → Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → S × AD₀) (P : SidecarDef PSt PHdr S)
    (maxSkip maxStored : ℕ) {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) (q : ℕ)
    (hA : ∀ t T, (A.play t T).IsQueryBound q) :
    (acdIDHdrSideSM C R G (saltedAEAD D₀ F) hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored)
        maxSkip maxStored).idAdvantage ΔFS ΔPCS A ≤
      acdIDSideIntBound C R G (saltedAEAD D₀ F) hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored)
          maxSkip maxStored ΔFS ΔPCS initP q A +
        (∑ b : Bool, CKA_Corrupt_Advantage C ΔFS ΔPCS (smcCKARed R G (saltedAEAD D₀ F) b
            (acdIDSideRed G hdrAD P maxSkip maxStored ΔFS ΔPCS A)) +
          ∑ b : Bool, PRFPRNG_Advantage R (smcRootRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS b initP
            (acdIDSideRed G hdrAD P maxSkip maxStored ΔFS ΔPCS A)) +
          (∑ i ∈ Finset.range q, PRG_Advantage G (fsCorrPRGRed G (saltedAEAD D₀ F) false i
              (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP
                (acdIDSideRed G hdrAD P maxSkip maxStored ΔFS ΔPCS A))) +
            ∑ i ∈ Finset.range q, PRG_Advantage G (fsCorrPRGRed G (saltedAEAD D₀ F) true i
              (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP
                (acdIDSideRed G hdrAD P maxSkip maxStored ΔFS ΔPCS A))) +
            (DualPRF_Left_Advantage F (saltedPRFRed D₀ (fsCorrAEADRed G (saltedAEAD D₀ F)
                (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP
                  (acdIDSideRed G hdrAD P maxSkip maxStored ΔFS ΔPCS A)))) +
              ∑ j ∈ Finset.range q, AEAD_CCA_Advantage D₀ (saltedAEADRed D₀
                (fsCorrAEADRed G (saltedAEAD D₀ F)
                  (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP
                    (acdIDSideRed G hdrAD P maxSkip maxStored ΔFS ΔPCS A))) j)))) :=
  (acdIDHdrSideSM_idAdvantage_le_salt C hS hJ initP hinit hJi R G D₀ F hdrAD P maxSkip maxStored
    hFS hPCS A q hA).trans (add_le_add (acdIDHdrSideSM_intAdvantage_le C hS hJ initP hinit hJi R
      G (saltedAEAD D₀ F) hdrAD P maxSkip maxStored hFS hPCS q A hA) le_rfl)

end Bound

section Deployed

variable {Sc Msg Key Rand RK Sa W Ct PSt PHdr S Kt : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [SampleableType Kt] [Fintype RK] [Nonempty RK]
  [Inhabited Msg]
  [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr] [Fintype Key]
  [Nonempty Key] [Fintype Sa] [Nonempty Sa] [DecidableEq RK] [DecidableEq Key] [DecidableEq S]

/-- **Immediate decryption of the deployed Triple Ratchet from the primitives, with the
integrity term bounded.** Under the hypotheses of `tripleRatchetDeployedSide_idAdvantage_le_prim`
at the key type `Kt`, the advantage against `tripleRatchetDeployedSide` is at most
`acdIDSideIntBound` at the salted AEAD, the layout `deployedSideAD` and the skip check
`ACDIDSt.recvSkipOk`, plus the CKA, PRF-PRNG, PRG, dual-PRF and AEAD terms of
`tripleRatchetDeployedSide_idAdvantage_le_prim`. -/
theorem tripleRatchetDeployedSide_idAdvantage_le_prim_int (C : CKADef Sc Msg Key)
    [CKACoins C Rand] (hS : CKACoins.Sound C) {J : Sc → Sc → Prop} (hJ : CKACorrect C J)
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D₀ : AEADDef W Ct ((PHdr × W) × ACDHdr Msg) Kt)
    (F : Kt → S → Kt) (P : SidecarDef PSt PHdr S) (maxSkip maxStored : ℕ) {ΔFS ΔPCS : ℕ}
    (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) (q : ℕ)
    (hA : ∀ t T, (A.play t T).IsQueryBound q) :
    (tripleRatchetDeployedSide C R G D₀ F P maxSkip maxStored).idAdvantage ΔFS ΔPCS A ≤
      acdIDSideIntBound C R G (saltedAEAD D₀ F) deployedSideAD P id
          (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip maxStored ΔFS ΔPCS initP q A +
        (∑ b : Bool, CKA_Corrupt_Advantage C ΔFS ΔPCS (smcCKARed R G (saltedAEAD D₀ F) b
            (acdIDSideRed G deployedSideAD P maxSkip maxStored ΔFS ΔPCS A)) +
          ∑ b : Bool, PRFPRNG_Advantage R (smcRootRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS b initP
            (acdIDSideRed G deployedSideAD P maxSkip maxStored ΔFS ΔPCS A)) +
          (∑ i ∈ Finset.range q, PRG_Advantage G (fsCorrPRGRed G (saltedAEAD D₀ F) false i
              (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP
                (acdIDSideRed G deployedSideAD P maxSkip maxStored ΔFS ΔPCS A))) +
            ∑ i ∈ Finset.range q, PRG_Advantage G (fsCorrPRGRed G (saltedAEAD D₀ F) true i
              (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP
                (acdIDSideRed G deployedSideAD P maxSkip maxStored ΔFS ΔPCS A))) +
            (DualPRF_Left_Advantage F (saltedPRFRed D₀ (fsCorrAEADRed G (saltedAEAD D₀ F)
                (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP
                  (acdIDSideRed G deployedSideAD P maxSkip maxStored ΔFS ΔPCS A)))) +
              ∑ j ∈ Finset.range q, AEAD_CCA_Advantage D₀ (saltedAEADRed D₀
                (fsCorrAEADRed G (saltedAEAD D₀ F)
                  (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP
                    (acdIDSideRed G deployedSideAD P maxSkip maxStored ΔFS ΔPCS A))) j)))) :=
  acdIDHdrSideSM_idAdvantage_le_salt_int C hS hJ initP hinit hJi R G D₀ F deployedSideAD P
    maxSkip maxStored hFS hPCS A q hA

end Deployed

end CatCrypt.Crypto.Messaging

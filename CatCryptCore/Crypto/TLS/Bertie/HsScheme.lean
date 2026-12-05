/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquare
public import CatCryptCore.Crypto.KDFLazyEager

/-!
# The TLS 1.3 handshake as a scheme record

`HsScheme S W Tr VK SK Sig Sec Cs Ss` is the record of the four steps of a unilaterally
authenticated TLS 1.3 handshake with randomness as explicit inputs, over client states `Cs` and
server states `Ss`:
* `cHello sid c s x`: the ClientHello share of the client `c` of the session `sid` with the
  server `s` on the coins `x`, and the client state;
* `sRespond sid c s y sk vk X`: the server flight (share, Certificate, CertificateVerify,
  Finished) on the coins `y`, the signing key pair `(vk, sk)` and the client share `X`, and the
  server state, or `none` when the server aborts;
* `cFinish cs vk Y σ sf`: the client Finished and the session key, when the server flight
  `(Y, σ, sf)` verifies under the registered key `vk` of the peer, or `none`;
* `sFinish ss cfin`: the session key when the client Finished `cfin` verifies, or `none`;
together with the key generation of the signing keys and the key derivation that the adversary
queries.

`hsGame M` is the oracle game of the handshake `M` over the events `TOEv` and outputs `TOOut` of
core `TLSSquare`: the session records, corruption and the signing keys are handled as in
`realGameK`, the coins are drawn uniformly, and the cryptographic steps are those of `M`. The
model's algorithms `A` with the fixed key derivation `H` form the scheme `tlsHsOf A H`, and its
game accepts every adversary with the probability of `realGameK (fixedKDF H) A`
(`hsGame_tlsHsOf`).

`HsScheme.Sim M' M encC encS` says that `M'` computes the steps of `M` at the encodings `encC` of
client states and `encS` of server states. Simulating schemes have games that accept every
adversary with the same probability (`hsGame_sim`).

## Main definitions

* `HsScheme`, `HsScheme.Sim`: the scheme record and its simulation notion.
* `HsSt`, `hsGame`: the state and the oracle game of a scheme.
* `tlsKeys`, `tlsHsOf`: the model's algorithms with a fixed key derivation as a scheme.

## Main results

* `hsGame_tlsHsOf`: the game of `tlsHsOf A H` and `realGameK (fixedKDF H) A` accept every
  adversary with the same probability.
* `hsGame_sim`: the games of simulating schemes accept every adversary with the same
  probability.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.TLS.Bertie

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp fixedKDF)
open scoped ENNReal

/-! ## The scheme record -/

/-- **A TLS 1.3 handshake scheme** with ephemeral coins `S`, shares `W`, transcripts `Tr`,
verification and signing keys `VK`, `SK`, signatures `Sig`, stage values `Sec`, client states
`Cs` and server states `Ss`. In `cHello` and `sRespond` the first party is the client and the
second the server. -/
structure HsScheme (S W Tr VK SK Sig Sec Cs Ss : Type) where
  /-- The key generation of the signing keys. -/
  keyDist : PMF (VK × SK)
  /-- The key derivation queried by the adversary. -/
  kdf : TInp Tr W → Sec
  /-- ClientHello: the share and the client state on the coins. -/
  cHello : SessionId → PartyId → PartyId → S → W × Cs
  /-- The server flight and the server state on the coins, the signing key pair and the client
  share, or `none`. -/
  sRespond : SessionId → PartyId → PartyId → S → SK → VK → W →
    PMF (Option ((W × VK × Sig × Sec) × Ss))
  /-- The client Finished and the key on the peer's registered key and the server flight, or
  `none`. -/
  cFinish : Cs → VK → W → Sig → Sec → Option (Sec × TKey Sec)
  /-- The key of the server on the client Finished, or `none`. -/
  sFinish : Ss → Sec → Option (TKey Sec)

/-- **A simulation of handshake schemes.** `M'` simulates `M` at the encodings `encC` of client
states and `encS` of server states: the same key generation and key derivation, the encoded
results of `cHello` and `sRespond`, and the results of `cFinish` and `sFinish` at encoded
states. -/
structure HsScheme.Sim {S W Tr VK SK Sig Sec Cs Ss Cs' Ss' : Type}
    (M' : HsScheme S W Tr VK SK Sig Sec Cs' Ss') (M : HsScheme S W Tr VK SK Sig Sec Cs Ss)
    (encC : Cs → Cs') (encS : Ss → Ss') : Prop where
  /-- The same key generation. -/
  keyDist : M'.keyDist = M.keyDist
  /-- The same key derivation. -/
  kdf : M'.kdf = M.kdf
  /-- ClientHello at the encoding. -/
  cHello : ∀ sid c s x, M'.cHello sid c s x = Prod.map id encC (M.cHello sid c s x)
  /-- The server flight at the encoding. -/
  sRespond : ∀ sid c s y sk vk X, M'.sRespond sid c s y sk vk X =
    (M.sRespond sid c s y sk vk X).map (Option.map (Prod.map id encS))
  /-- The client completion at encoded states. -/
  cFinish : ∀ cs vk Y σ sf, M'.cFinish (encC cs) vk Y σ sf = M.cFinish cs vk Y σ sf
  /-- The server completion at encoded states. -/
  sFinish : ∀ ss cf, M'.sFinish (encS ss) cf = M.sFinish ss cf

/-! ## The game of a scheme -/

/-- The state of the game of a scheme: session records, corrupt parties and notices, the signing
key pair of each party once drawn, the coins of each client session and the state of each server
session that answered. -/
structure HsSt (S VK SK Sec Ss : Type) where
  /-- Session records, corrupt parties and notices. -/
  st : St (TKey Sec)
  /-- The signing key pair of a party, once drawn. -/
  lt : PartyId → Option (VK × SK)
  /-- The coins of a client session. -/
  eph : Inst → Option S
  /-- The state of a server session that answered. -/
  srv : Inst → Option Ss

section Game

variable {S W Tr VK SK Sig Sec Cs Ss : Type} [Fintype S] [Nonempty S]

/-- The state with the key `k` at the session `x`. -/
def hsSetKey (s : HsSt S VK SK Sec Ss) (x : Inst) (k : TKey Sec) : HsSt S VK SK Sec Ss :=
  { s with
    st := match s.st.recs x with
      | some r => setRec s.st x { r with key := some k }
      | none => s.st }

/-- Whether `corrupt pid` is refused, as `Pending` of core `TLSSquare`: a session of the notices
has a key, has `pid` as its party or its peer, and the session of its peer has no key. -/
def hsPending (s : HsSt S VK SK Sec Ss) (pid : PartyId) : Bool :=
  s.st.notices.any fun n =>
    match s.st.recs (n.sid, n.pid) with
    | some r => r.key.isSome && (n.pid == pid || r.peer == pid) &&
        (keyOf s.st (n.sid, r.peer)).isNone
    | none => false

/-- A step of the honest port. -/
noncomputable def hsHon (s : HsSt S VK SK Sec Ss) :
    HEv → PMF (HOut (TKey Sec) × HsSt S VK SK Sec Ss)
  | .newSession sid pid peer role =>
    if (s.st.recs (sid, pid)).isNone then
      PMF.pure (.ok, { s with st := addSession s.st (sid, pid) peer role })
    else PMF.pure (.ok, s)
  | .getKey sid pid => PMF.pure (.key (keyOf s.st (sid, pid)), s)

variable (M : HsScheme S W Tr VK SK Sig Sec Cs Ss)

/-- The signing key pair of the party `pid`, drawn by the key generation at its first use. -/
noncomputable def hsLtAt (s : HsSt S VK SK Sec Ss) (pid : PartyId) :
    PMF ((VK × SK) × HsSt S VK SK Sec Ss) :=
  match s.lt pid with
  | some l => PMF.pure (l, s)
  | none => M.keyDist.map fun l => (l, { s with lt := Function.update s.lt pid (some l) })

/-- `hello` at the client session `x`: the share of `cHello` on its coins, drawn at the first
`hello`. -/
noncomputable def hsHello (s : HsSt S VK SK Sec Ss) (x : Inst) :
    PMF (TOut W VK SK Sig Sec × HsSt S VK SK Sec Ss) :=
  match s.st.recs x with
  | some r =>
    if r.role = .initiator then
      match s.eph x with
      | some xs => PMF.pure (.share (some (M.cHello x.1 x.2 r.peer xs).1), s)
      | none => (PMF.uniformFintype S).map fun xs =>
          (.share (some (M.cHello x.1 x.2 r.peer xs).1),
            { s with eph := Function.update s.eph x (some xs) })
    else PMF.pure (.share none, s)
  | none => PMF.pure (.share none, s)

/-- `srvRecv` at the server session `x` on the client share `X`: the flight of `sRespond` on
fresh coins and the server's signing key pair; the server state is recorded. -/
noncomputable def hsSrvRecv (s : HsSt S VK SK Sec Ss) (x : Inst) (X : W) :
    PMF (TOut W VK SK Sig Sec × HsSt S VK SK Sec Ss) :=
  match s.st.recs x with
  | some r =>
    if r.role = .responder ∧ r.key.isNone ∧ (s.srv x).isNone then
      (hsLtAt M s x.2).bind fun l => (PMF.uniformFintype S).bind fun y =>
        (M.sRespond x.1 r.peer x.2 y l.1.2 l.1.1 X).map fun o =>
          match o with
          | some p => (.srvMsg (some p.1), { l.2 with srv := Function.update l.2.srv x (some p.2) })
          | none => (.srvMsg none, l.2)
    else PMF.pure (.srvMsg none, s)
  | none => PMF.pure (.srvMsg none, s)

/-- `cliRecv` at the client session `x` on the server flight `(Y, σ, sf)`: `cFinish` at the
client state of its coins and the registered key of its peer; on success the session completes
with the key and the answer is the client Finished. -/
noncomputable def hsCliRecv (s : HsSt S VK SK Sec Ss) (x : Inst) (Y : W) (σ : Sig) (sf : Sec) :
    PMF (TOut W VK SK Sig Sec × HsSt S VK SK Sec Ss) :=
  match s.st.recs x, s.eph x with
  | some r, some xs =>
    if r.role = .initiator ∧ r.key.isNone then
      (hsLtAt M s r.peer).map fun l =>
        match M.cFinish (M.cHello x.1 x.2 r.peer xs).2 l.1.1 Y σ sf with
        | some p => (.cliFin (some p.1), hsSetKey l.2 x p.2)
        | none => (.cliFin none, l.2)
    else PMF.pure (.cliFin none, s)
  | _, _ => PMF.pure (.cliFin none, s)

/-- `srvFin` at the server session `x` on the client Finished `cfin`: the session completes with
the key of `sFinish` at its state. -/
def hsSrvFin (s : HsSt S VK SK Sec Ss) (x : Inst) (cfin : Sec) : HsSt S VK SK Sec Ss :=
  match s.st.recs x, s.srv x with
  | some r, some ss =>
    if r.role = .responder ∧ r.key.isNone then
      match M.sFinish ss cfin with
      | some k => hsSetKey s x k
      | none => s
    else s
  | _, _ => s

/-- A step of the adversary port of the game of `M`. -/
noncomputable def hsAdv (s : HsSt S VK SK Sec Ss) :
    TEv W Tr Sig Sec → PMF (TOut W VK SK Sig Sec × HsSt S VK SK Sec Ss)
  | .idle => PMF.pure (.ack, s)
  | .poll => PMF.pure (.notice (pollStep s.st).2, { s with st := (pollStep s.st).1 })
  | .pub pid => (hsLtAt M s pid).map fun l => (.pub l.1.1, l.2)
  | .corrupt pid => if hsPending s pid then PMF.pure (.ack, s) else
      (hsLtAt M s pid).map fun l => (.secret l.1.2, { l.2 with st := corruptStep l.2.st pid })
  | .hello sid pid => hsHello M s (sid, pid)
  | .srvRecv sid pid X => hsSrvRecv M s (sid, pid) X
  | .cliRecv sid pid Y σ sf => hsCliRecv M s (sid, pid) Y σ sf
  | .srvFin sid pid cfin => PMF.pure (.ack, hsSrvFin M s (sid, pid) cfin)
  | .kdf x => PMF.pure (.hash (M.kdf x), s)

/-- **The oracle game of the handshake scheme `M`**: a trivial key, the honest port, and the
adversary port whose cryptographic steps are those of `M`. -/
noncomputable abbrev hsGame : KeyedGame (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) where
  Key := Unit
  State := HsSt S VK SK Sec Ss
  keyDist := PMF.pure ()
  oracle _ s
    | .inl h => (hsHon s h).map fun p => (.inl p.1, p.2)
    | .inr a => (hsAdv M s a).map fun p => (.inr p.1, p.2)
  init := ⟨initSt, fun _ => none, fun _ => none, fun _ => none⟩

end Game

/-! ## Transfer along a simulation -/

section Sim

variable {S W Tr VK SK Sig Sec Cs Ss Cs' Ss' : Type} [Fintype S] [Nonempty S]
  {M' : HsScheme S W Tr VK SK Sig Sec Cs' Ss'} {M : HsScheme S W Tr VK SK Sig Sec Cs Ss}
  {encC : Cs → Cs'} {encS : Ss → Ss'}

/-- The state with the server states encoded by `encS`. -/
def HsSt.enc {VK SK Sec : Type} (encS : Ss → Ss') (s : HsSt S VK SK Sec Ss) :
    HsSt S VK SK Sec Ss' :=
  ⟨s.st, s.lt, s.eph, fun x => (s.srv x).map encS⟩

omit [Fintype S] [Nonempty S] in
/-- The records of the encoded state, an unfolding lemma of `HsSt.enc`. -/
@[simp] theorem HsSt.enc_st (s : HsSt S VK SK Sec Ss) : (s.enc encS).st = s.st := rfl

omit [Fintype S] [Nonempty S] in
/-- The key pairs of the encoded state, an unfolding lemma of `HsSt.enc`. -/
@[simp] theorem HsSt.enc_lt (s : HsSt S VK SK Sec Ss) : (s.enc encS).lt = s.lt := rfl

omit [Fintype S] [Nonempty S] in
/-- The coins of the encoded state, an unfolding lemma of `HsSt.enc`. -/
@[simp] theorem HsSt.enc_eph (s : HsSt S VK SK Sec Ss) : (s.enc encS).eph = s.eph := rfl

omit [Fintype S] [Nonempty S] in
/-- The server states of the encoded state, an unfolding lemma of `HsSt.enc`. -/
@[simp] theorem HsSt.enc_srv (s : HsSt S VK SK Sec Ss) (x : Inst) :
    (s.enc encS).srv x = (s.srv x).map encS := rfl

omit [Fintype S] [Nonempty S] in
/-- The key pair of a party at the encoded state is the encoded key pair. -/
theorem hsLtAt_enc (h : M'.Sim M encC encS) (s : HsSt S VK SK Sec Ss) (p : PartyId) :
    hsLtAt M' (s.enc encS) p = (hsLtAt M s p).map fun l => (l.1, l.2.enc encS) := by
  unfold hsLtAt
  cases hl : s.lt p with
  | some l => simp [HsSt.enc, hl, PMF.pure_map]
  | none => simp [HsSt.enc, hl, h.keyDist, PMF.map_comp, Function.comp_def]

omit [Fintype S] [Nonempty S] in
/-- Setting a key commutes with the encoding of the server states. -/
theorem hsSetKey_enc (s : HsSt S VK SK Sec Ss) (x : Inst) (k : TKey Sec) :
    (hsSetKey s x k).enc encS = hsSetKey (s.enc encS) x k := by
  cases s; rfl

/-- A step of the adversary port of `M'` at the encoded state is the encoded step of `M`. -/
theorem hsAdv_enc (h : M'.Sim M encC encS) (s : HsSt S VK SK Sec Ss) (a : TEv W Tr Sig Sec) :
    hsAdv M' (s.enc encS) a = (hsAdv M s a).map fun p => (p.1, p.2.enc encS) := by
  cases a with
  | idle => simp [hsAdv, PMF.pure_map]
  | poll => simp [hsAdv, PMF.pure_map, HsSt.enc]
  | pub pid => simp [hsAdv, hsLtAt_enc h, PMF.map_comp, Function.comp_def]
  | corrupt pid =>
    simp only [hsAdv]
    have hp : hsPending (s.enc encS) pid = hsPending s pid := rfl
    rw [hp]
    split
    · simp [PMF.pure_map]
    · rw [hsLtAt_enc h]
      simp [PMF.map_comp, Function.comp_def, HsSt.enc]
  | hello sid pid =>
    obtain ⟨st, lt, eph, srv⟩ := s
    simp only [hsAdv, hsHello, HsSt.enc]
    rcases st.recs (sid, pid) with _ | r
    · simp [PMF.pure_map]
    · dsimp only
      split_ifs
      · rcases eph (sid, pid) with _ | xs
        · simp [PMF.map_comp, Function.comp_def, h.cHello]
        · simp [PMF.pure_map, h.cHello]
      · simp [PMF.pure_map]
  | srvRecv sid pid X =>
    simp only [hsAdv, hsSrvRecv, HsSt.enc_st, HsSt.enc_srv, Option.isNone_map]
    rcases s.st.recs (sid, pid) with _ | r
    · simp [PMF.pure_map]
    · dsimp only
      split_ifs
      · rw [hsLtAt_enc h]
        simp only [PMF.map_bind, PMF.bind_map, h.sRespond, PMF.map_comp]
        congr 1; funext l; simp only [Function.comp_apply]
        congr 1; funext y; congr 1; funext o
        rcases o with _ | p
        · rfl
        · simp only [Function.comp_apply, Option.map_some, Prod.map_fst, Prod.map_snd, id_eq]
          congr 1
          simp only [HsSt.enc, HsSt.mk.injEq, true_and]
          funext z
          by_cases hz : z = (sid, pid) <;> simp [hz]
      · simp [PMF.pure_map]
  | cliRecv sid pid Y σ sf =>
    simp only [hsAdv, hsCliRecv, HsSt.enc_st, HsSt.enc_eph]
    rcases s.st.recs (sid, pid) with _ | r
    · simp [PMF.pure_map]
    · rcases s.eph (sid, pid) with _ | xs
      · simp [PMF.pure_map]
      · dsimp only
        split_ifs
        · rw [hsLtAt_enc h]
          simp only [PMF.map_comp, h.cHello, Prod.map_snd, h.cFinish]
          congr 1; funext l
          simp only [Function.comp_apply]
          split <;> simp [*, hsSetKey_enc]
        · simp [PMF.pure_map]
  | srvFin sid pid cfin =>
    simp only [hsAdv, hsSrvFin, PMF.pure_map, HsSt.enc_st, HsSt.enc_srv]
    rcases s.st.recs (sid, pid) with _ | r
    · rfl
    · rcases s.srv (sid, pid) with _ | ss
      · rfl
      · dsimp only [Option.map_some]
        split_ifs
        · rw [h.sFinish]
          rcases M.sFinish ss cfin with _ | k
          · rfl
          · simp [hsSetKey_enc]
        · rfl
  | kdf x => simp [hsAdv, PMF.pure_map, h.kdf]

/-- **Transfer along a simulation.** When `M'` simulates `M`, the games of `M'` and `M` accept
every adversary with the same probability. -/
theorem hsGame_sim (h : M'.Sim M encC encS)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) Bool) :
    (hsGame M').accept B = (hsGame M).accept B := by
  refine (KeyedGame.accept_eq_of_kernel (hsGame M) (hsGame M') (fun _ => ())
    (by simp only [hsGame, PMF.pure_map]) (fun s => PMF.pure (HsSt.enc encS s)) (fun _ => True)
    rfl trivial (fun _ (s : HsSt S VK SK Sec Ss) q _ => ?_) (fun _ _ _ _ _ _ => trivial) B).symm
  simp only [PMF.pure_bind, PMF.pure_map]
  rcases q with e | a
  · cases e with
    | newSession sid pid peer role =>
      by_cases hr : s.st.recs (sid, pid) = none <;> simp [hsHon, hr, PMF.pure_map, HsSt.enc]
    | getKey sid pid => simp [hsHon, PMF.pure_map]
  · dsimp only
    simp only [hsAdv_enc h, PMF.map_comp]
    rw [PMF.bind_map]; rfl

end Sim

/-! ## The model's algorithms as a scheme -/

section Model

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]

/-- The key of a session with the key derivation `H` at the transcript `tSF` up to server
Finished, the (EC)DHE value `Z` and the client Finished `cf`: CATS, SATS and EMS at `tSF`, RMS at
the transcript up to client Finished. -/
def tlsKeys (A : TLSAlg S W Tr VK SK Sig Sec) (H : TInp Tr W → Sec) (tSF : Tr) (Z : W)
    (cf : Sec) : TKey Sec :=
  (H ⟨.cap, tSF, Z⟩, H ⟨.sap, tSF, Z⟩, H ⟨.exp, tSF, Z⟩, H ⟨.res, A.trCF tSF cf, Z⟩)

/-- **The model's algorithms `A` with the fixed key derivation `H` as a handshake scheme.** The
client state is the session, the parties and the ephemeral secret; the server state is the
transcript up to server Finished, the (EC)DHE value and the expected client Finished. -/
noncomputable def tlsHsOf (A : TLSAlg S W Tr VK SK Sig Sec) (H : TInp Tr W → Sec) :
    HsScheme S W Tr VK SK Sig Sec (SessionId × PartyId × PartyId × S) (Tr × W × Sec) where
  keyDist := A.sig.keyDist
  kdf := H
  cHello sid c s x := (A.pub x, (sid, c, s, x))
  sRespond sid c s y sk vk X :=
    (A.sig.sign sk (A.trCert (A.tr1 sid c s X (A.pub y)) vk)).map fun σ =>
      some ((A.pub y, vk, σ,
          H ⟨.sfin, A.trCV (A.trCert (A.tr1 sid c s X (A.pub y)) vk) σ, A.dh y X⟩),
        (A.trSF (A.trCV (A.trCert (A.tr1 sid c s X (A.pub y)) vk) σ)
            (H ⟨.sfin, A.trCV (A.trCert (A.tr1 sid c s X (A.pub y)) vk) σ, A.dh y X⟩),
          A.dh y X,
          H ⟨.cfin, A.trSF (A.trCV (A.trCert (A.tr1 sid c s X (A.pub y)) vk) σ)
            (H ⟨.sfin, A.trCV (A.trCert (A.tr1 sid c s X (A.pub y)) vk) σ, A.dh y X⟩),
            A.dh y X⟩))
  cFinish cs vk Y σ sf :=
    if A.sig.verify vk (A.trCert (A.tr1 cs.1 cs.2.1 cs.2.2.1 (A.pub cs.2.2.2) Y) vk) σ = true ∧
        sf = H ⟨.sfin, A.trCV (A.trCert (A.tr1 cs.1 cs.2.1 cs.2.2.1 (A.pub cs.2.2.2) Y) vk) σ,
          A.dh cs.2.2.2 Y⟩ then
      some (H ⟨.cfin, A.trSF (A.trCV (A.trCert (A.tr1 cs.1 cs.2.1 cs.2.2.1 (A.pub cs.2.2.2) Y)
          vk) σ) sf, A.dh cs.2.2.2 Y⟩,
        tlsKeys A H (A.trSF (A.trCV (A.trCert (A.tr1 cs.1 cs.2.1 cs.2.2.1 (A.pub cs.2.2.2) Y)
          vk) σ) sf) (A.dh cs.2.2.2 Y)
          (H ⟨.cfin, A.trSF (A.trCV (A.trCert (A.tr1 cs.1 cs.2.1 cs.2.2.1 (A.pub cs.2.2.2) Y)
            vk) σ) sf, A.dh cs.2.2.2 Y⟩))
    else none
  sFinish ss cfin := if cfin = ss.2.2 then some (tlsKeys A H ss.1 ss.2.1 ss.2.2) else none

/-- The state of the game of a scheme in a state of the real protocol: the transcripts signed
and the key-derivation state are dropped. -/
def toHs {T : Type} (s : TRStT S W Tr VK SK Sec T) : HsSt S VK SK Sec (Tr × W × Sec) :=
  ⟨s.st, s.lt, s.eph, s.srv⟩

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] in
/-- The records of `toHs s`, an unfolding lemma of `toHs`. -/
@[simp] theorem toHs_st {T : Type} (s : TRStT S W Tr VK SK Sec T) : (toHs s).st = s.st := rfl

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] in
/-- The coins of `toHs s`, an unfolding lemma of `toHs`. -/
@[simp] theorem toHs_eph {T : Type} (s : TRStT S W Tr VK SK Sec T) : (toHs s).eph = s.eph := rfl

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] in
/-- The server states of `toHs s`, an unfolding lemma of `toHs`. -/
@[simp] theorem toHs_srv {T : Type} (s : TRStT S W Tr VK SK Sec T) : (toHs s).srv = s.srv := rfl

variable (A : TLSAlg S W Tr VK SK Sig Sec) (H : TInp Tr W → Sec)

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [Fintype Sec] [Nonempty Sec] in
/-- The key pair of a party in the scheme's game is that of the real protocol. -/
theorem hsLtAt_toHs (s : TRStT S W Tr VK SK Sec Unit) (p : PartyId) :
    hsLtAt (tlsHsOf A H) (toHs s) p = (ltAt A s p).map fun l => (l.1, toHs l.2) := by
  unfold hsLtAt ltAt
  cases hl : s.lt p with
  | some l => simp [toHs, hl, PMF.pure_map]
  | none => simp [toHs, hl, tlsHsOf, PMF.map_comp, Function.comp_def]

omit [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- A step of the adversary port of the game of `tlsHsOf A H` is the step of the real protocol
with the key derivation `fixedKDF H`, with the state mapped by `toHs`. -/
theorem hsAdv_toHs (s : TRStT S W Tr VK SK Sec Unit) (a : TEv W Tr Sig Sec) :
    hsAdv (tlsHsOf A H) (toHs s) a =
      (realAdvK (fixedKDF H) A false s a).map fun p => (p.1, toHs p.2) := by
  cases a with
  | idle => simp [hsAdv, realAdvK, PMF.pure_map]
  | poll => simp [hsAdv, realAdvK, PMF.pure_map, toHs]
  | pub pid =>
    simp [hsAdv, realAdvK, hsLtAt_toHs, PMF.map_comp, Function.comp_def]
  | corrupt pid =>
    simp only [hsAdv, realAdvK, corruptK]
    have hp : hsPending (toHs s) pid = Pending s pid := rfl
    rw [hp]
    split
    · simp [PMF.pure_map]
    · rw [hsLtAt_toHs]
      simp [PMF.map_comp, Function.comp_def, toHs]
  | hello sid pid =>
    simp only [hsAdv, realAdvK, hsHello, helloStep, toHs_st, toHs_eph]
    rcases s.st.recs (sid, pid) with _ | r
    · simp [PMF.pure_map]
    · dsimp only
      split_ifs
      · rcases s.eph (sid, pid) with _ | xs
        · simp [PMF.map_comp, Function.comp_def, tlsHsOf, toHs]
        · simp [PMF.pure_map, tlsHsOf]
      · simp [PMF.pure_map]
  | srvRecv sid pid X =>
    simp only [hsAdv, realAdvK, hsSrvRecv, srvRecvK, toHs_st, toHs_srv]
    rcases s.st.recs (sid, pid) with _ | r
    · simp [PMF.pure_map]
    · dsimp only
      by_cases hc : r.role = .responder ∧ r.key.isNone = true ∧ (s.srv (sid, pid)).isNone = true
      · simp only [hc, and_self, ↓reduceIte]
        rw [hsLtAt_toHs]
        simp only [PMF.map_bind, PMF.bind_map, fixedKDF, PMF.pure_bind, PMF.pure_map, tlsHsOf,
          PMF.map_comp]
        congr 1
      · simp only [hc, ↓reduceIte, PMF.pure_map]
  | cliRecv sid pid Y σ sf =>
    simp only [hsAdv, realAdvK, hsCliRecv, cliCheckK, toHs_st, toHs_eph]
    rcases s.st.recs (sid, pid) with _ | r
    · simp [PMF.pure_map]
    · rcases s.eph (sid, pid) with _ | xs
      · simp [PMF.pure_map]
      · dsimp only
        split_ifs
        · rw [hsLtAt_toHs]
          simp only [PMF.map_bind, PMF.bind_bind, fixedKDF, PMF.pure_bind, PMF.pure_map,
            PMF.map_comp]
          rw [← PMF.bind_pure_comp]
          congr 1; funext l
          by_cases hv : A.sig.verify l.1.1 (A.trCert (A.tr1 sid pid r.peer (A.pub xs) Y) l.1.1) σ
              = true ∧ sf = H ⟨.sfin, A.trCV (A.trCert (A.tr1 sid pid r.peer (A.pub xs) Y) l.1.1) σ,
                A.dh xs Y⟩
          · simp [hv, tlsHsOf, keysK, PMF.pure_bind, PMF.pure_map, toHs, hsSetKey, setKey,
              tlsKeys]
            rfl
          · simp [hv, tlsHsOf, PMF.pure_bind, PMF.pure_map, toHs]
        · simp [PMF.pure_map]
  | srvFin sid pid cfin =>
    simp only [hsAdv, realAdvK, hsSrvFin, srvFinCheck, toHs_st, toHs_srv]
    rcases s.st.recs (sid, pid) with _ | r
    · simp [PMF.pure_map]
    · rcases s.srv (sid, pid) with _ | p
      · simp [PMF.pure_map]
      · dsimp only
        by_cases hr : r.role = .responder <;> by_cases hk : r.key = none <;>
          by_cases hf : cfin = p.2.2 <;>
          simp [hr, hk, hf, tlsHsOf, keysK, fixedKDF, PMF.pure_map, PMF.pure_bind, hsSetKey,
            setKey, toHs, tlsKeys]
        rfl
  | kdf x => simp [hsAdv, realAdvK, fixedKDF, tlsHsOf, PMF.pure_map, toHs]

omit [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- **The game of the model's scheme is the real game.** The game of `tlsHsOf A H` accepts every
adversary with the probability of the real game of `A` with the key derivation `fixedKDF H`. -/
theorem hsGame_tlsHsOf (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) Bool) :
    (hsGame (tlsHsOf A H)).accept B = (realGameK (fixedKDF H) A).accept B := by
  refine (KeyedGame.accept_eq_of_kernel (realGameK (fixedKDF H) A) (hsGame (tlsHsOf A H))
    (fun _ => ()) ?_ (fun s : TRStT S W Tr VK SK Sec Unit => PMF.pure (toHs s)) (fun _ => True)
    rfl trivial (fun _ (s : TRStT S W Tr VK SK Sec Unit) q _ => ?_)
    (fun _ _ _ _ _ _ => trivial) B).symm
  · simp [realGameK, gameK, PMF.pure_map]
  · unfold realGameK gameK
    simp only [PMF.pure_bind, PMF.pure_map]
    rcases q with e | a
    · cases e with
      | newSession sid pid peer role =>
        by_cases hr : s.st.recs (sid, pid) = none <;>
          simp [hsHon, realHonK, hr, fixedKDF, PMF.pure_map, toHs]
      | getKey sid pid => simp [hsHon, realHonK, PMF.pure_map, toHs]
    · dsimp only
      rw [hsAdv_toHs]
      simp only [PMF.map_comp]
      rw [PMF.bind_map]; rfl

end Model

end CatCrypt.Crypto.TLS.Bertie

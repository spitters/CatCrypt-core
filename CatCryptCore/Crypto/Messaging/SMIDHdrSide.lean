/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SMHdrSide
public import CatCryptCore.Crypto.Messaging.SMIDHdrACD

/-!
# The header-aware ACD construction with a sidecar, with immediate decryption

`acdIDHdrSideSM C R G D hdrAD P pub₀ pnOk maxSkip maxStored` is the header-aware ACD construction
`acdIDHdrSM` whose party state carries the state of a deterministic sidecar key schedule
`P : SidecarDef PSt PHdr S`. Its header is the pair of the ACD header and the sidecar header
`P.hdr y`, and its message key is the pair of the ACD message key and the salt of the sidecar. A
send from sidecar state `y` encrypts at the associated data `hdrAD ad (h, P.hdr y, (P.next y).2)`
in its own type `AD` and moves the sidecar to `(P.next y).1`; the key lookup pairs `acdIDRKey`
with `P.rkey`, so that a successful delivery advances the sidecar of the receiver; decryption
reads the salt from the key. The sidecar and the salt are carried in the state and the key, and no
encoding into the word type is needed.

## The reduction to `sm_corrupt_game`

In the game with decryption from the log, a delivery reads neither the message key nor the salt.
The reduction `acdIDSideRed` keeps the epoch counters, the bookkeeping, the cuts of the closed
receiving epochs (`acdCutStep`) and the sidecar states of both parties. It asks each send and
challenge of `sm_corrupt_game` at the associated data of the header computed from the
bookkeeping and the sidecar state of the sender, and it answers a delivery from the log, with the
success of the key lookup computed from the bookkeeping, the cuts and `P.rkey`, committing the
sidecar of the receiver on success. Both games are mapped to a common game over the states of the
reduction and the party states of the ACD construction (`acdIDSideMid`): the game with decryption
from the log by projecting the party states, under the invariant `ACDIDHdrInv` of the ACD part,
and `sm_corrupt_game` by forgetting the root output in transit, under `ACDInv`.

## Main definitions

* `acdIDHdrSideSM` — the construction
* `acdIDSideImpl`, `acdIDSideRed` — the simulator and the reduction to `sm_corrupt_game`

## Main results

* `smIDGame_logDec_acdIDHdrSide` — the game with decryption from the log is `sm_corrupt_game` at
  the reduction
* `acdIDHdrSideSM_idAdvantage_le` —
  `Adv_id(A) ≤ Adv_int(A) + Adv_sm_corrupt(acdIDSideRed A)`
* `acdIDHdrSideSM_idAdvantage_le_prim`, `acdIDHdrSideSM_idAdvantage_le_salt` — the bounds from
  CKA, PRF-PRNG, PRG and AEAD security, and at the salted AEAD `saltedAEAD D₀ F`
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open scoped ENNReal

/-! ## The construction -/

section Construction

variable {Sc Msg Key Rand RK Sa W Ct AD PSt PHdr S : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] {Kt : Type}
  [SampleableType Kt]

/-- **The header-aware ACD construction with a sidecar.** Both parties start with the states of
`acdIDHdrSM` and the initial sidecar states of `P`. At the sidecar state `y`, opening an epoch,
receiving and the corruption answer are those of `acdIDHdrSM` at the header layout
`sideHdrAD hdrAD P y` and keep `y`; sending is that of `acdIDHdrSM` and moves the sidecar to
`(P.next y).1`. The header is the ACD header with `P.hdr y`; the key lookup pairs `acdIDRKey`
with `P.rkey`; decryption under the key `(k, s)` reads the associated data
`hdrAD ad (h, hp, s)`. -/
noncomputable def acdIDHdrSideSM [Inhabited Msg] [DecidableEq Msg]
    (C : CKADef Sc Msg Key) [CKACoins C Rand] (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S) (pub₀ : Msg → Msg)
    (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool) (maxSkip maxStored : ℕ) :
    SMIDScheme (ACDIDSt Sc RK Sa Msg Kt × PSt) (Msg × ℕ) Rand W Ct
      (ACDIDLeak Sc RK Sa Msg Kt × PSt) (ACDHdr Msg × PHdr) (Kt × S) where
  init := SPComp.bind C.init fun i => SPComp.bind (SPComp.sample RK) fun rk =>
    SPComp.pure ((i.1, 0),
      (⟨⟨i.2.1, rk, none, none⟩, (pub₀ i.1, 0), 0, 0, 0, 0, [], []⟩, P.init.1),
      (⟨⟨i.2.2, rk, none, none⟩, (pub₀ i.1, 0), 0, 0, 0, 0, [], []⟩, P.init.2))
  ratchet x r :=
    ((((acdIDHdrSM C R G D (sideHdrAD hdrAD P x.2) pub₀ pnOk maxSkip maxStored).ratchet x.1
        r).1, x.2),
      ((acdIDHdrSM C R G D (sideHdrAD hdrAD P x.2) pub₀ pnOk maxSkip maxStored).ratchet x.1 r).2)
  recv x T :=
    ((acdIDHdrSM C R G D (sideHdrAD hdrAD P x.2) pub₀ pnOk maxSkip maxStored).recv x.1 T, x.2)
  send x m :=
    ((acdIDHdrSM C R G D (sideHdrAD hdrAD P x.2) pub₀ pnOk maxSkip maxStored).send x.1 m).map
      fun z => ((z.1, (P.next x.2).1), z.2)
  expose x :=
    ((acdIDHdrSM C R G D (sideHdrAD hdrAD P x.2) pub₀ pnOk maxSkip maxStored).expose x.1, x.2)
  idealCt := PMF.uniformFintype Ct
  hdr x := ((x.1.pubS, x.1.ns), P.hdr x.2)
  hdrPub h := h.1.1
  hdrPos h := h.1.2
  rkey x h :=
    match acdIDRKey G maxSkip maxStored x.1 h.1, P.rkey x.2 h.2 with
    | some a, some b => some ((a.1, b.1), (a.2, b.2))
    | _, _ => none
  decrypt k h a c := D.decrypt k.1 c (hdrAD a (h.1, h.2, k.2))

end Construction

/-! ## The reduction -/

section Red

variable {Sc Msg RK Sa W Ct AD PSt PHdr S Kt : Type} [Inhabited Msg] [DecidableEq Msg]

/-- The bookkeeping of the game with immediate decryption over the construction with a
sidecar. -/
abbrev ACDIDSideAux (W Msg Ct PHdr : Type) := SMIDAux W (Msg × ℕ) (ACDHdr Msg × PHdr) Ct

/-- The state of the simulator of the reduction: the epoch counters and the bookkeeping, the
cuts of the closed receiving epochs, and the sidecar states of the parties. -/
abbrev ACDIDSideSimSt (W Msg Ct PSt PHdr : Type) :=
  ((CKAGameSt Unit Unit × ACDIDSideAux W Msg Ct PHdr) × (CKAParty → ℕ → Option ℕ)) ×
    (CKAParty → PSt)

/-- The bookkeeping with the sidecar headers dropped. -/
def sideAuxProj (x : ACDIDSideAux W Msg Ct PHdr) : SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct :=
  x.map id Prod.fst id

/-- The ACD header of the next ciphertext of party `p`, computed from the bookkeeping `x` and
the epoch counters `sh`. -/
def acdIDSideHdr (x : ACDIDSideAux W Msg Ct PHdr) (sh : CKAGameSt Unit Unit) (p : CKAParty) :
    ACDHdr Msg :=
  (acdPubSAt id (sideAuxProj x).pubs (sh.t p) p, acdNs (sideAuxProj x).log (sh.t p) p)

/-- The associated data of the AEAD of a send of party `p`: the ACD header from the bookkeeping,
the sidecar header and the salt of the sidecar state of `p`. -/
def acdIDSideAD (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (x : ACDIDSideAux W Msg Ct PHdr) (sh : CKAGameSt Unit Unit) (sd : CKAParty → PSt)
    (p : CKAParty) : W → AD :=
  fun ad => hdrAD ad (acdIDSideHdr x sh p, P.hdr (sd p), (P.next (sd p)).2)

/-- The answer of the simulator to a query `q` of the corruption game answered by `a`: the
public value of an opened epoch with the count of the sending epoch, the corruption answer of
the view at the cuts completed by the sidecar state, and the header of the sender. -/
def acdIDSideAns (G : PRGDef Sa (Kt × Sa)) (maxSkip maxStored : ℕ) (P : SidecarDef PSt PHdr S)
    (σ : ACDIDSideSimSt W Msg Ct PSt PHdr) (q : SMQuery W)
    (a : SMSchemeAns Msg Ct (SMPartySt Sc RK Sa)) :
    SMSchemeAns (Msg × ℕ) ((ACDHdr Msg × PHdr) × Ct) (ACDIDLeak Sc RK Sa Msg Kt × PSt) :=
  (a.map (fun T => (T, acdNs (sideAuxProj σ.1.1.2).log (σ.1.1.1.t q.party) q.party)) id
      (fun b => ((acdIDViewAt G maxSkip maxStored (fun _ m => m) id σ.1.2).leak
        (sideAuxProj σ.1.1.2) σ.1.1.1 q.party b, σ.2 q.party))).withHdr
    (acdIDSideHdr σ.1.1.2 σ.1.1.1 q.party, P.hdr (σ.2 q.party))

/-- The answer and the next state of the simulator after a query `q` of the corruption game
answered by `a`: the counters step, the bookkeeping logs the answer, the cuts move by
`acdCutStep`, and the sidecar of the party steps by the answer. -/
def acdIDSidePost (G : PRGDef Sa (Kt × Sa)) (maxSkip maxStored : ℕ) (P : SidecarDef PSt PHdr S)
    (σ : ACDIDSideSimSt W Msg Ct PSt PHdr) (q : SMQuery W)
    (a : SMSchemeAns Msg Ct (SMPartySt Sc RK Sa)) :
    SMIDAns (Msg × ℕ) (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt) W ×
      ACDIDSideSimSt W Msg Ct PSt PHdr :=
  (.sm (acdIDSideAns G maxSkip maxStored P σ q a),
    (((ckaShadowStep σ.1.1.1 q,
        σ.1.1.2.upd (fun h => h.1.2) σ.1.1.1 q (acdIDSideAns G maxSkip maxStored P σ q a)),
      acdCutStep maxSkip maxStored (sideAuxProj σ.1.1.2) σ.1.1.1 q σ.1.2),
      Function.update σ.2 q.party (sideStep P (σ.2 q.party) a)))

variable [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr]

/-- The answer of the simulator to the delivery of the header `h`, the associated data `ad` and
the ciphertext `c` to party `p`: the plaintext of an undelivered matching log entry when the
delivery is safe, the key lookup of the view at the cuts succeeds and the sidecar lookup
`P.rkey` succeeds, with the matching entries marked delivered and the sidecar of `p` moved to
the state of the lookup; a rejection otherwise. -/
def acdIDSideDeliver (G : PRGDef Sa (Kt × Sa)) (maxSkip maxStored : ℕ)
    (P : SidecarDef PSt PHdr S) (ΔFS ΔPCS : ℕ) (σ : ACDIDSideSimSt W Msg Ct PSt PHdr)
    (p : CKAParty) (h : ACDHdr Msg × PHdr) (ad : W) (c : Ct) :
    Option W × ACDIDSideSimSt W Msg Ct PSt PHdr :=
  match σ.1.1.2.epochOf σ.1.1.1 p h.1.1 with
  | none => (none, σ)
  | some e =>
    if σ.1.1.2.safe ΔFS ΔPCS p e h.1.2 &&
        (acdIDViewAt (Sc := Sc) (RK := RK) G maxSkip maxStored (fun _ m => m) id σ.1.2).rkeyOk
          (sideAuxProj σ.1.1.2) σ.1.1.1 p h.1 then
      match σ.1.1.2.findEntry e h ad c, P.rkey (σ.2 p) h.2 with
      | some l, some y =>
        (some l.pt, (((σ.1.1.1, σ.1.1.2.mark e h ad c), σ.1.2), Function.update σ.2 p y.1))
      | _, _ => (none, σ)
    else (none, σ)

/-- **The simulator of the reduction.** A query of the corruption game that passes `smIDGate` is
asked of `sm_corrupt_game` at the associated data `acdIDSideAD` of its party, and its answer is
completed by `acdIDSidePost`; a delivery is answered from the log by `acdIDSideDeliver`. -/
def acdIDSideImpl (G : PRGDef Sa (Kt × Sa)) (hdrAD : W → ACDHdr Msg × PHdr × S → AD)
    (P : SidecarDef PSt PHdr S) (maxSkip maxStored ΔFS ΔPCS : ℕ)
    (σ : ACDIDSideSimSt W Msg Ct PSt PHdr) :
    SMIDQuery W (ACDHdr Msg × PHdr) Ct → OracleAdv (SMQuery W AD) (SMAns Sc Msg RK Sa Ct)
      (SMIDAns (Msg × ℕ) (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt) W ×
        ACDIDSideSimSt W Msg Ct PSt PHdr)
  | .sm q =>
    if smIDGate σ.1.1.2 σ.1.1.1 q then
      .query (q.mapAD (acdIDSideAD hdrAD P σ.1.1.2 σ.1.1.1 σ.2 q.party)) fun a =>
        .ret (acdIDSidePost G maxSkip maxStored P σ q a.toScheme)
    else .ret (.sm .none, σ)
  | .deliver p h ad c =>
    .ret (Prod.map SMIDAns.dec id
      (acdIDSideDeliver (Sc := Sc) (RK := RK) G maxSkip maxStored P ΔFS ΔPCS σ p h ad c))

/-- **The reduction to `sm_corrupt_game`**: the adversary that keeps the challenge epoch of `A`
and runs `A` against the simulator `acdIDSideImpl`, started at the public value `(T, 0)` of the
public value `T` of the initialisation, no cuts and the initial sidecar states. -/
def acdIDSideRed (G : PRGDef Sa (Kt × Sa)) (hdrAD : W → ACDHdr Msg × PHdr × S → AD)
    (P : SidecarDef PSt PHdr S) (maxSkip maxStored ΔFS ΔPCS : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) :
    SMCorruptAdv Sc Msg RK Sa W Ct AD where
  tStar := A.tStar
  play t T := (OracleAdv.simulate (acdIDSideImpl G hdrAD P maxSkip maxStored ΔFS ΔPCS)
    (A.play t (T, 0))
    (((CKAGameSt.init () () (), SMIDAux.init (T, 0)), fun _ _ => none), sideInit P)).bind
    fun r => .ret r.1

/-- The reduction keeps the query bound of `A`. -/
theorem acdIDSideRed_play_isQueryBound (G : PRGDef Sa (Kt × Sa))
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (maxSkip maxStored ΔFS ΔPCS : ℕ)
    {A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)}
    {q : ℕ} (hA : ∀ t T, (A.play t T).IsQueryBound q) (t : ℕ) (T : Msg) :
    ((acdIDSideRed G hdrAD P maxSkip maxStored ΔFS ΔPCS A).play t T).IsQueryBound q := by
  have himpl : ∀ (σ : ACDIDSideSimSt W Msg Ct PSt PHdr) (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct),
      (acdIDSideImpl (Sc := Sc) (RK := RK) (Kt := Kt) G hdrAD P maxSkip maxStored ΔFS ΔPCS
        σ d).IsQueryBound 1 := by
    intro σ d
    cases d with
    | sm q' =>
      simp only [acdIDSideImpl]
      split_ifs
      · exact fun _ => trivial
      · trivial
    | deliver => trivial
  simp only [acdIDSideRed]
  simpa using OracleAdv.isQueryBound_bind (n := 0) (f := fun x => OracleAdv.ret x.1)
    (OracleAdv.isQueryBound_simulate _ (fun _ => 1) himpl (hA t (T, 0)).isQueryBoundBy_one _)
    (fun _ => trivial)

/-- The cuts after the query `d` of the game with immediate decryption, from the bookkeeping `x`
and the epoch counters `sh`: `acdCutStep` after a query of the corruption game that passes
`smIDGate`, unchanged otherwise. -/
def acdIDSideCutStep (maxSkip maxStored : ℕ) (x : ACDIDSideAux W Msg Ct PHdr)
    (sh : CKAGameSt Unit Unit) :
    SMIDQuery W (ACDHdr Msg × PHdr) Ct → (CKAParty → ℕ → Option ℕ) → CKAParty → ℕ → Option ℕ
  | .sm q, γ => if smIDGate x sh q then acdCutStep maxSkip maxStored (sideAuxProj x) sh q γ else γ
  | .deliver _ _ _ _, γ => γ

/-- A state of the game with immediate decryption over the construction with a sidecar, with the
cuts as a ghost value. -/
abbrev ACDIDSideGameSt (Sc RK Sa Msg Kt W Ct PSt PHdr : Type) :=
  (SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt × PSt) (Msg × ℕ) × ACDIDSideAux W Msg Ct PHdr) ×
    (CKAParty → ℕ → Option ℕ)

/-- The state of the game over `acdIDHdrSM` of a state over the construction with a sidecar: the
sidecar states and the sidecar headers dropped. -/
def acdIDSideProj (s : SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt × PSt) (Msg × ℕ) ×
    ACDIDSideAux W Msg Ct PHdr) :
    SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt) (Msg × ℕ) × SMIDAux W (Msg × ℕ) (ACDHdr Msg) Ct :=
  (⟨⟨fun p => (s.1.ck.st p).1, s.1.ck.t, s.1.ck.msg⟩, s.1.done⟩, sideAuxProj s.2)

/-- The state of the simulator and the party states of the ACD construction that a state of the
game with immediate decryption corresponds to. -/
def acdIDSideEmb (s : ACDIDSideGameSt Sc RK Sa Msg Kt W Ct PSt PHdr) :
    ACDIDSideSimSt W Msg Ct PSt PHdr × SMSchemeSt (SMPartySt Sc RK Sa) Msg :=
  ((((ckaShadow s.1.1.ck, s.1.2), s.2), fun p => (s.1.1.ck.st p).2),
    ⟨⟨fun p => (s.1.1.ck.st p).1.base, s.1.1.ck.t, s.1.1.ck.msg.1⟩, s.1.1.done⟩)

omit [Inhabited Msg] [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr] in
/-- The gate of the game reads the bookkeeping through the projection that drops the sidecar
headers. -/
theorem smIDGate_sideAuxProj (x : ACDIDSideAux W Msg Ct PHdr) (sh : CKAGameSt Unit Unit)
    (q : SMQuery W) : smIDGate (sideAuxProj x) sh q = smIDGate x sh q := by
  cases q <;> simp [smIDGate, sideAuxProj, SMIDAux.storeClear_map]

omit [Inhabited Msg] in
/-- When the epochs and positions of the log are distinct and the position of each entry is
that of its header, an entry matches the epoch `e`, the ACD header `h.1`, the associated data
`ad` and the ciphertext `c` after the sidecar headers are dropped exactly when it matches with
the full header `h`, provided some entry of the log matches `h`. -/
theorem sideAux_isMatch_eq (x : ACDIDSideAux W Msg Ct PHdr) (e : ℕ) (h : ACDHdr Msg × PHdr)
    (ad : W) (c : Ct) (l : SMIDLogEntry W (ACDHdr Msg × PHdr) Ct) (hl : l ∈ x.log)
    (hm : l.isMatch e h ad c = true) (hnd : ((sideAuxProj x).log.map acdTag).Nodup)
    (hj : ∀ l ∈ (sideAuxProj x).log, l.j = l.hdr.2) :
    ∀ l' ∈ x.log, (l'.map Prod.fst id).isMatch e h.1 ad c = l'.isMatch e h ad c := by
  have hnd' : (x.log.map acdTag).Nodup := by
    grind [sideAuxProj, SMIDAux.map, List.map_map, Function.comp_def, acdTag, SMIDLogEntry.map]
  have hj' : ∀ l ∈ x.log, l.j = l.hdr.1.2 := by
    intro l hl
    simpa [SMIDLogEntry.map] using hj (l.map Prod.fst id)
      (by simp only [sideAuxProj, SMIDAux.map]; exact List.mem_map_of_mem hl)
  intro l' hl'
  by_cases hm' : (l'.map Prod.fst id).isMatch e h.1 ad c = true
  · have heq : l' = l := by
      refine List.inj_on_of_nodup_map hnd' hl' hl ?_
      simp only [SMIDLogEntry.isMatch, SMIDLogEntry.map, Bool.and_eq_true, Bool.not_eq_true',
        beq_iff_eq, decide_eq_true_eq] at hm hm'
      have h1 : l'.hdr.1 = h.1 := of_decide_eq_true hm'.1.1.2
      simp only [acdTag, hj' l' hl', hj' l hl, hm.1.1.1.2, hm'.1.1.1.2, hm.1.1.2, h1]
    rw [hm', heq, hm]
  · rw [Bool.not_eq_true] at hm'
    rw [hm']
    symm
    by_contra hc
    rw [Bool.not_eq_false] at hc
    simp only [SMIDLogEntry.isMatch, SMIDLogEntry.map, Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq, decide_eq_true_eq, Bool.and_eq_false_iff, Bool.not_eq_false',
      beq_eq_false_iff_ne] at hc hm'
    grind

omit [Inhabited Msg] in
/-- The entry found after the sidecar headers are dropped is the entry found with the full
header, under the hypotheses of `sideAux_isMatch_eq`. -/
theorem sideAux_findEntry (x : ACDIDSideAux W Msg Ct PHdr) (e : ℕ) (h : ACDHdr Msg × PHdr)
    (ad : W) (c : Ct) (l : SMIDLogEntry W (ACDHdr Msg × PHdr) Ct)
    (hl : x.findEntry e h ad c = some l) (hnd : ((sideAuxProj x).log.map acdTag).Nodup)
    (hj : ∀ l ∈ (sideAuxProj x).log, l.j = l.hdr.2) :
    (sideAuxProj x).findEntry e h.1 ad c = some (l.map Prod.fst id) := by
  have hc := sideAux_isMatch_eq x e h ad c l (List.mem_of_find?_eq_some hl) (List.find?_some hl)
    hnd hj
  simp only [SMIDAux.findEntry, sideAuxProj, SMIDAux.map, List.find?_map, Function.comp_def]
  rw [find?_congr_mem hc]
  simp only [SMIDAux.findEntry] at hl
  rw [hl]
  rfl

omit [Inhabited Msg] in
/-- Marking the entries delivered commutes with dropping the sidecar headers, under the
hypotheses of `sideAux_isMatch_eq`. -/
theorem sideAux_mark (x : ACDIDSideAux W Msg Ct PHdr) (e : ℕ) (h : ACDHdr Msg × PHdr)
    (ad : W) (c : Ct) (l : SMIDLogEntry W (ACDHdr Msg × PHdr) Ct)
    (hl : x.findEntry e h ad c = some l) (hnd : ((sideAuxProj x).log.map acdTag).Nodup)
    (hj : ∀ l ∈ (sideAuxProj x).log, l.j = l.hdr.2) :
    sideAuxProj (x.mark e h ad c) = (sideAuxProj x).mark e h.1 ad c := by
  have hc := sideAux_isMatch_eq x e h ad c l (List.mem_of_find?_eq_some hl) (List.find?_some hl)
    hnd hj
  simp only [SMIDAux.mark, sideAuxProj, SMIDAux.map, List.map_map, SMIDAux.mk.injEq, and_true]
  refine List.map_congr_left fun l' hl' => ?_
  simp only [Function.comp_apply, hc l' hl']
  split <;> rfl

end Red

/-! ## The game with decryption from the log is `sm_corrupt_game` at the reduction -/

section Aux

/-- Relabelling the corruption answer of an answer by two maps that agree on it. -/
theorem SMSchemeAns.map_congr_state {Pub Ct L Pub' Ct' L' : Type} (a : SMSchemeAns Pub Ct L)
    (f : Pub → Pub') (g : Ct → Ct') (l l' : L → L') (h : ∀ b, a = .state b → l b = l' b) :
    a.map f g l = a.map f g l' := by
  cases a <;> simp_all [SMSchemeAns.map]

/-- A corruption answer of the oracle of the corruption game over a scheme answers a corruption
of a party `p` and is the corruption answer of the scheme at the state of `p`. -/
theorem smSchemeOracle_state {St Pub Rand W Ct Leak : Type} [Fintype Rand] [Nonempty Rand]
    (M : SMScheme St Pub Rand W Ct Leak) (ΔFS ΔPCS t : ℕ) (ideal : Bool) (s : SMSchemeSt St Pub)
    (q : SMQuery W) :
    ∀ y ∈ (smSchemeOracle M ΔFS ΔPCS t ideal s q).support, ∀ b, y.1 = .state b →
      ∃ p, q = .corrupt p ∧ b = M.expose (s.ck.st p) := by
  intro y hy b hb
  cases q <;> simp only [smSchemeOracle] at hy <;> split_ifs at hy <;> (try split at hy) <;>
    simp only [PMF.support_bind, PMF.support_pure, PMF.support_uniformFintype, Set.mem_iUnion,
      Set.mem_singleton_iff, exists_prop] at hy <;> grind

end Aux

section Game

variable {Sc Msg Key Rand RK Sa W Ct AD PSt PHdr S : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [Inhabited Msg]
  [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr] {Kt : Type}
  [SampleableType Kt]

/-- The oracle of the game with decryption from the log over the construction with a sidecar,
extended by the cuts, which it updates by `acdIDSideCutStep` and never reads. -/
noncomputable def acdIDSideOracleG {K : Type}
    (M : SMIDScheme (ACDIDSt Sc RK Sa Msg Kt × PSt) (Msg × ℕ) Rand W Ct
      (ACDIDLeak Sc RK Sa Msg Kt × PSt) (ACDHdr Msg × PHdr) K)
    (maxSkip maxStored ΔFS ΔPCS t : ℕ) (idealC : Bool)
    (s : ACDIDSideGameSt Sc RK Sa Msg Kt W Ct PSt PHdr) (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) :
    PMF (SMIDAns (Msg × ℕ) (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt) W ×
      ACDIDSideGameSt Sc RK Sa Msg Kt W Ct PSt PHdr) :=
  (smIDOracleAt M ΔFS ΔPCS t idealC (fun _ => true) s.1 d).map fun z =>
    (z.1, (z.2, acdIDSideCutStep maxSkip maxStored s.1.2 (ckaShadow s.1.1.ck) d s.2))

/-- The common oracle of the two games: the simulator against the oracle of the corruption game
over `acdSMAD` at the associated data `acdIDSideAD` of the party of the query. -/
noncomputable def acdIDSideMid (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (hdrAD : W → ACDHdr Msg × PHdr × S → AD) (P : SidecarDef PSt PHdr S)
    (maxSkip maxStored ΔFS ΔPCS t : ℕ) (idealC : Bool)
    (z : ACDIDSideSimSt W Msg Ct PSt PHdr × SMSchemeSt (SMPartySt Sc RK Sa) Msg) :
    SMIDQuery W (ACDHdr Msg × PHdr) Ct →
      PMF (SMIDAns (Msg × ℕ) (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt) W ×
        (ACDIDSideSimSt W Msg Ct PSt PHdr × SMSchemeSt (SMPartySt Sc RK Sa) Msg))
  | .sm q =>
    if smIDGate z.1.1.1.2 z.1.1.1.1 q then
      (smSchemeOracle (acdSMAD C R G D fun _ => acdIDSideAD hdrAD P z.1.1.1.2 z.1.1.1.1 z.1.2
          q.party) ΔFS ΔPCS t idealC z.2 q).map fun y =>
        ((acdIDSidePost G maxSkip maxStored P z.1 q y.1).1,
          ((acdIDSidePost G maxSkip maxStored P z.1 q y.1).2, y.2))
    else PMF.pure (.sm .none, z)
  | .deliver p h ad c =>
    PMF.pure (SMIDAns.dec (acdIDSideDeliver (Sc := Sc) (RK := RK) G maxSkip maxStored P ΔFS ΔPCS
        z.1 p h ad c).1,
      ((acdIDSideDeliver (Sc := Sc) (RK := RK) G maxSkip maxStored P ΔFS ΔPCS z.1 p h ad c).2,
        z.2))

variable (C : CKADef Sc Msg Key) [CKACoins C Rand] (R : PRGDef (RK × Key) (RK × Sa))
  (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg × PHdr × S → AD)
  (P : SidecarDef PSt PHdr S) (maxSkip maxStored : ℕ)

omit [SampleableType Kt] in
/-- **The simulator against `sm_corrupt_game` is the common oracle.** Under `ACDInv`, each call
of the simulator against the oracle of `sm_corrupt_game`, with the root output in transit
forgotten, is the call of `acdIDSideMid`. -/
theorem acdIDSide_red_step {J : Sc → Sc → Prop} (ΔFS ΔPCS t : ℕ) (idealC : Bool)
    (z : ACDIDSideSimSt W Msg Ct PSt PHdr × SMSt Sc Msg RK Sa) (hz : ACDInv C R J z.2)
    (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) :
    (OracleAdv.simOracle (acdIDSideImpl (Kt := Kt) G hdrAD P maxSkip maxStored ΔFS ΔPCS)
        (smOracleOf C R G D ΔFS ΔPCS t idealC (realRoot R)) z d).map
        (fun y => (y.1, (y.2.1, y.2.2.toScheme))) =
      acdIDSideMid C R G D hdrAD P maxSkip maxStored ΔFS ΔPCS t idealC (z.1, z.2.toScheme) d := by
  obtain ⟨σ, s⟩ := z
  cases d with
  | sm q =>
    simp only [acdIDSideMid]
    by_cases hg : smIDGate σ.1.1.2 σ.1.1.1 q = true
    · simp only [OracleAdv.simOracle, acdIDSideImpl, hg, ite_true, OracleAdv.run_query,
        OracleAdv.run_ret, PMF.map_bind, PMF.pure_map]
      rw [← acdAD_step C R G D _ J ΔFS ΔPCS t idealC s hz q, PMF.map_comp, ← PMF.bind_pure_comp]
      rfl
    · simp [OracleAdv.simOracle, acdIDSideImpl, hg, OracleAdv.run_ret, PMF.pure_map]
  | deliver p h ad c =>
    simp [OracleAdv.simOracle, acdIDSideImpl, acdIDSideMid, OracleAdv.run_ret, PMF.pure_map]

omit [SampleableType Kt] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr] in
/-- **The oracle over the construction with a sidecar on the party states of the ACD
construction.** Each call of the oracle over `acdIDHdrSideSM`, with the party states projected to
the states of the ACD construction and the sidecar states, is the call of the oracle over
`acdSMAD` at the associated data of the header and the sidecar state of the party of the query,
with the public value completed by the count of the sending epoch, the corruption answer of the
construction, and the sidecar of the party stepped by the answer. -/
theorem smSchemeOracle_acdIDHdrSideSM_base (pub₀ : Msg → Msg)
    (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool) (ΔFS ΔPCS t : ℕ) (ideal : Bool)
    (s : SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt × PSt) (Msg × ℕ)) (q : SMQuery W) :
    (smSchemeOracle (acdIDHdrSideSM C R G D hdrAD P pub₀ pnOk maxSkip maxStored).toSMScheme
        ΔFS ΔPCS t ideal s q).map (fun y => (y.1,
          ((⟨⟨fun p => (y.2.ck.st p).1.base, y.2.ck.t, y.2.ck.msg.1⟩, y.2.done⟩ :
            SMSchemeSt (SMPartySt Sc RK Sa) Msg), fun p => (y.2.ck.st p).2))) =
      (smSchemeOracle (acdSMAD C R G D fun _ ad => hdrAD ad
          (((s.ck.st q.party).1.pubS, (s.ck.st q.party).1.ns), P.hdr (s.ck.st q.party).2,
            (P.next (s.ck.st q.party).2).2)) ΔFS ΔPCS t ideal
          ⟨⟨fun p => (s.ck.st p).1.base, s.ck.t, s.ck.msg.1⟩, s.done⟩ q).map fun y =>
        (y.1.map (fun T => (T, (s.ck.st q.party).1.ns)) id
          (fun _ => (acdIDHdrSideSM C R G D hdrAD P pub₀ pnOk maxSkip maxStored).expose
            (s.ck.st q.party)),
          (y.2, Function.update (fun p => (s.ck.st p).2) q.party
            (sideStep P (s.ck.st q.party).2 y.1))) := by
  have hu1 : ∀ (f : CKAParty → ACDIDSt Sc RK Sa Msg Kt × PSt) (p : CKAParty)
      (x : ACDIDSt Sc RK Sa Msg Kt × PSt),
      (fun r => (Function.update f p x r).1.base) =
        Function.update (fun r => (f r).1.base) p x.1.base := by
    intro f p x
    funext r
    by_cases hr : r = p
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  have hu2 : ∀ (f : CKAParty → ACDIDSt Sc RK Sa Msg Kt × PSt) (p : CKAParty)
      (x : ACDIDSt Sc RK Sa Msg Kt × PSt),
      (fun r => (Function.update f p x r).2) = Function.update (fun r => (f r).2) p x.2 := by
    intro f p x
    funext r
    by_cases hr : r = p
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  cases q with
  | ratchet p =>
    have hc : (⟨fun p => (s.ck.st p).1.base, s.ck.t, s.ck.msg.1⟩ :
        CKAGameSt (SMPartySt Sc RK Sa) Msg).canSend p = s.ck.canSend p := rfl
    simp only [smSchemeOracle, SMQuery.party, hc]
    split
    · simp only [PMF.map_bind, PMF.pure_map]
      refine congrArg _ (funext fun r => ?_)
      simp [SMSchemeAns.map, CKAGameSt.sent, hu1, hu2, sideStep, acdIDHdrSideSM, acdIDHdrSM,
        acdIDHdrBase, acdSMAD]
    · simp [PMF.pure_map, SMSchemeAns.map, sideStep]
  | recv p =>
    have hc : (⟨fun p => (s.ck.st p).1.base, s.ck.t, s.ck.msg.1⟩ :
        CKAGameSt (SMPartySt Sc RK Sa) Msg).canRecv p = s.ck.canRecv p := rfl
    simp only [smSchemeOracle, SMQuery.party, hc]
    split
    · simp [PMF.pure_map, SMSchemeAns.map, CKAGameSt.recvd, hu1, hu2, sideStep, acdIDHdrSideSM,
        acdIDHdrSM, acdIDHdrBase, acdSMAD]
    · simp [PMF.pure_map, SMSchemeAns.map, sideStep]
  | send p m =>
    simp only [smSchemeOracle, SMQuery.party]
    split_ifs with hc
    · cases hx : (s.ck.st p).1.base.snd <;>
        simp [hx, PMF.pure_map, SMSchemeAns.map, SMSchemeSt.upd, hu1, hu2, sideStep,
          acdIDHdrSideSM, acdIDHdrSM, acdIDHdrBase, acdSMAD, sideHdrAD]
    · simp [PMF.pure_map, SMSchemeAns.map, sideStep]
  | chall p m =>
    simp only [smSchemeOracle, SMQuery.party]
    by_cases hc : (!s.done && ckaSender (s.ck.t p) == p && s.ck.t p == t) = true
    · rw [ite_eq_left hc, ite_eq_left (show _ from hc)]
      cases hx : (s.ck.st p).1.base.snd <;> cases ideal <;>
        simp [hx, PMF.pure_map, PMF.map_bind, SMSchemeAns.map, SMSchemeSt.upd, hu1, hu2,
          sideStep, acdIDHdrSideSM, acdIDHdrSM, acdIDHdrBase, acdSMAD, sideHdrAD]
    · rw [ite_eq_right hc, ite_eq_right (show ¬ _ from hc)]
      simp [PMF.pure_map, SMSchemeAns.map, sideStep]
  | corrupt p =>
    have hc : ckaAllowCorr ΔFS ΔPCS t
        (⟨fun p => (s.ck.st p).1.base, s.ck.t, s.ck.msg.1⟩ :
          CKAGameSt (SMPartySt Sc RK Sa) Msg) p = ckaAllowCorr ΔFS ΔPCS t s.ck p := rfl
    simp only [smSchemeOracle, SMQuery.party, PMF.pure_map, hc]
    cases ckaAllowCorr ΔFS ΔPCS t s.ck p <;> simp [SMSchemeAns.map, sideStep]

omit [SampleableType Kt] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr] in
/-- **The oracle over the construction with a sidecar without the sidecar.** Each call of the
oracle over `acdIDHdrSideSM`, with the sidecar states dropped from the party states and the
corruption answers, is the call of the oracle over `acdIDHdrSM` at the header layout
`sideHdrAD hdrAD P y` of the sidecar state `y` of the party of the query. -/
theorem smSchemeOracle_acdIDHdrSideSM_drop (pub₀ : Msg → Msg)
    (pnOk : ACDIDSt Sc RK Sa Msg Kt → ℕ → Bool) (ΔFS ΔPCS t : ℕ) (ideal : Bool)
    (s : SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt × PSt) (Msg × ℕ)) (q : SMQuery W) :
    (smSchemeOracle (acdIDHdrSideSM C R G D hdrAD P pub₀ pnOk maxSkip maxStored).toSMScheme
        ΔFS ΔPCS t ideal s q).map (fun y => (y.1.map id id Prod.fst,
          (⟨⟨fun p => (y.2.ck.st p).1, y.2.ck.t, y.2.ck.msg⟩, y.2.done⟩ :
            SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt) (Msg × ℕ)))) =
      smSchemeOracle (acdIDHdrSM C R G D (sideHdrAD hdrAD P (s.ck.st q.party).2) pub₀ pnOk
          maxSkip maxStored).toSMScheme ΔFS ΔPCS t ideal
        ⟨⟨fun p => (s.ck.st p).1, s.ck.t, s.ck.msg⟩, s.done⟩ q := by
  have hu1 : ∀ (f : CKAParty → ACDIDSt Sc RK Sa Msg Kt × PSt) (p : CKAParty)
      (x : ACDIDSt Sc RK Sa Msg Kt × PSt),
      (fun r => (Function.update f p x r).1) = Function.update (fun r => (f r).1) p x.1 := by
    intro f p x
    funext r
    by_cases hr : r = p
    · subst hr; simp
    · simp [Function.update_of_ne hr]
  cases q with
  | ratchet p =>
    have hc : (⟨fun p => (s.ck.st p).1, s.ck.t, s.ck.msg⟩ :
        CKAGameSt (ACDIDSt Sc RK Sa Msg Kt) (Msg × ℕ)).canSend p = s.ck.canSend p := rfl
    simp only [smSchemeOracle, SMQuery.party, hc]
    split
    · simp only [PMF.map_bind, PMF.pure_map]
      refine congrArg _ (funext fun r => ?_)
      simp [SMSchemeAns.map, CKAGameSt.sent, hu1, acdIDHdrSideSM]
    · simp [PMF.pure_map, SMSchemeAns.map]
  | recv p =>
    have hc : (⟨fun p => (s.ck.st p).1, s.ck.t, s.ck.msg⟩ :
        CKAGameSt (ACDIDSt Sc RK Sa Msg Kt) (Msg × ℕ)).canRecv p = s.ck.canRecv p := rfl
    simp only [smSchemeOracle, SMQuery.party, hc]
    split
    · simp [PMF.pure_map, SMSchemeAns.map, CKAGameSt.recvd, hu1, acdIDHdrSideSM]
    · simp [PMF.pure_map, SMSchemeAns.map]
  | send p m =>
    simp only [smSchemeOracle, SMQuery.party]
    split_ifs with hc
    · cases hx : (acdIDHdrSM C R G D (sideHdrAD hdrAD P (s.ck.st p).2) pub₀ pnOk maxSkip
          maxStored).send (s.ck.st p).1 m <;>
        simp [hx, PMF.pure_map, SMSchemeAns.map, SMSchemeSt.upd, hu1, acdIDHdrSideSM]
    · simp [PMF.pure_map, SMSchemeAns.map]
  | chall p m =>
    simp only [smSchemeOracle, SMQuery.party]
    by_cases hc : (!s.done && ckaSender (s.ck.t p) == p && s.ck.t p == t) = true
    · rw [ite_eq_left hc, ite_eq_left (show _ from hc)]
      have hid : (acdIDHdrSM C R G D (sideHdrAD hdrAD P (s.ck.st p).2) pub₀ pnOk maxSkip
          maxStored).idealCt = PMF.uniformFintype Ct := rfl
      cases hx : (acdIDHdrSM C R G D (sideHdrAD hdrAD P (s.ck.st p).2) pub₀ pnOk maxSkip
          maxStored).send (s.ck.st p).1 m <;> cases ideal <;>
        simp [hx, hid, PMF.pure_map, PMF.map_bind, SMSchemeAns.map, SMSchemeSt.upd, hu1,
          acdIDHdrSideSM]
    · rw [ite_eq_right hc, ite_eq_right (show ¬ _ from hc)]
      simp [PMF.pure_map, SMSchemeAns.map]
  | corrupt p =>
    have hc : ckaAllowCorr ΔFS ΔPCS t
        (⟨fun p => (s.ck.st p).1, s.ck.t, s.ck.msg⟩ :
          CKAGameSt (ACDIDSt Sc RK Sa Msg Kt) (Msg × ℕ)) p = ckaAllowCorr ΔFS ΔPCS t s.ck p := rfl
    simp only [smSchemeOracle, SMQuery.party, PMF.pure_map, hc]
    cases ckaAllowCorr ΔFS ΔPCS t s.ck p <;> simp [SMSchemeAns.map, acdIDHdrSideSM]

omit [SampleableType Kt] [Fintype RK] [Nonempty RK] in
/-- The simulator against `sm_corrupt_game` keeps `ACDInv`. -/
theorem acdIDSide_red_inv {J : Sc → Sc → Prop} (hJ : CKACorrect C J) (ΔFS ΔPCS t : ℕ)
    (idealC : Bool) (z : ACDIDSideSimSt W Msg Ct PSt PHdr × SMSt Sc Msg RK Sa)
    (hz : ACDInv C R J z.2) (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) :
    ∀ x ∈ (OracleAdv.simOracle (acdIDSideImpl (Kt := Kt) G hdrAD P maxSkip maxStored ΔFS ΔPCS)
        (smOracleOf C R G D ΔFS ΔPCS t idealC (realRoot R)) z d).support, ACDInv C R J x.2.2 := by
  obtain ⟨σ, s⟩ := z
  intro x hx
  cases d with
  | sm q =>
    simp only [OracleAdv.simOracle, acdIDSideImpl] at hx
    split_ifs at hx
    · simp only [OracleAdv.run_query, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map,
        PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact acdInv_step C R G D hJ ΔFS ΔPCS t idealC s hz _ y hy
    · simp only [OracleAdv.run_ret, PMF.pure_map, PMF.support_pure,
        Set.mem_singleton_iff] at hx
      subst hx
      exact hz
  | deliver =>
    simp only [OracleAdv.simOracle, acdIDSideImpl, OracleAdv.run_ret, PMF.pure_map,
      PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact hz

/-- The invariant of the game with immediate decryption over the construction with a sidecar:
`ACDIDHdrInv` of the ACD part at the cuts. -/
abbrev ACDIDSideInv (G : PRGDef Sa (Kt × Sa)) (s : ACDIDSideGameSt Sc RK Sa Msg Kt W Ct PSt PHdr) :
    Prop :=
  ACDIDHdrInv G id s.2 (acdIDSideProj s.1)

omit [SampleableType Kt] in
/-- **The oracle with the cuts keeps the invariant.** -/
theorem acdIDSide_inv_step (ΔFS ΔPCS t : ℕ) (idealC : Bool)
    (s : ACDIDSideGameSt Sc RK Sa Msg Kt W Ct PSt PHdr) (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct)
    (hs : ACDIDSideInv G s) :
    ∀ z ∈ (acdIDSideOracleG (acdIDHdrSideSM C R G D hdrAD P id
      (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip maxStored) maxSkip maxStored ΔFS ΔPCS t
        idealC s d).support, ACDIDSideInv G z.2 := by
  obtain ⟨⟨s, x⟩, γ⟩ := s
  intro z hz
  simp only [acdIDSideOracleG, PMF.support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  cases d with
  | sm q =>
    simp only [smIDOracleAt] at hw
    by_cases hg : smIDGate x (ckaShadow s.ck) q = true
    · rw [ite_eq_left hg, PMF.support_map] at hw
      obtain ⟨y, hy, rfl⟩ := hw
      have hd := smSchemeOracle_acdIDHdrSideSM_drop C R G D hdrAD P maxSkip maxStored id
        (ACDIDSt.recvSkipOk maxSkip maxStored) ΔFS ΔPCS t idealC s q
      have hy' : (y.1.map id id Prod.fst,
          (⟨⟨fun p => (y.2.ck.st p).1, y.2.ck.t, y.2.ck.msg⟩, y.2.done⟩ :
            SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt) (Msg × ℕ))) ∈
          (smSchemeOracle (acdIDHdrSM C R G D (sideHdrAD hdrAD P (s.ck.st q.party).2) id
            (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip maxStored).toSMScheme ΔFS ΔPCS t
            idealC (acdIDSideProj (s, x)).1 q).support := by
        rw [acdIDSideProj, ← hd, PMF.support_map]
        exact ⟨y, hy, rfl⟩
      have hg' : smIDGate (acdIDSideProj (s, x)).2 (ckaShadow (acdIDSideProj (s, x)).1.ck) q =
          true := by
        rw [acdIDSideProj, smIDGate_sideAuxProj]
        exact hg
      have hI := acdIDHdr_inv_step_cut C R G D (sideHdrAD hdrAD P (s.ck.st q.party).2) id γ
        maxSkip maxStored (L₀ := SMHdrSt Sc RK Sa Msg) SMHdrSt.base ΔFS ΔPCS t idealC
        (acdIDSideProj (s, x)) (.sm q) hs _
        (by
          simp only [smIDOracleAt]
          rw [ite_eq_left hg', PMF.support_map]
          exact ⟨_, hy', rfl⟩)
      have hcut : acdIDSideCutStep maxSkip maxStored x (ckaShadow s.ck) (.sm q) γ =
          smIDStepG (acdIDViewG (Sc := Sc) (RK := RK) (Ct := Ct) G maxSkip maxStored id
            (SMHdrSt.base (Msg := Msg))) (acdIDSideProj (s, x)).2
            (ckaShadow (acdIDSideProj (s, x)).1.ck)
            (.sm q) γ := by
        simp only [acdIDSideCutStep, smIDStepG, hg, hg', ite_true]
        rfl
      dsimp only at hI ⊢
      rw [hcut]
      convert hI using 2
      · rfl
      change sideAuxProj (x.upd (fun h => h.1.2) (ckaShadow s.ck) q
          (y.1.withHdr (((s.ck.st q.party).1.pubS, (s.ck.st q.party).1.ns),
            P.hdr (s.ck.st q.party).2))) =
        (sideAuxProj x).upd (fun h => h.2) (ckaShadow s.ck) q
          ((y.1.map id id Prod.fst).withHdr ((s.ck.st q.party).1.pubS, (s.ck.st q.party).1.ns))
      rw [sideAuxProj, sideAuxProj,
        SMIDAux.upd_map id Prod.fst id Prod.fst (fun h : ACDHdr Msg × PHdr => h.1.2)
          (fun h : ACDHdr Msg => h.2) (fun _ => rfl),
        SMSchemeAns.withHdr_map]
    · rw [ite_eq_right hg] at hw
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hw
      subst hw
      simpa [acdIDSideCutStep, hg] using hs
  | deliver p h ad c =>
    simp only [smIDOracleAt, PMF.support_pure, Set.mem_singleton_iff] at hw
    subst hw
    change ACDIDHdrInv G id γ (acdIDSideProj (smIDDeliver (acdIDHdrSideSM C R G D hdrAD P id
      (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip maxStored) ΔFS ΔPCS (fun _ => true) (s, x)
        p h ad c).2)
    have hrkey : (acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored)
        maxSkip maxStored).rkey (s.ck.st p) h =
        match acdIDRKey G maxSkip maxStored (s.ck.st p).1 h.1, P.rkey (s.ck.st p).2 h.2 with
        | some a, some b => some ((a.1, b.1), (a.2, b.2))
        | _, _ => none := rfl
    have hpub : (acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored)
        maxSkip maxStored).hdrPub h = h.1.1 := rfl
    have hpos : (acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored)
        maxSkip maxStored).hdrPos h = h.1.2 := rfl
    simp only [smIDDeliver]
    rw [hrkey, hpub, hpos]
    cases he : x.epochOf (ckaShadow s.ck) p h.1.1 with
    | none => exact hs
    | some e =>
      dsimp only
      by_cases hsafe : x.safe ΔFS ΔPCS p e h.1.2 = true
      · rw [ite_eq_left hsafe]
        cases hf : x.findEntry e h ad c with
        | none =>
          cases acdIDRKey G maxSkip maxStored (s.ck.st p).1 h.1 <;>
            cases P.rkey (s.ck.st p).2 h.2 <;> exact hs
        | some l =>
          cases ha : acdIDRKey G maxSkip maxStored (s.ck.st p).1 h.1 with
          | none => exact hs
          | some a =>
            cases hb : P.rkey (s.ck.st p).2 h.2 with
            | none => exact hs
            | some b =>
              dsimp only
              simp only [ite_true, Option.map_some]
              have he' : (sideAuxProj x).epochOf (ckaShadow s.ck) p h.1.1 = some e := by
                rw [sideAuxProj, SMIDAux.epochOf_map id Prod.fst id x _ p _ _ (fun _ => Iff.rfl)]
                exact he
              have hf' := sideAux_findEntry x e h ad c l hf hs.log_nodup hs.log_j
              have hI := acdIDHdr_inv_mark G id γ maxSkip maxStored (acdIDSideProj (s, x)) hs p
                h.1 ad c e he' (l.map Prod.fst id) hf' a ha s.done
              convert hI using 1
              simp only [acdIDSideProj, SMSchemeSt.upd, Prod.mk.injEq]
              refine ⟨?_, sideAux_mark x e h ad c l hf hs.log_nodup hs.log_j⟩
              congr 2
              funext r
              by_cases hr : r = p
              · subst hr; simp
              · simp [Function.update_of_ne hr]
      · rw [ite_eq_right hsafe]
        exact hs

omit [SampleableType Kt] [Fintype Rand] [Nonempty Rand] in
/-- **The delivery from the log is the delivery of the simulator.** On a state of the invariant,
the delivery with decryption from the log over the construction with a sidecar, mapped by
`acdIDSideEmb` at the cuts, is the delivery `acdIDSideDeliver` of the simulator, which keeps the
party states of the ACD construction. -/
theorem acdIDSide_deliver_emb (ΔFS ΔPCS : ℕ) (s : ACDIDSideGameSt Sc RK Sa Msg Kt W Ct PSt PHdr)
    (hs : ACDIDSideInv G s) (p : CKAParty) (h : ACDHdr Msg × PHdr) (ad : W) (c : Ct) :
    Prod.map id (fun s' => acdIDSideEmb (s', s.2))
        (smIDDeliver (acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored)
          maxSkip maxStored) ΔFS ΔPCS (fun _ => true) s.1 p h ad c) =
      ((acdIDSideDeliver (Sc := Sc) (RK := RK) G maxSkip maxStored P ΔFS ΔPCS
          (acdIDSideEmb s).1 p h ad c).1,
        ((acdIDSideDeliver (Sc := Sc) (RK := RK) G maxSkip maxStored P ΔFS ΔPCS
          (acdIDSideEmb s).1 p h ad c).2, (acdIDSideEmb s).2)) := by
  obtain ⟨⟨s, x⟩, γ⟩ := s
  simp only [smIDDeliver, acdIDSideDeliver, acdIDSideEmb]
  have hpub : (acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip
      maxStored).hdrPub h = h.1.1 := rfl
  have hpos : (acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip
      maxStored).hdrPos h = h.1.2 := rfl
  have hrkey : (acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip
      maxStored).rkey (s.ck.st p) h =
      match acdIDRKey G maxSkip maxStored (s.ck.st p).1 h.1, P.rkey (s.ck.st p).2 h.2 with
      | some a, some b => some ((a.1, b.1), (a.2, b.2))
      | _, _ => none := rfl
  rw [hpub, hpos, hrkey]
  cases he : x.epochOf (ckaShadow s.ck) p h.1.1 with
  | none => rfl
  | some e =>
    dsimp only
    by_cases hsafe : x.safe ΔFS ΔPCS p e h.1.2 = true
    · cases hf : x.findEntry e h ad c with
      | none =>
        cases acdIDRKey G maxSkip maxStored (s.ck.st p).1 h.1 <;>
          cases P.rkey (s.ck.st p).2 h.2 <;> simp
      | some l =>
        have he' : (sideAuxProj x).epochOf (ckaShadow s.ck) p h.1.1 = some e := by
          rw [sideAuxProj, SMIDAux.epochOf_map id Prod.fst id x _ p _ _ (fun _ => Iff.rfl)]
          exact he
        have hf' : ((sideAuxProj x).findEntry e h.1 ad c).isSome := by
          have hl := List.find?_some hf
          have hm := List.mem_of_find?_eq_some hf
          simp only [SMIDAux.findEntry, sideAuxProj, SMIDAux.map, List.find?_map,
            Option.isSome_map]
          refine List.find?_isSome.2 ⟨l, hm, ?_⟩
          simp_all [SMIDLogEntry.isMatch, SMIDLogEntry.map]
        have hk : (acdIDRKey G maxSkip maxStored (s.ck.st p).1 h.1).isSome =
            (acdIDViewAt (Sc := Sc) (RK := RK) G maxSkip maxStored (fun _ m => m) id γ).rkeyOk
              (sideAuxProj x) (ckaShadow s.ck) p h.1 :=
          acdIDHdr_rkeyOk_eq G id γ maxSkip maxStored (fun _ m => m)
            (acdIDSideProj (s, x)) p h.1 e ad c hs he' hf'
        cases ha : acdIDRKey G maxSkip maxStored (s.ck.st p).1 h.1 with
        | none =>
          have hk' : (acdIDViewAt (Sc := Sc) (RK := RK) G maxSkip maxStored (fun _ m => m) id
              γ).rkeyOk (sideAuxProj x) (ckaShadow s.ck) p h.1 = false := by
            rw [← hk]
            simp [ha]
          simp [hk']
        | some a =>
          have hk' : (acdIDViewAt (Sc := Sc) (RK := RK) G maxSkip maxStored (fun _ m => m) id
              γ).rkeyOk (sideAuxProj x) (ckaShadow s.ck) p h.1 = true := by
            rw [← hk]
            simp [ha]
          have hab := acdIDRKey_base G maxSkip maxStored (s.ck.st p).1 h.1 a ha
          cases hb : P.rkey (s.ck.st p).2 h.2 with
          | none => simp [hsafe, hk']
          | some b =>
            simp only [hsafe, hk', Bool.and_true, ite_true, Option.map_some, Prod.map, id]
            simp only [SMSchemeSt.upd, Prod.mk.injEq, SMSchemeSt.mk.injEq, CKAGameSt.mk.injEq,
              and_true, true_and]
            refine ⟨⟨rfl, funext fun r => ?_⟩, funext fun r => ?_⟩ <;> by_cases hr : r = p <;>
              (try subst hr) <;> simp [Function.update_of_ne, *]
    · simp [hsafe]

omit [SampleableType Kt] in
/-- **The game with decryption from the log maps to the common oracle.** On a state of the
invariant, each call of the oracle with the cuts, mapped by `acdIDSideEmb`, is the call of
`acdIDSideMid`. -/
theorem acdIDSide_id_step (ΔFS ΔPCS t : ℕ) (idealC : Bool)
    (s : ACDIDSideGameSt Sc RK Sa Msg Kt W Ct PSt PHdr) (hs : ACDIDSideInv G s)
    (d : SMIDQuery W (ACDHdr Msg × PHdr) Ct) :
    (acdIDSideOracleG (acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored)
        maxSkip maxStored) maxSkip maxStored ΔFS ΔPCS t idealC s d).map
        (Prod.map id acdIDSideEmb) =
      acdIDSideMid C R G D hdrAD P maxSkip maxStored ΔFS ΔPCS t idealC (acdIDSideEmb s) d := by
  obtain ⟨⟨s, x⟩, γ⟩ := s
  cases d with
  | sm q =>
    by_cases hg : smIDGate x (ckaShadow s.ck) q = true
    · have hpS : (s.ck.st q.party).1.pubS =
          acdPubSAt id (sideAuxProj x).pubs (s.ck.t q.party) q.party := (hs.party q.party).pubS
      have hns : (s.ck.st q.party).1.ns = acdNs (sideAuxProj x).log (s.ck.t q.party) q.party :=
        (hs.party q.party).ns
      have hAD : (fun (_ : SMPartySt Sc RK Sa) ad => hdrAD ad
          (((s.ck.st q.party).1.pubS, (s.ck.st q.party).1.ns), P.hdr (s.ck.st q.party).2,
            (P.next (s.ck.st q.party).2).2)) =
          fun _ => acdIDSideAD hdrAD P x (ckaShadow s.ck) (fun r => (s.ck.st r).2) q.party := by
        funext _ ad
        simp only [acdIDSideAD, acdIDSideHdr, hpS, hns, ckaShadow_t]
      have hb := smSchemeOracle_acdIDHdrSideSM_base C R G D hdrAD P maxSkip maxStored id
        (ACDIDSt.recvSkipOk maxSkip maxStored) ΔFS ΔPCS t idealC s q
      rw [hAD] at hb
      have hL : (acdIDSideOracleG (acdIDHdrSideSM C R G D hdrAD P id
          (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip maxStored) maxSkip maxStored ΔFS ΔPCS t
          idealC ((s, x), γ) (.sm q)).map (Prod.map id acdIDSideEmb) =
          ((smSchemeOracle (acdIDHdrSideSM C R G D hdrAD P id
            (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip maxStored).toSMScheme ΔFS ΔPCS t idealC
            s q).map (fun y => (y.1,
              ((⟨⟨fun p => (y.2.ck.st p).1.base, y.2.ck.t, y.2.ck.msg.1⟩, y.2.done⟩ :
                SMSchemeSt (SMPartySt Sc RK Sa) Msg), fun p => (y.2.ck.st p).2)))).map
            (fun w => (SMIDAns.sm (w.1.withHdr (((s.ck.st q.party).1.pubS,
                (s.ck.st q.party).1.ns), P.hdr (s.ck.st q.party).2)),
              ((((ckaShadow w.2.1.ck, x.upd (fun h => h.1.2) (ckaShadow s.ck) q
                  (w.1.withHdr (((s.ck.st q.party).1.pubS, (s.ck.st q.party).1.ns),
                    P.hdr (s.ck.st q.party).2))),
                acdCutStep maxSkip maxStored (sideAuxProj x) (ckaShadow s.ck) q γ), w.2.2),
                w.2.1))) := by
        simp only [acdIDSideOracleG, smIDOracleAt, hg, ite_true, acdIDSideCutStep, PMF.map_comp]
        rfl
      rw [hL, hb, PMF.map_comp]
      simp only [acdIDSideMid, acdIDSideEmb, hg, ite_true]
      rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
      refine PMF.bind_congr_support _ _ _ fun y hy => ?_
      have hsh : ckaShadow y.2.ck = ckaShadowStep (ckaShadow s.ck) q :=
        smSchemeOracle_shadow _ ΔFS ΔPCS t idealC _ q y hy
      have hans : (y.1.map (fun T => (T, (s.ck.st q.party).1.ns)) id
            (fun _ => (acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored)
              maxSkip maxStored).expose (s.ck.st q.party))).withHdr
            (((s.ck.st q.party).1.pubS, (s.ck.st q.party).1.ns), P.hdr (s.ck.st q.party).2) =
          acdIDSideAns G maxSkip maxStored P (((ckaShadow s.ck, x), γ), fun p => (s.ck.st p).2)
            q y.1 := by
        simp only [acdIDSideAns, acdIDSideHdr, hpS, hns, ckaShadow_t]
        congr 1
        refine SMSchemeAns.map_congr_state _ _ _ _ _ fun b hb => ?_
        obtain ⟨p, rfl, rfl⟩ := smSchemeOracle_state _ ΔFS ΔPCS t idealC _ _ y hy b hb
        have hc : (sideAuxProj x).storeClear (ckaShadow s.ck) p = true := by
          rw [sideAuxProj, SMIDAux.storeClear_map]
          exact hg
        have he := acdIDHdr_expose (C := C) (R := R) (G := G) (DH := D)
          (hdrAD := sideHdrAD hdrAD P (s.ck.st p).2) (pub₀ := id)
          (pnOk := ACDIDSt.recvSkipOk maxSkip maxStored) (cut := γ) (maxSkip := maxSkip)
          (maxStored := maxStored) (msg := fun _ m => m) (s := acdIDSideProj (s, x)) (p := p) hs hc
        exact Prod.ext he rfl
      simp only [Function.comp_apply, acdIDSidePost, hans, hsh]
    · simp [acdIDSideOracleG, smIDOracleAt, hg, acdIDSideMid, acdIDSideEmb, acdIDSideCutStep,
        PMF.pure_map]
  | deliver p h ad c =>
    simp only [acdIDSideOracleG, smIDOracleAt, acdIDSideMid, acdIDSideCutStep, PMF.pure_map]
    congr 1
    have := acdIDSide_deliver_emb C R G D hdrAD P maxSkip maxStored ΔFS ΔPCS ((s, x), γ) hs p h
      ad c
    simp only [Prod.map] at this ⊢
    grind

omit [SampleableType Kt] in
/-- **The game with decryption from the log is `sm_corrupt_game` at the reduction.** For a CKA
`C` correct along `J`, with an initialisation that is the lift of `initP` and initial states
related by `J`, the game with immediate decryption and decryption from the log over the
construction with a sidecar, with the public values `id` and the skip check
`ACDIDSt.recvSkipOk`, against `A` is `sm_corrupt_game C R G D` against `acdIDSideRed A`. -/
theorem smIDGame_logDec_acdIDHdrSide {J : Sc → Sc → Prop} (hJ : CKACorrect C J)
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (ΔFS ΔPCS : ℕ) (idealC : Bool)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) :
    smIDGame (acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip
        maxStored) ΔFS ΔPCS idealC true A =
      sm_corrupt_game C R G D ΔFS ΔPCS idealC
        (acdIDSideRed G hdrAD P maxSkip maxStored ΔFS ΔPCS A) := by
  set M := acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip
    maxStored with hM
  have hI : M.init = SPComp.bind C.init fun i => SPComp.bind (SPComp.sample RK) fun rk =>
      SPComp.pure ((i.1, 0),
        (⟨⟨i.2.1, rk, none, none⟩, (i.1, 0), 0, 0, 0, 0, [], []⟩, P.init.1),
        (⟨⟨i.2.2, rk, none, none⟩, (i.1, 0), 0, 0, 0, 0, [], []⟩, P.init.2)) := rfl
  rw [sm_corrupt_game, sm_corrupt_gameOf_eq_liftPMF C initP hinit]
  simp only [smIDGame, smIDGameAt, hI, hinit, sample_eq_liftPMF, SPComp.bind_assoc,
    SPComp.pure_bind, liftPMF_bind_liftPMF]
  refine congrArg _ (congrArg _ (funext fun t => ?_))
  refine PMF.bind_congr_support _ _ _ fun i hi => congrArg _ (funext fun rk => ?_)
  simp only [acdIDSideRed]
  rw [OracleAdv.run_simulate_fst]
  set s₀ : SMSchemeSt (ACDIDSt Sc RK Sa Msg Kt × PSt) (Msg × ℕ) × ACDIDSideAux W Msg Ct PHdr :=
    (SMSchemeSt.init ((i.1, 0),
      (⟨⟨i.2.1, rk, none, none⟩, (i.1, 0), 0, 0, 0, 0, [], []⟩, P.init.1),
      (⟨⟨i.2.2, rk, none, none⟩, (i.1, 0), 0, 0, 0, 0, [], []⟩, P.init.2)),
      SMIDAux.init (i.1, 0)) with hs₀
  have h1 := OracleAdv.run_map_fst_of_map_state_inv
    (acdIDSideOracleG M maxSkip maxStored ΔFS ΔPCS t idealC)
    (smIDOracleAt M ΔFS ΔPCS t idealC fun _ => true) Prod.fst (fun _ => True)
    (fun _ _ _ _ _ => trivial)
    (fun s d _ => by simp only [acdIDSideOracleG, PMF.map_comp]; exact PMF.map_id _)
    (A.play t (i.1, 0)) (s₀, fun _ _ => none) trivial
  have hinv₀ : ACDIDSideInv G
      ((s₀, fun _ _ => none) : ACDIDSideGameSt Sc RK Sa Msg Kt W Ct PSt PHdr) := by
    have h := acdIDHdr_inv_init (W := W) (Ct := Ct) G id (fun _ _ => none)
      (i.1, (⟨i.2.1, rk, none, none⟩ : SMPartySt Sc RK Sa),
        (⟨i.2.2, rk, none, none⟩ : SMPartySt Sc RK Sa))
    convert h using 2
    · simp only [acdIDSideProj, hs₀, SMSchemeSt.init, CKAGameSt.init, SMSchemeSt.mk.injEq,
        CKAGameSt.mk.injEq, and_true]
      funext p
      cases p <;> rfl
    · simp [acdIDSideProj, hs₀, sideAuxProj]
  have h2 := OracleAdv.run_map_fst_of_map_state_inv
    (acdIDSideOracleG M maxSkip maxStored ΔFS ΔPCS t idealC)
    (acdIDSideMid C R G D hdrAD P maxSkip maxStored ΔFS ΔPCS t idealC) acdIDSideEmb
    (ACDIDSideInv G) (fun s d hs z hz => acdIDSide_inv_step C R G D hdrAD P maxSkip maxStored
      ΔFS ΔPCS t idealC s d hs z hz)
    (fun s d hs => acdIDSide_id_step C R G D hdrAD P maxSkip maxStored ΔFS ΔPCS t idealC s hs d)
    (A.play t (i.1, 0)) (s₀, fun _ _ => none) hinv₀
  have h3 := OracleAdv.run_map_fst_of_map_state_inv
    (OracleAdv.simOracle (acdIDSideImpl (Kt := Kt) G hdrAD P maxSkip maxStored ΔFS ΔPCS)
      (smOracleOf C R G D ΔFS ΔPCS t idealC (realRoot R)))
    (acdIDSideMid C R G D hdrAD P maxSkip maxStored ΔFS ΔPCS t idealC)
    (fun z => (z.1, z.2.toScheme)) (fun z => ACDInv C R J z.2)
    (fun z d hz => acdIDSide_red_inv C R G D hdrAD P maxSkip maxStored hJ ΔFS ΔPCS t idealC z hz d)
    (fun z d hz => acdIDSide_red_step C R G D hdrAD P maxSkip maxStored ΔFS ΔPCS t idealC z hz d)
    (A.play t (i.1, 0))
    ((((CKAGameSt.init () () (), SMIDAux.init (i.1, 0)), fun _ _ => none), sideInit P),
      smInit i rk) (acdInv_smInit C R i (hJi i hi) rk)
  have he : acdIDSideEmb ((s₀, fun _ _ => none) : ACDIDSideGameSt Sc RK Sa Msg Kt W Ct PSt PHdr) =
      ((((CKAGameSt.init () () (), SMIDAux.init (i.1, 0)), fun _ _ => none), sideInit P),
        (smInit (Sa := Sa) i rk).toScheme) := by
    simp only [acdIDSideEmb, hs₀, SMSchemeSt.init, ckaShadow_init, smInit, SMSt.toScheme]
    simp only [CKAGameSt.init, SMLoc.init, Prod.mk.injEq, SMSchemeSt.mk.injEq, CKAGameSt.mk.injEq,
      and_true, true_and]
    refine ⟨funext fun p => ?_, funext fun p => ?_⟩ <;> cases p <;> rfl
  rw [← h1, h2, he, ← h3]

omit [SampleableType Kt] in
/-- **Immediate decryption of the construction with a sidecar** from its integrity and
`sm_corrupt_game` at the reduction `acdIDSideRed`. -/
theorem acdIDHdrSideSM_idAdvantage_le {J : Sc → Sc → Prop} (hJ : CKACorrect C J)
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (ΔFS ΔPCS : ℕ)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) :
    (acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip
        maxStored).idAdvantage ΔFS ΔPCS A ≤
      (acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip
        maxStored).intAdvantage ΔFS ΔPCS A +
        SM_Corrupt_Advantage C R G D ΔFS ΔPCS
          (acdIDSideRed G hdrAD P maxSkip maxStored ΔFS ΔPCS A) := by
  unfold SMIDScheme.idAdvantage SMIDScheme.intAdvantage SM_Corrupt_Advantage
  rw [← smIDGame_logDec_acdIDHdrSide C R G D hdrAD P maxSkip maxStored hJ initP hinit hJi,
    ← smIDGame_logDec_acdIDHdrSide C R G D hdrAD P maxSkip maxStored hJ initP hinit hJi]
  exact advantage_triangle _ _ _

end Game

/-! ## The bounds from the primitives -/

section Prim

variable {Sc Msg Key Rand RK Sa W Ct AD PSt PHdr S : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [Fintype Key] [Nonempty Key]
  [Fintype Sa] [Nonempty Sa] [DecidableEq RK] [DecidableEq Key] [Inhabited Msg]
  [DecidableEq Msg] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr] {Kt : Type}
  [SampleableType Kt]

/-- **Immediate decryption of the construction with a sidecar from CKA, PRF-PRNG, PRG and AEAD
security.** For a CKA correct along `J` with a sound explicit-randomness sending algorithm,
`2 ≤ ΔFS`, `1 ≤ ΔPCS`, every sidecar `P` and an adversary `A` whose interactions ask at most
`q` queries, the advantage against `acdIDHdrSideSM` is at most its integrity advantage plus the
CKA and PRF-PRNG advantages of `smcCKARed` and `smcRootRed`, the PRG advantages of
`fsCorrPRGRed G D b i` for `i < q` and both bits `b`, and the AEAD advantage of
`fsCorrAEADRed G D`, all at the reduction `acdIDSideRed A`. -/
theorem acdIDHdrSideSM_idAdvantage_le_prim [DecidableEq AD] (C : CKADef Sc Msg Key)
    [CKACoins C Rand] (hS : CKACoins.Sound C) {J : Sc → Sc → Prop} (hJ : CKACorrect C J)
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt) (hdrAD : W → ACDHdr Msg × PHdr × S → AD)
    (P : SidecarDef PSt PHdr S) (maxSkip maxStored : ℕ) {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS)
    (hPCS : 1 ≤ ΔPCS)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) (q : ℕ)
    (hA : ∀ t T, (A.play t T).IsQueryBound q) :
    (acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip
        maxStored).idAdvantage ΔFS ΔPCS A ≤
      (acdIDHdrSideSM C R G D hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip
        maxStored).intAdvantage ΔFS ΔPCS A +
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
              (acdIDSideRed G hdrAD P maxSkip maxStored ΔFS ΔPCS A))))) := by
  refine (acdIDHdrSideSM_idAdvantage_le C R G D hdrAD P maxSkip maxStored hJ initP hinit hJi
    ΔFS ΔPCS A).trans ?_
  gcongr
  exact sm_corrupt_advantage_le_prim C hS initP hinit R G D hFS hPCS _ q
    (acdIDSideRed_play_isQueryBound G hdrAD P maxSkip maxStored ΔFS ΔPCS hA)

/-- **Immediate decryption of the construction with a sidecar under a salted key.** Under the
hypotheses of `acdIDHdrSideSM_idAdvantage_le_prim`, for the AEAD `saltedAEAD D₀ F` with
associated data `S × AD₀` and key type `Kt`, the AEAD term of the bound is at most the left
dual-PRF advantage of `F` against `saltedPRFRed` and the sum over `j < q` of the AEAD
advantages of `D₀` against `saltedAEADRed j`, both at the AEAD reduction
`fsCorrAEADRed G (saltedAEAD D₀ F)` of `smcFSRed` at the reduction `acdIDSideRed A`. -/
theorem acdIDHdrSideSM_idAdvantage_le_salt {AD₀ : Type} [DecidableEq S] [DecidableEq AD₀]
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
      (acdIDHdrSideSM C R G (saltedAEAD D₀ F) hdrAD P id (ACDIDSt.recvSkipOk maxSkip maxStored)
        maxSkip maxStored).intAdvantage ΔFS ΔPCS A +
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
                    (acdIDSideRed G hdrAD P maxSkip maxStored ΔFS ΔPCS A))) j)))) := by
  have hB := smcFSRed_isQueryBoundBy C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP _ q
    (acdIDSideRed_play_isQueryBound G hdrAD P maxSkip maxStored ΔFS ΔPCS hA)
  have hX := fsCorrAEADRed_isQueryBound G (saltedAEAD D₀ F) _ q hB
  have hI := OracleAdv.indexBound_of_isQueryBound querySalt hX ∅
  rw [Finset.card_empty, zero_add] at hI
  refine (acdIDHdrSideSM_idAdvantage_le_prim C hS hJ initP hinit hJi R G _ hdrAD P maxSkip
    maxStored hFS hPCS A q hA).trans ?_
  gcongr
  exact saltedAEAD_advantage_le D₀ F _ q hI

end Prim

end CatCrypt.Crypto.Messaging

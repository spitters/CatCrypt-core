/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SCKA

/-!
# The ML-KEM Braid as a sparse continuous key agreement

The ML-KEM Braid of the Signal post-quantum ratchet SPQR (Signal, "The ML-KEM Braid Protocol"),
a variant of the opportunistic unidirectional KEM-based SCKA of Auerbach, Dodis, Jost, Katsumata
and Schmidt (USENIX Security 2025, §4.1), over three abstractions.

* `IncrKEM` — an incremental KEM: key generation outputs a decapsulation key, a header and an
  encapsulation-key vector; `encaps1` on the header gives the first ciphertext, an encapsulation
  state and the shared secret; `encaps2` on that state and the vector gives the second
  ciphertext. `IncrKEM.SplitLaw` states that `encaps1` followed by `encaps2` is the full
  encapsulation on header and vector, and `IncrKEM.Correct` is perfect correctness of the full
  KEM.
* `ErasureCode` — chunks `encode d i` indexed by `i < width`, and a decoder that recovers `d`
  from any `need` chunks with distinct indices.
* `mlkemBraid K E kdf` — the Braid as an `SCKADef`. The party generating keys in an epoch
  (states `keysUnsampled`, `keysSampled`, `headerSent`, `ct1Received`, `ekSentCt1Received`)
  sends the header in chunks, then the encapsulation-key vector, acknowledging the first
  ciphertext; the encapsulating party (states `noHeaderReceived`, `headerReceived`,
  `ct1Sampled`, `ct1Acknowledged`, `ekReceivedCt1Sampled`, `ct2Sampled`) outputs the epoch key
  `kdf ss e` at its `encaps1` step, before the vector has arrived, and sends the two
  ciphertexts in chunks. The generating party outputs the key when the second ciphertext is
  decoded, and the roles swap for the next epoch. Every message carries its epoch `e`, and its
  `t_snd` is `e - 1`.
* `mlkemBraid_correct` — under the split law, KEM correctness and the decoding law of the
  erasure code, the Braid satisfies `SCKADef.Correct`: every schedule of sends and deliveries
  (any order, any repetitions, any losses) keeps every assertion of the SCKA runs.

The proof is an induction over the runs with the invariant `BraidInv`: the key lists of both
parties are prefixes of one key sequence, the two states form one of the pairs of `BraidPair`,
and every recorded message satisfies `BraidMsgOk` against the current states of its sender and
receiver.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

/-! ## Incremental KEM and erasure code -/

/-- An incremental KEM with key-generation coins `KC`, encapsulation coins `EC`, decapsulation
keys `DK`, encapsulation states `ES`, shared secrets `SS` and wire values `W` (header,
encapsulation-key vector, ciphertexts). -/
structure IncrKEM (KC EC DK ES SS W : Type) where
  /-- The distribution of key-generation coins. -/
  kgCoins : PMF KC
  /-- The distribution of encapsulation coins. -/
  encCoins : PMF EC
  /-- Key generation: decapsulation key, header and encapsulation-key vector. -/
  keyGen : KC → DK × W × W
  /-- Full encapsulation on header and vector: first and second ciphertext, shared secret. -/
  encaps : W → W → EC → W × W × SS
  /-- `Encaps1` on the header: first ciphertext, encapsulation state, shared secret. -/
  encaps1 : W → EC → W × ES × SS
  /-- `Encaps2` on the encapsulation state and the vector: the second ciphertext. -/
  encaps2 : ES → W → W
  /-- Decapsulation of the two ciphertexts. -/
  decaps : DK → W → W → SS

namespace IncrKEM

variable {KC EC DK ES SS W : Type} (K : IncrKEM KC EC DK ES SS W)

/-- The split law: `encaps1` on the header followed by `encaps2` on the vector is `encaps`. -/
def SplitLaw : Prop :=
  ∀ (hdr ekv : W) (r : EC),
    K.encaps hdr ekv r =
      ((K.encaps1 hdr r).1, K.encaps2 (K.encaps1 hdr r).2.1 ekv, (K.encaps1 hdr r).2.2)

/-- Perfect correctness of the full KEM. -/
def Correct : Prop :=
  ∀ (rk : KC) (r : EC),
    K.decaps (K.keyGen rk).1 (K.encaps (K.keyGen rk).2.1 (K.keyGen rk).2.2 r).1
      (K.encaps (K.keyGen rk).2.1 (K.keyGen rk).2.2 r).2.1 =
      (K.encaps (K.keyGen rk).2.1 (K.keyGen rk).2.2 r).2.2

/-- Correctness of the incremental encapsulation, from the split law and KEM correctness. -/
theorem decaps_encaps2 (hs : K.SplitLaw) (hc : K.Correct) (rk : KC) (r : EC) :
    K.decaps (K.keyGen rk).1 (K.encaps1 (K.keyGen rk).2.1 r).1
      (K.encaps2 (K.encaps1 (K.keyGen rk).2.1 r).2.1 (K.keyGen rk).2.2) =
      (K.encaps1 (K.keyGen rk).2.1 r).2.2 := by
  have h := hc rk r
  rw [hs] at h
  exact h

end IncrKEM

/-- An erasure code for data `D` with chunks `Ch`: chunk `i < width` of `d` is `encode d i`,
and `decode` recovers `d` from any `need` chunks with distinct indices. -/
structure ErasureCode (D Ch : Type) where
  /-- The number of chunks that suffice for decoding. -/
  need : ℕ
  /-- The number of chunk indices. -/
  width : ℕ
  /-- There is at least one chunk index. -/
  width_pos : 0 < width
  /-- The chunk of index `i`. -/
  encode : D → ℕ → Ch
  /-- Decoding from indexed chunks. -/
  decode : List (ℕ × Ch) → D
  /-- Decoding law: `need` or more correct chunks with distinct indices decode to the data. -/
  decode_encode : ∀ (d : D) (l : List (ℕ × Ch)), (l.map Prod.fst).Nodup → need ≤ l.length →
    (∀ x ∈ l, x.1 < width ∧ x.2 = encode d x.1) → decode l = d

/-! ## Messages and states -/

/-- The kinds of chunked payloads: header, encapsulation-key vector, the vector with an
acknowledgement of the first ciphertext, first and second ciphertext. -/
inductive BraidKind
  /-- A header chunk. -/
  | hdr
  /-- An encapsulation-key-vector chunk. -/
  | ek
  /-- An encapsulation-key-vector chunk acknowledging the first ciphertext. -/
  | ekAck
  /-- A chunk of the first ciphertext. -/
  | ct1
  /-- A chunk of the second ciphertext. -/
  | ct2
  deriving DecidableEq

/-- The body of a Braid message: empty, or a chunk of index `i`. -/
inductive BraidBody (Ch : Type)
  /-- No payload. -/
  | none
  /-- The chunk `c` of index `i` of a payload of kind `k`. -/
  | chunk (k : BraidKind) (i : ℕ) (c : Ch)
  deriving DecidableEq, Inhabited

/-- A Braid message: its epoch and its body. -/
structure BraidMsg (Ch : Type) where
  /-- The epoch of the sender. -/
  epoch : ℕ
  /-- The body. -/
  body : BraidBody Ch
  deriving DecidableEq, Inhabited

/-- The eleven states of the Braid, each at its epoch `e`. Counters `k` index the next chunk
to send; `dec` holds the chunks received of the payload being decoded. -/
inductive BraidState (DK ES W Ch : Type)
  /-- Key generator, before sampling. -/
  | keysUnsampled (e : ℕ)
  /-- Key generator, keys sampled, sending the header. -/
  | keysSampled (e : ℕ) (dk : DK) (hdr ekv : W) (k : ℕ)
  /-- Key generator, header received by the peer, sending the vector, decoding `ct1`. -/
  | headerSent (e : ℕ) (dk : DK) (ekv : W) (k : ℕ) (dec : List (ℕ × Ch))
  /-- Key generator, `ct1` decoded. -/
  | ct1Received (e : ℕ) (dk : DK) (ekv ct1 : W) (k : ℕ)
  /-- Key generator, `ct1` acknowledged, decoding `ct2`. -/
  | ekSentCt1Received (e : ℕ) (dk : DK) (ekv ct1 : W) (k : ℕ) (dec : List (ℕ × Ch))
  /-- Encapsulator, decoding the header. -/
  | noHeaderReceived (e : ℕ) (dec : List (ℕ × Ch))
  /-- Encapsulator, header decoded. -/
  | headerReceived (e : ℕ) (hdr : W)
  /-- Encapsulator, `encaps1` done, sending `ct1`, decoding the vector. -/
  | ct1Sampled (e : ℕ) (ct1 : W) (es : ES) (k : ℕ) (dec : List (ℕ × Ch))
  /-- Encapsulator, `ct1` acknowledged, decoding the vector. -/
  | ct1Acknowledged (e : ℕ) (es : ES) (dec : List (ℕ × Ch))
  /-- Encapsulator, vector decoded, sending `ct1` until acknowledged. -/
  | ekReceivedCt1Sampled (e : ℕ) (ct1 : W) (es : ES) (k : ℕ) (ekv : W)
  /-- Encapsulator, `encaps2` done, sending `ct2`. -/
  | ct2Sampled (e : ℕ) (ct2 : W) (k : ℕ)
  deriving DecidableEq, Inhabited

variable {KC EC DK ES SS W Ch Key : Type}

namespace BraidState

/-- The epoch of a state. -/
def ep : BraidState DK ES W Ch → ℕ
  | .keysUnsampled e | .keysSampled e .. | .headerSent e .. | .ct1Received e ..
  | .ekSentCt1Received e .. | .noHeaderReceived e .. | .headerReceived e ..
  | .ct1Sampled e .. | .ct1Acknowledged e .. | .ekReceivedCt1Sampled e ..
  | .ct2Sampled e .. => e

/-- The number of epoch keys output in a state: the encapsulator has the key of its epoch
from `ct1Sampled` on. -/
def nk : BraidState DK ES W Ch → ℕ
  | .ct1Sampled e .. | .ct1Acknowledged e .. | .ekReceivedCt1Sampled e ..
  | .ct2Sampled e .. => e
  | .keysUnsampled e | .keysSampled e .. | .headerSent e .. | .ct1Received e ..
  | .ekSentCt1Received e .. | .noHeaderReceived e .. | .headerReceived e .. => e - 1

/-- The vulnerable epoch set: the current epoch while the decapsulation key or the
encapsulation state is held. -/
def vuln : BraidState DK ES W Ch → Finset ℕ
  | .keysSampled e .. | .headerSent e .. | .ct1Received e .. | .ekSentCt1Received e ..
  | .ct1Sampled e .. | .ct1Acknowledged e .. | .ekReceivedCt1Sampled e .. => {e}
  | _ => ∅

end BraidState

open BraidState

/-- The message carrying chunk `k mod width` of the payload `p` of kind `kd` at epoch `e`. -/
def chunkMsg (E : ErasureCode W Ch) (e : ℕ) (kd : BraidKind) (p : W) (k : ℕ) : BraidMsg Ch :=
  ⟨e, .chunk kd (k % E.width) (E.encode p (k % E.width))⟩

/-- Adding a received chunk to a decoder, unless its index is already present. -/
def addChunk (dec : List (ℕ × Ch)) (i : ℕ) (c : Ch) : List (ℕ × Ch) :=
  if i ∈ dec.map Prod.fst then dec else dec ++ [(i, c)]

section Machine

variable (K : IncrKEM KC EC DK ES SS W) (E : ErasureCode W Ch) (kdf : SS → ℕ → Key)

/-- `Send` of the Braid on coins for key generation and encapsulation: the key output, the
message, `t_snd` and the next state. -/
def braidSend (s : BraidState DK ES W Ch) (r : KC × EC) :
    Option (ℕ × Key) × BraidMsg Ch × ℕ × BraidState DK ES W Ch :=
  match s with
  | .keysUnsampled e =>
    (none, chunkMsg E e .hdr (K.keyGen r.1).2.1 0, e - 1,
      .keysSampled e (K.keyGen r.1).1 (K.keyGen r.1).2.1 (K.keyGen r.1).2.2 1)
  | .keysSampled e dk h ekv k =>
    (none, chunkMsg E e .hdr h k, e - 1, .keysSampled e dk h ekv (k + 1))
  | .headerSent e dk ekv k dec =>
    (none, chunkMsg E e .ek ekv k, e - 1, .headerSent e dk ekv (k + 1) dec)
  | .ct1Received e dk ekv ct1 k =>
    (none, chunkMsg E e .ekAck ekv k, e - 1, .ekSentCt1Received e dk ekv ct1 (k + 1) [])
  | .ekSentCt1Received e dk ekv ct1 k dec =>
    (none, chunkMsg E e .ekAck ekv k, e - 1, .ekSentCt1Received e dk ekv ct1 (k + 1) dec)
  | .noHeaderReceived e dec => (none, ⟨e, .none⟩, e - 1, .noHeaderReceived e dec)
  | .headerReceived e h =>
    (some (e, kdf (K.encaps1 h r.2).2.2 e), chunkMsg E e .ct1 (K.encaps1 h r.2).1 0, e - 1,
      .ct1Sampled e (K.encaps1 h r.2).1 (K.encaps1 h r.2).2.1 1 [])
  | .ct1Sampled e ct1 es k dec =>
    (none, chunkMsg E e .ct1 ct1 k, e - 1, .ct1Sampled e ct1 es (k + 1) dec)
  | .ct1Acknowledged e es dec => (none, ⟨e, .none⟩, e - 1, .ct1Acknowledged e es dec)
  | .ekReceivedCt1Sampled e ct1 es k ekv =>
    (none, chunkMsg E e .ct1 ct1 k, e - 1, .ekReceivedCt1Sampled e ct1 es (k + 1) ekv)
  | .ct2Sampled e ct2 k => (none, chunkMsg E e .ct2 ct2 k, e - 1, .ct2Sampled e ct2 (k + 1))

/-- The key generator after a chunk of `ct1`: `ct1Received` once `ct1` decodes. -/
def ct1Step (e : ℕ) (dk : DK) (ekv : W) (k : ℕ) (d : List (ℕ × Ch)) :
    BraidState DK ES W Ch :=
  if E.need ≤ d.length then .ct1Received e dk ekv (E.decode d) k else .headerSent e dk ekv k d

/-- The encapsulator after an acknowledging chunk: `encaps2` once the vector decodes. -/
def ackStep (e : ℕ) (es : ES) (d : List (ℕ × Ch)) : BraidState DK ES W Ch :=
  if E.need ≤ d.length then .ct2Sampled e (K.encaps2 es (E.decode d)) 0
  else .ct1Acknowledged e es d

/-- The key generator after a chunk of `ct2`: once `ct2` decodes, the key of epoch `e` from
`decaps`, and the encapsulator role of epoch `e + 1`. -/
def ct2Step (e : ℕ) (dk : DK) (ekv ct1 : W) (k : ℕ) (d : List (ℕ × Ch)) :
    Option (ℕ × Key) × BraidState DK ES W Ch :=
  if E.need ≤ d.length then
    (some (e, kdf (K.decaps dk ct1 (E.decode d)) e), .noHeaderReceived (e + 1) [])
  else (none, .ekSentCt1Received e dk ekv ct1 k d)

/-- The encapsulator after a header chunk: `headerReceived` once the header decodes. -/
def hdrStep (e : ℕ) (d : List (ℕ × Ch)) : BraidState DK ES W Ch :=
  if E.need ≤ d.length then .headerReceived e (E.decode d) else .noHeaderReceived e d

/-- The encapsulator after a vector chunk: `ekReceivedCt1Sampled` once the vector decodes. -/
def ekStep (e : ℕ) (ct1 : W) (es : ES) (k : ℕ) (d : List (ℕ × Ch)) :
    BraidState DK ES W Ch :=
  if E.need ≤ d.length then .ekReceivedCt1Sampled e ct1 es k (E.decode d)
  else .ct1Sampled e ct1 es k d

/-- `Receive` of the Braid at a message of epoch `e'` and body `b`: the key output and the
next state. Messages of another epoch or kind leave the state unchanged. -/
def braidRecvAt (s : BraidState DK ES W Ch) (e' : ℕ) (b : BraidBody Ch) :
    Option (ℕ × Key) × BraidState DK ES W Ch :=
  match s, b with
  | .keysSampled e dk _ ekv _, .chunk .ct1 i c =>
    if e' = e then (none, ct1Step E e dk ekv 0 (addChunk [] i c)) else (none, s)
  | .headerSent e dk ekv k dec, .chunk .ct1 i c =>
    if e' = e then (none, ct1Step E e dk ekv k (addChunk dec i c)) else (none, s)
  | .ekSentCt1Received e dk ekv ct1 k dec, .chunk .ct2 i c =>
    if e' = e then ct2Step K E kdf e dk ekv ct1 k (addChunk dec i c) else (none, s)
  | .noHeaderReceived e dec, .chunk .hdr i c =>
    if e' = e then (none, hdrStep E e (addChunk dec i c)) else (none, s)
  | .ct1Sampled e ct1 es k dec, .chunk .ek i c =>
    if e' = e then (none, ekStep E e ct1 es k (addChunk dec i c)) else (none, s)
  | .ct1Sampled e _ es _ dec, .chunk .ekAck i c =>
    if e' = e then (none, ackStep K E e es (addChunk dec i c)) else (none, s)
  | .ct1Acknowledged e es dec, .chunk .ek i c =>
    if e' = e then (none, ackStep K E e es (addChunk dec i c)) else (none, s)
  | .ct1Acknowledged e es dec, .chunk .ekAck i c =>
    if e' = e then (none, ackStep K E e es (addChunk dec i c)) else (none, s)
  | .ekReceivedCt1Sampled e _ es _ ekv, .chunk .ekAck _ _ =>
    if e' = e then (none, .ct2Sampled e (K.encaps2 es ekv) 0) else (none, s)
  | .ct2Sampled e _ _, _ => if e' = e + 1 then (none, .keysUnsampled (e + 1)) else (none, s)
  | _, _ => (none, s)

/-- `Receive` of the Braid: the key output, `t_rcv = epoch - 1` and the next state. -/
def braidRecv (s : BraidState DK ES W Ch) (m : BraidMsg Ch) :
    Option (ℕ × Key) × ℕ × BraidState DK ES W Ch :=
  ((braidRecvAt K E kdf s m.epoch m.body).1, m.epoch - 1, (braidRecvAt K E kdf s m.epoch m.body).2)

/-- **The ML-KEM Braid** as an SCKA: party `A` starts as key generator of epoch `1`, party `B`
as its encapsulator; the coins of a send are key-generation and encapsulation coins; the key
of epoch `e` is `kdf ss e`. -/
noncomputable def mlkemBraid :
    SCKADef Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) where
  keyGen := PMF.pure ()
  init P _ := match P with
    | .A => .keysUnsampled 1
    | .B => .noHeaderReceived 1 []
  coins := K.kgCoins.bind fun a => K.encCoins.map (a, ·)
  send _ s r := braidSend K E kdf s r
  recv _ s m := braidRecv K E kdf s m
  vuln := vuln

end Machine

/-! ## The invariant -/

section Invariant

variable (K : IncrKEM KC EC DK ES SS W) (E : ErasureCode W Ch) (kdf : SS → ℕ → Key)

/-- The recorded key list holding the keys `κ 1, …, κ n`. -/
def keyList (κ : ℕ → Key) (n : ℕ) : List (ℕ × Key) :=
  (List.range' 1 n).map fun t => (t, κ t)

/-- A decoder holds correct chunks of `p` with distinct indices. -/
def DecIn (dec : List (ℕ × Ch)) (p : W) : Prop :=
  (dec.map Prod.fst).Nodup ∧ ∀ x ∈ dec, x.1 < E.width ∧ x.2 = E.encode p x.1

/-- `(dk, h, ekv)` is an output of key generation. -/
def KeyGenOut (dk : DK) (h ekv : W) : Prop :=
  ∃ rk, K.keyGen rk = (dk, h, ekv)

/-- The key of epoch `e` is the one the key generator obtains from `ct1` and the second
ciphertext `encaps2 es ekv`. -/
def BraidGood (κ : ℕ → Key) (e : ℕ) (dk : DK) (ekv ct1 : W) (es : ES) : Prop :=
  κ e = kdf (K.decaps dk ct1 (K.encaps2 es ekv)) e

/-- The pairs of states of the key generator (left) and the encapsulator (right) of an epoch,
with the facts relating them, at the key sequence `κ`. -/
inductive BraidPair (κ : ℕ → Key) : BraidState DK ES W Ch → BraidState DK ES W Ch → Prop
  | ku {e : ℕ} : BraidPair κ (.keysUnsampled e) (.noHeaderReceived e [])
  | ksNh {e : ℕ} {dk : DK} {h ekv : W} {k : ℕ} {dec : List (ℕ × Ch)} :
      KeyGenOut K dk h ekv → DecIn E dec h →
      BraidPair κ (.keysSampled e dk h ekv k) (.noHeaderReceived e dec)
  | ksHr {e : ℕ} {dk : DK} {h ekv : W} {k : ℕ} :
      KeyGenOut K dk h ekv → BraidPair κ (.keysSampled e dk h ekv k) (.headerReceived e h)
  | ksC1 {e : ℕ} {dk : DK} {h ekv ct1 : W} {k k' : ℕ} {es : ES} :
      BraidGood K kdf κ e dk ekv ct1 es →
      BraidPair κ (.keysSampled e dk h ekv k) (.ct1Sampled e ct1 es k' [])
  | hsC1 {e : ℕ} {dk : DK} {ekv ct1 : W} {k k' : ℕ} {es : ES} {dec dec' : List (ℕ × Ch)} :
      BraidGood K kdf κ e dk ekv ct1 es → DecIn E dec ct1 → DecIn E dec' ekv →
      BraidPair κ (.headerSent e dk ekv k dec) (.ct1Sampled e ct1 es k' dec')
  | hsEr {e : ℕ} {dk : DK} {ekv ct1 : W} {k k' : ℕ} {es : ES} {dec : List (ℕ × Ch)} :
      BraidGood K kdf κ e dk ekv ct1 es → DecIn E dec ct1 →
      BraidPair κ (.headerSent e dk ekv k dec) (.ekReceivedCt1Sampled e ct1 es k' ekv)
  | crC1 {e : ℕ} {dk : DK} {ekv ct1 : W} {k k' : ℕ} {es : ES} {dec' : List (ℕ × Ch)} :
      BraidGood K kdf κ e dk ekv ct1 es → DecIn E dec' ekv →
      BraidPair κ (.ct1Received e dk ekv ct1 k) (.ct1Sampled e ct1 es k' dec')
  | crEr {e : ℕ} {dk : DK} {ekv ct1 : W} {k k' : ℕ} {es : ES} :
      BraidGood K kdf κ e dk ekv ct1 es →
      BraidPair κ (.ct1Received e dk ekv ct1 k) (.ekReceivedCt1Sampled e ct1 es k' ekv)
  | ecC1 {e : ℕ} {dk : DK} {ekv ct1 : W} {k k' : ℕ} {es : ES} {dec' : List (ℕ × Ch)} :
      BraidGood K kdf κ e dk ekv ct1 es → DecIn E dec' ekv →
      BraidPair κ (.ekSentCt1Received e dk ekv ct1 k []) (.ct1Sampled e ct1 es k' dec')
  | ecEr {e : ℕ} {dk : DK} {ekv ct1 : W} {k k' : ℕ} {es : ES} :
      BraidGood K kdf κ e dk ekv ct1 es →
      BraidPair κ (.ekSentCt1Received e dk ekv ct1 k []) (.ekReceivedCt1Sampled e ct1 es k' ekv)
  | ecCa {e : ℕ} {dk : DK} {ekv ct1 : W} {k : ℕ} {es : ES} {dec' : List (ℕ × Ch)} :
      BraidGood K kdf κ e dk ekv ct1 es → DecIn E dec' ekv →
      BraidPair κ (.ekSentCt1Received e dk ekv ct1 k []) (.ct1Acknowledged e es dec')
  | ecC2 {e : ℕ} {dk : DK} {ekv ct1 ct2 : W} {k k' : ℕ} {dec : List (ℕ × Ch)} :
      κ e = kdf (K.decaps dk ct1 ct2) e → DecIn E dec ct2 →
      BraidPair κ (.ekSentCt1Received e dk ekv ct1 k dec) (.ct2Sampled e ct2 k')
  | nhC2 {e : ℕ} {ct2 : W} {k : ℕ} :
      BraidPair κ (.noHeaderReceived (e + 1) []) (.ct2Sampled e ct2 k)

/-- The two states form a pair of `BraidPair` in one of the two orders. -/
def BraidPairOr (κ : ℕ → Key) (a b : BraidState DK ES W Ch) : Prop :=
  BraidPair K E kdf κ a b ∨ BraidPair K E kdf κ b a

/-- The rank of a body: the phase of its sender within the epoch. -/
def krank : BraidKind → ℕ
  | .hdr => 1
  | .ek => 2
  | .ekAck => 3
  | .ct1 => 1
  | .ct2 => 2

/-- The rank of a message body. -/
def brank : BraidBody Ch → ℕ
  | .none => 0
  | .chunk k _ _ => krank k

/-- The phase of a state within its epoch: the largest rank of the bodies it has sent. -/
def srank : BraidState DK ES W Ch → ℕ
  | .keysSampled .. => 1
  | .headerSent .. | .ct1Received .. => 2
  | .ekSentCt1Received .. => 3
  | .ct1Sampled .. | .ct1Acknowledged .. | .ekReceivedCt1Sampled .. => 1
  | .ct2Sampled .. => 2
  | _ => 0

/-- The payload of kind `k` held by a state, with its epoch. -/
def payOf : BraidKind → BraidState DK ES W Ch → Option (ℕ × W)
  | .hdr, .keysSampled e _ h _ _ => some (e, h)
  | .ek, .headerSent e _ ekv _ _ => some (e, ekv)
  | .ek, .ct1Received e _ ekv _ _ => some (e, ekv)
  | .ek, .ekSentCt1Received e _ ekv _ _ _ => some (e, ekv)
  | .ekAck, .ekSentCt1Received e _ ekv _ _ _ => some (e, ekv)
  | .ct1, .ct1Sampled e ct1 _ _ _ => some (e, ct1)
  | .ct1, .ekReceivedCt1Sampled e ct1 _ _ _ => some (e, ct1)
  | .ct2, .ct2Sampled e ct2 _ => some (e, ct2)
  | _, _ => none

/-- Whether a state processes chunks of kind `k` at epoch `e'`. -/
def acc : BraidKind → BraidState DK ES W Ch → ℕ → Prop
  | .hdr, .noHeaderReceived e _, e' => e' = e
  | .ct1, .keysSampled e .., e' => e' = e
  | .ct1, .headerSent e .., e' => e' = e
  | .ek, .ct1Sampled e .., e' => e' = e
  | .ek, .ct1Acknowledged e .., e' => e' = e
  | .ekAck, .ct1Sampled e .., e' => e' = e
  | .ekAck, .ct1Acknowledged e .., e' => e' = e
  | .ekAck, .ekReceivedCt1Sampled e .., e' => e' = e
  | .ct2, .ekSentCt1Received e .., e' => e' = e
  | _, _, _ => False

/-- A recorded message `(ρ, t_snd)` of the sender `snd` to the receiver `rcv`: `t_snd + 1` is
its epoch, at most the sender's; a message of the sender's epoch has rank at most the
sender's phase; a chunk has an index below `width`, and a chunk the receiver processes is a
chunk of the payload the sender holds. -/
def BraidMsgOk (m : BraidMsg Ch × ℕ) (snd rcv : BraidState DK ES W Ch) : Prop :=
  m.2 + 1 = m.1.epoch ∧ m.1.epoch ≤ ep snd ∧ (m.1.epoch = ep snd → brank m.1.body ≤ srank snd) ∧
    ∀ k i c, m.1.body = .chunk k i c → i < E.width ∧
      (acc k rcv m.1.epoch → ∃ p, payOf k snd = some (m.1.epoch, p) ∧ c = E.encode p i)

/-- A change `a → a'` of the sender keeps the messages it sent to `b` correct. -/
def SenderMono (a a' b : BraidState DK ES W Ch) : Prop :=
  ep a ≤ ep a' ∧ (ep a' = ep a → srank a ≤ srank a') ∧
    ∀ k e p, acc k b e → payOf k a = some (e, p) → payOf k a' = some (e, p)

/-- A change `a → a'` of the receiver keeps the messages of `b` correct: a newly processed
kind at an epoch has no message of `b` yet. -/
def RecvMono (b a a' : BraidState DK ES W Ch) : Prop :=
  ∀ k e, acc k a' e → acc k a e ∨ ep b < e ∨ (e = ep b ∧ srank b < krank k)

/-- The key step of a transition `a → a'` beside `b` from the key sequence `κ` to `κ'`:
without output, `κ` and the number of keys stay; with output `(t, I)`, `t` is the next epoch
of `a`, `κ'` has `I` at `t` and agrees with `κ` elsewhere, and `I` is `κ t` if `b` has `t`. -/
def KeyStep (κ κ' : ℕ → Key) (a a' b : BraidState DK ES W Ch) : Option (ℕ × Key) → Prop
  | none => κ' = κ ∧ nk a' = nk a
  | some (t, I) => t = nk a + 1 ∧ nk a' = t ∧ κ' t = I ∧ (t ≤ nk b → κ t = I) ∧
      ∀ j, j ≠ t → κ' j = κ j

/-- The facts a receive `a → o.2` beside the sender `b` of a message of epoch `e'`
establishes: the next pair and key step, the two monotonicity facts and the epoch bounds. -/
def RecvResult (κ : ℕ → Key) (a b : BraidState DK ES W Ch) (e' : ℕ)
    (o : Option (ℕ × Key) × BraidState DK ES W Ch) : Prop :=
  (∃ κ', BraidPairOr K E kdf κ' o.2 b ∧ KeyStep κ κ' a o.2 b o.1) ∧ SenderMono a o.2 b ∧
    RecvMono b a o.2 ∧ e' ≤ ep o.2 ∧ ep a ≤ ep o.2

/-- **The invariant of the Braid runs**: the assertions hold, epochs are positive and above
`t_cur`, the key lists are prefixes of one key sequence `κ`, the two states form a
`BraidPair` at `κ`, and every recorded message is correct. -/
def BraidInv (c : SCKAConf (BraidState DK ES W Ch) (BraidMsg Ch) Key) : Prop :=
  ∃ κ : ℕ → Key, c.ok = true ∧ (∀ P, 0 < ep (c.st P)) ∧ (∀ P, c.tcur P < ep (c.st P)) ∧
    (∀ P, c.keys P = keyList κ (nk (c.st P))) ∧ BraidPairOr K E kdf κ (c.st .A) (c.st .B) ∧
    ∀ P, ∀ m ∈ c.msgs P, BraidMsgOk E m (c.st P) (c.st P.other)

end Invariant

/-! ## Lemmas on key lists and decoders -/

section Lemmas

variable {K : IncrKEM KC EC DK ES SS W} {E : ErasureCode W Ch} {kdf : SS → ℕ → Key}

/-- The recorded key of epoch `t` in `keyList κ n` is `κ t` for `1 ≤ t ≤ n`. -/
theorem lookup_keyList (κ : ℕ → Key) (n t : ℕ) :
    (keyList κ n).lookup t = if 1 ≤ t ∧ t < n + 1 then some (κ t) else none := by
  have key : ∀ xs : List ℕ,
      (xs.map fun x => (x, κ x)).lookup t = if t ∈ xs then some (κ t) else none := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      by_cases h : t = x
      · simp [h]
      · have hb : (t == x) = false := beq_eq_false_iff_ne.mpr h
        simp [List.lookup, hb, ih, h]
  rw [keyList, key]
  simp [List.mem_range'_1, Nat.add_comm]

/-- Recording `κ (n + 1)` at epoch `n + 1` after `keyList κ n` keeps unique epochs and
consistent keys beside any `keyList κ m`. -/
theorem keysRecordOk_keyList [DecidableEq Key] (κ : ℕ → Key) (n m : ℕ) :
    keysRecordOk (keyList κ n) (keyList κ m) (n + 1) (κ (n + 1)) = true := by
  simp only [keysRecordOk, lookup_keyList]
  split_ifs <;> simp_all

/-- `keyList κ n` has the known prefix up to every `m ≤ n`. -/
theorem keysPrefix_keyList (κ : ℕ → Key) {n m : ℕ} (h : m ≤ n) :
    keysPrefix (keyList κ n) m = true := by
  simp only [keysPrefix, List.all_eq_true, lookup_keyList, List.mem_range'_1]
  intro t ht
  split_ifs with h' <;> simp_all
  omega

/-- The key list of `n + 1` epochs appends the key of epoch `n + 1`. -/
theorem keyList_succ (κ : ℕ → Key) (n : ℕ) :
    keyList κ (n + 1) = keyList κ n ++ [(n + 1, κ (n + 1))] := by
  simp [keyList, List.range'_concat, Nat.add_comm]

/-- Key lists depend only on the keys of the epochs up to their length. -/
theorem keyList_congr {κ κ' : ℕ → Key} {n : ℕ} (h : ∀ j, j ≤ n → κ' j = κ j) :
    keyList κ' n = keyList κ n := by
  simp only [keyList]
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range'_1] at ht
  rw [h t (by omega)]

/-- The empty decoder holds correct chunks of every payload. -/
theorem decIn_nil (p : W) : DecIn E ([] : List (ℕ × Ch)) p := by
  simp [DecIn]

/-- Adding a correct chunk keeps a decoder correct. -/
theorem decIn_add {dec : List (ℕ × Ch)} {p : W} {i : ℕ} (h : DecIn E dec p)
    (hi : i < E.width) : DecIn E (addChunk dec i (E.encode p i)) p := by
  unfold addChunk
  split_ifs with hm
  · exact h
  · refine ⟨?_, ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
      refine ⟨h.1, by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb hab
      exact hm ha
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h.2 x hx
      · exact ⟨hi, rfl⟩

/-- A correct decoder with `need` chunks decodes to its payload. -/
theorem decIn_decode {d : List (ℕ × Ch)} {p : W} (h : DecIn E d p) (hn : E.need ≤ d.length) :
    E.decode d = p :=
  E.decode_encode p d h.1 hn h.2

/-- A state has output at most the keys up to its epoch. -/
theorem nk_le (s : BraidState DK ES W Ch) : nk s ≤ ep s := by
  cases s <;> simp [nk, ep]

/-- A state has output the keys of all epochs before its own. -/
theorem ep_sub_le_nk (s : BraidState DK ES W Ch) : ep s - 1 ≤ nk s := by
  cases s <;> simp [nk, ep]

/-- A sender change satisfying `SenderMono` keeps a recorded message correct. -/
theorem msgOk_sender {m : BraidMsg Ch × ℕ} {a a' b : BraidState DK ES W Ch}
    (h : BraidMsgOk E m a b) (hs : SenderMono a a' b) : BraidMsgOk E m a' b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨s1, s2, s3⟩ := hs
  refine ⟨h1, by omega, fun he => ?_, fun k i c hb => ?_⟩
  · have : m.1.epoch = ep a := by omega
    have := h3 this
    have := s2 (by omega)
    omega
  · obtain ⟨hi, hc⟩ := h4 k i c hb
    refine ⟨hi, fun hacc => ?_⟩
    obtain ⟨p, hp, hcp⟩ := hc hacc
    exact ⟨p, s3 k _ p hacc hp, hcp⟩

/-- A receiver change satisfying `RecvMono` keeps a recorded message correct. -/
theorem msgOk_receiver {m : BraidMsg Ch × ℕ} {a a' b : BraidState DK ES W Ch}
    (h : BraidMsgOk E m b a) (hr : RecvMono b a a') : BraidMsgOk E m b a' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun k i c hb => ?_⟩
  obtain ⟨hi, hc⟩ := h4 k i c hb
  refine ⟨hi, fun hacc => ?_⟩
  rcases hr k _ hacc with h' | h' | ⟨h', h''⟩
  · exact hc h'
  · omega
  · have := h3 h'
    rw [hb] at this
    simp only [brank] at this
    omega

/-- `BraidPairOr` is symmetric. -/
theorem pairOr_symm {κ : ℕ → Key} {a b : BraidState DK ES W Ch} :
    BraidPairOr K E kdf κ a b ↔ BraidPairOr K E kdf κ b a := Or.comm

/-! ## Sends -/

/-- A send keeps the epoch. -/
theorem braidSend_ep (s : BraidState DK ES W Ch) (r : KC × EC) :
    ep (braidSend K E kdf s r).2.2.2 = ep s := by
  cases s <;> rfl

/-- The `t_snd` of a send is the epoch before the sender's. -/
theorem braidSend_tsnd (s : BraidState DK ES W Ch) (r : KC × EC) :
    (braidSend K E kdf s r).2.2.1 = ep s - 1 := by
  cases s <;> rfl

/-- The message of a send is correct against the next state of its sender. -/
theorem braidSend_msgOk {s : BraidState DK ES W Ch} (hpos : 0 < ep s) (r : KC × EC)
    (b : BraidState DK ES W Ch) :
    BraidMsgOk E ((braidSend K E kdf s r).2.1, (braidSend K E kdf s r).2.2.1)
      (braidSend K E kdf s r).2.2.2 b := by
  have hw := E.width_pos
  cases s <;> simp only [ep] at hpos <;> refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try first
    | (simp only [braidSend, chunkMsg, ep]; omega)
    | (intro _; simp [braidSend, chunkMsg, brank, krank, srank]; done)
  all_goals
    intro k i c hb
    simp only [braidSend, chunkMsg] at hb
    cases hb
  all_goals exact ⟨Nat.mod_lt _ hw, fun _ => ⟨_, rfl, rfl⟩⟩

/-- A send keeps the messages of the sender correct. -/
theorem braidSend_senderMono (a b : BraidState DK ES W Ch) (r : KC × EC) :
    SenderMono a (braidSend K E kdf a r).2.2.2 b := by
  refine ⟨by rw [braidSend_ep], fun _ => ?_, fun k => ?_⟩
  · cases a <;> simp [braidSend, srank]
  · cases a <;> cases k <;> simp [braidSend, payOf]

/-- A send keeps the messages of the peer correct. -/
theorem braidSend_recvMono {κ : ℕ → Key} {a b : BraidState DK ES W Ch}
    (h : BraidPairOr K E kdf κ a b) (r : KC × EC) :
    RecvMono b a (braidSend K E kdf a r).2.2.2 := by
  intro k e' hacc
  cases a <;> cases k <;> simp only [braidSend, acc] at hacc ⊢ <;> (try exact Or.inl hacc)
  all_goals (rcases h with h | h <;> cases h <;> simp_all [ep, srank, krank])

/-- A send keeps the pair of states, with the key step of its output; the encapsulator's
key is `κ e` for the decapsulation result by the incremental KEM laws. -/
theorem braidSend_pair_local {κ : ℕ → Key} {a b : BraidState DK ES W Ch} (hpos : 0 < ep a)
    (h : BraidPairOr K E kdf κ a b) (r : KC × EC)
    (hc : ∀ e hd dk ekv k, a = .headerReceived e hd → b = .keysSampled e dk hd ekv k →
      K.decaps dk (K.encaps1 hd r.2).1 (K.encaps2 (K.encaps1 hd r.2).2.1 ekv) =
        (K.encaps1 hd r.2).2.2) :
    ∃ κ', BraidPairOr K E kdf κ' (braidSend K E kdf a r).2.2.2 b ∧
      KeyStep κ κ' a (braidSend K E kdf a r).2.2.2 b (braidSend K E kdf a r).1 := by
  rcases h with h | h <;> cases h
  all_goals try first
    | (refine ⟨κ, Or.inl ?_, ?_⟩; (constructor <;> assumption); simp [KeyStep, braidSend, nk])
    | (refine ⟨κ, Or.inr ?_, ?_⟩; (constructor <;> assumption); simp [KeyStep, braidSend, nk])
  · exact ⟨κ, Or.inl (.ksNh ⟨r.1, rfl⟩ (decIn_nil _)), by simp [KeyStep, braidSend, nk]⟩
  · rename_i e dk h ekv k _
    refine ⟨Function.update κ e (kdf (K.encaps1 h r.2).2.2 e), Or.inr (.ksC1 ?_), ?_⟩
    · have := hc e h dk ekv k rfl rfl
      simp [BraidGood, this]
    · simp only [ep] at hpos
      refine ⟨by simp [nk]; omega, by simp [braidSend, nk], by simp, ?_, ?_⟩
      · simp [nk]; omega
      · intro j hj
        simp [Function.update_of_ne hj]

/-- KEM correctness gives the local correctness fact of a send at `headerReceived` paired with
`keysSampled`. -/
theorem braidPairOr_localCorrect (hs : K.SplitLaw) (hc : K.Correct) {κ : ℕ → Key}
    {a b : BraidState DK ES W Ch} (h : BraidPairOr K E kdf κ a b) (r : KC × EC) :
    ∀ e hd dk ekv k, a = .headerReceived e hd → b = .keysSampled e dk hd ekv k →
      K.decaps dk (K.encaps1 hd r.2).1 (K.encaps2 (K.encaps1 hd r.2).2.1 ekv) =
        (K.encaps1 hd r.2).2.2 := by
  intro e hd dk ekv k ha hb
  subst ha hb
  rcases h with h | h <;> cases h
  rename_i hk
  obtain ⟨rk, hrk⟩ := hk
  have := K.decaps_encaps2 hs hc rk r.2
  simp only [hrk] at this
  exact this

/-- A send keeps the pair of states, with the key step of its output, under KEM correctness. -/
theorem braidSend_pair (hs : K.SplitLaw) (hc : K.Correct) {κ : ℕ → Key}
    {a b : BraidState DK ES W Ch} (hpos : 0 < ep a) (h : BraidPairOr K E kdf κ a b)
    (r : KC × EC) :
    ∃ κ', BraidPairOr K E kdf κ' (braidSend K E kdf a r).2.2.2 b ∧
      KeyStep κ κ' a (braidSend K E kdf a r).2.2.2 b (braidSend K E kdf a r).1 := by
  exact braidSend_pair_local hpos h r (braidPairOr_localCorrect hs hc h r)

/-! ## Receives -/

/-- A receive that leaves the state unchanged. -/
private theorem recv_same {κ : ℕ → Key} {a b : BraidState DK ES W Ch} {e' : ℕ}
    (h : BraidPairOr K E kdf κ a b) (he : e' ≤ ep a) :
    RecvResult K E kdf κ a b e' (none, a) :=
  ⟨⟨κ, h, rfl, rfl⟩, ⟨le_rfl, fun _ => le_rfl, fun _ _ _ _ hp => hp⟩, fun _ _ h => Or.inl h,
    he, le_rfl⟩

/-- `keysSampled` receives a chunk of `ct1` from `ct1Sampled`. -/
private theorem rr_ksC1 {κ : ℕ → Key} {e k k' i : ℕ} {dk : DK} {h ekv ct1 : W} {es : ES}
    (hG : BraidGood K kdf κ e dk ekv ct1 es) (hi : i < E.width) :
    RecvResult K E kdf κ (.keysSampled e dk h ekv k) (.ct1Sampled e ct1 es k' []) e
      (none, ct1Step E e dk ekv 0 (addChunk [] i (E.encode ct1 i))) := by
  have hd := decIn_add (decIn_nil (E := E) ct1) hi
  unfold ct1Step
  split_ifs with hn
  · rw [decIn_decode hd hn]
    refine ⟨⟨κ, Or.inl (.crC1 hG (decIn_nil _)), by simp [KeyStep, nk]⟩, ?_⟩
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]
  · refine ⟨⟨κ, Or.inl (.hsC1 hG hd (decIn_nil _)), by simp [KeyStep, nk]⟩, ?_⟩
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]

/-- `headerSent` receives a chunk of `ct1` from `ct1Sampled`. -/
private theorem rr_hsC1 {κ : ℕ → Key} {e k k' i : ℕ} {dk : DK} {ekv ct1 : W} {es : ES}
    {dec dec' : List (ℕ × Ch)} (hG : BraidGood K kdf κ e dk ekv ct1 es) (hd : DecIn E dec ct1)
    (hd' : DecIn E dec' ekv) (hi : i < E.width) :
    RecvResult K E kdf κ (.headerSent e dk ekv k dec) (.ct1Sampled e ct1 es k' dec') e
      (none, ct1Step E e dk ekv k (addChunk dec i (E.encode ct1 i))) := by
  have hd2 := decIn_add hd hi
  unfold ct1Step
  split_ifs with hn
  · rw [decIn_decode hd2 hn]
    refine ⟨⟨κ, Or.inl (.crC1 hG hd'), by simp [KeyStep, nk]⟩, ?_⟩
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]
  · refine ⟨⟨κ, Or.inl (.hsC1 hG hd2 hd'), by simp [KeyStep, nk]⟩, ?_⟩
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]

/-- `headerSent` receives a chunk of `ct1` from `ekReceivedCt1Sampled`. -/
private theorem rr_hsEr {κ : ℕ → Key} {e k k' i : ℕ} {dk : DK} {ekv ct1 : W} {es : ES}
    {dec : List (ℕ × Ch)} (hG : BraidGood K kdf κ e dk ekv ct1 es) (hd : DecIn E dec ct1)
    (hi : i < E.width) :
    RecvResult K E kdf κ (.headerSent e dk ekv k dec) (.ekReceivedCt1Sampled e ct1 es k' ekv) e
      (none, ct1Step E e dk ekv k (addChunk dec i (E.encode ct1 i))) := by
  have hd2 := decIn_add hd hi
  unfold ct1Step
  split_ifs with hn
  · rw [decIn_decode hd2 hn]
    refine ⟨⟨κ, Or.inl (.crEr hG), by simp [KeyStep, nk]⟩, ?_⟩
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]
  · refine ⟨⟨κ, Or.inl (.hsEr hG hd2), by simp [KeyStep, nk]⟩, ?_⟩
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]

/-- `ekSentCt1Received` receives a chunk of `ct2`; once it decodes, the key is `κ e`. -/
private theorem rr_ecC2 {κ : ℕ → Key} {e k k' i : ℕ} {dk : DK} {ekv ct1 ct2 : W}
    {dec : List (ℕ × Ch)} (hk : κ e = kdf (K.decaps dk ct1 ct2) e) (hd : DecIn E dec ct2)
    (hi : i < E.width) (hpos : 0 < e) :
    RecvResult K E kdf κ (.ekSentCt1Received e dk ekv ct1 k dec) (.ct2Sampled e ct2 k') e
      (ct2Step K E kdf e dk ekv ct1 k (addChunk dec i (E.encode ct2 i))) := by
  have hd2 := decIn_add hd hi
  unfold ct2Step
  split_ifs with hn
  · rw [decIn_decode hd2 hn]
    refine ⟨⟨κ, Or.inl .nhC2, by simp [nk]; omega, by simp [nk], hk, fun _ => hk,
      fun _ _ => rfl⟩, ?_⟩
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]
  · refine ⟨⟨κ, Or.inl (.ecC2 hk hd2), by simp [KeyStep, nk]⟩, ?_⟩
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]

/-- `noHeaderReceived` receives a header chunk from `keysSampled`. -/
private theorem rr_nhKs {κ : ℕ → Key} {e k i : ℕ} {dk : DK} {h ekv : W} {dec : List (ℕ × Ch)}
    (hkg : KeyGenOut K dk h ekv) (hd : DecIn E dec h) (hi : i < E.width) :
    RecvResult K E kdf κ (.noHeaderReceived e dec) (.keysSampled e dk h ekv k) e
      (none, hdrStep E e (addChunk dec i (E.encode h i))) := by
  have hd2 := decIn_add hd hi
  unfold hdrStep
  split_ifs with hn
  · rw [decIn_decode hd2 hn]
    refine ⟨⟨κ, Or.inr (.ksHr hkg), by simp [KeyStep, nk]⟩, ?_⟩
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]
  · refine ⟨⟨κ, Or.inr (.ksNh hkg hd2), by simp [KeyStep, nk]⟩, ?_⟩
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]

/-- `ct1Sampled` receives a vector chunk from `headerSent`. -/
private theorem rr_c1Hs {κ : ℕ → Key} {e k k' i : ℕ} {dk : DK} {ekv ct1 : W} {es : ES}
    {dec dec' : List (ℕ × Ch)} (hG : BraidGood K kdf κ e dk ekv ct1 es) (hd : DecIn E dec ct1)
    (hd' : DecIn E dec' ekv) (hi : i < E.width) :
    RecvResult K E kdf κ (.ct1Sampled e ct1 es k' dec') (.headerSent e dk ekv k dec) e
      (none, ekStep E e ct1 es k' (addChunk dec' i (E.encode ekv i))) := by
  have hd2 := decIn_add hd' hi
  unfold ekStep
  split_ifs with hn
  · rw [decIn_decode hd2 hn]
    refine ⟨⟨κ, Or.inr (.hsEr hG hd), by simp [KeyStep, nk]⟩, ?_⟩
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]
  · refine ⟨⟨κ, Or.inr (.hsC1 hG hd hd2), by simp [KeyStep, nk]⟩, ?_⟩
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]

/-- `ct1Sampled` receives a vector chunk from `ct1Received`. -/
private theorem rr_c1Cr {κ : ℕ → Key} {e k k' i : ℕ} {dk : DK} {ekv ct1 : W} {es : ES}
    {dec' : List (ℕ × Ch)} (hG : BraidGood K kdf κ e dk ekv ct1 es)
    (hd' : DecIn E dec' ekv) (hi : i < E.width) :
    RecvResult K E kdf κ (.ct1Sampled e ct1 es k' dec') (.ct1Received e dk ekv ct1 k) e
      (none, ekStep E e ct1 es k' (addChunk dec' i (E.encode ekv i))) := by
  have hd2 := decIn_add hd' hi
  unfold ekStep
  split_ifs with hn
  · rw [decIn_decode hd2 hn]
    refine ⟨⟨κ, Or.inr (.crEr hG), by simp [KeyStep, nk]⟩, ?_⟩
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]
  · refine ⟨⟨κ, Or.inr (.crC1 hG hd2), by simp [KeyStep, nk]⟩, ?_⟩
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]

/-- `ct1Sampled` receives a vector chunk from `ekSentCt1Received`. -/
private theorem rr_c1Ec {κ : ℕ → Key} {e k k' i : ℕ} {dk : DK} {ekv ct1 : W} {es : ES}
    {dec' : List (ℕ × Ch)} (hG : BraidGood K kdf κ e dk ekv ct1 es)
    (hd' : DecIn E dec' ekv) (hi : i < E.width) :
    RecvResult K E kdf κ (.ct1Sampled e ct1 es k' dec') (.ekSentCt1Received e dk ekv ct1 k []) e
      (none, ekStep E e ct1 es k' (addChunk dec' i (E.encode ekv i))) := by
  have hd2 := decIn_add hd' hi
  unfold ekStep
  split_ifs with hn
  · rw [decIn_decode hd2 hn]
    refine ⟨⟨κ, Or.inr (.ecEr hG), by simp [KeyStep, nk]⟩, ?_⟩
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]
  · refine ⟨⟨κ, Or.inr (.ecC1 hG hd2), by simp [KeyStep, nk]⟩, ?_⟩
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]

/-- `ct1Sampled` or `ct1Acknowledged` receives an acknowledging vector chunk. -/
private theorem rr_ack {κ : ℕ → Key} {e k i : ℕ} {dk : DK} {ekv ct1 : W} {es : ES}
    {dec' : List (ℕ × Ch)} {a : BraidState DK ES W Ch}
    (ha : a = .ct1Acknowledged e es dec' ∨ ∃ ct1' k', a = .ct1Sampled e ct1' es k' dec')
    (hG : BraidGood K kdf κ e dk ekv ct1 es) (hd' : DecIn E dec' ekv) (hi : i < E.width) :
    RecvResult K E kdf κ a (.ekSentCt1Received e dk ekv ct1 k []) e
      (none, ackStep K E e es (addChunk dec' i (E.encode ekv i))) := by
  have hd2 := decIn_add hd' hi
  unfold ackStep
  split_ifs with hn
  · rw [decIn_decode hd2 hn]
    refine ⟨⟨κ, Or.inr (.ecC2 hG (decIn_nil _)), ?_⟩, ?_⟩
    · rcases ha with rfl | ⟨_, _, rfl⟩ <;> simp [KeyStep, nk]
    rcases ha with rfl | ⟨_, _, rfl⟩ <;>
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]
  · refine ⟨⟨κ, Or.inr (.ecCa hG hd2), ?_⟩, ?_⟩
    · rcases ha with rfl | ⟨_, _, rfl⟩ <;> simp [KeyStep, nk]
    rcases ha with rfl | ⟨_, _, rfl⟩ <;>
    refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
      simp_all [ep, srank, acc, payOf, krank]

/-- `ct1Sampled` receives an acknowledging vector chunk. -/
private theorem rr_c1Ack {κ : ℕ → Key} {e k k' i : ℕ} {dk : DK} {ekv ct1 ct1' : W} {es : ES}
    {dec' : List (ℕ × Ch)} (hG : BraidGood K kdf κ e dk ekv ct1 es) (hd' : DecIn E dec' ekv)
    (hi : i < E.width) :
    RecvResult K E kdf κ (.ct1Sampled e ct1' es k' dec') (.ekSentCt1Received e dk ekv ct1 k []) e
      (none, ackStep K E e es (addChunk dec' i (E.encode ekv i))) :=
  rr_ack (Or.inr ⟨_, _, rfl⟩) hG hd' hi

/-- `ct1Acknowledged` receives a vector chunk. -/
private theorem rr_caEc {κ : ℕ → Key} {e k i : ℕ} {dk : DK} {ekv ct1 : W} {es : ES}
    {dec' : List (ℕ × Ch)} (hG : BraidGood K kdf κ e dk ekv ct1 es) (hd' : DecIn E dec' ekv)
    (hi : i < E.width) :
    RecvResult K E kdf κ (.ct1Acknowledged e es dec') (.ekSentCt1Received e dk ekv ct1 k []) e
      (none, ackStep K E e es (addChunk dec' i (E.encode ekv i))) :=
  rr_ack (Or.inl rfl) hG hd' hi

/-- `ekReceivedCt1Sampled` receives an acknowledgement and runs `encaps2`. -/
private theorem rr_erEc {κ : ℕ → Key} {e k k' : ℕ} {dk : DK} {ekv ct1 : W} {es : ES}
    (hG : BraidGood K kdf κ e dk ekv ct1 es) :
    RecvResult K E kdf κ (.ekReceivedCt1Sampled e ct1 es k' ekv)
      (.ekSentCt1Received e dk ekv ct1 k []) e (none, .ct2Sampled e (K.encaps2 es ekv) 0) := by
  refine ⟨⟨κ, Or.inr (.ecC2 hG (decIn_nil _)), by simp [KeyStep, nk]⟩, ?_⟩
  refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
    simp_all [ep, srank, acc, payOf, krank]

/-- `ct2Sampled` receives a message of the next epoch and becomes key generator. -/
private theorem rr_c2 {κ : ℕ → Key} {e k : ℕ} {ct2 : W} :
    RecvResult K E kdf κ (.ct2Sampled e ct2 k) (.noHeaderReceived (e + 1) []) (e + 1)
      (none, .keysUnsampled (e + 1)) := by
  refine ⟨⟨κ, Or.inl .ku, by simp [KeyStep, nk]⟩, ?_⟩
  refine ⟨⟨?_, fun _ => ?_, fun kd => ?_⟩, fun kd => ?_, ?_, ?_⟩ <;> (try cases kd) <;>
    simp_all [ep, srank, acc, payOf, krank]

/-- A receive of a correct message keeps the pair of states, with the key step of its
output, the two monotonicity facts and the epoch bounds. -/
theorem braidRecv_step {κ : ℕ → Key} {a b : BraidState DK ES W Ch} {e' ts : ℕ}
    {body : BraidBody Ch} (hpos : 0 < ep a) (h : BraidPairOr K E kdf κ a b)
    (hm : BraidMsgOk E (⟨e', body⟩, ts) b a) :
    RecvResult K E kdf κ a b e' (braidRecvAt K E kdf a e' body) := by
  obtain ⟨-, hle, -, hch⟩ := hm
  simp only at hle hch
  rcases h with h | h <;> cases h <;> rcases body with _ | ⟨k, i, c⟩
  all_goals (try obtain ⟨hi, hacc⟩ := hch _ _ _ rfl)
  all_goals (try cases k)
  all_goals (simp only [ep] at hpos hle; simp only [braidRecvAt]; (try split_ifs with he))
  all_goals first
    | (apply recv_same <;> first
        | (simp only [ep]; omega)
        | (left; constructor <;> assumption)
        | (right; constructor <;> assumption))
    | (exfalso; omega)
    | (subst he; apply rr_c2)
    | (obtain ⟨p, hp, -⟩ := hacc he; simp [payOf] at hp; done)
    | (obtain ⟨p, hp, rfl⟩ := hacc he
       simp only [payOf, Option.some.injEq, Prod.mk.injEq] at hp
       obtain ⟨-, rfl⟩ := hp
       subst he
       first
         | (apply rr_ksC1 <;> assumption)
         | (apply rr_hsC1 <;> assumption)
         | (apply rr_hsEr <;> assumption)
         | (apply rr_ecC2 <;> assumption)
         | (apply rr_nhKs <;> assumption)
         | (apply rr_c1Hs <;> assumption)
         | (apply rr_c1Cr <;> assumption)
         | (apply rr_c1Ec <;> assumption)
         | (apply rr_c1Ack <;> assumption)
         | (apply rr_caEc <;> assumption)
         | (apply rr_erEc; assumption))

/-! ## Configurations -/

/-- The peer of a party is another party. -/
theorem party_other_ne (P : SCKAParty) : P.other ≠ P := by
  cases P <;> simp [SCKAParty.other]

/-- The peer of the peer is the party. -/
theorem party_other_other (P : SCKAParty) : P.other.other = P := by
  cases P <;> rfl

/-- A party other than `P` is the peer of `P`. -/
theorem party_eq_other {P Q : SCKAParty} (h : Q ≠ P) : Q = P.other := by
  cases P <;> cases Q <;> simp_all [SCKAParty.other]

/-- A delivered message is a recorded message. -/
private theorem msgAt_mem {M : Type} {ms : List (M × ℕ)} {n : ℕ} {x : M × ℕ}
    (h : msgAt ms n = some x) : x ∈ ms := by
  cases n with
  | zero => simp [msgAt] at h
  | succ n => exact List.mem_of_getElem? h

/-- A key step keeps the key list of the peer. -/
theorem keyStep_peer {κ κ' : ℕ → Key} {a a' b : BraidState DK ES W Ch}
    {o : Option (ℕ × Key)} (h : KeyStep κ κ' a a' b o) :
    keyList κ' (nk b) = keyList κ (nk b) := by
  match o, h with
  | none, ⟨h1, _⟩ => rw [h1]
  | some (t, I), ⟨_, _, h3, h4, h5⟩ =>
    apply keyList_congr
    intro j hj
    by_cases hjt : j = t
    · subst hjt
      rw [h3, h4 hj]
    · exact h5 j hjt

/-- A key step with output appends the output to the key list and keeps the record
assertions. -/
theorem keyStep_some [DecidableEq Key] {κ κ' : ℕ → Key} {a a' b : BraidState DK ES W Ch}
    {t : ℕ} {I : Key} (h : KeyStep κ κ' a a' b (some (t, I))) :
    keyList κ (nk a) ++ [(t, I)] = keyList κ' (nk a') ∧
      keysRecordOk (keyList κ (nk a)) (keyList κ (nk b)) t I = true := by
  have hb := keyStep_peer h
  obtain ⟨h1, h2, h3, -, h5⟩ := h
  have hc : keyList κ' (nk a) = keyList κ (nk a) := keyList_congr fun j hj => h5 j (by omega)
  subst h1 h3
  refine ⟨?_, ?_⟩
  · rw [h2, keyList_succ, hc]
  · rw [← hc, ← hb]
    exact keysRecordOk_keyList κ' _ _

/-- The pair of the two parties' states, seen from either party. -/
theorem pairOr_party {κ : ℕ → Key} {st : SCKAParty → BraidState DK ES W Ch}
    (h : BraidPairOr K E kdf κ (st .A) (st .B)) (P : SCKAParty) :
    BraidPairOr K E kdf κ (st P) (st P.other) := by
  cases P
  · exact h
  · exact pairOr_symm.mp h

/-- The pair of states after updating the state of `P`. -/
theorem pairOr_update {κ : ℕ → Key} {st : SCKAParty → BraidState DK ES W Ch} {P : SCKAParty}
    {a' : BraidState DK ES W Ch} (h : BraidPairOr K E kdf κ a' (st P.other)) :
    BraidPairOr K E kdf κ (Function.update st P a' .A) (Function.update st P a' .B) := by
  cases P
  · simpa [Function.update, SCKAParty.other] using h
  · simpa [Function.update, SCKAParty.other] using pairOr_symm.mp h

/-- The invariant holds at the initial configuration. -/
theorem braidInv_init [Inhabited Key] :
    BraidInv K E kdf ((mlkemBraid K E kdf).initConf ()) := by
  refine ⟨fun _ => default, rfl, fun P => ?_, fun P => ?_, fun P => ?_, Or.inl .ku, fun P => ?_⟩
  all_goals cases P <;> simp [SCKADef.initConf, mlkemBraid, ep, nk, keyList]

/-- A send keeps the invariant. -/
theorem braidInv_send_local [DecidableEq Key]
    {c : SCKAConf (BraidState DK ES W Ch) (BraidMsg Ch) Key} (hinv : BraidInv K E kdf c)
    (P : SCKAParty) (r : KC × EC)
    (hc : ∀ e hd dk ekv k, c.st P = .headerReceived e hd →
      c.st P.other = .keysSampled e dk hd ekv k →
      K.decaps dk (K.encaps1 hd r.2).1 (K.encaps2 (K.encaps1 hd r.2).2.1 ekv) =
        (K.encaps1 hd r.2).2.2) :
    BraidInv K E kdf ((mlkemBraid K E kdf).step c (.send P r)) := by
  obtain ⟨κ, hok, hpos, htc, hkeys, hpair, hmsgs⟩ := hinv
  have hpP := pairOr_party hpair P
  obtain ⟨κ', hp', hks⟩ := braidSend_pair_local (hpos P) hpP r hc
  have hsm := braidSend_senderMono (K := K) (E := E) (kdf := kdf) (c.st P) (c.st P.other) r
  have hrm := braidSend_recvMono hpP r
  have hnew := braidSend_msgOk (K := K) (E := E) (kdf := kdf) (hpos P) r (c.st P.other)
  have hep := braidSend_ep (K := K) (E := E) (kdf := kdf) (c.st P) r
  have hts := braidSend_tsnd (K := K) (E := E) (kdf := kdf) (c.st P) r
  have hnk := ep_sub_le_nk (braidSend K E kdf (c.st P) r).2.2.2
  have hne := party_other_ne P
  have hpb := hkeys P.other
  have hpa := hkeys P
  have hposP := hpos P
  have htcP := htc P
  obtain hko | ⟨t, I, hko⟩ : (braidSend K E kdf (c.st P) r).1 = none ∨
      ∃ t I, (braidSend K E kdf (c.st P) r).1 = some (t, I) := by
    rcases (braidSend K E kdf (c.st P) r).1 with _ | ⟨t, I⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t, I, rfl⟩
  all_goals rw [hko] at hks
  · obtain ⟨rfl, hnk'⟩ := hks
    simp only [SCKADef.step, mlkemBraid, hko, SCKAConf.record]
    refine ⟨κ', ?_, fun Q => ?_, fun Q => ?_, fun Q => ?_, pairOr_update hp', fun Q => ?_⟩
    · simp only [Bool.and_eq_true]
      refine ⟨⟨hok, decide_eq_true (by omega)⟩, ?_⟩
      rw [hpa, hts]
      exact keysPrefix_keyList _ (ep_sub_le_nk _)
    · rcases eq_or_ne Q P with rfl | hQ
      · simp [hep, hposP]
      · simp [Function.update_of_ne hQ, hpos Q]
    · rcases eq_or_ne Q P with rfl | hQ
      · simp only [Function.update_self, hep, hts]
        omega
      · simp [Function.update_of_ne hQ, htc Q]
    · rcases eq_or_ne Q P with rfl | hQ
      · simp [hpa, hnk']
      · simp [Function.update_of_ne hQ, hkeys Q]
    · rcases eq_or_ne Q P with rfl | hQ
      · intro m hm
        simp only [Function.update_self, Function.update_of_ne hne, List.mem_append,
          List.mem_singleton] at hm ⊢
        rcases hm with hm | rfl
        · exact msgOk_sender (hmsgs Q m hm) hsm
        · exact hnew
      · obtain rfl := party_eq_other hQ
        intro m hm
        simp only [Function.update_of_ne hQ, party_other_other, Function.update_self] at hm ⊢
        have hm' := hmsgs _ m hm
        rw [party_other_other] at hm'
        exact msgOk_receiver hm' hrm
  · obtain ⟨hl, hrec⟩ := keyStep_some hks
    have hb' := keyStep_peer hks
    simp only [SCKADef.step, mlkemBraid, hko, SCKAConf.record]
    refine ⟨κ', ?_, fun Q => ?_, fun Q => ?_, fun Q => ?_, pairOr_update hp', fun Q => ?_⟩
    · simp only [Bool.and_eq_true, Function.update_self]
      refine ⟨⟨⟨hok, decide_eq_true (by omega)⟩, by rw [hpa, hpb]; exact hrec⟩, ?_⟩
      rw [hpa, hl, hts]
      exact keysPrefix_keyList _ (by omega)
    · rcases eq_or_ne Q P with rfl | hQ
      · simp [hep, hposP]
      · simp [Function.update_of_ne hQ, hpos Q]
    · rcases eq_or_ne Q P with rfl | hQ
      · simp only [Function.update_self, hep, hts]
        omega
      · simp [Function.update_of_ne hQ, htc Q]
    · rcases eq_or_ne Q P with rfl | hQ
      · simp [hpa, hl]
      · obtain rfl := party_eq_other hQ
        simp [Function.update_of_ne hQ, hpb, hb']
    · rcases eq_or_ne Q P with rfl | hQ
      · intro m hm
        simp only [Function.update_self, Function.update_of_ne hne, List.mem_append,
          List.mem_singleton] at hm ⊢
        rcases hm with hm | rfl
        · exact msgOk_sender (hmsgs Q m hm) hsm
        · exact hnew
      · obtain rfl := party_eq_other hQ
        intro m hm
        simp only [Function.update_of_ne hQ, party_other_other, Function.update_self] at hm ⊢
        have hm' := hmsgs _ m hm
        rw [party_other_other] at hm'
        exact msgOk_receiver hm' hrm

/-- A delivery keeps the invariant. -/
theorem braidInv_recv [DecidableEq Key]
    {c : SCKAConf (BraidState DK ES W Ch) (BraidMsg Ch) Key} (hinv : BraidInv K E kdf c)
    (P : SCKAParty) (n : ℕ) :
    BraidInv K E kdf ((mlkemBraid K E kdf).step c (.recv P n)) := by
  obtain ⟨κ, hok, hpos, htc, hkeys, hpair, hmsgs⟩ := hinv
  obtain hn | ⟨ρ, ts, hn⟩ : msgAt (c.msgs P.other) n = none ∨
      ∃ ρ ts, msgAt (c.msgs P.other) n = some (ρ, ts) := by
    rcases msgAt (c.msgs P.other) n with _ | ⟨ρ, ts⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨ρ, ts, rfl⟩
  · simp only [SCKADef.step, hn]
    exact ⟨κ, hok, hpos, htc, hkeys, hpair, hmsgs⟩
  have hm := hmsgs P.other _ (msgAt_mem hn)
  rw [party_other_other] at hm
  obtain ⟨e', body⟩ := ρ
  have hts1 : ts + 1 = e' := hm.1
  have hpP := pairOr_party hpair P
  obtain ⟨⟨κ', hp', hks⟩, hsm, hrm, hle1, hle2⟩ := braidRecv_step (hpos P) hpP hm
  have hnk := ep_sub_le_nk (braidRecvAt K E kdf (c.st P) e' body).2
  have hne := party_other_ne P
  have hpb := hkeys P.other
  have hpa := hkeys P
  have hposP := hpos P
  have htcP := htc P
  obtain hko | ⟨t, I, hko⟩ : (braidRecvAt K E kdf (c.st P) e' body).1 = none ∨
      ∃ t I, (braidRecvAt K E kdf (c.st P) e' body).1 = some (t, I) := by
    rcases (braidRecvAt K E kdf (c.st P) e' body).1 with _ | ⟨t, I⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t, I, rfl⟩
  all_goals rw [hko] at hks
  · obtain ⟨rfl, hnk'⟩ := hks
    simp only [SCKADef.step, hn, mlkemBraid, braidRecv, hko, SCKAConf.record]
    refine ⟨κ', ?_, fun Q => ?_, fun Q => ?_, fun Q => ?_, pairOr_update hp', fun Q => ?_⟩
    · simp only [Bool.and_eq_true, Function.update_self]
      refine ⟨⟨hok, by simp; omega⟩, ?_⟩
      rw [hpa, ← hnk']
      exact keysPrefix_keyList _ (by omega)
    · rcases eq_or_ne Q P with rfl | hQ
      · simp only [Function.update_self]
        omega
      · simp [Function.update_of_ne hQ, hpos Q]
    · rcases eq_or_ne Q P with rfl | hQ
      · simp only [Function.update_self]
        omega
      · simp [Function.update_of_ne hQ, htc Q]
    · rcases eq_or_ne Q P with rfl | hQ
      · simp [hpa, hnk']
      · simp [Function.update_of_ne hQ, hkeys Q]
    · rcases eq_or_ne Q P with rfl | hQ
      · intro m hm
        simp only [Function.update_self, Function.update_of_ne hne]
        exact msgOk_sender (hmsgs Q m hm) hsm
      · obtain rfl := party_eq_other hQ
        intro m hm
        simp only [Function.update_of_ne hQ, party_other_other, Function.update_self]
        have hm' := hmsgs _ m hm
        rw [party_other_other] at hm'
        exact msgOk_receiver hm' hrm
  · obtain ⟨hl, hrec⟩ := keyStep_some hks
    have hb' := keyStep_peer hks
    simp only [SCKADef.step, hn, mlkemBraid, braidRecv, hko, SCKAConf.record]
    refine ⟨κ', ?_, fun Q => ?_, fun Q => ?_, fun Q => ?_, pairOr_update hp', fun Q => ?_⟩
    · simp only [Bool.and_eq_true, Function.update_self]
      refine ⟨⟨⟨hok, by simp; omega⟩, by rw [hpa, hpb]; exact hrec⟩, ?_⟩
      rw [hpa, hl]
      exact keysPrefix_keyList _ (by omega)
    · rcases eq_or_ne Q P with rfl | hQ
      · simp only [Function.update_self]
        omega
      · simp [Function.update_of_ne hQ, hpos Q]
    · rcases eq_or_ne Q P with rfl | hQ
      · simp only [Function.update_self]
        omega
      · simp [Function.update_of_ne hQ, htc Q]
    · rcases eq_or_ne Q P with rfl | hQ
      · simp [hpa, hl]
      · obtain rfl := party_eq_other hQ
        simp [Function.update_of_ne hQ, hpb, hb']
    · rcases eq_or_ne Q P with rfl | hQ
      · intro m hm
        simp only [Function.update_self, Function.update_of_ne hne]
        exact msgOk_sender (hmsgs Q m hm) hsm
      · obtain rfl := party_eq_other hQ
        intro m hm
        simp only [Function.update_of_ne hQ, party_other_other, Function.update_self]
        have hm' := hmsgs _ m hm
        rw [party_other_other] at hm'
        exact msgOk_receiver hm' hrm

/-- A send keeps the invariant, under KEM correctness. -/
theorem braidInv_send [DecidableEq Key] (hs : K.SplitLaw) (hc : K.Correct)
    {c : SCKAConf (BraidState DK ES W Ch) (BraidMsg Ch) Key} (hinv : BraidInv K E kdf c)
    (P : SCKAParty) (r : KC × EC) :
    BraidInv K E kdf ((mlkemBraid K E kdf).step c (.send P r)) := by
  obtain ⟨κ, -, -, -, -, hpair, -⟩ := id hinv
  exact braidInv_send_local hinv P r (braidPairOr_localCorrect hs hc (pairOr_party hpair P) r)

/-- Every step keeps the invariant. -/
theorem braidInv_step [DecidableEq Key] (hs : K.SplitLaw) (hc : K.Correct)
    {c : SCKAConf (BraidState DK ES W Ch) (BraidMsg Ch) Key} (hinv : BraidInv K E kdf c)
    (act : SCKAAct (KC × EC)) : BraidInv K E kdf ((mlkemBraid K E kdf).step c act) := by
  cases act with
  | send P r => exact braidInv_send hs hc hinv P r
  | recv P n => exact braidInv_recv hinv P n

/-- The invariant holds along every run. -/
theorem braidInv_run [Inhabited Key] [DecidableEq Key] (hs : K.SplitLaw) (hc : K.Correct)
    (acts : List (SCKAAct (KC × EC))) : BraidInv K E kdf ((mlkemBraid K E kdf).run () acts) := by
  unfold SCKADef.run
  suffices h : ∀ c, BraidInv K E kdf c →
      BraidInv K E kdf (acts.foldl (mlkemBraid K E kdf).step c) from h _ braidInv_init
  induction acts with
  | nil => exact fun _ h => h
  | cons a acts ih => exact fun c h => ih _ (braidInv_step hs hc h a)

end Lemmas

/-- **Correctness of the ML-KEM Braid**: under the split law and correctness of the
incremental KEM (and the decoding law of the erasure code, a field of `ErasureCode`), every
run of the Braid keeps every assertion of the SCKA runs: consistent keys, unique epochs, known
prefix, monotone `t_snd` and matching epoch. -/
theorem mlkemBraid_correct [Inhabited Key] [DecidableEq Key] {K : IncrKEM KC EC DK ES SS W}
    (E : ErasureCode W Ch) (kdf : SS → ℕ → Key) (hs : K.SplitLaw) (hc : K.Correct) :
    (mlkemBraid K E kdf).Correct := by
  intro ik acts
  obtain ⟨κ, hok, -⟩ := braidInv_run hs hc acts (E := E) (kdf := kdf)
  exact hok

end CatCrypt.Crypto.Messaging

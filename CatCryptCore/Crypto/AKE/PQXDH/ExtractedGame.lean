/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.PQXDH.SquareCorrespondence
public import CatCryptCore.Crypto.AKE.PQXDHSquareGDH
public import CatCryptCore.Crypto.AKE.X3DH.ExtractedGame

/-!
# The multi-session PQXDH game over the extracted functions

`extGameK Pa κ coins encX encW encPK encSK encSS encM` is the game of the PQXDH protocol whose
cryptographic operations are the extracted functions of the Rust crate `pqxdh-hax` in the
`Pqxdh.PqxdhDeps` instance in scope, at a key-derivation operation
`κ : KDFOp T (PInp (Array Int) (Array Int)) K` on the arrays that the extracted functions compute.
The secrets are drawn uniformly from a type `Sx` and encoded by `encX`; the KEM key pairs of
responder sessions are drawn from `Pa.keygen`, and the encapsulation randomness of an initiator
from `coins`. The group elements of the adversary events are encoded by `encW`, and their
encapsulations are arrays. The state holds the encapsulations as arrays. The outputs of the
extracted functions are not decoded:
* the public keys read by the adversary are the arrays `Pqxdh.dh_pub (encX x)`;
* an initiator completes on the bundle of the responder's encoded secrets and encoded KEM public
  key, signed by `Pqxdh.sign` as in `Pqxdh.create_bundle`, and the encoded randomness, with the
  one-time prekey; it records the encapsulation of the message of `Pqxdh.initiate`, and its key
  is `κ.derive` at the arguments of the key derivation of `Pqxdh.initiate` (`initKdfInp`,
  `initiate_key`);
* a responder completes on the message of the encoded identity key of the initiator, the encoded
  ephemeral key and the delivered encapsulation; its key is `κ.derive` at the arguments of the
  key derivation of `Pqxdh.respond` (`respKdfInp`, `respond_key`);
* a query of the adversary to the key derivation at `i : PInp W SS` is `κ.query` at
  `inpMap encW encSS i`.
The results of the two signature verifications of `Pqxdh.initiate` are dropped, and the extracted
functions check no public key: a key is returned whatever the bundle or message is.

`extGame Pa coins encX encW encPK encSK encSS encM decK` is the game at the fixed key derivation
`extKDF id id decK`, the extracted `Pqxdh.kdf` on the arrays, decoded by `decK`.

The model is the square model at the KEM `encKEM P encC dec`, whose encapsulations are the
arrays `encC c`: its key generation is that of `P`, its encapsulation that of `P` with the
encapsulation encoded, and its decapsulation of an array `a` is `dec sk a`. A KEM assumption on
the model is stated for this scheme. Under
`PqxdhSquareHom G P encX decX encW encPK encSK encC encSS encM encK encaps coins dec H`, the game
at every `κ` is the real game of the square model over the secrets `Sx`,
`realGameK (encKEM P encC dec) (κ.comap (inpMap encW encSS)) ((x3dhAlg G).comapKey decX)`, with
the group elements of its answers encoded by `encW` (`extGameK_eq`, `extSysK_eq`). With `decK` a
left inverse of `encK`, `extKDF` is `H` (`extKDF_eq`), so the game `extGame` is the encoded real
game at `fixedKDF H` (`extGame_eq`, `extSys_eq`). No public value, key or shared secret is
decoded. With `Sx = S`, `decX = id` and `decW`, `decSS` left inverses of `encW`, `encSS`, the game
at the lazily sampled random function on decoded inputs, with its answers decoded, is the real
game of `encKEM P encC dec` over `G` in the random-oracle model (`extGameK_lazy_decode`), and its
system realizes `F_AKE` behind `pqxdhSim (encKEM P encC dec) G` with the gap Diffie–Hellman bound
of the square model (`extSysK_lazy_realizesSim_gapDH`). The session context in the argument of
`κ` is supplied by the game: the extracted `Pqxdh.kdf` takes none, and under the hom record `H`
does not depend on it when `encK` is injective, whereas the random function of `lazyKDF` separates
the sessions by it.

## Main definitions

* `encKEM` — a KEM with its encapsulations encoded and a decapsulation on arrays.
* `inpMap` — the input of the key derivation with its values mapped.
* `extBundle` — the bundle of a responder as `Pqxdh.create_bundle` forms it.
* `initKdfInp`, `respKdfInp` — the input of the key derivation on arrays.
* `extKDF` — the extracted key derivation at encodings.
* `extCompleteK`, `extSendK`, `extAdvK` — the adversary steps of the game.
* `extGameK`, `extGame` — the game at a key-derivation operation and at `extKDF`.

## Main results

* `initiate_key`, `respond_key` — the extracted keys are `Pqxdh.kdf` at the arguments that
  `initKdfInp` and `respKdfInp` collect.
* `extCompleteK_eq`, `extSendK_eq`, `extAdvK_eq` — each step is the step of the square model
  over `Sx` at `encKEM P encC dec` with its answers encoded.
* `extGameK_eq`, `extSysK_eq` — the game and its system are those of the encoded square model.
* `extGameK_lazy_decode`, `extSysK_lazy_realizesSim_gapDH` — the random-oracle-model statements
  at `decX = id`.
* `extKDF_eq`, `extGame_eq`, `extSys_eq` — the game at the extracted key derivation.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.PQXDH.ExtractedGame

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.AKE.X3DHSquare (Inp aliceInp bobInp RSt ROut ltAt keyed realHon
  ephPubOf opkOf corruptRStep realAdv fixedKDF fixedKDF_comap lazyKDF KDFOp rInit AKEAlg x3dhAlg)
open CatCrypt.Crypto.AKE.PQXDHSquare
open CatCrypt.Crypto.AKE.PQXDH.SquareCorrespondence
open CatCrypt.Crypto.KEM.Games (Scheme)

variable {S Sx W K PK SK SS C M : Type} [Field S] [Pqxdh.PqxdhDeps]

/-! ## The model at encoded encapsulations -/

/-- **The KEM `P` at encoded encapsulations**: key generation is that of `P`, encapsulation is
that of `P` with the encapsulation encoded by `encC`, and the decapsulation of an array `a`
under `sk` is `dec sk a`; no array is rejected. -/
noncomputable def encKEM (P : Scheme PK SK SS C) (encC : C → Array Int)
    (dec : SK → Array Int → SS) : Scheme PK SK SS (Array Int) where
  keygen := P.keygen
  encaps pk := (P.encaps pk).map fun kc => (kc.1, encC kc.2)
  decaps sk a := some (dec sk a)

/-- The input of the key derivation with its Diffie–Hellman values mapped by `f` and its shared
secret by `g`. -/
def inpMap {W' SS' : Type} (f : W → W') (g : SS → SS') (i : PInp W SS) : PInp W' SS' :=
  (i.1.map f, g i.2)

omit [Pqxdh.PqxdhDeps] in
/-- Mapping by left inverses undoes the map. -/
theorem inpMap_inpMap_of_leftInverse {W' SS' : Type} {f : W → W'} {f' : W' → W}
    {g : SS → SS'} {g' : SS' → SS} (hf : ∀ w, f' (f w) = w) (hg : ∀ s, g' (g s) = s)
    (i : PInp W SS) : inpMap f' g' (inpMap f g i) = i := by
  simp only [inpMap, X3DHSquare.Inp.map_map_of_leftInverse hf, hg]

section Inputs

variable (encX : Sx → Array Int) (encPK : PK → Array Int)

/-- The bundle of the encoded secrets `ik`, `spk`, `opk` of a responder and its encoded KEM
public key `pk`, as `Pqxdh.create_bundle` forms it. -/
def extBundle (ik spk opk : Sx) (pk : PK) :
    Array Int × Array Int × Array Int × Array Int × Array Int × Array Int :=
  Pqxdh.PqxdhPreKeyBundle (Pqxdh.dh_pub (encX ik)) (Pqxdh.dh_pub (encX spk))
    (Pqxdh.dh_pub (encX opk)) (encPK pk) (Pqxdh.sign (encX ik) (Pqxdh.dh_pub (encX spk)))
    (Pqxdh.sign (encX ik) (Pqxdh.kem_pk_encode (encPK pk)))

/-- The input of the key derivation of `Pqxdh.initiate` with the one-time prekey at the session
context `c`, the encoded secrets `ik`, `ek`, the bundle `b` and the randomness `m`: the context,
the four Diffie–Hellman values and the encapsulated secret, as arrays. -/
def initKdfInp (c : SessionId × PartyId × PartyId) (ik ek : Array Int)
    (b : Array Int × Array Int × Array Int × Array Int × Array Int × Array Int)
    (m : Array Int) : PInp (Array Int) (Array Int) :=
  (⟨c.1, c.2.1, c.2.2, Pqxdh.dh ik (Pqxdh.«.spk» b), Pqxdh.dh ek (Pqxdh.«.ik» b),
    Pqxdh.dh ek (Pqxdh.«.spk» b), Pqxdh.dh ek (Pqxdh.«.opk» b)⟩,
    (Pqxdh.kem_encaps (Pqxdh.«.pqpk» b) m).2)

/-- The input of the key derivation of `Pqxdh.respond` with the one-time prekey at the session
context `c`, the encoded secrets `ik`, `spk`, `opk`, `sk` and the message `msg`: the context, the
four Diffie–Hellman values and the decapsulated secret, as arrays. -/
def respKdfInp (c : SessionId × PartyId × PartyId) (ik spk opk sk : Array Int)
    (msg : Array Int × Array Int × Array Int × Array Int) : PInp (Array Int) (Array Int) :=
  (⟨c.1, c.2.1, c.2.2, Pqxdh.dh spk (Pqxdh.«.ik_a» msg), Pqxdh.dh ik (Pqxdh.«.ek_a» msg),
    Pqxdh.dh spk (Pqxdh.«.ek_a» msg), Pqxdh.dh opk (Pqxdh.«.ek_a» msg)⟩,
    Pqxdh.kem_decaps sk (Pqxdh.«.kem_ct» msg))

end Inputs

/-- The key of `Pqxdh.initiate` with the one-time prekey is `Pqxdh.kdf` at the arguments that
`initKdfInp` collects. -/
theorem initiate_key (ik ek : Array Int)
    (b : Array Int × Array Int × Array Int × Array Int × Array Int × Array Int) (m : Array Int) :
    (Pqxdh.initiate ik ek b m true).1 =
      Pqxdh.kdf (Pqxdh.dh ik (Pqxdh.«.spk» b)) (Pqxdh.dh ek (Pqxdh.«.ik» b))
        (Pqxdh.dh ek (Pqxdh.«.spk» b)) (Pqxdh.dh ek (Pqxdh.«.opk» b))
        (Pqxdh.kem_encaps (Pqxdh.«.pqpk» b) m).2 := by
  simp only [Pqxdh.initiate, ↓reduceIte]

/-- The key of `Pqxdh.respond` with the one-time prekey is `Pqxdh.kdf` at the arguments that
`respKdfInp` collects. -/
theorem respond_key (ik spk opk sk : Array Int)
    (msg : Array Int × Array Int × Array Int × Array Int) :
    Pqxdh.respond ik spk opk sk msg true =
      Pqxdh.kdf (Pqxdh.dh spk (Pqxdh.«.ik_a» msg)) (Pqxdh.dh ik (Pqxdh.«.ek_a» msg))
        (Pqxdh.dh spk (Pqxdh.«.ek_a» msg)) (Pqxdh.dh opk (Pqxdh.«.ek_a» msg))
        (Pqxdh.kem_decaps sk (Pqxdh.«.kem_ct» msg)) := by
  simp only [Pqxdh.respond, ↓reduceIte]

/-- **The extracted key derivation** at encodings: `Pqxdh.kdf` at the encoded Diffie–Hellman
values and the encoded shared secret of an input, decoded by `decK`. -/
def extKDF {W' SS' : Type} (encW : W' → Array Int) (encSS : SS' → Array Int)
    (decK : Array Int → K) (i : PInp W' SS') : K :=
  decK (Pqxdh.kdf (encW i.1.dh1) (encW i.1.dh2) (encW i.1.dh3) (encW i.1.dh4) (encSS i.2))

section Steps

variable [Fintype Sx] [Nonempty Sx] [DecidableEq W] [Fintype K] [Nonempty K] {T : Type}
  (Pa : Scheme PK SK SS (Array Int)) (κ : KDFOp T (PInp (Array Int) (Array Int)) K)
  (coins : PMF M) (encX : Sx → Array Int) (encW : W → Array Int) (encPK : PK → Array Int)
  (encSK : SK → Array Int) (encSS : SS → Array Int) (encM : M → Array Int)

/-- The completion of the initiator session `x = (sid, a)`: `Pqxdh.initiate` with the encoded
secrets of `a` on the bundle of the peer `b` and encoded randomness drawn from `coins`, with the
one-time prekey; the encapsulation of its message is recorded, and the key is `κ.derive` at the
input of its key derivation. -/
noncomputable def extCompleteK (s : PStT Sx W K PK SK (Array Int) T) (x : Inst) :
    PMF (POut Sx (Array Int) K PK (Array Int) × PStT Sx W K PK SK (Array Int) T) :=
  match s.x.st.recs x, s.x.eph x with
  | some r, some ek =>
    match opkOf s.x x.1 r.peer, pkOf s x.1 r.peer with
    | some opk, some pk =>
      if r.role = .initiator ∧ r.key.isNone then
        (ltAt s.x x.2).bind fun la => (ltAt la.2 r.peer).bind fun lb =>
          coins.bind fun m =>
            let o := Pqxdh.initiate (encX la.1.1) (encX ek)
              (extBundle encX encPK lb.1.1 lb.1.2 opk pk) (encM m) true
            let ct := Function.update s.ct x (some o.2.1.2.2.1)
            (κ.derive s.ro x (initKdfInp (x.1, x.2, r.peer) (encX la.1.1) (encX ek)
              (extBundle encX encPK lb.1.1 lb.1.2 opk pk) (encM m))).map fun q =>
                (.inl .ack, pKeyed { s with x := lb.2, ct := ct } x r q.1 q.2)
      else PMF.pure (.inl .ack, s)
    | _, _ => PMF.pure (.inl .ack, s)
  | _, _ => PMF.pure (.inl .ack, s)

/-- The completion of the responder session `x = (sid, b)` on the ephemeral public key `e` and
the encapsulation `c`: the key is `κ.derive` at the input of the key derivation of
`Pqxdh.respond` with the encoded secrets of `b` and its encoded KEM secret key, on the message of
the encoded identity key `Pqxdh.dh_pub` of the peer `a`, the encoded `e` and `c`, with the one-time
prekey. -/
noncomputable def extSendK (s : PStT Sx W K PK SK (Array Int) T) (x : Inst) (e : W)
    (c : Array Int) :
    PMF (POut Sx (Array Int) K PK (Array Int) × PStT Sx W K PK SK (Array Int) T) :=
  match s.x.st.recs x, s.x.eph x, s.kem x with
  | some r, some opk, some kp =>
    if r.role = .responder ∧ r.key.isNone then
      (ltAt s.x x.2).bind fun lb => (ltAt lb.2 r.peer).bind fun la =>
        (κ.derive s.ro x (respKdfInp (x.1, r.peer, x.2) (encX lb.1.1) (encX lb.1.2)
          (encX opk) (encSK kp.2) (Pqxdh.dh_pub (encX la.1.1), encW e, c,
            #[0, 0, 0, 1]))).map fun q => (.inl .ack, pKeyed { s with x := la.2 } x r q.1 q.2)
    else PMF.pure (.inl .ack, s)
  | _, _, _ => PMF.pure (.inl .ack, s)

/-- A step of the adversary port; the public keys are the arrays of `Pqxdh.dh_pub`, and a query
to the key derivation at `i` is answered by `κ.query` at `inpMap encW encSS i`. -/
noncomputable def extAdvK (s : PStT Sx W K PK SK (Array Int) T) :
    PAEv W SS (Array Int) →
      PMF (POut Sx (Array Int) K PK (Array Int) × PStT Sx W K PK SK (Array Int) T)
  | .idle => PMF.pure (.inl .ack, s)
  | .poll => PMF.pure (.inl (.notice (pollStep s.x.st).2),
      { s with x := { s.x with st := (pollStep s.x.st).1 } })
  | .pub pid => (ltAt s.x pid).map fun l =>
      (.inl (.pub (Pqxdh.dh_pub (encX l.1.1)) (Pqxdh.dh_pub (encX l.1.2))), { s with x := l.2 })
  | .ephPub sid pid => PMF.pure
      (.inl (.eph ((s.x.eph (sid, pid)).map fun y => Pqxdh.dh_pub (encX y))), s)
  | .pqPub sid pid => PMF.pure (.inr (pkOf s sid pid, s.ct (sid, pid)), s)
  | .corrupt pid => (corruptRStep s.x pid).map fun p => (.inl p.1, { s with x := p.2 })
  | .complete sid pid => extCompleteK κ coins encX encPK encM s (sid, pid)
  | .send sid pid e c => extSendK κ encX encW encSK s (sid, pid) e c
  | .kdf i => (κ.query s.ro (inpMap encW encSS i)).map fun p =>
      (.inl (.hash p.1), { s with ro := p.2 })

/-- **The PQXDH game over the extracted functions at the key derivation `κ`**: a trivial key, the
honest step is that of the square model with the key pairs of `Pa`, and the adversary step is the
step of the protocol whose cryptographic operations are the extracted functions, with the key
derivation answered by `κ`. -/
noncomputable def extGameK :
    KeyedGame (HEv ⊕ PAEv W SS (Array Int)) (HOut K ⊕ POut Sx (Array Int) K PK (Array Int)) where
  Key := Unit
  State := PStT Sx W K PK SK (Array Int) T
  keyDist := PMF.pure ()
  oracle _ s
    | .inl h => (pqHonK Pa (κ.comap (inpMap encW encSS)) s h).map fun p => (.inl p.1, p.2)
    | .inr a => (extAdvK κ coins encX encW encPK encSK encSS encM s a).map
        fun p => (.inr p.1, p.2)
  init := ⟨rInit, fun _ => none, fun _ => none, κ.init⟩

end Steps

/-- **The PQXDH game over the extracted functions**, with the key derivation the extracted
`Pqxdh.kdf` on the arrays, decoded by `decK` (`extKDF` at the identity encodings). -/
noncomputable def extGame [Fintype Sx] [Nonempty Sx] [DecidableEq W] [Fintype K] [Nonempty K]
    (Pa : Scheme PK SK SS (Array Int)) (coins : PMF M) (encX : Sx → Array Int)
    (encW : W → Array Int) (encPK : PK → Array Int) (encSK : SK → Array Int)
    (encSS : SS → Array Int) (encM : M → Array Int) (decK : Array Int → K) :
    KeyedGame (HEv ⊕ PAEv W SS (Array Int)) (HOut K ⊕ POut Sx (Array Int) K PK (Array Int)) :=
  extGameK Pa (fixedKDF (extKDF id id decK)) coins encX encW encPK encSK encSS encM

variable {G : DHGroup S W} {P : Scheme PK SK SS C} {encX : Sx → Array Int} {decX : Sx → S}
  {encW : W → Array Int} {encPK : PK → Array Int} {encSK : SK → Array Int}
  {encC : C → Array Int} {encSS : SS → Array Int} {encM : M → Array Int}
  {encK : K → Array Int} {encaps : PK → M → SS × C} {coins : PMF M} {dec : SK → Array Int → SS}
  {H : PInp W SS → K} {decK : Array Int → K} {T : Type}
  {κ : KDFOp T (PInp (Array Int) (Array Int)) K}

/-- The input of the initiator's key derivation at encoded secrets, a bundle of encoded group
elements with an encoded KEM public key, and encoded randomness is the initiator's input
`aliceInp` at the exponents of the secrets and the encapsulated secret, encoded. -/
theorem initKdfInp_square
    (h : PqxdhSquareHom G P encX decX encW encPK encSK encC encSS encM encK encaps coins dec H)
    (c : SessionId × PartyId × PartyId) (ik ek : Sx) (IKB SPKB OPKB : W) (pk : PK) (m : M)
    (sig₁ sig₂ : Array Int) :
    initKdfInp c (encX ik) (encX ek) (encW IKB, encW SPKB, encW OPKB, encPK pk, sig₁, sig₂)
        (encM m) =
      inpMap encW encSS (aliceInp G c.1 c.2.1 c.2.2 (decX ik) (decX ek) IKB SPKB OPKB,
        (encaps pk m).1) := by
  simp only [initKdfInp, inpMap, X3DHSquare.Inp.map, Pqxdh.«.ik», Pqxdh.«.spk», Pqxdh.«.opk»,
    Pqxdh.«.pqpk», h.dh, h.kem_encaps, aliceInp]

/-- The input of the responder's key derivation at encoded secrets and a message of encoded group
elements and an array `a` is the responder's input `bobInp` at the exponents of the secrets and
the decapsulation `dec sk a`, encoded. -/
theorem respKdfInp_square
    (h : PqxdhSquareHom G P encX decX encW encPK encSK encC encSS encM encK encaps coins dec H)
    (c : SessionId × PartyId × PartyId) (IKA E : W) (ik spk opk : Sx) (sk : SK)
    (a oid : Array Int) :
    respKdfInp c (encX ik) (encX spk) (encX opk) (encSK sk) (encW IKA, encW E, a, oid) =
      inpMap encW encSS (bobInp G c.1 c.2.1 c.2.2 IKA E (decX ik) (decX spk) (decX opk),
        dec sk a) := by
  simp only [respKdfInp, inpMap, X3DHSquare.Inp.map, Pqxdh.«.ik_a», Pqxdh.«.ek_a»,
    Pqxdh.«.kem_ct», h.dh, h.kem_decaps, bobInp]

section Eq

variable [Fintype Sx] [Nonempty Sx] [DecidableEq W] [Fintype K] [Nonempty K]

omit [DecidableEq W] [Fintype K] [Nonempty K] in
/-- The completion of an initiator is that of the square model over `Sx` at the KEM
`encKEM P encC dec` with the key derivation `κ` at encoded inputs, its answer encoded. -/
theorem extCompleteK_eq
    (h : PqxdhSquareHom G P encX decX encW encPK encSK encC encSS encM encK encaps coins dec H)
    (s : PStT Sx W K PK SK (Array Int) T) (x : Inst) :
    extCompleteK κ coins encX encPK encM s x =
      (pqCompleteK (encKEM P encC dec) (κ.comap (inpMap encW encSS))
        ((x3dhAlg G).comapKey decX) s x).map fun p => (Sum.map (ROut.mapW encW) id p.1, p.2) := by
  unfold extCompleteK pqCompleteK
  cases s.x.st.recs x with
  | none => simp only [PMF.pure_map, Sum.map_inl, ROut.mapW]
  | some r =>
    cases s.x.eph x with
    | none => simp only [PMF.pure_map, Sum.map_inl, ROut.mapW]
    | some ek =>
      dsimp only
      cases opkOf s.x x.1 r.peer with
      | none => simp only [PMF.pure_map, Sum.map_inl, ROut.mapW]
      | some opk =>
        cases pkOf s x.1 r.peer with
        | none => simp only [PMF.pure_map, Sum.map_inl, ROut.mapW]
        | some pk =>
          dsimp only
          split_ifs
          · simp only [extBundle, Pqxdh.PqxdhPreKeyBundle, h.dh_pub, encKEM, h.encaps_coins pk,
              PMF.map_comp, PMF.bind_map, initKdfInp_square h, initiate_msg_square_enc h,
              PMF.map_bind, Function.comp_def]
            rfl
          · simp only [PMF.pure_map, Sum.map_inl, ROut.mapW]

omit [DecidableEq W] [Fintype K] [Nonempty K] in
/-- The completion of a responder is that of the square model over `Sx` at the KEM
`encKEM P encC dec` with the key derivation `κ` at encoded inputs, its answer encoded. -/
theorem extSendK_eq
    (h : PqxdhSquareHom G P encX decX encW encPK encSK encC encSS encM encK encaps coins dec H)
    (s : PStT Sx W K PK SK (Array Int) T) (x : Inst) (e : W) (c : Array Int) :
    extSendK κ encX encW encSK s x e c =
      (pqSendK (encKEM P encC dec) (κ.comap (inpMap encW encSS)) ((x3dhAlg G).comapKey decX)
        s x e c).map fun p => (Sum.map (ROut.mapW encW) id p.1, p.2) := by
  unfold extSendK pqSendK
  cases s.x.st.recs x with
  | none => simp only [PMF.pure_map, Sum.map_inl, ROut.mapW]
  | some r =>
    cases s.x.eph x with
    | none => simp only [PMF.pure_map, Sum.map_inl, ROut.mapW]
    | some opk =>
      cases s.kem x with
      | none => simp only [PMF.pure_map, Sum.map_inl, ROut.mapW]
      | some kp =>
        dsimp only [encKEM]
        split_ifs
        · simp only [h.dh_pub, respKdfInp_square h, PMF.map_bind, PMF.map_comp, Function.comp_def]
          rfl
        · simp only [PMF.pure_map, Sum.map_inl, ROut.mapW]

/-- The adversary step is the adversary step of the square model over `Sx` at the KEM
`encKEM P encC dec` with the key derivation `κ` at encoded inputs, its answer encoded. -/
theorem extAdvK_eq
    (h : PqxdhSquareHom G P encX decX encW encPK encSK encC encSS encM encK encaps coins dec H)
    (s : PStT Sx W K PK SK (Array Int) T) (e : PAEv W SS (Array Int)) :
    extAdvK κ coins encX encW encPK encSK encSS encM s e =
      (pqAdvK (encKEM P encC dec) (κ.comap (inpMap encW encSS)) ((x3dhAlg G).comapKey decX)
        s e).map fun p => (Sum.map (ROut.mapW encW) id p.1, p.2) := by
  cases e with
  | complete sid pid => exact extCompleteK_eq h s _
  | send sid pid e c => exact extSendK_eq h s _ e c
  | corrupt pid =>
    simp only [extAdvK, pqAdvK, onX, corruptRStep]
    split_ifs
    · simp only [PMF.pure_map, Sum.map_inl, ROut.mapW]
    · simp only [PMF.map_comp]
      rfl
  | _ => simp [extAdvK, pqAdvK, onX, realAdv, X3DHSquare.realAdvK, ephPubOf, h.dh_pub,
      ROut.mapW, PMF.map_comp, PMF.pure_map, X3DHSquare.KDFOp.comap, AKEAlg.comapKey,
      Option.map_map, Function.comp_def]

/-- **The extracted game is the square model at every key derivation.** Under
`PqxdhSquareHom G P encX decX encW encPK encSK encC encSS encM encK encaps coins dec H`, the game
over the extracted functions at the KEM `encKEM P encC dec` and the key derivation `κ` is the
real PQXDH game of `encKEM P encC dec` and `(x3dhAlg G).comapKey decX` at `κ` on encoded inputs,
with the group elements of its answers encoded by `encW`. -/
theorem extGameK_eq
    (h : PqxdhSquareHom G P encX decX encW encPK encSK encC encSS encM encK encaps coins dec H) :
    extGameK (encKEM P encC dec) κ coins encX encW encPK encSK encSS encM =
      (realGameK (encKEM P encC dec) (κ.comap (inpMap encW encSS))
        ((x3dhAlg G).comapKey decX)).mapOut (Sum.map id (Sum.map (ROut.mapW encW) id)) := by
  have ho : (fun (_ : Unit) (s : PStT Sx W K PK SK (Array Int) T)
      (q : HEv ⊕ PAEv W SS (Array Int)) =>
      (extGameK (encKEM P encC dec) κ coins encX encW encPK encSK encSS encM).oracle () s q) =
      fun _ s q => ((realGameK (encKEM P encC dec) (κ.comap (inpMap encW encSS))
        ((x3dhAlg G).comapKey decX)).mapOut
          (Sum.map id (Sum.map (ROut.mapW encW) id))).oracle () s q := by
    funext _ s q
    cases q with
    | inl e =>
      simp only [extGameK, realGameK, KeyedGame.mapOut, PMF.map_comp]
      rfl
    | inr e =>
      simp only [extGameK, realGameK, KeyedGame.mapOut, extAdvK_eq h, PMF.map_comp]
      rfl
  simp only [extGameK, realGameK, KeyedGame.mapOut] at ho ⊢
  congr

/-- **The system of the extracted game at `κ`** is the system of the encoded real PQXDH game of
`encKEM P encC dec` and `(x3dhAlg G).comapKey decX` with the key derivation `κ` on encoded
inputs. -/
theorem extSysK_eq
    (h : PqxdhSquareHom G P encX decX encW encPK encSK encC encSS encM encK encaps coins dec H) :
    (OProt.oracle (Q := HEv ⊕ PAEv W SS (Array Int))
        (A := HOut K ⊕ POut Sx (Array Int) K PK (Array Int))).sys
        (extGameK (encKEM P encC dec) κ coins encX encW encPK encSK encSS encM) =
      (OProt.oracle (Q := HEv ⊕ PAEv W SS (Array Int))
        (A := HOut K ⊕ POut Sx (Array Int) K PK (Array Int))).sys
        ((realGameK (encKEM P encC dec) (κ.comap (inpMap encW encSS))
          ((x3dhAlg G).comapKey decX)).mapOut (Sum.map id (Sum.map (ROut.mapW encW) id))) :=
  eq_of_heq (OProt.sys_heq_of_eq _ (extGameK_eq h))

end Eq

/-- **The extracted game in the random-oracle model, at the exponents as secrets.** Under
`PqxdhSquareHom G P encS id encW encPK encSK encC encSS encM encK encaps coins dec H`, with `decW`
and `decSS` left inverses of `encW` and `encSS`, the game over the extracted functions with the
key derivation the lazily sampled random function `lazyKDF` on the decoded inputs, its answers
decoded by `decW`, is the real PQXDH game of `encKEM P encC dec` over `G`. -/
theorem extGameK_lazy_decode [Fintype S] [DecidableEq W] [Fintype K] [Nonempty K]
    [DecidableEq SS] {encS : S → Array Int} {decW : Array Int → W} {decSS : Array Int → SS}
    (h : PqxdhSquareHom G P encS id encW encPK encSK encC encSS encM encK encaps coins dec H)
    (hW : ∀ Y, decW (encW Y) = Y) (hSS : ∀ ss, decSS (encSS ss) = ss) :
    (extGameK (encKEM P encC dec) ((lazyKDF (D := PInp W SS) (K := K)).comap (inpMap decW decSS))
        coins encS encW encPK encSK encSS encM).mapOut
        (Sum.map id (Sum.map (ROut.mapW decW) id)) =
      realGameK (encKEM P encC dec) (lazyKDF (D := PInp W SS) (K := K)) (x3dhAlg G) := by
  rw [extGameK_eq h, X3DHSquare.KDFOp.comap_comap_of_leftInverse _
      (inpMap_inpMap_of_leftInverse hW hSS), X3DHSquare.AKEAlg.comapKey_id,
    KeyedGame.mapOut_mapOut]
  have hid : (Sum.map id (Sum.map (ROut.mapW decW) id) ∘ Sum.map id (Sum.map (ROut.mapW encW) id) :
      HOut K ⊕ POut S W K PK (Array Int) → HOut K ⊕ POut S W K PK (Array Int)) = id := by
    funext o
    rcases o with o | o | o <;> simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr, id_eq,
      X3DHSquare.ROut.mapW_mapW_of_leftInverse hW]
  rw [hid, KeyedGame.mapOut_id]

/-- **The extracted PQXDH in the random-oracle model.** Under
`PqxdhSquareHom G P encS id encW encPK encSK encC encSS encM encK encaps coins dec H`, with `decW`
and `decSS` left inverses of `encW` and `encSS`, the system of the game over the extracted
functions with the key derivation the lazily sampled random function `lazyKDF` on the decoded
inputs, its answers decoded by `decW`, realizes `F_AKE` behind `pqxdhSim (encKEM P encC dec) G`:
for every finite set of parties `N` and every environment `Z`, the distance is at most the gap
Diffie–Hellman bound `gdhBoundP (encKEM P encC dec) G N` of the square model at the oracle
reduction of `Z` (`pqxdh_realizesSim_gapDH` transported by `extGameK_lazy_decode`). -/
theorem extSysK_lazy_realizesSim_gapDH [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
    [Inhabited K] [DecidableEq SS] {encS : S → Array Int} {decW : Array Int → W}
    {decSS : Array Int → SS}
    (h : PqxdhSquareHom G P encS id encW encPK encSK encC encSS encM encK encaps coins dec H)
    (hW : ∀ Y, decW (encW Y) = Y) (hSS : ∀ ss, decSS (encSS ss) = ss) (N : Finset PartyId) :
    RealizesSim ((OProt.oracle (Q := HEv ⊕ PAEv W SS (Array Int))
        (A := HOut K ⊕ POut S W K PK (Array Int))).sys
        ((extGameK (encKEM P encC dec)
          ((lazyKDF (D := PInp W SS) (K := K)).comap (inpMap decW decSS))
          coins encS encW encPK encSK encSS encM).mapOut
          (Sum.map id (Sum.map (ROut.mapW decW) id))))
      (F_AKE (SPComp.sample K) true) (pqxdhSim (encKEM P encC dec) G)
      (fun _ Z => PQXDHSquareGDH.gdhBoundP (encKEM P encC dec) G N
        ((OProt.oracle (Q := OEv W SS (Array Int)) (A := OOut S W K PK (Array Int))).reduction
          Z)) := by
  have hs : (OProt.oracle (Q := HEv ⊕ PAEv W SS (Array Int))
      (A := HOut K ⊕ POut S W K PK (Array Int))).sys
      ((extGameK (encKEM P encC dec)
        ((lazyKDF (D := PInp W SS) (K := K)).comap (inpMap decW decSS))
        coins encS encW encPK encSK encSS encM).mapOut
        (Sum.map id (Sum.map (ROut.mapW decW) id))) =
      (OProt.oracle (Q := HEv ⊕ PAEv W SS (Array Int))
        (A := HOut K ⊕ POut S W K PK (Array Int))).sys
        (realGameK (encKEM P encC dec) (lazyKDF (D := PInp W SS) (K := K)) (x3dhAlg G)) :=
    eq_of_heq (OProt.sys_heq_of_eq _ (extGameK_lazy_decode h hW hSS))
  rw [hs]
  exact PQXDHSquareGDH.pqxdh_realizesSim_gapDH (encKEM P encC dec) G N

/-- **The extracted key derivation is `H`.** Under `PqxdhSquareHom`, with `decK` a left inverse
of `encK`, `extKDF encW encSS decK` is `H`. -/
theorem extKDF_eq
    (h : PqxdhSquareHom G P encX decX encW encPK encSK encC encSS encM encK encaps coins dec H)
    (hK : ∀ k, decK (encK k) = k) :
    extKDF encW encSS decK = H := by
  funext i
  obtain ⟨⟨sid, a, b, d1, d2, d3, d4⟩, ss⟩ := i
  simp only [extKDF, h.kdf sid a b, hK]

/-- At the extracted key derivation, the key of an initiator in the game is the decoded key of
`Pqxdh.initiate`. -/
theorem extKDF_initKdfInp (c : SessionId × PartyId × PartyId) (ik ek : Array Int)
    (b : Array Int × Array Int × Array Int × Array Int × Array Int × Array Int) (m : Array Int) :
    extKDF id id decK (initKdfInp c ik ek b m) = decK (Pqxdh.initiate ik ek b m true).1 := by
  rw [initiate_key]
  rfl

/-- At the extracted key derivation, the key of a responder in the game is the decoded key of
`Pqxdh.respond`. -/
theorem extKDF_respKdfInp (c : SessionId × PartyId × PartyId) (ik spk opk sk : Array Int)
    (msg : Array Int × Array Int × Array Int × Array Int) :
    extKDF id id decK (respKdfInp c ik spk opk sk msg) =
      decK (Pqxdh.respond ik spk opk sk msg true) := by
  rw [respond_key]
  rfl

section Fixed

variable [Fintype Sx] [Nonempty Sx] [DecidableEq W] [Fintype K] [Nonempty K]

/-- **The extracted game is the square model.** Under
`PqxdhSquareHom G P encX decX encW encPK encSK encC encSS encM encK encaps coins dec H`, with
`decK` a left inverse of `encK`, the game over the extracted functions at the KEM
`encKEM P encC dec` is the real PQXDH game of `encKEM P encC dec` and
`(x3dhAlg G).comapKey decX` with the key derivation the fixed function `H`, with the group
elements of its answers encoded by `encW`. -/
theorem extGame_eq
    (h : PqxdhSquareHom G P encX decX encW encPK encSK encC encSS encM encK encaps coins dec H)
    (hK : ∀ k, decK (encK k) = k) :
    extGame (encKEM P encC dec) coins encX encW encPK encSK encSS encM decK =
      (realGameK (encKEM P encC dec) (fixedKDF H) ((x3dhAlg G).comapKey decX)).mapOut
        (Sum.map id (Sum.map (ROut.mapW encW) id)) := by
  have hk : extKDF id id decK ∘ inpMap encW encSS = H := by
    rw [← extKDF_eq h hK]
    rfl
  rw [extGame, extGameK_eq h, fixedKDF_comap, hk]

/-- **The system of the extracted game** is the system of the encoded real PQXDH game of
`encKEM P encC dec` and `(x3dhAlg G).comapKey decX` with the key derivation `H`. -/
theorem extSys_eq
    (h : PqxdhSquareHom G P encX decX encW encPK encSK encC encSS encM encK encaps coins dec H)
    (hK : ∀ k, decK (encK k) = k) :
    (OProt.oracle (Q := HEv ⊕ PAEv W SS (Array Int))
        (A := HOut K ⊕ POut Sx (Array Int) K PK (Array Int))).sys
        (extGame (encKEM P encC dec) coins encX encW encPK encSK encSS encM decK) =
      (OProt.oracle (Q := HEv ⊕ PAEv W SS (Array Int))
        (A := HOut K ⊕ POut Sx (Array Int) K PK (Array Int))).sys
        ((realGameK (encKEM P encC dec) (fixedKDF H) ((x3dhAlg G).comapKey decX)).mapOut
          (Sum.map id (Sum.map (ROut.mapW encW) id))) :=
  eq_of_heq (OProt.sys_heq_of_eq _ (extGame_eq h hK))

end Fixed

end CatCrypt.Crypto.AKE.PQXDH.ExtractedGame

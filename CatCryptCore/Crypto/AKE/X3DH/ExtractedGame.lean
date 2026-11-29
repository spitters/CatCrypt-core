/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.X3DH.SquareCorrespondence
public import CatCryptCore.Crypto.AKE.X3DHSquareGDH

/-!
# The multi-session X3DH game over the extracted functions

`extGameK encCtx encX encW κ` is the game of the X3DH protocol whose cryptographic operations are
the extracted functions of the Rust crate `x3dh-hax` in the `X3dh.X3dhDeps` instance in scope, at
a key-derivation operation `κ : KDFOp T (Inp (Array Int)) K` on the arrays that the extracted
functions compute. The secrets are drawn uniformly from a type `Sx` and encoded by `encX`; the
group elements of the adversary events are encoded by `encW`. The honest step is `realHonK κ`.
The state holds the session records, the sampled secrets and the state of `κ`, as in
`RStT Sx K T`. The outputs of the extracted functions are not decoded:
* the public keys read by the adversary are the arrays `X3dh.dh_pub (encX x)`;
* an initiator completes when the input check of `X3dh.initiate` at the context
  `encCtx (sid, a, b)` accepts the bundle `X3dh.create_bundle` of the responder's encoded
  secrets, with the one-time prekey; its key is `κ.derive` at the arguments of the key
  derivation of `X3dh.initiate_checked` (`initKdfInp`, `initiate_checked_key`);
* a responder completes when the input check of `X3dh.respond` accepts the message of the
  initiator's encoded identity key `X3dh.dh_pub (encX ik)` and the encoded ephemeral key; its
  key is `κ.derive` at the arguments of the key derivation of `X3dh.respond_checked`
  (`respKdfInp`, `respond_checked_key`);
* a query of the adversary to the key derivation at an input `i : Inp W` is `κ.query` at
  `i.map encW`.
A rejection of the input check leaves the session without key. The result of the signature
verification of `X3dh.initiate` is dropped: a key is returned whatever it is.

`extGame encCtx encX encW decK` is the game at the fixed key derivation `extKDF encCtx id decK`,
the extracted `X3dh.kdf` on the arrays, decoded by `decK`.

Under `X3dhSquareHom G encCtx encX decX encW encK H`, the game at every `κ` is the real game of
the square model over the secrets `Sx`, `realGameK (κ.comap (Inp.map encW))
((x3dhAlg G).comapKey decX)`, with the group elements of its answers encoded by `encW`
(`KeyedGame.mapOut`, `extGameK_eq`, `extSysK_eq`). With `decK` a left inverse of `encK`,
`extKDF` is `H` (`extKDF_eq`), so the game `extGame` is the encoded real game at
`fixedKDF H` (`extGame_eq`, `extSys_eq`). No group element is decoded, so the statements hold at
X25519, where `encW` is the u-coordinate, which identifies `T` and `-T`, and `Sx` is the key
strings with a sign. With `Sx = S`, `decX = id` and `decW` a left inverse of `encW`, the game
at the lazily sampled random function on decoded inputs, with its answers decoded, is the real
game of `x3dhAlg G` in the random-oracle model, and its system realizes `F_AKE` behind
`x3dhSim G` with the gap Diffie–Hellman bound of the square model
(`extSysK_lazy_realizesSim_gapDH`). That statement has no instance at X25519.

## Main definitions

* `Inp.map`, `AKEAlg.comapKey`, `KDFOp.comap`, `ROut.mapW`, `KeyedGame.mapOut` — the input of
  the key derivation with its values mapped, the algorithms at the exponents of other secrets,
  the key derivation at mapped inputs, the answers with their group elements mapped, and a game
  with its answers mapped.
* `kdfInp`, `initKdfInp`, `respKdfInp` — the input of the key derivation on arrays.
* `extKDF` — the extracted key derivation at encodings.
* `extCompleteK`, `extSendK`, `extAdvK` — the adversary steps of the game.
* `extGameK`, `extGame` — the game at a key-derivation operation and at `extKDF`.

## Main results

* `initiate_checked_key`, `respond_checked_key` — the extracted keys are `X3dh.kdf` at the
  arguments that `initKdfInp` and `respKdfInp` collect.
* `extCompleteK_eq`, `extSendK_eq`, `extAdvK_eq` — each step is the step of the square model
  over `Sx` with its answers encoded.
* `extGameK_eq`, `extSysK_eq` — the game and its system are those of the encoded square model.
* `extSysK_lazy_realizesSim_gapDH` — the random-oracle-model statement at `decX = id`.
* `extKDF_eq`, `extGame_eq`, `extSys_eq` — the game at the extracted key derivation.
-/

@[expose] public section

set_option autoImplicit false

/-! ## Maps of the square model -/

namespace CatCrypt.Crypto.AKE.X3DHSquare

/-- The input of the key derivation with its four Diffie–Hellman values mapped by `f`. -/
def Inp.map {W W' : Type} (f : W → W') (i : Inp W) : Inp W' :=
  ⟨i.sid, i.ini, i.res, f i.dh1, f i.dh2, f i.dh3, f i.dh4⟩

/-- Mapping by a left inverse undoes the map. -/
theorem Inp.map_map_of_leftInverse {W W' : Type} {f : W → W'} {g : W' → W}
    (hgf : ∀ w, g (f w) = w) (i : Inp W) : (i.map f).map g = i := by
  cases i
  simp only [Inp.map, hgf]

/-- **The algorithms at the exponents of other secrets**: the secrets are `Sx`, and each
algorithm of `A` reads the secret `f s`. -/
def AKEAlg.comapKey {S Sx W : Type} (A : AKEAlg S W) (f : Sx → S) : AKEAlg Sx W where
  pub s := A.pub (f s)
  initInp sid a b ik ek IKB SPKB OPKB := A.initInp sid a b (f ik) (f ek) IKB SPKB OPKB
  respInp sid a b IKA E ik spk opk := A.respInp sid a b IKA E (f ik) (f spk) (f opk)

/-- The algorithms at the identity are the algorithms. -/
theorem AKEAlg.comapKey_id {S W : Type} (A : AKEAlg S W) : A.comapKey id = A := by
  cases A
  rfl

/-- **The key derivation at mapped inputs**: the key and the answer at `d` are those of `κ` at
`g d`. -/
def KDFOp.comap {T D D' K : Type} (κ : KDFOp T D K) (g : D' → D) : KDFOp T D' K where
  init := κ.init
  start := κ.start
  derive t x d := κ.derive t x (g d)
  query t d := κ.query t (g d)

/-- The key derivation at the inputs mapped by `g` and then by `f`, with `g` a left inverse of
`f`, is the key derivation. -/
theorem KDFOp.comap_comap_of_leftInverse {T D D' K : Type} (κ : KDFOp T D K) {f : D → D'}
    {g : D' → D} (hgf : ∀ d, g (f d) = d) : (κ.comap g).comap f = κ := by
  cases κ
  simp only [KDFOp.comap, hgf]

/-- Unfolding lemma of `KDFOp.comap` at `fixedKDF`: the fixed key derivation `H` at the
inputs mapped by `g` is the fixed key derivation `H ∘ g`. -/
theorem fixedKDF_comap {D D' K : Type} (H : D → K) (g : D' → D) :
    (fixedKDF H).comap g = fixedKDF (H ∘ g) :=
  rfl

/-- The answers of the real protocol with their group elements mapped by `f`. -/
def ROut.mapW {S W W' K : Type} (f : W → W') : ROut S W K → ROut S W' K
  | .ack => .ack
  | .notice o => .notice o
  | .pub ik spk => .pub (f ik) (f spk)
  | .eph o => .eph (o.map f)
  | .secret o => .secret o
  | .hash k => .hash k

/-- Mapping by a left inverse undoes the map. -/
theorem ROut.mapW_mapW_of_leftInverse {S W W' K : Type} {f : W → W'} {g : W' → W}
    (hgf : ∀ w, g (f w) = w) (o : ROut S W K) : (o.mapW f).mapW g = o := by
  cases o with
  | eph o => cases o <;> simp only [ROut.mapW, Option.map_some, Option.map_none, hgf]
  | _ => simp only [ROut.mapW, hgf]

end CatCrypt.Crypto.AKE.X3DHSquare

namespace CatCrypt.Crypto.UCTransparent.KeyedGame

variable {Q A A' A'' : Type}

/-- **The game with its answers mapped by `f`**: the keys, the states and the initial state of
`G`, and each answer of the oracle of `G` mapped by `f`. -/
noncomputable def mapOut (G : KeyedGame Q A) (f : A → A') : KeyedGame Q A' where
  Key := G.Key
  State := G.State
  keyDist := G.keyDist
  oracle k s q := (G.oracle k s q).map fun p => (f p.1, p.2)
  init := G.init

/-- Mapping the answers twice is mapping them by the composite. -/
theorem mapOut_mapOut (G : KeyedGame Q A) (f : A → A') (g : A' → A'') :
    (G.mapOut f).mapOut g = G.mapOut (g ∘ f) := by
  simp only [mapOut, PMF.map_comp]
  rfl

/-- Mapping the answers by the identity is the game. -/
theorem mapOut_id (G : KeyedGame Q A) : G.mapOut id = G := by
  cases G
  simp only [mapOut, id_eq, Prod.mk.eta]
  congr
  funext k s q
  exact PMF.map_id _

end CatCrypt.Crypto.UCTransparent.KeyedGame

namespace CatCrypt.Crypto.UCTransparent.OProt

/-- Equal games have equal systems, as terms of their types. -/
theorem sys_heq_of_eq {τ E O Q A : Type} (P : OProt τ E O Q A) {G₁ G₂ : KeyedGame Q A}
    (h : G₁ = G₂) : P.sys G₁ ≍ P.sys G₂ := by
  subst h
  rfl

end CatCrypt.Crypto.UCTransparent.OProt

namespace CatCrypt.Crypto.AKE.X3DH.ExtractedGame

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.AKE.X3DHSquare
open CatCrypt.Crypto.AKE.X3DH.SquareCorrespondence

variable {S Sx W K : Type} [Field S] [X3dh.X3dhDeps]

section Inputs

/-- The input of the key derivation at the session context `c = (sid, a, b)` and the four
Diffie–Hellman values. -/
def kdfInp (c : SessionId × PartyId × PartyId) (d1 d2 d3 d4 : Array Int) : Inp (Array Int) :=
  ⟨c.1, c.2.1, c.2.2, d1, d2, d3, d4⟩

/-- The input of the key derivation of `X3dh.initiate_checked` with the one-time prekey, at the
context `c`, the encoded secrets `ik`, `ek` and the bundle `b`. -/
def initKdfInp (c : SessionId × PartyId × PartyId) (ik ek : Array Int)
    (b : Array Int × Array Int × Array Int × Array Int) : Inp (Array Int) :=
  kdfInp c (X3dh.dh ik (X3dh.«.spk» b)) (X3dh.dh ek (X3dh.«.ik» b))
    (X3dh.dh ek (X3dh.«.spk» b)) (X3dh.dh ek (X3dh.«.opk» b))

/-- The input of the key derivation of `X3dh.respond_checked` with the one-time prekey, at the
context `c`, the encoded secrets `ik`, `spk`, `opk` and the message `m`. -/
def respKdfInp (c : SessionId × PartyId × PartyId) (ik spk opk : Array Int)
    (m : Array Int × Array Int × Array Int) : Inp (Array Int) :=
  kdfInp c (X3dh.dh spk (X3dh.«.ik_a» m)) (X3dh.dh ik (X3dh.«.ek_a» m))
    (X3dh.dh spk (X3dh.«.ek_a» m)) (X3dh.dh opk (X3dh.«.ek_a» m))

end Inputs

/-- The key of `X3dh.initiate_checked` with the one-time prekey is `X3dh.kdf` at the context and
the arguments that `initKdfInp` collects. -/
theorem initiate_checked_key (ctx ik ek : Array Int)
    (b : Array Int × Array Int × Array Int × Array Int) :
    (X3dh.initiate_checked ctx ik ek b true).1 =
      X3dh.kdf ctx (X3dh.dh ik (X3dh.«.spk» b)) (X3dh.dh ek (X3dh.«.ik» b))
        (X3dh.dh ek (X3dh.«.spk» b)) (X3dh.dh ek (X3dh.«.opk» b)) := by
  simp only [X3dh.initiate_checked, ↓reduceIte]

/-- The key of `X3dh.respond_checked` with the one-time prekey is `X3dh.kdf` at the context and
the arguments that `respKdfInp` collects. -/
theorem respond_checked_key (ctx ik spk opk : Array Int) (m : Array Int × Array Int × Array Int) :
    X3dh.respond_checked ctx ik spk opk m true =
      X3dh.kdf ctx (X3dh.dh spk (X3dh.«.ik_a» m)) (X3dh.dh ik (X3dh.«.ek_a» m))
        (X3dh.dh spk (X3dh.«.ek_a» m)) (X3dh.dh opk (X3dh.«.ek_a» m)) := by
  simp only [X3dh.respond_checked, ↓reduceIte]

/-- **The extracted key derivation** at encodings: `X3dh.kdf` at the encoded context and the
encoded Diffie–Hellman values of an input, decoded by `decK`. -/
def extKDF (encCtx : SessionId × PartyId × PartyId → Array Int) (encW : W → Array Int)
    (decK : Array Int → K) (i : Inp W) : K :=
  decK (X3dh.kdf (encCtx (i.sid, i.ini, i.res)) (encW i.dh1) (encW i.dh2) (encW i.dh3)
    (encW i.dh4))

section Steps

variable [Fintype Sx] [Nonempty Sx] {T : Type}
  (encCtx : SessionId × PartyId × PartyId → Array Int) (encX : Sx → Array Int)
  (encW : W → Array Int) (κ : KDFOp T (Inp (Array Int)) K)

/-- The completion of the initiator session `x = (sid, a)`: when the input check of
`X3dh.initiate` at the context `encCtx (sid, a, b)` with the encoded identity and ephemeral
secrets of `a` accepts the bundle `X3dh.create_bundle` of the encoded secrets of the peer `b`, with
the one-time prekey, the key is `κ.derive` at the input of its key derivation. -/
noncomputable def extCompleteK (s : RStT Sx K T) (x : Inst) :
    PMF (ROut Sx (Array Int) K × RStT Sx K T) :=
  match s.st.recs x, s.eph x with
  | some r, some ek =>
    match opkOf s x.1 r.peer with
    | some opk =>
      if r.role = .initiator ∧ r.key.isNone then
        (ltAt s x.2).bind fun la => (ltAt la.2 r.peer).bind fun lb =>
          match X3dh.initiate (encCtx (x.1, x.2, r.peer)) (encX la.1.1) (encX ek)
              (X3dh.create_bundle (encX lb.1.1) (encX lb.1.2) (encX opk)) true with
          | some _ =>
            (κ.derive lb.2.ro x (initKdfInp (x.1, x.2, r.peer) (encX la.1.1) (encX ek)
              (X3dh.create_bundle (encX lb.1.1) (encX lb.1.2) (encX opk)))).map
              fun p => (.ack, keyed lb.2 x r p.1 p.2)
          | none => PMF.pure (.ack, lb.2)
      else PMF.pure (.ack, s)
    | none => PMF.pure (.ack, s)
  | _, _ => PMF.pure (.ack, s)

/-- The completion of the responder session `x = (sid, b)` on the ephemeral public key `e`: when
the input check of `X3dh.respond` at the context `encCtx (sid, a, b)` with the encoded secrets of
`b` accepts the message of the encoded identity key `X3dh.dh_pub` of the peer `a` and the encoded
`e`, with the one-time prekey, the key is `κ.derive` at the input of its key derivation. -/
noncomputable def extSendK (s : RStT Sx K T) (x : Inst) (e : W) :
    PMF (ROut Sx (Array Int) K × RStT Sx K T) :=
  match s.st.recs x, s.eph x with
  | some r, some opk =>
    if r.role = .responder ∧ r.key.isNone then
      (ltAt s x.2).bind fun lb => (ltAt lb.2 r.peer).bind fun la =>
        match X3dh.respond (encCtx (x.1, r.peer, x.2)) (encX lb.1.1) (encX lb.1.2) (encX opk)
            (X3dh.dh_pub (encX la.1.1), encW e, #[0, 0, 0, 1]) true with
        | some _ =>
          (κ.derive la.2.ro x (respKdfInp (x.1, r.peer, x.2) (encX lb.1.1) (encX lb.1.2)
            (encX opk) (X3dh.dh_pub (encX la.1.1), encW e, #[0, 0, 0, 1]))).map
            fun p => (.ack, keyed la.2 x r p.1 p.2)
        | none => PMF.pure (.ack, la.2)
    else PMF.pure (.ack, s)
  | _, _ => PMF.pure (.ack, s)

/-- A step of the adversary port; the public keys are the arrays of `X3dh.dh_pub`, and a query to
the key derivation at `i` is answered by `κ.query` at `i.map encW`. -/
noncomputable def extAdvK (s : RStT Sx K T) : RAEv W → PMF (ROut Sx (Array Int) K × RStT Sx K T)
  | .idle => PMF.pure (.ack, s)
  | .poll => PMF.pure (.notice (pollStep s.st).2, { s with st := (pollStep s.st).1 })
  | .pub pid => (ltAt s pid).map fun l =>
      (.pub (X3dh.dh_pub (encX l.1.1)) (X3dh.dh_pub (encX l.1.2)), l.2)
  | .ephPub sid pid =>
      PMF.pure (.eph ((s.eph (sid, pid)).map fun y => X3dh.dh_pub (encX y)), s)
  | .corrupt pid => corruptRStep s pid
  | .complete sid pid => extCompleteK encCtx encX κ s (sid, pid)
  | .send sid pid e => extSendK encCtx encX encW κ s (sid, pid) e
  | .kdf i => (κ.query s.ro (i.map encW)).map fun p => (.hash p.1, { s with ro := p.2 })

/-- **The X3DH game over the extracted functions at the key derivation `κ`**: a trivial key, the
honest step is that of the square model at `κ` with secrets drawn uniformly from `Sx`, and the
adversary step is the step of the protocol whose cryptographic operations are the extracted
functions, with the key derivation answered by `κ`. -/
noncomputable def extGameK : KeyedGame (HEv ⊕ RAEv W) (HOut K ⊕ ROut Sx (Array Int) K) where
  Key := Unit
  State := RStT Sx K T
  keyDist := PMF.pure ()
  oracle _ s
    | .inl h => (realHonK κ s h).map fun p => (.inl p.1, p.2)
    | .inr a => (extAdvK encCtx encX encW κ s a).map fun p => (.inr p.1, p.2)
  init := ⟨initSt, fun _ => none, fun _ => none, κ.init⟩

end Steps

/-- **The X3DH game over the extracted functions**, with the key derivation the extracted
`X3dh.kdf` on the arrays, decoded by `decK` (`extKDF` at the identity encoding). -/
noncomputable def extGame [Fintype Sx] [Nonempty Sx]
    (encCtx : SessionId × PartyId × PartyId → Array Int)
    (encX : Sx → Array Int) (encW : W → Array Int) (decK : Array Int → K) :
    KeyedGame (HEv ⊕ RAEv W) (HOut K ⊕ ROut Sx (Array Int) K) :=
  extGameK encCtx encX encW (fixedKDF (extKDF encCtx id decK))

variable {G : DHGroup S W} {encCtx : SessionId × PartyId × PartyId → Array Int}
  {encX : Sx → Array Int} {decX : Sx → S} {encW : W → Array Int} {encK : K → Array Int}
  {H : Inp W → K} {decK : Array Int → K} {T : Type} {κ : KDFOp T (Inp (Array Int)) K}

/-- The input of the initiator's key derivation at encoded secrets and a bundle of encoded group
elements is the initiator's input `aliceInp` at the exponents of the secrets, encoded. -/
theorem initKdfInp_square (h : X3dhSquareHom G encCtx encX decX encW encK H)
    (c : SessionId × PartyId × PartyId) (ik ek : Sx) (IKB SPKB OPKB : W) (sig : Array Int) :
    initKdfInp c (encX ik) (encX ek) (encW IKB, encW SPKB, encW OPKB, sig) =
      (aliceInp G c.1 c.2.1 c.2.2 (decX ik) (decX ek) IKB SPKB OPKB).map encW := by
  simp only [initKdfInp, kdfInp, X3dh.«.ik», X3dh.«.spk», X3dh.«.opk», h.dh, aliceInp, Inp.map]

/-- The input of the responder's key derivation at encoded secrets and a message of encoded group
elements is the responder's input `bobInp` at the exponents of the secrets, encoded. -/
theorem respKdfInp_square (h : X3dhSquareHom G encCtx encX decX encW encK H)
    (c : SessionId × PartyId × PartyId) (IKA E : W) (ik spk opk : Sx) (oid : Array Int) :
    respKdfInp c (encX ik) (encX spk) (encX opk) (encW IKA, encW E, oid) =
      (bobInp G c.1 c.2.1 c.2.2 IKA E (decX ik) (decX spk) (decX opk)).map encW := by
  simp only [respKdfInp, kdfInp, X3dh.«.ik_a», X3dh.«.ek_a», h.dh, bobInp, Inp.map]

section Eq

variable [Fintype Sx] [Nonempty Sx]

/-- The completion of an initiator is that of the square model over `Sx` with the key derivation
`κ` at encoded inputs, its answer encoded. -/
theorem extCompleteK_eq (h : X3dhSquareHom G encCtx encX decX encW encK H) (s : RStT Sx K T)
    (x : Inst) :
    extCompleteK encCtx encX κ s x =
      (completeStepK (κ.comap (Inp.map encW)) ((x3dhAlg G).comapKey decX) s x).map
        fun p => (p.1.mapW encW, p.2) := by
  unfold extCompleteK completeStepK
  cases s.st.recs x with
  | none => simp only [PMF.pure_map, ROut.mapW]
  | some r =>
    cases s.eph x with
    | none => simp only [PMF.pure_map, ROut.mapW]
    | some ek =>
      dsimp only
      cases opkOf s x.1 r.peer with
      | none => simp only [PMF.pure_map, ROut.mapW]
      | some opk =>
        dsimp only
        split_ifs
        · simp only [create_bundle_square_enc h, initiate_square_eq_some h,
            initKdfInp_square h, PMF.map_bind, PMF.map_comp]
          rfl
        · simp only [PMF.pure_map, ROut.mapW]

/-- The completion of a responder is that of the square model over `Sx` with the key derivation
`κ` at encoded inputs, its answer encoded. -/
theorem extSendK_eq (h : X3dhSquareHom G encCtx encX decX encW encK H) (s : RStT Sx K T)
    (x : Inst) (e : W) :
    extSendK encCtx encX encW κ s x e =
      (sendStepK (κ.comap (Inp.map encW)) ((x3dhAlg G).comapKey decX) s x e).map
        fun p => (p.1.mapW encW, p.2) := by
  unfold extSendK sendStepK
  cases s.st.recs x with
  | none => simp only [PMF.pure_map, ROut.mapW]
  | some r =>
    cases s.eph x with
    | none => simp only [PMF.pure_map, ROut.mapW]
    | some opk =>
      dsimp only
      split_ifs
      · simp only [h.dh_pub, respond_square_eq_some h, respKdfInp_square h, PMF.map_bind,
          PMF.map_comp]
        rfl
      · simp only [PMF.pure_map, ROut.mapW]

/-- The adversary step is the adversary step of the square model over `Sx` with the key
derivation `κ` at encoded inputs, its answer encoded. -/
theorem extAdvK_eq (h : X3dhSquareHom G encCtx encX decX encW encK H) (s : RStT Sx K T)
    (e : RAEv W) :
    extAdvK encCtx encX encW κ s e =
      (realAdvK (κ.comap (Inp.map encW)) ((x3dhAlg G).comapKey decX) s e).map
        fun p => (p.1.mapW encW, p.2) := by
  cases e with
  | complete sid pid => exact extCompleteK_eq h s _
  | send sid pid e => exact extSendK_eq h s _ e
  | corrupt pid =>
    simp only [extAdvK, realAdvK, corruptRStep]
    split_ifs
    · simp only [PMF.pure_map, ROut.mapW]
    · simp only [PMF.map_comp]
      rfl
  | _ => simp [extAdvK, realAdvK, ephPubOf, h.dh_pub, ROut.mapW, PMF.map_comp, PMF.pure_map,
      KDFOp.comap, AKEAlg.comapKey, Option.map_map, Function.comp_def]

/-- **The extracted game is the square model at every key derivation.** Under
`X3dhSquareHom G encCtx encX decX encW encK H`, the game over the extracted functions at the key
derivation `κ` is the real game of `(x3dhAlg G).comapKey decX` at `κ` on encoded inputs, with the
group elements of its answers encoded by `encW`. -/
theorem extGameK_eq (h : X3dhSquareHom G encCtx encX decX encW encK H) :
    extGameK encCtx encX encW κ =
      (realGameK (κ.comap (Inp.map encW)) ((x3dhAlg G).comapKey decX)).mapOut
        (Sum.map id (ROut.mapW encW)) := by
  have ho : (fun (_ : Unit) (s : RStT Sx K T) (q : HEv ⊕ RAEv W) =>
      (extGameK encCtx encX encW κ).oracle () s q) =
      fun _ s q => ((realGameK (κ.comap (Inp.map encW)) ((x3dhAlg G).comapKey decX)).mapOut
        (Sum.map id (ROut.mapW encW))).oracle () s q := by
    funext _ s q
    cases q with
    | inl e =>
      simp only [extGameK, realGameK, KeyedGame.mapOut, PMF.map_comp]
      cases e <;> rfl
    | inr e => simp only [extGameK, realGameK, KeyedGame.mapOut, extAdvK_eq h, PMF.map_comp]; rfl
  simp only [extGameK, realGameK, KeyedGame.mapOut] at ho ⊢
  congr

/-- **The system of the extracted game at `κ`** is the system of the encoded real game of
`(x3dhAlg G).comapKey decX` with the key derivation `κ` on encoded inputs. -/
theorem extSysK_eq (h : X3dhSquareHom G encCtx encX decX encW encK H) :
    (OProt.oracle (Q := HEv ⊕ RAEv W) (A := HOut K ⊕ ROut Sx (Array Int) K)).sys
        (extGameK encCtx encX encW κ) =
      (OProt.oracle (Q := HEv ⊕ RAEv W) (A := HOut K ⊕ ROut Sx (Array Int) K)).sys
        ((realGameK (κ.comap (Inp.map encW)) ((x3dhAlg G).comapKey decX)).mapOut
          (Sum.map id (ROut.mapW encW))) :=
  eq_of_heq (OProt.sys_heq_of_eq _ (extGameK_eq h))

end Eq

/-- **The extracted X3DH in the random-oracle model, at the exponents as secrets.** Under
`X3dhSquareHom G encCtx encS id encW encK H`, with `decW` a left inverse of `encW`, the system of
the game over the extracted functions with the key derivation the lazily sampled random function
`lazyKDF` on the decoded inputs, its answers decoded by `decW`, realizes `F_AKE` behind
`x3dhSim G`: for every finite set of parties `P` and every environment `Z`, the distance is at
most the gap Diffie–Hellman bound `gdhBound G P` of the square model at the oracle reduction of
`Z` (`x3dh_realizesSim_gapDH` transported by `extGameK_eq`). The left inverse excludes X25519,
whose u-coordinate identifies `T` and `-T`. -/
theorem extSysK_lazy_realizesSim_gapDH [Fintype S] [Nonempty S] [SampleableType W] [Fintype K]
    [Nonempty K] [Inhabited K] {encS : S → Array Int} {decW : Array Int → W}
    (h : X3dhSquareHom G encCtx encS id encW encK H) (hW : ∀ Y, decW (encW Y) = Y)
    (P : Finset PartyId) :
    RealizesSim ((OProt.oracle (Q := HEv ⊕ RAEv W) (A := HOut K ⊕ ROut S W K)).sys
        ((extGameK encCtx encS encW ((lazyKDF (D := Inp W) (K := K)).comap (Inp.map decW))).mapOut
          (Sum.map id (ROut.mapW decW))))
      (F_AKE (SPComp.sample K) true) (x3dhSim G)
      (fun _ Z => X3DHSquareGDH.gdhBound G P
        ((OProt.oracle (Q := OEv W) (A := OOut S W K)).reduction Z)) := by
  have hg : (extGameK encCtx encS encW ((lazyKDF (D := Inp W) (K := K)).comap
      (Inp.map decW))).mapOut (Sum.map id (ROut.mapW decW)) =
      realGameK (lazyKDF (D := Inp W) (K := K)) (x3dhAlg G) := by
    rw [extGameK_eq h, KDFOp.comap_comap_of_leftInverse _ (Inp.map_map_of_leftInverse hW),
      AKEAlg.comapKey_id, KeyedGame.mapOut_mapOut]
    have hid : (Sum.map id (ROut.mapW decW) ∘ Sum.map id (ROut.mapW encW) :
        HOut K ⊕ ROut S W K → HOut K ⊕ ROut S W K) = id := by
      funext o
      cases o <;> simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr, id_eq,
        ROut.mapW_mapW_of_leftInverse hW]
    rw [hid, KeyedGame.mapOut_id]
  have hs : (OProt.oracle (Q := HEv ⊕ RAEv W) (A := HOut K ⊕ ROut S W K)).sys
      ((extGameK encCtx encS encW ((lazyKDF (D := Inp W) (K := K)).comap
        (Inp.map decW))).mapOut (Sum.map id (ROut.mapW decW))) =
      x3dhRealOfK (lazyKDF (D := Inp W) (K := K)) (x3dhAlg G) :=
    eq_of_heq (OProt.sys_heq_of_eq _ hg)
  rw [hs]
  exact X3DHSquareGDH.x3dh_realizesSim_gapDH G P

/-- **The extracted key derivation is `H`.** Under `X3dhSquareHom G encCtx encX decX encW encK H`,
with `decK` a left inverse of `encK`, `extKDF encCtx encW decK` is `H`. -/
theorem extKDF_eq (h : X3dhSquareHom G encCtx encX decX encW encK H)
    (hK : ∀ k, decK (encK k) = k) : extKDF encCtx encW decK = H := by
  funext i
  simp only [extKDF, h.kdf, hK]

/-- At the extracted key derivation, the key of an initiator in the game is the decoded key of
`X3dh.initiate_checked` at the context `encCtx c`. -/
theorem extKDF_initKdfInp (c : SessionId × PartyId × PartyId) (ik ek : Array Int)
    (b : Array Int × Array Int × Array Int × Array Int) :
    extKDF encCtx id decK (initKdfInp c ik ek b) =
      decK (X3dh.initiate_checked (encCtx c) ik ek b true).1 := by
  rw [initiate_checked_key]
  rfl

/-- At the extracted key derivation, the key of a responder in the game is the decoded key of
`X3dh.respond_checked` at the context `encCtx c`. -/
theorem extKDF_respKdfInp (c : SessionId × PartyId × PartyId) (ik spk opk : Array Int)
    (m : Array Int × Array Int × Array Int) :
    extKDF encCtx id decK (respKdfInp c ik spk opk m) =
      decK (X3dh.respond_checked (encCtx c) ik spk opk m true) := by
  rw [respond_checked_key]
  rfl

section Fixed

variable [Fintype Sx] [Nonempty Sx]

/-- **The extracted game is the square model.** Under
`X3dhSquareHom G encCtx encX decX encW encK H`, with `decK` a left inverse of `encK`, the game
over the extracted functions is the real game of `(x3dhAlg G).comapKey decX` with the key
derivation the fixed function `H`, with the group elements of its answers encoded by `encW`. -/
theorem extGame_eq (h : X3dhSquareHom G encCtx encX decX encW encK H)
    (hK : ∀ k, decK (encK k) = k) :
    extGame encCtx encX encW decK =
      (realGameK (fixedKDF H) ((x3dhAlg G).comapKey decX)).mapOut
        (Sum.map id (ROut.mapW encW)) := by
  have hk : extKDF encCtx id decK ∘ Inp.map encW = H := by
    rw [← extKDF_eq h hK]
    rfl
  rw [extGame, extGameK_eq h, fixedKDF_comap, hk]

/-- **The system of the extracted game** is the system of the encoded real game of
`(x3dhAlg G).comapKey decX` with the key derivation `H`. -/
theorem extSys_eq (h : X3dhSquareHom G encCtx encX decX encW encK H)
    (hK : ∀ k, decK (encK k) = k) :
    (OProt.oracle (Q := HEv ⊕ RAEv W) (A := HOut K ⊕ ROut Sx (Array Int) K)).sys
        (extGame encCtx encX encW decK) =
      (OProt.oracle (Q := HEv ⊕ RAEv W) (A := HOut K ⊕ ROut Sx (Array Int) K)).sys
        ((realGameK (fixedKDF H) ((x3dhAlg G).comapKey decX)).mapOut
          (Sum.map id (ROut.mapW encW))) :=
  eq_of_heq (OProt.sys_heq_of_eq _ (extGame_eq h hK))

end Fixed

end CatCrypt.Crypto.AKE.X3DH.ExtractedGame

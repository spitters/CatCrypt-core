/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.FlowPhase

/-!
# Signal's X3DH with a bounded double ratchet as a flow

The X3DH key agreement (Marlinspike and Perrin, "The X3DH Key Agreement Protocol", 2016,
sections 2-3) followed by a double ratchet (Perrin and Marlinspike, "The Double Ratchet
Algorithm", 2016) unrolled to four messages per session, delivered in order, as a flow
description with a table and phases (`FlowDescP`).

The parties come in `n` pairs: pair `i` has Alice's identity key `ikA[i]`, Bob's Diffie-Hellman
identity key `ikB[i]`, Bob's signing key `sgB[i]` and Bob's signed prekey `spk[i]`. Bob's identity
is split into two keys: `sgB` only signs the signed prekey and `ikB` only enters the
Diffie-Hellman value `DH2`; deployed Signal uses one key for both (XEdDSA), which the flow does
not model. A session `(i, j)` of each role runs in one of two
variants: with a one-time prekey (`o = true`) or without (`o = false`). The session names are
Bob's one-time prekey `opk[i, j]` and the names `eph o k [i, j]` of kind `k`: Alice's ephemeral
key `ek`, the ratchet keys `ra1`, `ra2` of Alice and `rb1` of Bob, and the plaintexts `m1`-`m4`.

The function and hash symbols are abstract (`SFn`, `SHs`), interpreted by arbitrary functions
`I` and `H` on messages; the flow is parametric in them. A hash `h(t, k)` takes a message `t`
and a key `k`. `pk` is the public key of a secret, `dhE(Y, x)` and `dhD(X, y)` the
Diffie-Hellman value computed by the two sides of a pair of keys (the side that holds the
ephemeral or initiating key and the other), with the secret as hash key. The key derivations
are keyed hashes (`SHs.kdf`): `kdf(ℓ, DH3)` the X3DH key derivation, keyed by `DH3` with the
other Diffie-Hellman values in the label `ℓ`; `kdf_rk((b, d), rk)` the root KDF of a DH ratchet
step, keyed by the root key, with label `b = true` for the new root key and `false` for the new
chain key; `kdf_ck(b, ck)` the chain KDF of a symmetric ratchet step, keyed by the chain key,
with `b = true` for the next chain key and `false` for the message key. The two outputs of a
root or chain step share one symbol, so that every key is the key of one hash symbol.
`sign`/`ver` are signatures, `enc`/`dec` authenticated encryption.

* Bob (`bob o`, seven blocks). Block 0 outputs the bundle `(pk(spk), sign(pk(spk), sgB))` with
  `pk(opk)` when `o`, and inserts `pk(opk)` under `pk(ikB)` into the table `opk`. Block 1 reads
  Alice's initial message `(pk(ikA'), (pk(ek), pk(ra1)))` and checks `ikA'`. Blocks 2-4 decrypt
  the messages `m1`, `m2` of Alice's first sending chain; block 2 logs `AcceptB`. Block 5 makes a
  DH ratchet step with `rb1` and sends `m3`. Block 6 makes the DH ratchet step of Alice's `ra2`
  and decrypts `m4`.
* Alice (`alice o`, six blocks). Block 0 gets the one-time prekey of Bob from the table `opk`
  when `o`. Block 1 reads the bundle, verifies the signature of the signed prekey under
  `pk(sgB)`, computes `DH1 = dh(ikA, SPK)`, `DH2 = dh(ek, IKB)`, `DH3 = dh(ek, SPK)`,
  `DH4 = dh(ek, OPK)` when `o`, and `SK = kdf((DH1, DH2[, DH4]), DH3)`, logs `AcceptA` and sends
  the initial message. Blocks 2, 3 send `m1`, `m2` on the chain of the DH ratchet step of `ra1`
  against `SPK`; block 4 reads Bob's ratchet key and decrypts `m3`; block 5 makes the DH ratchet
  step of `ra2` and sends `m4`.
* The leak (`leak`, two blocks): a switch block, which starts phase 1, and a block of phase 1 that
  outputs `ikA[i]`, `ikB[i]`, `sgB[i]` and `spk[i]`.

At a group (`signalFlowG`), `pk` is `x ↦ g^x`, both Diffie-Hellman symbols are exponentiation,
and the key derivations are keyed functions `prf`: the X3DH key derivation is the PRF of the
PRF-ODH assumptions at `DH3`, and the root and chain KDFs are PRFs keyed by the root and chain
keys. Honest sessions agree on the Diffie-Hellman values and the session key when
exponentiation commutes (`eval_dhT_agree`, `eval_skAT_eq_skBT`, `eval_d1AT_eq_d1BT`).

The state of a session is held in its session cells: Alice's block 1 records
`(SK, (ra1, SPK))`, Bob's block 0 his one-time prekey, block 1 `(SK, im)` and block 5 his
ratchet key; the other blocks record their input or the value of their `get`. Every session name
is drawn by one block of its session and reaches the later blocks through these records. The
associated data of every message is `(pk(ikA), pk(ikB))`. The plaintexts are declared secret.

## Main results

* `SSym`, `sNames`, `SFn`, `SKdf`, `SHs`, `sFun` — the names and the abstract function
  signature.
* `SPay`, `payAD`, `payPT`, `adChk` — the payload mode (`fresh`: the present flow; `env uid`: the
  environment's plaintext and the user identifiers in the associated data) and its terms.
* `aliceBlk`, `bobBlk`, `leakBlk`, `aliceKeep`, `bobKeep`, `sDesc`, `signalFlow` — the blocks,
  their recorded terms and the flow with the table `opk`, the compromise phase and the secrecy
  declarations of the plaintexts.
* `bobAuth`, `aliceAuth`, `msgAuthB`, `msgAuthA` — the correspondences: Bob's acceptance is
  preceded by Alice's with the same identities and session key; Alice's receipt of a message is
  preceded by Bob's acceptance of the same session; every received message was sent in the same
  session.
* `signalFlow_leak_switched` — the leak of the long-term keys executes only after the switch.
* `signalSq`, `signalSqS` — the Squirrel protocol of the flow and its protocol with cells.
* `grpI`, `grpH`, `signalFlowG` — the signature at a group and the flow over it; `grpH_dhD`,
  `eval_kdf`, `eval_dhT_name` — its evaluation; `eval_dhT_agree`, `eval_skAT_eq_skBT`,
  `eval_d1AT_eq_d1BT` — agreement of the honest Diffie-Hellman values and session keys.
* `signalCtx`, `signalTheory`, `signalQueries`, `signalPv` — the ProVerif layout, the theory
  (the Diffie-Hellman equation, or the KEM of Bertie's model), the further queries and the
  printed file.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.SignalFlow

/-! ## Names and function symbols -/

/-- The kinds of session names: Alice's ephemeral key, the ratchet keys and the plaintexts. -/
inductive SKind
  | ek
  | ra1
  | ra2
  | rb1
  | m1
  | m2
  | m3
  | m4
  deriving DecidableEq

/-- The eight kinds of session names. -/
instance SKind.fintype : Fintype SKind :=
  ⟨{.ek, .ra1, .ra2, .rb1, .m1, .m2, .m3, .m4}, fun x => by cases x <;> simp⟩

/-- Name symbols: the identity keys, Bob's signing key, the signed prekey, the one-time prekey
and the session names of each variant. -/
inductive SSym
  | ikA
  | ikB
  | sgB
  | spk
  | opk
  | eph (o : Bool) (k : SKind)
  deriving DecidableEq

/-- The five long-term and prekey symbols and the sixteen session symbols. -/
instance SSym.fintype : Fintype SSym :=
  ⟨{.ikA, .ikB, .sgB, .spk, .opk} ∪
      (Finset.univ : Finset (Bool × SKind)).image fun p => .eph p.1 p.2,
    fun x => by cases x <;> simp⟩

/-- Index types: a pair for the long-term keys, a pair and a session for the others. -/
abbrev sIdx (n m : ℕ) : SSym → Type
  | .ikA => Fin n
  | .ikB => Fin n
  | .sgB => Fin n
  | .spk => Fin n
  | .opk => Fin n × Fin m
  | .eph _ _ => Fin n × Fin m

/-- The index types are finite. -/
instance sIdx.fintype (n m : ℕ) (s : SSym) : Fintype (sIdx n m s) := by
  cases s <;> infer_instance

/-- The index types have decidable equality. -/
instance sIdx.decEq (n m : ℕ) (s : SSym) : DecidableEq (sIdx n m s) := by
  cases s <;> infer_instance

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V]

/-- The names of `n` pairs and `m` sessions, with values in `V`. -/
abbrev sNames : NameSig where
  Sym := SSym
  Idx := sIdx n m
  Val _ := V

/-- Function symbols: the public key. -/
inductive SFn
  | pk

/-- The key derivations: the X3DH KDF, the root KDF (new root key and new chain key, told apart
by their labels) and the chain KDF (next chain key and message key, told apart by their
labels). -/
inductive SKdf
  | x3dh
  | root
  | chain
  deriving DecidableEq

/-- Hash symbols: Diffie-Hellman on the encapsulating and on the decapsulating side, the key
derivations keyed by their key argument, signing, verification, encryption, decryption. -/
inductive SHs
  | dhE
  | dhD
  | kdf (f : SKdf)
  | sign
  | ver
  | enc
  | dec
  deriving DecidableEq

/-- **The abstract function signature**: data `D`, the function symbols interpreted by `I`, the
hash symbols by `H`. -/
abbrev sFun (D : Type) (I : SFn → Msg (sNames n m V) D → Msg (sNames n m V) D)
    (H : SHs → Msg (sNames n m V) D → Msg (sNames n m V) D → Msg (sNames n m V) D) :
    FunSig (sNames n m V) where
  D := D
  Fn := SFn
  Hs := SHs
  fn := I
  hash := H

variable {n m V} {D : Type} {I : SFn → Msg (sNames n m V) D → Msg (sNames n m V) D}
  {H : SHs → Msg (sNames n m V) D → Msg (sNames n m V) D → Msg (sNames n m V) D} {W : Type}

local notation "Tm" W => STm (sNames n m V) (sFun n m V D I H) W

/-! ## Terms -/

/-- The public key `pk(t)`. -/
def pkT (t : Tm W) : Tm W := .fn SFn.pk t

/-- The Diffie-Hellman value of the secret `x` and the public key `y`, computed by the party that
draws or holds the encapsulating side of the pair of keys: `dhE(y, x)`, the public key raised to
the secret, with the secret as hash key. -/
def dhT (x y : Tm W) : Tm W := .hash SHs.dhE y x

/-- The Diffie-Hellman value of the secret `x` and the public key `y`, computed by the party on
the decapsulating side of the pair of keys: `dhD(y, x)`, with the secret as hash key. -/
def dhDT (x y : Tm W) : Tm W := .hash SHs.dhD y x

/-- The root KDF: the new root key `kdf_rk((true, d), rk)`, keyed by the root key `rk`, of the
DH value `d`. -/
def rkT (rk d : Tm W) : Tm W := .hash (SHs.kdf .root) (.pair (.bool true) d) rk

/-- The root KDF: the new chain key `kdf_rk((false, d), rk)`, keyed by the root key `rk`, of the
DH value `d`. -/
def ckT (rk d : Tm W) : Tm W := .hash (SHs.kdf .root) (.pair (.bool false) d) rk

/-- The message key `kdf_ck(false, ck)`, keyed by the chain key `ck`. -/
def mkT (ck : Tm W) : Tm W := .hash (SHs.kdf .chain) (.bool false) ck

/-- The next chain key `kdf_ck(true, ck)`, keyed by the chain key `ck`. -/
def nxT (ck : Tm W) : Tm W := .hash (SHs.kdf .chain) (.bool true) ck

/-- The encryption `enc(x, k)` of `x` under `k`. -/
def encT (k x : Tm W) : Tm W := .hash SHs.enc x k

/-- The decryption `dec(c, k)` of `c` under `k`. -/
def decT (k c : Tm W) : Tm W := .hash SHs.dec c k

/-- The signature `sign(x, sk)` of `x` under `sk`. -/
def signT (sk x : Tm W) : Tm W := .hash SHs.sign x sk

/-- The verification `ver((x, s), vk)` of the signature `s` of `x` under `vk`. -/
def verT (vk x s : Tm W) : Tm W := .hash SHs.ver (.pair x s) vk

/-- Alice's identity key `ikA[i]`. -/
def ikAT (i : Fin n) : Tm W := .name SSym.ikA i

/-- Bob's Diffie-Hellman identity key `ikB[i]`. -/
def ikBT (i : Fin n) : Tm W := .name SSym.ikB i

/-- Bob's signing key `sgB[i]`, which signs the signed prekey. -/
def sgBT (i : Fin n) : Tm W := .name SSym.sgB i

/-- Bob's signed prekey `spk[i]`. -/
def spkT (i : Fin n) : Tm W := .name SSym.spk i

/-- Bob's one-time prekey `opk[i, j]`. -/
def opkT (i : Fin n) (j : Fin m) : Tm W := .name SSym.opk (i, j)

/-- The session name of kind `k` of variant `o` of session `(i, j)`. -/
def ephT (o : Bool) (k : SKind) (i : Fin n) (j : Fin m) : Tm W := .name (SSym.eph o k) (i, j)

/-- The associated data `(pk(ikA[i]), pk(ikB[i]))`. -/
def adT (i : Fin n) : Tm W := .pair (pkT (ikAT i)) (pkT (ikBT i))

/-- The X3DH session key `kdf((DH1, DH2[, DH4]), DH3)`, keyed by `DH3`, the value of Alice's
ephemeral key and Bob's signed prekey, with `DH4` in the label when `o`. -/
def x3dhT (o : Bool) (d1 d2 d3 d4 : Tm W) : Tm W :=
  .hash (SHs.kdf .x3dh) (.pair d1 (bif o then .pair d2 d4 else d2)) d3

/-- The message key of `m1`: the first key of the chain of the DH ratchet step `d1` from `sk`. -/
def mk1T (sk d1 : Tm W) : Tm W := mkT (ckT sk d1)

/-- The message key of `m2`: the symmetric ratchet step after `m1`. -/
def mk2T (sk d1 : Tm W) : Tm W := mkT (nxT (ckT sk d1))

/-- The message key of `m3`: the first key of the chain of the DH ratchet step `d2`. -/
def mk3T (sk d1 d2 : Tm W) : Tm W := mkT (ckT (rkT sk d1) d2)

/-- The message key of `m4`: the first key of the chain of the DH ratchet step `d3`. -/
def mk4T (sk d1 d2 d3 : Tm W) : Tm W := mkT (ckT (rkT (rkT sk d1) d2) d3)

/-- Alice's session key at the one-time prekey `op` and the bundle `bun`. -/
def skAT (o : Bool) (i : Fin n) (j : Fin m) (op bun : Tm W) : Tm W :=
  x3dhT o (dhT (ikAT i) (.fst bun)) (dhT (ephT o .ek i j) (pkT (ikBT i)))
    (dhT (ephT o .ek i j) (.fst bun)) (dhT (ephT o .ek i j) op)

/-- Bob's session key at his one-time prekey `op` and Alice's initial message `im`. -/
def skBT (o : Bool) (i : Fin n) (op im : Tm W) : Tm W :=
  x3dhT o (dhDT (spkT i) (.fst im)) (dhDT (ikBT i) (.fst (.snd im)))
    (dhDT (spkT i) (.fst (.snd im))) (dhDT op (.fst (.snd im)))

/-- Alice's first DH ratchet value `dh(ra1, SPK)`, at her record `st = (SK, (ra1, SPK))`. -/
def d1AT (st : Tm W) : Tm W :=
  dhT (.fst (.snd st)) (.snd (.snd st))

/-- Bob's first DH ratchet value `dh(spk, RA1)`. -/
def d1BT (i : Fin n) (im : Tm W) : Tm W := dhDT (spkT i) (.snd (.snd im))

/-! ## The payload mode -/

/-- **The payload mode** of the flow. In mode `fresh` the plaintext of a message is the session
name `m1`-`m4` and its associated data is `(pk(ikA[i]), pk(ikB[i]))`; the plaintexts are secret.
In mode `env uid` the environment chooses the message: a sending block reads `(r, pt)` from its
input and encrypts `pt` with the associated data `((pk(ikA[i]), pk(ikB[i])), (uid i side, r))`,
where `r` is the receiver's user identifier and `uid i side` the identifier of the sending
device (`side = false` for Alice's device of pair `i`, `true` for Bob's); a receiving block checks
the first component of the associated data against `(pk(ikA[i]), pk(ikB[i]))`; no plaintext is
declared secret. -/
inductive SPay (n : ℕ) (D : Type)
  | fresh
  | env (uid : Fin n → Bool → D)

/-- The associated data of a ciphertext sent by the device `side` of pair `i`. -/
def payAD (pm : SPay n D) (side : Bool) (i : Fin n) : Tm W :=
  match pm with
  | .fresh => adT i
  | .env uid => .pair (adT i) (.pair (.cst (uid i side)) (.fst .input))

/-- The plaintext of a sent message: the session name of kind `k` in mode `fresh`, the second
component of the input in mode `env`. -/
def payPT (pm : SPay n D) (o : Bool) (k : SKind) (i : Fin n) (j : Fin m) : Tm W :=
  match pm with
  | .fresh => ephT o k i j
  | .env _ => .snd .input

/-- The term a receiving block compares with `(pk(ikA[i]), pk(ikB[i]))`, from the decryption
`dc`: the associated data in mode `fresh`, its first component in mode `env`. -/
def adChk (pm : SPay n D) (dc : Tm W) : Tm W :=
  match pm with
  | .fresh => .snd dc
  | .env _ => .fst (.snd dc)

/-! ## The flow -/



/-- Events: acceptance of a session by Alice and by Bob, sending and receipt of a message. -/
inductive SEvt
  | acceptA
  | acceptB
  | sendA
  | sendB
  | recvA
  | recvB

/-- The blocks of Alice's session `(i, j)` of variant `o`. The variable `0` is the one-time
prekey of the `get` of block 0, `1` Alice's record `(SK, (ra1, SPK))` of block 1, `4` Bob's
ratchet key and the ciphertext of `m3`. -/
def aliceBlk (pm : SPay n D) (o : Bool) (i : Fin n) (j : Fin m) :
    (b : Fin 6) → Block (sNames n m V) (sFun n m V D I H) SEvt (Fin b.val)
  | ⟨0, _⟩ => { checks := [], event := none, out := .bool true, onFail := none }
  | ⟨1, _⟩ =>
    let v : Fin 1 → Tm (Fin 1) := .var
    { checks := [.test (.eq (verT (pkT (sgBT i)) (.fst .input) (.snd .input)) (.bool true))]
      event := some (.acceptA, [pkT (ikAT i), pkT (ikBT i), skAT o i j (v 0) .input])
      out := .pair (pkT (ikAT i)) (.pair (pkT (ephT o .ek i j)) (pkT (ephT o .ra1 i j)))
      onFail := none }
  | ⟨2, _⟩ =>
    let st : Tm (Fin 2) := .var ⟨1, by decide⟩
    let sk := .fst st
    { checks := []
      event := some (.sendA, [pkT (ikAT i), pkT (ikBT i), sk, payPT pm o .m1 i j])
      out := encT (mk1T sk (d1AT st)) (.pair (payPT pm o .m1 i j) (payAD pm false i))
      onFail := none }
  | ⟨3, _⟩ =>
    let st : Tm (Fin 3) := .var ⟨1, by decide⟩
    let sk := .fst st
    { checks := []
      event := some (.sendA, [pkT (ikAT i), pkT (ikBT i), sk, payPT pm o .m2 i j])
      out := encT (mk2T sk (d1AT st)) (.pair (payPT pm o .m2 i j) (payAD pm false i))
      onFail := none }
  | ⟨4, _⟩ =>
    let st : Tm (Fin 4) := .var ⟨1, by decide⟩
    let sk := .fst st
    let dc := decT (mk3T sk (d1AT st) (dhDT (.fst (.snd st)) (.fst .input))) (.snd .input)
    { checks := [.test (.eq (adChk pm dc) (adT i))]
      event := some (.recvA, [pkT (ikAT i), pkT (ikBT i), sk, .fst dc])
      out := .bool true
      onFail := none }
  | ⟨5, _⟩ =>
    let st : Tm (Fin 5) := .var ⟨1, by decide⟩
    let sk := .fst st
    let rb : Tm (Fin 5) := .fst (.var ⟨4, by decide⟩)
    { checks := []
      event := some (.sendA, [pkT (ikAT i), pkT (ikBT i), sk, payPT pm o .m4 i j])
      out := .pair (pkT (ephT o .ra2 i j))
        (encT (mk4T sk (d1AT st) (dhDT (.fst (.snd st)) rb) (dhT (ephT o .ra2 i j) rb))
          (.pair (payPT pm o .m4 i j) (payAD pm false i)))
      onFail := none }

/-- The terms that Alice's blocks record: block 1 records `(SK, (ra1, SPK))`, its session key,
its ratchet key and Bob's signed prekey from the bundle. -/
def aliceKeep (o : Bool) (i : Fin n) (j : Fin m) : (b : Fin 6) → Option (Tm (Fin b.val))
  | ⟨1, _⟩ => some (.pair (skAT o i j (.var 0) .input) (.pair (ephT o .ra1 i j) (.fst .input)))
  | _ => none

/-- The blocks of Bob's session `(i, j)` of variant `o`. The variable `0` is his one-time prekey,
`1` his record `(SK, im)` with Alice's initial message `im`, `5` his ratchet key `rb1`. -/
def bobBlk (pm : SPay n D) (o : Bool) (i : Fin n) (j : Fin m) :
    (b : Fin 7) → Block (sNames n m V) (sFun n m V D I H) SEvt (Fin b.val)
  | ⟨0, _⟩ =>
    { checks := [], event := none
      out := .pair (pkT (spkT i)) (.pair (signT (sgBT i) (pkT (spkT i)))
        (bif o then pkT (opkT i j) else .bool true))
      onFail := none }
  | ⟨1, _⟩ =>
    { checks := [.test (.eq (.fst .input) (pkT (ikAT i)))], event := none, out := .bool true
      onFail := none }
  | ⟨2, _⟩ =>
    let st : Tm (Fin 2) := .var ⟨1, by decide⟩
    let dc := decT (mk1T (.fst st) (d1BT i (.snd st))) .input
    { checks := [.test (.eq (adChk pm dc) (adT i))]
      event := some (.acceptB, [pkT (ikAT i), pkT (ikBT i), .fst st])
      out := .bool true, onFail := none }
  | ⟨3, _⟩ =>
    let st : Tm (Fin 3) := .var ⟨1, by decide⟩
    let dc := decT (mk1T (.fst st) (d1BT i (.snd st))) .input
    { checks := [.test (.eq (adChk pm dc) (adT i))]
      event := some (.recvB, [pkT (ikAT i), pkT (ikBT i), .fst st, .fst dc])
      out := .bool true, onFail := none }
  | ⟨4, _⟩ =>
    let st : Tm (Fin 4) := .var ⟨1, by decide⟩
    let dc := decT (mk2T (.fst st) (d1BT i (.snd st))) .input
    { checks := [.test (.eq (adChk pm dc) (adT i))]
      event := some (.recvB, [pkT (ikAT i), pkT (ikBT i), .fst st, .fst dc])
      out := .bool true, onFail := none }
  | ⟨5, _⟩ =>
    let st : Tm (Fin 5) := .var ⟨1, by decide⟩
    let im := .snd st
    let d2 := dhT (ephT o .rb1 i j) (.snd (.snd im))
    { checks := []
      event := some (.sendB, [pkT (ikAT i), pkT (ikBT i), .fst st, payPT pm o .m3 i j])
      out := .pair (pkT (ephT o .rb1 i j))
        (encT (mk3T (.fst st) (d1BT i im) d2) (.pair (payPT pm o .m3 i j) (payAD pm true i)))
      onFail := none }
  | ⟨6, _⟩ =>
    let st : Tm (Fin 6) := .var ⟨1, by decide⟩
    let im := .snd st
    let rb : Tm (Fin 6) := .var ⟨5, by decide⟩
    let d2 := dhT rb (.snd (.snd im))
    let d3 := dhDT rb (.fst .input)
    let dc := decT (mk4T (.fst st) (d1BT i im) d2 d3) (.snd .input)
    { checks := [.test (.eq (adChk pm dc) (adT i))]
      event := some (.recvB, [pkT (ikAT i), pkT (ikBT i), .fst st, .fst dc])
      out := .bool true, onFail := none }

/-- The terms that Bob's blocks record: block 0 his one-time prekey `opk` (with a one-time
prekey), block 1 `(SK, im)`, block 5 his ratchet key `rb1`. -/
def bobKeep (o : Bool) (i : Fin n) (j : Fin m) : (b : Fin 7) → Option (Tm (Fin b.val))
  | ⟨0, _⟩ => bif o then some (opkT i j) else none
  | ⟨1, _⟩ => some (.pair (skBT o i (.var 0) .input) .input)
  | ⟨5, _⟩ => some (ephT o .rb1 i j)
  | _ => none

/-- The blocks of the leak of pair `i`: the switch block outputs `true`; the block of phase 1
outputs the long-term keys `ikA[i]`, `ikB[i]`, `sgB[i]`, `spk[i]`. -/
def leakBlk (i : Fin n) :
    (b : Fin 2) → Block (sNames n m V) (sFun n m V D I H) SEvt (Fin b.val)
  | ⟨0, _⟩ => { checks := [], event := none, out := .bool true, onFail := none }
  | ⟨1, _⟩ =>
    { checks := [], event := none
      out := .pair (ikAT i) (.pair (ikBT i) (.pair (sgBT i) (spkT i)))
      onFail := none }

/-- Roles: Alice and Bob of each variant, and the leak. -/
inductive SRole
  | alice (o : Bool)
  | bob (o : Bool)
  | leak
  deriving DecidableEq

/-- The five roles. -/
instance SRole.fintype : Fintype SRole :=
  ⟨{.alice true, .alice false, .bob true, .bob false, .leak}, fun x => by
    rcases x with ⟨_ | _⟩ | ⟨_ | _⟩ | _ <;> simp⟩

/-- The number of blocks of a role. -/
def sLen : SRole → ℕ
  | .alice _ => 6
  | .bob _ => 7
  | .leak => 2

variable (n m) in
/-- The action signature: an action is a role and a block; its instances are the sessions. -/
abbrev sActs : ActSig where
  Act := (r : SRole) × Fin (sLen r)
  Ix _ := Fin n × Fin m

variable (pm : SPay n D)

variable (n m V D I H) in
/-- The flow description: a session of each role is a pair and a session index; every action is
the success action of its block. -/
abbrev sDesc : FlowDesc (sNames n m V) (sFun n m V D I H) (sActs n m) where
  Role := SRole
  Sess _ := Fin n × Fin m
  len := sLen
  Evt := SEvt
  blk r := match r with
    | .alice o => fun s => aliceBlk pm o s.1 s.2
    | .bob o => fun s => bobBlk pm o s.1 s.2
    | .leak => fun s => leakBlk s.1
  role a := a.1
  pos a := a.2
  ok _ := true
  sess _ i := i

variable (n m V D I H) in
/-- **The flow with the one-time prekey table and the compromise phase.** Block 0 of Bob with a
one-time prekey inserts `pk(opk[i, j])` under `pk(ikB[i])` into the table; block 0 of Alice with
a one-time prekey gets the newest entry under `pk(ikB[i])`. The table holds at most `n * m`
entries. The blocks record the terms of `aliceKeep` and `bobKeep`. The leak's block 1 is of
phase 1 and its block 0 is the switch block. The plaintexts `m1`-`m4` of both variants are
declared secret against the attacker of every phase. -/
abbrev signalFlow : FlowDescP (sNames n m V) (sFun n m V D I H) (sActs n m) where
  T :=
    { D := sDesc n m V D I H pm
      Tbl := Unit
      cap := n * m
      ins r := match r with
        | .bob true => fun s b =>
          if b.val = 0 then some ((), pkT (ikBT s.1), pkT (opkT s.1 s.2)) else none
        | _ => fun _ _ => none
      get r := match r with
        | .alice true => fun s b => if b.val = 0 then some ((), pkT (ikBT s.1)) else none
        | _ => fun _ _ => none
      keep r := match r with
        | .alice o => fun s => aliceKeep o s.1 s.2
        | .bob o => fun s => bobKeep o s.1 s.2
        | .leak => fun _ _ => none }
  phase r _ b := match r with
    | .leak => b.val == 1
    | _ => false
  switch r _ b := match r with
    | .leak => b.val == 0
    | _ => false
  secrets := match pm with
    | .fresh => [true, false].flatMap fun o => [SKind.m1, .m2, .m3, .m4].map fun k => (.eph o k, none)
    | .env _ => []

/-- The roles of the flow are finite. -/
instance : Fintype (signalFlow n m V D I H pm).T.D.Role := inferInstanceAs (Fintype SRole)

/-- The roles of the flow have decidable equality. -/
instance : DecidableEq (signalFlow n m V D I H pm).T.D.Role := inferInstanceAs (DecidableEq SRole)

/-- The sessions of a role are finite. -/
instance (r : (signalFlow n m V D I H pm).T.D.Role) :
    Fintype ((signalFlow n m V D I H pm).T.D.Sess r) := inferInstanceAs (Fintype (Fin n × Fin m))

/-- The sessions of a role have decidable equality. -/
instance (r : (signalFlow n m V D I H pm).T.D.Role) :
    DecidableEq ((signalFlow n m V D I H pm).T.D.Sess r) :=
  inferInstanceAs (DecidableEq (Fin n × Fin m))

/-! ## Correspondences and the compromise phase -/

/-- **Bob authenticates Alice.** Every `AcceptB(pk(ikA), pk(ikB), sk)` is preceded by
`AcceptA(pk(ikA), pk(ikB), sk)`. -/
def bobAuth : Corr (signalFlow n m V D I H pm).T.D :=
  ⟨.acceptB, .acceptA, fun u v => u = v⟩

/-- **Alice authenticates Bob.** Every `RecvA(pk(ikA), pk(ikB), sk, x)` is preceded by
`AcceptB(pk(ikA), pk(ikB), sk)`. -/
def aliceAuth : Corr (signalFlow n m V D I H pm).T.D :=
  ⟨.recvA, .acceptB, fun u v => u.take 3 = v⟩

/-- **Authenticity of the messages to Bob.** Every `RecvB(pk(ikA), pk(ikB), sk, x)` is preceded
by `SendA(pk(ikA), pk(ikB), sk, x)`. -/
def msgAuthB : Corr (signalFlow n m V D I H pm).T.D :=
  ⟨.recvB, .sendA, fun u v => u = v⟩

/-- **Authenticity of the messages to Alice.** Every `RecvA(pk(ikA), pk(ikB), sk, x)` is
preceded by `SendB(pk(ikA), pk(ikB), sk, x)`. -/
def msgAuthA : Corr (signalFlow n m V D I H pm).T.D :=
  ⟨.recvA, .sendB, fun u v => u = v⟩

/-- **The leak executes only after the switch.** If the step of the protocol with cells of the
flow from a history executes an instance of the leak of the long-term keys, the history has
executed a switch block. -/
theorem signalFlow_leak_switched (ν : NameVal (sNames n m V))
    (h : SqHist (sFun n m V D I H) (sActs n m)) (e : SqEv (sFun n m V D I H) (sActs n m))
    (he : e.act = ⟨SRole.leak, ⟨1, by decide⟩⟩)
    (hx : ((signalFlow n m V D I H pm).toSqSP.stepKS ν
      (h, (signalFlow n m V D I H pm).toSqSP.storeOf ν h) e).2.1 = true) :
    (signalFlow n m V D I H pm).switched h = true := by
  rw [← (signalFlow n m V D I H pm).exec_phase ν h e hx]
  cases e
  cases he
  rfl

/-- The printed name of a kind of session name. -/
def kindName : SKind → String
  | .ek => "ek"
  | .ra1 => "ra1"
  | .ra2 => "ra2"
  | .rb1 => "rb1"
  | .m1 => "m1"
  | .m2 => "m2"
  | .m3 => "m3"
  | .m4 => "m4"

/-- The suffix of a variant: `t` with a one-time prekey, `f` without. -/
def varName (o : Bool) : String := if o then "t" else "f"

/-! ## The Squirrel readings -/

open Classical in
variable (n m V D I H) in
/-- The Squirrel protocol `toSq` of the flow without its table and phases. It reads every
earlier input as `false`; the flow reads earlier inputs, so its reading is `signalSqS`. -/
noncomputable abbrev signalSq : SqProto (sNames n m V) (sFun n m V D I H) (sActs n m) :=
  (sDesc n m V D I H pm).toSq

variable (n m V D I H) in
/-- **The Squirrel protocol with cells of the flow**: the session cells of the earlier inputs,
the cell of the table `opk` and the phase cell. -/
noncomputable abbrev signalSqS :
    SqProtoS (sNames n m V) (sFun n m V D I H) (sActs n m) (signalFlow n m V D I H pm).cellsP :=
  (signalFlow n m V D I H pm).toSqSP

/-! ## The instance at a group -/

section Group

variable {G K : Type} [Inhabited G] {N : NameSig}

/-- The group element a message stands for: `g` for the datum `inl g`, the default element
otherwise. -/
def grpOf : Msg N (G ⊕ K) → G
  | .dat (.inl g) => g
  | _ => default

/-- The key a message stands for: a datum itself (a group element or a key), the key
`ekey (val s v)` for the value `v` of a name of the symbol `s`, and the default group element
otherwise. -/
def keyOf (val : ∀ s, N.Val s → V) (ekey : V → K) : Msg N (G ⊕ K) → G ⊕ K
  | .dat d => d
  | .name s v => .inr (ekey (val s v))
  | _ => .inl default

/-- The function symbol at a group: `pk(x)` is `g^x = gpow (val s x)` for the value `x` of a
name of the symbol `s`. -/
def grpI (val : ∀ s, N.Val s → V) (gpow : V → G) : SFn → Msg N (G ⊕ K) → Msg N (G ⊕ K)
  | .pk, .name s x => .dat (.inl (gpow (val s x)))
  | .pk, _ => .empty

/-- The hash symbols at a group: `dhE(S, x)` and `dhD(S, x)` are `S^x = dh S (val s x)` for the
value `x` of a name of the symbol `s`, the key derivation `f` maps `(t, k)` to `prf f k t` at the
key `keyOf val ekey k`, and the signature and encryption symbols are `aux`. -/
def grpH (val : ∀ s, N.Val s → V) (dh : G → V → G) (ekey : V → K)
    (prf : SKdf → G ⊕ K → Msg N (G ⊕ K) → K)
    (aux : SHs → Msg N (G ⊕ K) → Msg N (G ⊕ K) → Msg N (G ⊕ K)) :
    SHs → Msg N (G ⊕ K) → Msg N (G ⊕ K) → Msg N (G ⊕ K)
  | .dhE, t, .name s x => .dat (.inl (dh (grpOf t) (val s x)))
  | .dhE, _, _ => .empty
  | .dhD, t, .name s x => .dat (.inl (dh (grpOf t) (val s x)))
  | .dhD, _, _ => .empty
  | .kdf f, t, k => .dat (.inr (prf f (keyOf val ekey k) t))
  | h, t, k => aux h t k

variable (n m V) in
/-- **The flow at a group** `G` with exponents `V` and keys `K`: `pk` is `x ↦ g^x = gpow x`,
both Diffie-Hellman symbols are exponentiation `dh`, the three key derivations are the keyed
functions `prf`, and the signature and encryption symbols are `aux` (`grpI`, `grpH` at the
names of the flow, whose values are the exponents). -/
abbrev signalFlowG (pm : SPay n (G ⊕ K)) (gpow : V → G) (dh : G → V → G) (ekey : V → K)
    (prf : SKdf → G ⊕ K → Msg (sNames n m V) (G ⊕ K) → K)
    (aux : SHs → Msg (sNames n m V) (G ⊕ K) → Msg (sNames n m V) (G ⊕ K) →
      Msg (sNames n m V) (G ⊕ K)) :=
  signalFlow n m V (G ⊕ K) (grpI (fun _ x => x) gpow) (grpH (fun _ x => x) dh ekey prf aux) pm

variable {gpow : V → G} {dh : G → V → G} {ekey : V → K}
  {prf : SKdf → G ⊕ K → Msg (sNames n m V) (G ⊕ K) → K}
  {aux : SHs → Msg (sNames n m V) (G ⊕ K) → Msg (sNames n m V) (G ⊕ K) →
    Msg (sNames n m V) (G ⊕ K)}

local notation "GTm" W => STm (sNames n m V)
  (sFun n m V (G ⊕ K) (grpI (fun _ x => x) gpow) (grpH (fun _ x => x) dh ekey prf aux)) W

/-- The two Diffie-Hellman symbols have the same value at a group. -/
theorem grpH_dhD (t k : Msg (sNames n m V) (G ⊕ K)) :
    grpH (fun _ x => x) dh ekey prf aux .dhD t k =
      grpH (fun _ x => x) dh ekey prf aux .dhE t k := by
  cases k <;> rfl

/-- The key derivation `f` keyed by `k` at the label `t` is
`prf f (keyOf (fun _ x => x) ekey k) t` (the unfolding of `STm.eval` and `grpH` at a key
derivation). -/
theorem eval_kdf (ν : NameVal (sNames n m V)) (inp : Msg (sNames n m V) (G ⊕ K))
    (ρ : W → Msg (sNames n m V) (G ⊕ K)) (f : SKdf) (t k : GTm W) :
    (STm.hash (SHs.kdf f) t k).eval ν inp ρ =
      .dat (.inr (prf f (keyOf (fun _ x => x) ekey (k.eval ν inp ρ)) (t.eval ν inp ρ))) := by
  rfl

/-- The Diffie-Hellman value of the name `s[i]` and the public key `Y` is `Y^x` at the value
`x` of `s[i]` (the unfolding of `STm.eval` and `grpH` at `dhT`). -/
theorem eval_dhT_name (ν : NameVal (sNames n m V)) (inp : Msg (sNames n m V) (G ⊕ K))
    (ρ : W → Msg (sNames n m V) (G ⊕ K)) (s : SSym) (i : sIdx n m s) (y : GTm W) :
    (dhT (.name s i) y : GTm W).eval ν inp ρ =
      .dat (.inl (dh (grpOf (y.eval ν inp ρ)) (ν s i))) := by
  rfl

/-- **Agreement of Diffie-Hellman values.** When `dh (gpow x) y = dh (gpow y) x`, the value
`dh(x, pk(y))` of the encapsulating side equals the value `dh(y, pk(x))` of the decapsulating
side. -/
theorem eval_dhT_agree (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (ν : NameVal (sNames n m V)) (inp : Msg (sNames n m V) (G ⊕ K))
    (ρ : W → Msg (sNames n m V) (G ⊕ K)) (s s' : SSym) (i : sIdx n m s) (i' : sIdx n m s') :
    (dhT (.name s i) (pkT (.name s' i')) : GTm W).eval ν inp ρ =
      (dhDT (.name s' i') (pkT (.name s i)) : GTm W).eval ν inp ρ := by
  simp only [dhT, dhDT, pkT, STm.eval, grpI, grpH, grpOf, hdh]

/-- **Agreement of the session keys.** When `dh (gpow x) y = dh (gpow y) x`, Alice's session
key at Bob's one-time prekey and bundle equals Bob's session key at Alice's initial message. -/
theorem eval_skAT_eq_skBT (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (ν : NameVal (sNames n m V)) (inp : Msg (sNames n m V) (G ⊕ K))
    (ρ : W → Msg (sNames n m V) (G ⊕ K)) (o : Bool) (i : Fin n) (j : Fin m) (sg ra : GTm W) :
    (skAT o i j (pkT (opkT i j)) (.pair (pkT (spkT i)) sg) : GTm W).eval ν inp ρ =
      (skBT o i (opkT i j) (.pair (pkT (ikAT i)) (.pair (pkT (ephT o .ek i j)) ra)) :
        GTm W).eval ν inp ρ := by
  cases o <;>
    simp only [skAT, skBT, x3dhT, dhT, dhDT, pkT, ikAT, ikBT, spkT, opkT, ephT, STm.eval, grpI,
      grpH, grpOf, Msg.fst, Msg.snd, hdh, Bool.cond_true, Bool.cond_false]

/-- **Agreement of the first DH ratchet value.** When `dh (gpow x) y = dh (gpow y) x`, Alice's
first DH ratchet value at the record `(SK, (ra1, pk(spk)))` equals Bob's at the initial message
with the ratchet key `pk(ra1)`. -/
theorem eval_d1AT_eq_d1BT (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (ν : NameVal (sNames n m V)) (inp : Msg (sNames n m V) (G ⊕ K))
    (ρ : W → Msg (sNames n m V) (G ⊕ K)) (o : Bool) (i : Fin n) (j : Fin m)
    (sk ia ek : GTm W) :
    (d1AT (.pair sk (.pair (ephT o .ra1 i j) (pkT (spkT i)))) : GTm W).eval ν inp ρ =
      (d1BT i (.pair ia (.pair ek (pkT (ephT o .ra1 i j)))) : GTm W).eval ν inp ρ := by
  simp only [d1AT, d1BT, dhT, dhDT, pkT, spkT, ephT, STm.eval, grpI, grpH, grpOf, Msg.fst,
    Msg.snd, hdh]

end Group

/-! ## The ProVerif file -/

/-- The printed name of a name symbol: the long-term keys as private functions of the identity
`k` of the pair, a session name by its kind and variant. -/
def symName : SSym → String
  | .ikA => "ika_of(k)"
  | .ikB => "ikb_of(k)"
  | .sgB => "sgb_of(k)"
  | .spk => "spk_of(k)"
  | .opk => "opk"
  | .eph o k => kindName k ++ "_" ++ varName o

/-- The printed fresh names of a session of variant `o` of kind in `ks`. -/
def freshOf (o : Bool) (ks : List SKind) : List String :=
  ks.map fun k => kindName k ++ "_" ++ varName o

variable [NeZero n] [NeZero m]

variable (n m V D I H) in
/-- The ProVerif layout: one identity `k` per pair, holding its four long-term keys, with every
role inside it; the representative session `(0, 0)`; and the correspondences of equal arguments
`bobAuth`, `msgAuthB` and `msgAuthA`. Both Diffie-Hellman symbols print as `dh` when `kem` is
`false`, and as `kem_ss` (encapsulating side) and `kem_dec` (decapsulating side) when `kem`. -/
def signalCtx (kem : Bool) : SapicCtx (signalFlow n m V D I H pm).T.D where
  theory := "Signal X3DH with a double ratchet of four messages in order"
  functions := []
  syms :=
    { name := symName
      fn := fun f => match f with
        | .pk => "pk"
      hash := fun h => match h with
        | .dhE => if kem then "kem_ss" else "dh"
        | .dhD => if kem then "kem_dec" else "dh"
        | .kdf .x3dh => "kdf"
        | .kdf .root => "kdf_rk"
        | .kdf .chain => "kdf_ck"
        | .sign => "sign"
        | .ver => "ver"
        | .enc => "enc"
        | .dec => "dec"
      cst := fun _ => "c0" }
  evt e := match e with
    | .acceptA => "AcceptA"
    | .acceptB => "AcceptB"
    | .sendA => "SendA"
    | .sendB => "SendB"
    | .recvA => "RecvA"
    | .recvB => "RecvB"
  roles := [.alice true, .alice false, .bob true, .bob false, .leak]
  rep _ := (0, 0)
  fresh r := match r with
    | .alice o => freshOf o [.ek, .ra1, .ra2, .m1, .m2, .m4]
    | .bob o => freshOf o [.rb1, .m3] ++ (if o then ["opk"] else [])
    | .leak => []
  table := some ("ids", "k")
  inIdent _ := true
  lemmas := [("Bob authenticates Alice", .acceptB, .acceptA, 3),
    ("messages to Bob", .recvB, .sendA, 4), ("messages to Alice", .recvA, .sendB, 4)]

/-- The equational theory in ProVerif. Diffie-Hellman, with the public key first and the secret
second, is the equation `dh(pk(y), x) = dh(pk(x), y)` when `kem` is `false`; when `kem`, it is
the constructor `kem_ss` of the encapsulating side and the destructor
`kem_dec(pk(x), y) = kem_ss(pk(y), x)` of the decapsulating side, as the KEM of Bertie's model.
The key derivations `kdf`, `kdf_rk`, `kdf_ck` are free binary functions of a label and a key;
the long-term keys of a pair are private functions of its identity; signatures are checked by
`ver`; `dec` decrypts authenticated encryption. -/
def signalTheory (kem : Bool) : String :=
  "fun pk(bitstring): bitstring.\n" ++
  (if kem then
    "fun kem_ss(bitstring, bitstring): bitstring.\n" ++
    "reduc forall x: bitstring, y: bitstring; kem_dec(pk(x), y) = kem_ss(pk(y), x).\n"
  else
    "fun dh(bitstring, bitstring): bitstring.\n" ++
    "equation forall x: bitstring, y: bitstring; dh(pk(y), x) = dh(pk(x), y).\n") ++
  "fun kdf(bitstring, bitstring): bitstring.\n" ++
  "fun kdf_rk(bitstring, bitstring): bitstring.\n" ++
  "fun kdf_ck(bitstring, bitstring): bitstring.\n" ++
  "fun ika_of(bitstring): bitstring [private].\n" ++
  "fun ikb_of(bitstring): bitstring [private].\n" ++
  "fun sgb_of(bitstring): bitstring [private].\n" ++
  "fun spk_of(bitstring): bitstring [private].\n" ++
  "fun sign(bitstring, bitstring): bitstring.\n" ++
  "reduc forall x: bitstring, y: bitstring; ver((x, sign(x, y)), pk(y)) = btrue.\n" ++
  "fun enc(bitstring, bitstring): bitstring.\n" ++
  "reduc forall x: bitstring, y: bitstring; dec(enc(x, y), y) = x.\n"

/-- The query that the printer does not state: `aliceAuth`, whose events have different numbers
of arguments. -/
def signalQueries : String :=
  "(* Alice authenticates Bob *)\n" ++
  "query x0: bitstring, x1: bitstring, x2: bitstring, x3: bitstring; " ++
  "event(RecvA(x0, x1, x2, x3)) ==> event(AcceptB(x0, x1, x2)).\n"

variable (n m V D I H) in
/-- **The ProVerif file of the flow**: the print of `signalFlow` by `FlowDescP.toPvP` in the
layout `signalCtx kem`, with the table labelled `opk`, `signalTheory kem` after the declarations
of the header and `signalQueries` before the roles. The secrecy queries are the print of the
secrecy declarations of the flow. -/
def signalPv (kem : Bool) : String :=
  let hdr := "const bfalse: bitstring.\n"
  (((signalFlow n m V D I H pm).toPvP (signalCtx n m V D I H pm kem)
    (fun r s b => ((signalFlow n m V D I H pm).T.D.blk r s b).out) fun _ => "opk").replace hdr
      (hdr ++ signalTheory kem)).replace "let Role0" (signalQueries ++ "let Role0")

end CatCrypt.Crypto.SquirrelLogic.Examples.SignalFlow

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.LinkStop
public import CatCryptCore.GameLang.Lib.PRFKeys
public import CatCryptCore.Crypto.HybridArgumentKeyed
public import CatCryptCore.Crypto.Assumptions.CR
public import CatCryptCore.Crypto.PAKE.DHExtractKit

/-!
# Parameters and sources of the TLS 1.3 key schedule

The data of the TLS 1.3 key schedule of Brzuska, Delignat-Lavaud, Egger, Fournet, Kohbrok,
Kohlweiss, "Key-schedule Security for the TLS 1.3 Standard", IACR ePrint 2021/467 ("BDEFKK"),
at one resumption level (`d = 1`) and with the repairs R1 to R5 of the domain conditions, that
the generic key-schedule game takes as parameters: the names and their graph, the label tables,
the handles, the functions of the schedule, the log patterns, and the sources of the handshake
secret with the facts about them.

## Main definitions

* `KSName`, `xtrPrnt`, `xpdPrnt` — the names of the key schedule and the name graph of Fig. 10
  (Def. 4.2).
* `Lab`, `rfcLab`, `bertieLab`, `LabOK` — label tables, the labels of RFC 8446 and of Bertie,
  and the side condition of a label table (Def. 4.1 with R2).
* `KH` — the handles of Fig. 2 and §4.2; `KSF` — the functions of the schedule on typed keys
  (Fig. 19 under R1 to R4).
* `Pat`, `patAct` — the patterns of the log package of Fig. 22 and their action at a collision.
* `HsSource`, `sodhSource`, `kemSource` — the source of the handshake secret as a package: the
  salted oracle Diffie–Hellman game of Fig. 9 with R3, and a KEM; `dhRep`, `sortH` — the
  representatives of source handles (the map `∞` of the DH log of Fig. 22 and the sorted
  handles of Fig. 29).
* `Par` — the parameters of the key-schedule game.
* `RepInv`, `SrcReps` — the values of the dishonest representatives of a source, read from its
  state: one representative per value.
* `logVal`, `RepLog` — the value of a handle in a log of handles with values, and the invariant
  of such a log: distinct handles, distinct values, each entry meets a predicate.
* `sodhReps`, `kemReps` — the representatives of the two sources.
* `findColl`, `hasColl` — a colliding pair of a list of hashed arguments, and the test for one.
* `thScheme`, `xtrScheme`, `xpdScheme` — the hash, the extract functions and the expand
  functions as unkeyed hash schemes (Fig. 7 with repair R4).

## Main results

* `labOK_rfc`, `labOK_bertie` — the labels of RFC 8446 and of Bertie meet `LabOK`.
* `sodhSource_factors`, `kemSource_factors` — the ideal game of each source is its DH package
  under `idealExtL`.
* `findColl_spec` — `findColl` finds a collision of a list that holds one.

## Implementation notes

`KSName` carries the names of Bertie's `TLSnames` constructor by constructor; the module imports
no Bertie module, and `bertieLab` is the label table as data.

The salted oracle Diffie–Hellman source is stated over a prime-order group: `DHGroup` takes
`pub` to be a bijection. The u-coordinate encoding of X25519 is two-to-one, so X25519 is not an
instance of `DHGroup` as stated. The KEM source (deviation B10 below) counts a handle as
honest when its ciphertext equals an encapsulation to its key; a raw X25519 KEM then needs an
assumption of IND-CCA type, or the transcript binding of the check of the schedule, in a later
reduction of the term of the source.

## Repairs of BDEFKK

The assumption games and domain conditions of BDEFKK are taken with the following changes. As
printed, the games of R1 to R3 can be won by queries outside the intended domain, and Lemma A.1
is false without R4.

* R1. The pseudorandomness game of the extract function keyed by the input key material
  (`xtr†` in Fig. 8) answers only salts of length `len(alg)`. The schedule uses only the zero
  salt, read as `0^{len(alg)}`, which HMAC treats as the one-bit zero key.
* R2. The pseudorandomness game of the expand function answers only nonempty labels `l` with
  `|"tls13 " ‖ l| ≤ 255` and contexts of at most 255 bytes; the binder (empty label) is an HMAC
  evaluation. On this domain the expand function is HMAC at an injective encoding, so every
  pseudorandomness term rests on HMAC. In a label table this is the length bound of `LabOK`.
* R3. The extract query of the salted oracle Diffie–Hellman game (Fig. 9) asserts that the salt
  has length `len(alg)`.
* R4. The domain of the collision games (Fig. 7) and of Lemma A.1 fixes the key length to
  `len(alg)`, and a key is used either with the empty label or with nonempty labels, never with
  both (the mode separation of Def. 4.1). With equal fixed-length keys an HMAC collision is an
  inner or an outer hash collision, so Lemma A.1 holds.
* R5. The statistical constant `c · 2^{-len(alg)}` is replaced by the collision probability of
  the function at two independent uniform inputs (`collProb`), a number defined from the
  function; the constant `c` is not quantified in the paper.

## Deviations of Bertie from BDEFKK and RFC 8446

Bertie is the Rust implementation of TLS 1.3 whose key schedule `bertieLab` and `kemSource`
model.

* B1. Bertie labels the exporter master secret `"e exp master"`, the label of the early
  exporter master secret; RFC 8446 and BDEFKK use `"exp master"`. The two names have different
  parents, so the sibling condition of Def. 4.1 still holds and the schedule is TLS-like
  (`labOK_bertie`); its exporter keys differ from those of RFC 8446.
* B2. Bertie derives the binder key with `"res binder"` for every PSK, also for an external
  PSK, where RFC 8446 requires `"ext binder"`. BDEFKK separates application and resumption PSKs
  by these two labels; `bertieLab` takes Bertie's label, and the PSK kind is not separated.
* B10. The second parent of Bertie's handshake secret is a KEM shared secret, where BDEFKK
  extracts it from a Diffie–Hellman value (Fig. 9). The term of the salted oracle Diffie–Hellman
  game of Theorem 4.5 therefore does not apply to Bertie's code; `kemSource` states the KEM
  source instead. No numbered statement of BDEFKK covers a KEM (§6 of the paper suggests the
  route and states no theorem).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.TLS.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open scoped ENNReal

/-! ## Names, labels and handles -/

/-- **The names of the TLS 1.3 key schedule** (BDEFKK Def. 4.2, Fig. 10), with the constructor
names of Bertie's `TLSnames`: secrets, salts, traffic secrets, the binder key and the binder, the
PSK, the zero salt, the zero input key material and the value of the handshake-secret source
(`KEM`, the name `dh` of BDEFKK). -/
inductive KSName where
  /-- The early secret. -/
  | ES
  /-- The early exporter master secret. -/
  | EEM
  /-- The client early traffic secret. -/
  | CET
  /-- The binder key. -/
  | Bind
  /-- The binder. -/
  | Binder
  /-- The handshake secret. -/
  | HS
  /-- The server handshake traffic secret. -/
  | SHT
  /-- The client handshake traffic secret. -/
  | CHT
  /-- The handshake salt. -/
  | HSalt
  /-- The master secret. -/
  | AS
  /-- The resumption master secret. -/
  | RM
  /-- The client application traffic secret. -/
  | CAT
  /-- The server application traffic secret. -/
  | SAT
  /-- The exporter master secret. -/
  | EAM
  /-- The pre-shared key. -/
  | PSK
  /-- The zero salt. -/
  | ZeroSalt
  /-- The early salt. -/
  | ESalt
  /-- The value of the handshake-secret source. -/
  | KEM
  /-- The zero input key material. -/
  | ZeroIKM
  deriving DecidableEq

/-- The parents `(salt, input key material)` of the names derived by an extract step (BDEFKK
Fig. 10, Def. 4.2). -/
def xtrPrnt : KSName → Option (KSName × KSName)
  | .ES => some (.ZeroSalt, .PSK)
  | .HS => some (.ESalt, .KEM)
  | .AS => some (.HSalt, .ZeroIKM)
  | _ => none

/-- The parent of the names derived by an expand step (BDEFKK Fig. 10) at one resumption
level: the resumption PSK has no parent. -/
def xpdPrnt : KSName → Option KSName
  | .EEM | .CET | .Bind | .ESalt => some .ES
  | .Binder => some .Bind
  | .CHT | .SHT | .HSalt => some .HS
  | .CAT | .SAT | .EAM | .RM => some .AS
  | _ => none

/-- A name derived by an extract step. -/
def isXtrN (n : KSName) : Bool := (xtrPrnt n).isSome

/-- A name derived by an expand step. -/
def isXpdN (n : KSName) : Bool := (xpdPrnt n).isSome

/-- The children of the name `p` under the expand step. -/
def chld (p n : KSName) : Bool := decide (xpdPrnt n = some p)

/-- The single name `m`. -/
def isN (m n : KSName) : Bool := decide (n = m)

/-- A label table: the Derive-Secret label of a name (BDEFKK Def. 4.1, `Label`). -/
abbrev Lab : Type := KSName → Option String

/-- The labels of RFC 8446 §7.1 with an external PSK. -/
def rfcLab : Lab
  | .EEM => some "e exp master"
  | .CET => some "c e traffic"
  | .Bind => some "ext binder"
  | .ESalt => some "derived"
  | .CHT => some "c hs traffic"
  | .SHT => some "s hs traffic"
  | .HSalt => some "derived"
  | .CAT => some "c ap traffic"
  | .SAT => some "s ap traffic"
  | .EAM => some "exp master"
  | .RM => some "res master"
  | _ => none

/-- The labels of Bertie: `"res binder"` for every PSK and `"e exp master"` for the exporter
master secret (deviations B1 and B2 of the module docstring). -/
def bertieLab : Lab
  | .Bind => some "res binder"
  | .EAM => some "e exp master"
  | n => rfcLab n

/-- **The side condition of a label table** (BDEFKK Def. 4.1 with repair R2): every name
derived by an expand step other than the binder has a nonempty label of at most 249 bytes,
and siblings have different labels. -/
def LabOK (lab : Lab) : Prop :=
  (∀ n p, xpdPrnt n = some p → n ≠ .Binder →
    ∃ l, lab n = some l ∧ l ≠ "" ∧ l.length ≤ 249) ∧
  ∀ n m p, xpdPrnt n = some p → xpdPrnt m = some p → lab n = lab m → n = m

/-- The labels of RFC 8446 meet `LabOK`. -/
theorem labOK_rfc : LabOK rfcLab := by
  refine ⟨?_, ?_⟩
  · intro n p h hb
    cases n <;> first
      | exact absurd rfl hb
      | (simp only [xpdPrnt, reduceCtorEq] at h; done)
      | exact ⟨_, rfl, by decide, by decide⟩
  · intro n m p hn hm hl
    rw [← hm] at hn
    cases n <;> cases m <;> first
      | rfl
      | (revert hn; decide)
      | (revert hl; decide)
      | simp only [xpdPrnt, reduceCtorEq] at hm

/-- The labels of Bertie meet `LabOK`, so Bertie's schedule is TLS-like (deviation B1). -/
theorem labOK_bertie : LabOK bertieLab := by
  refine ⟨?_, ?_⟩
  · intro n p h hb
    cases n <;> first
      | exact absurd rfl hb
      | (simp only [xpdPrnt, reduceCtorEq] at h; done)
      | exact ⟨_, rfl, by decide, by decide⟩
  · intro n m p hn hm hl
    rw [← hm] at hn
    cases n <;> cases m <;> first
      | rfl
      | (revert hn; decide)
      | (revert hl; decide)
      | simp only [xpdPrnt, reduceCtorEq] at hm

/-- The two exporter secrets have different parents, so Bertie's equal labels are not sibling
labels (deviation B1). -/
example : bertieLab .EEM = bertieLab .EAM ∧ xpdPrnt .EEM ≠ xpdPrnt .EAM := by
  decide

/-- **Handles** (BDEFKK Fig. 2 and §4.2) with source handles `SH` and expand arguments `A`:
the zero salt, the zero input key material, the absent PSK, an application PSK, a handle of
the handshake-secret source, and the handles of an extract and of an expand step. The label of
an expand handle is that of its name. -/
inductive KH (SH A : Type) where
  /-- The zero salt. -/
  | zsalt
  /-- The zero input key material. -/
  | zikm
  /-- The absent PSK. -/
  | nopsk
  /-- The application PSK with counter `i`. -/
  | psk (i : ℕ)
  /-- A handle of the handshake-secret source (`dh⟨sort(X, Y)⟩`). -/
  | src (s : SH)
  /-- The key `n` extracted from the keys at `h₁` (salt) and `h₂`. -/
  | xtr (n : KSName) (h₁ h₂ : KH SH A)
  /-- The key `n` expanded from the key at `h` at the arguments `a`. -/
  | xpd (n : KSName) (h : KH SH A) (a : A)
  deriving DecidableEq

/-- The name of a handle. -/
def KH.name {SH A : Type} : KH SH A → KSName
  | .zsalt => .ZeroSalt
  | .zikm => .ZeroIKM
  | .nopsk => .PSK
  | .psk _ => .PSK
  | .src _ => .KEM
  | .xtr n _ _ => n
  | .xpd n _ _ => n

/-- **The functions of the key schedule on typed keys** (BDEFKK Fig. 19 under R1 to R4):
keys and salts have the one type `Sec`, the three extract steps are separate functions, and
the expand step with a label (`xpd`) and the binder's HMAC (`mac`) are separate functions. -/
structure KSF (W A Hs Sec : Type) where
  /-- The early secret of a PSK, `xtr(0salt, psk)`. -/
  xes : Sec → Sec
  /-- The handshake secret of a salt and a value of the source, `xtr(esalt, dh)`. -/
  xhs : Sec → W → Sec
  /-- The master secret of a salt, `xtr(hsalt, 0ikm)`. -/
  xas : Sec → Sec
  /-- The expand step at a label and a digest. -/
  xpd : Sec → String → Hs → Sec
  /-- The binder, HMAC at a digest. -/
  mac : Sec → Hs → Sec
  /-- The hash of the expand arguments. -/
  th : A → Hs
  /-- The arguments of `"derived"`: the empty transcript. -/
  a0 : A
  /-- The zero key: the value of the zero salt, the zero input key material and the absent
  PSK. -/
  zero : Sec

/-! ## Log patterns -/

/-- The patterns of the log package (BDEFKK Fig. 22); at one level pattern `A` is `D`. -/
inductive Pat where
  /-- No action on a collision. -/
  | Z
  /-- Abort on a collision of two dishonest keys. -/
  | D
  /-- Abort on a collision of two dishonest keys, win on any other collision. -/
  | R
  /-- Abort on every collision. -/
  | F
  deriving DecidableEq

/-- The action of a pattern at a collision of keys with honesty `hon` and `hon'`: continue
(`none`), abort (`some false`) or win (`some true`). -/
def patAct : Pat → Bool → Bool → Option Bool
  | .Z, _, _ => none
  | .D, hon, hon' => if !hon && !hon' then some false else none
  | .R, hon, hon' => if !hon && !hon' then some false else some true
  | .F, _, _ => some false

/-- A pattern whose action is a win is `R`. -/
theorem patAct_eq_some_true {p : Pat} {a b : Bool} (h : patAct p a b = some true) : p = .R := by
  cases p <;> cases a <;> cases b <;> simp_all [patAct]

section Model

variable {SH SQ SA W A Hs Sec : Type}

variable [DecidableEq SH] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]

/-! ## The source of the handshake secret -/

/-- The layer of an ideal source over its DH package: at an honest handle the extracted value
is sampled lazily at the representative of the handle and the salt; at a dishonest handle it
is `xhs` of the salt and the value. The representative is passed on. -/
def idealExtL (u : PMF Sec) (xhs : Sec → W → Sec) :
    OProt (SH × Sec → Option Sec) (SQ ⊕ SH × Sec) (SA ⊕ Option (SH × Sec × Bool)) (SQ ⊕ SH)
      (SA ⊕ Option (SH × Option W)) where
  init := fun _ => none
  step τ q :=
    match q with
    | .inl q' => .query (.inl q') fun a =>
        match a with
        | .inl a' => .ret (τ, .inl a')
        | .inr _ => .ret (τ, .inr none)
    | .inr x => .query (.inr x.1) fun a =>
        match a with
        | .inr (some (s, some Z)) => .ret (τ, .inr (some (s, xhs x.2 Z, false)))
        | .inr (some (s, none)) =>
          match τ (s, x.2) with
          | some v => .ret (τ, .inr (some (s, v, true)))
          | none => .rand u fun v =>
              .ret (Function.update τ (s, x.2) (some v), .inr (some (s, v, true)))
        | _ => .ret (τ, .inr none)

/-- **A source of the handshake secret**, as a package. Its own queries `SQ` generate shares;
`(s, salt)` answers the representative of the handle `s`, the handshake secret extracted under
`salt` from the value at `s`, and its honesty. Handles with one value have one representative
(the sorted handle and the map `∞` of the DH log of BDEFKK Figs. 22 and 23). `game false`
computes the secret, `game true` samples it at an honest representative. `dh` is the package of
the values: at a handle it answers the representative and that the handle is honest, or the
value of a dishonest handle (BDEFKK Fig. 12 `DH` with `Nkey_dh` of Fig. 24e). -/
structure HsSource (SH SQ SA W Sec : Type) where
  /-- The real (`false`) and the ideal (`true`) game. -/
  game : Bool → KeyedGame (SQ ⊕ SH × Sec) (SA ⊕ Option (SH × Sec × Bool))
  /-- The package of the values. -/
  dh : KeyedGame (SQ ⊕ SH) (SA ⊕ Option (SH × Option W))

/-- The ideal game of a source is its DH package under `idealExtL`. -/
def HsSource.Factors (src : HsSource SH SQ SA W Sec) (u : PMF Sec) (xhs : Sec → W → Sec) :
    Prop :=
  ∀ B : OracleAdv (SQ ⊕ SH × Sec) (SA ⊕ Option (SH × Sec × Bool)) Bool,
    (src.game true).accept B = (src.dh.over (idealExtL u xhs)).accept B

/-- **The map `∞` of the DH log** (BDEFKK Fig. 22, `UNQ` at `map = ∞`): in a log of dishonest
handles with their values, the representative of the handle `s` with the value `Z` is the first
logged handle with the value `Z`; when there is none, `s` is its own representative and is
logged. -/
def dhRep {H : Type} [DecidableEq W] (L : List (H × W)) (s : H) (Z : W) : H × List (H × W) :=
  match L.find? (fun e => decide (e.2 = Z)) with
  | some e => (e.1, L)
  | none => (s, L ++ [(s, Z)])

/-- The map `∞` of the DH log: a dishonest handle with a logged value is represented by the
first handle with that value, and a new value is logged. -/
example : dhRep (W := ℕ) [((0, 5), 7)] (1, 1) 7 = ((0, 5), [((0, 5), 7)]) ∧
    dhRep (W := ℕ) [((0, 5), 7)] (1, 1) 8 = ((1, 1), [((0, 5), 7), ((1, 1), 8)]) := by
  decide

section Sources

variable {Sc : Type} [Field Sc] [Fintype Sc] [DecidableEq W]

/-- The state of the salted oracle Diffie–Hellman game: the generated exponents, the log of
dishonest handles with their values, and the sampled secrets at representatives and salts. -/
abbrev SodhSt (Sc W Sec : Type) : Type :=
  List Sc × List ((ℕ × W) × W) × ((ℕ × W) × Sec → Option Sec)

/-- The representative of an honest handle `(i, Y)` with the exponent `e` of the share `i`, the
peer share `Y` being the share `j`: the handle of the smaller index with the share of the
larger, the sorted handle `dh⟨sort(X, Y)⟩` of BDEFKK Fig. 29. -/
def sortH (G : DHGroup Sc W) (s : ℕ × W) (e : Sc) (j : ℕ) : ℕ × W :=
  if s.1 ≤ j then s else (j, G.pub e)

/-- One query of the salted oracle Diffie–Hellman game: `DHGEN` draws an exponent and answers
its share; the extract at `((i, Y), salt)` takes the value `Y ^ xᵢ`, which is honest when `Y`
is a generated share. An honest handle is represented by its sorted handle, a dishonest one by
the first dishonest handle with its value. -/
noncomputable def sodhStep (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool)
    (σ : SodhSt Sc W Sec) :
    Unit ⊕ (ℕ × W) × Sec → PMF ((W ⊕ Option ((ℕ × W) × Sec × Bool)) × SodhSt Sc W Sec)
  | .inl _ => (PMF.uniformFintype Sc).map fun x => (.inl (G.pub x), (σ.1 ++ [x], σ.2))
  | .inr x =>
    match σ.1[x.1.1]? with
    | none => PMF.pure (.inr none, σ)
    | some e =>
      match σ.1.findIdx? (fun y => decide (G.pub y = x.1.2)) with
      | some j =>
        let s := sortH G x.1 e j
        if b then
          match σ.2.2 (s, x.2) with
          | some v => PMF.pure (.inr (some (s, v, true)), σ)
          | none => u.map fun v =>
              (.inr (some (s, v, true)), (σ.1, σ.2.1, Function.update σ.2.2 (s, x.2) (some v)))
        else PMF.pure (.inr (some (s, xhs x.2 (G.exp x.1.2 e), true)), σ)
      | none =>
        let r := dhRep σ.2.1 x.1 (G.exp x.1.2 e)
        PMF.pure (.inr (some (r.1, xhs x.2 (G.exp x.1.2 e), false)), (σ.1, r.2, σ.2.2))

/-- **The salted oracle Diffie–Hellman source** (BDEFKK Fig. 9, `Gsodh2`, with repair R3 by
the type of salts): handles are an index of a generated share and a peer share, and the ideal
game samples at the sorted handle and the salt when both shares are generated. -/
noncomputable def sodhSource [Nonempty Sc] (G : DHGroup Sc W) (xhs : Sec → W → Sec)
    (u : PMF Sec) : HsSource (ℕ × W) Unit W W Sec where
  game b :=
    { Key := Unit
      State := SodhSt Sc W Sec
      keyDist := PMF.pure ()
      oracle := fun _ σ q => sodhStep G xhs u b σ q
      init := ([], [], fun _ => none) }
  dh :=
    { Key := Unit
      State := List Sc × List ((ℕ × W) × W)
      keyDist := PMF.pure ()
      oracle := fun _ σ q =>
        match q with
        | .inl _ => (PMF.uniformFintype Sc).map fun x => (.inl (G.pub x), (σ.1 ++ [x], σ.2))
        | .inr s =>
          match σ.1[s.1]? with
          | none => PMF.pure (.inr none, σ)
          | some e =>
            match σ.1.findIdx? (fun y => decide (G.pub y = s.2)) with
            | some j => PMF.pure (.inr (some (sortH G s e j, none)), σ)
            | none =>
              let r := dhRep σ.2 s (G.exp s.2 e)
              PMF.pure (.inr (some (r.1, some (G.exp s.2 e))), (σ.1, r.2))
      init := ([], []) }

end Sources

section Kem

variable {PK SK CT : Type} [DecidableEq CT] [DecidableEq W]

/-- The state of the KEM source: the key pairs, the honest ciphertexts, the log of dishonest
handles with their values, and the sampled secrets at handles and salts. -/
abbrev KemSt (PK SK CT W Sec : Type) : Type :=
  List (PK × SK) × List (ℕ × CT) × List ((ℕ × CT) × W) × (((ℕ × CT) × Sec) → Option Sec)

/-- One query of the KEM source. `inl none` generates a key pair and answers its public key;
`inl (some i)` encapsulates to the key `i` and answers the ciphertext. The extract at
`((i, c), salt)` decapsulates `c` under the key `i`; the handle is honest when `c` is an
encapsulation to the key `i`. An honest handle represents itself, a dishonest one is
represented by the first dishonest handle with its value. -/
noncomputable def kemStep (gen : PMF (PK × SK)) (enc : PK → PMF (CT × W))
    (dec : SK → CT → W) (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool)
    (σ : KemSt PK SK CT W Sec) :
    Option ℕ ⊕ (ℕ × CT) × Sec →
      PMF (((PK ⊕ CT) ⊕ Option ((ℕ × CT) × Sec × Bool)) × KemSt PK SK CT W Sec)
  | .inl none => gen.map fun k => (.inl (.inl k.1), (σ.1 ++ [k], σ.2))
  | .inl (some i) =>
    match σ.1[i]? with
    | none => PMF.pure (.inr none, σ)
    | some k => (enc k.1).map fun c => (.inl (.inr c.1), (σ.1, (i, c.1) :: σ.2.1, σ.2.2))
  | .inr x =>
    match σ.1[x.1.1]? with
    | none => PMF.pure (.inr none, σ)
    | some k =>
      if σ.2.1.contains x.1 then
        if b then
          match σ.2.2.2 x with
          | some v => PMF.pure (.inr (some (x.1, v, true)), σ)
          | none => u.map fun v =>
              (.inr (some (x.1, v, true)),
                (σ.1, σ.2.1, σ.2.2.1, Function.update σ.2.2.2 x (some v)))
        else PMF.pure (.inr (some (x.1, xhs x.2 (dec k.2 x.1.2), true)), σ)
      else
        let r := dhRep σ.2.2.1 x.1 (dec k.2 x.1.2)
        PMF.pure (.inr (some (r.1, xhs x.2 (dec k.2 x.1.2), false)),
          (σ.1, σ.2.1, r.2, σ.2.2.2))

/-- **The KEM source**, the deviation of Bertie from BDEFKK (deviation B10; no numbered
theorem covers it): the handshake secret is extracted from a decapsulated value, and the ideal
game samples it at an honest ciphertext and the salt. The DH package answers the decapsulated
value of a dishonest ciphertext. -/
noncomputable def kemSource (gen : PMF (PK × SK)) (enc : PK → PMF (CT × W))
    (dec : SK → CT → W) (xhs : Sec → W → Sec) (u : PMF Sec) :
    HsSource (ℕ × CT) (Option ℕ) (PK ⊕ CT) W Sec where
  game b :=
    { Key := Unit
      State := KemSt PK SK CT W Sec
      keyDist := PMF.pure ()
      oracle := fun _ σ q => kemStep gen enc dec xhs u b σ q
      init := ([], [], [], fun _ => none) }
  dh :=
    { Key := Unit
      State := List (PK × SK) × List (ℕ × CT) × List ((ℕ × CT) × W)
      keyDist := PMF.pure ()
      oracle := fun _ σ q =>
        match q with
        | .inl none => gen.map fun k => (.inl (.inl k.1), (σ.1 ++ [k], σ.2))
        | .inl (some i) =>
          match σ.1[i]? with
          | none => PMF.pure (.inr none, σ)
          | some k =>
            (enc k.1).map fun c => (.inl (.inr c.1), (σ.1, (i, c.1) :: σ.2.1, σ.2.2))
        | .inr s =>
          match σ.1[s.1]? with
          | none => PMF.pure (.inr none, σ)
          | some k =>
            if σ.2.1.contains s then PMF.pure (.inr (some (s, none)), σ)
            else
              let r := dhRep σ.2.2 s (dec k.2 s.2)
              PMF.pure (.inr (some (r.1, some (dec k.2 s.2))), (σ.1, σ.2.1, r.2))
      init := ([], [], []) }

end Kem

/-! ## The parameters of the key-schedule game -/

/-- The parameters of the key-schedule game: the sampler of honest keys, the label table, the
functions, the check of BDEFKK Fig. 16 on an expand step, the source and the output names. -/
structure Par (SH SQ SA W A Hs Sec : Type) where
  /-- The distribution of honest keys. -/
  u : PMF Sec
  /-- The label table. -/
  lab : Lab
  /-- The functions of the schedule. -/
  F : KSF W A Hs Sec
  /-- The check on the name, the parent handle and the arguments of an expand step. -/
  chk : KSName → KH SH A → A → Bool
  /-- The source of the handshake secret. -/
  src : HsSource SH SQ SA W Sec
  /-- The output names `O*`. -/
  O : KSName → Bool

end Model

section Reps

variable {SH SQ SA W A Hs Sec : Type}

/-! ## Representatives -/

/-- **An invariant of the values of representatives**: a predicate on the states of an oracle
that holds initially and is kept by every step, under which `val` assigns one representative to
a value, keeps the values it has assigned, and every step meets `sound`. -/
def RepInv {S Q R H V : Type} (init : S) (O : S → Q → PMF (R × S)) (val : S → H → Option V)
    (sound : Q → R → S → Prop) : Prop :=
  ∃ Inv : S → Prop, Inv init ∧
    (∀ σ, Inv σ → ∀ r r' Z, val σ r = some Z → val σ r' = some Z → r = r') ∧
    ∀ σ q, Inv σ → ∀ x ∈ (O σ q).support,
      Inv x.2 ∧ (∀ r Z, val σ r = some Z → val x.2 r = some Z) ∧ sound q x.1 x.2

/-- **The values of the dishonest representatives of a source** (the map `∞` of the DH log of
BDEFKK Fig. 22), read from the state of its real game and of its DH package. A dishonest answer
of the real game is `xhs` of the salt and the value of the answered representative; the DH
package answers the value of the representative; one representative has one value. -/
structure SrcReps (src : HsSource SH SQ SA W Sec) (xhs : Sec → W → Sec) where
  /-- The value of a dishonest representative in a state of the real game. -/
  rval : (src.game false).State → SH → Option W
  /-- The value of a dishonest representative in a state of the DH package. -/
  dval : src.dh.State → SH → Option W
  /-- The real game answers `xhs` of the salt and the value of the representative. -/
  rinv : ∀ k, RepInv (src.game false).init ((src.game false).oracle k) rval
    fun q a σ' => ∀ s salt r v, q = .inr (s, salt) → a = .inr (some (r, v, false)) →
      ∃ Z, rval σ' r = some Z ∧ v = xhs salt Z
  /-- The DH package answers the value of the representative. -/
  dinv : ∀ k, RepInv src.dh.init (src.dh.oracle k) dval
    fun _ a σ' => ∀ r Z, a = .inr (some (r, some Z)) → dval σ' r = some Z

/-! ## Logs of handles with values -/

section RepLog

variable {H V : Type} [DecidableEq H]

/-- The value of the handle `r` in a log of handles with values: the value of its first
entry. -/
def logVal (L : List (H × V)) (r : H) : Option V :=
  (L.find? fun e => decide (e.1 = r)).map Prod.snd

/-- **The invariant of a log of dishonest handles**: its handles are distinct, its values are
distinct, and every entry meets `P`. -/
def RepLog (P : H → V → Prop) (L : List (H × V)) : Prop :=
  (L.map Prod.fst).Nodup ∧ (L.map Prod.snd).Nodup ∧ ∀ e ∈ L, P e.1 e.2

/-- A value of a handle in a log is an entry of the log. -/
theorem mem_of_logVal_eq_some {L : List (H × V)} {r : H} {Z : V} (h : logVal L r = some Z) :
    (r, Z) ∈ L := by
  unfold logVal at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have h1 := List.mem_of_find?_eq_some he
  have h2 : e.1 = r := by simpa using List.find?_some he
  subst h2
  exact h1

/-- In a log with distinct handles, an entry gives the value of its handle. -/
theorem logVal_of_mem {L : List (H × V)} {r : H} {Z : V} (hL : (L.map Prod.fst).Nodup)
    (h : (r, Z) ∈ L) : logVal L r = some Z := by
  unfold logVal
  obtain ⟨e, he⟩ : ∃ e, L.find? (fun e => decide (e.1 = r)) = some e := by
    rw [← Option.isSome_iff_exists, List.find?_isSome]
    exact ⟨(r, Z), h, by simp⟩
  have h1 := List.mem_of_find?_eq_some he
  have h2 : e.1 = r := by simpa using List.find?_some he
  have : e = (r, Z) := List.inj_on_of_nodup_map hL h1 h h2
  simp [he, this]

/-- In a log with distinct values, one value belongs to one handle. -/
theorem logVal_inj {L : List (H × V)} {r r' : H} {Z : V} (hL : (L.map Prod.snd).Nodup)
    (h₁ : logVal L r = some Z) (h₂ : logVal L r' = some Z) : r = r' := by
  have := List.inj_on_of_nodup_map hL (mem_of_logVal_eq_some h₁) (mem_of_logVal_eq_some h₂) rfl
  simpa using this

omit [DecidableEq H] in
/-- The invariant of a log is monotone in the predicate on its entries. -/
theorem RepLog.mono {P P' : H → V → Prop} (hP : ∀ h Z, P h Z → P' h Z) {L : List (H × V)}
    (hL : RepLog P L) : RepLog P' L := by
  grind [RepLog]

variable [DecidableEq V]

/-- The map `∞` of the DH log keeps the values of the logged handles. -/
theorem logVal_dhRep {L : List (H × V)} {r s : H} {Z Z' : V} (h : logVal L r = some Z') :
    logVal (dhRep L s Z).2 r = some Z' := by
  unfold dhRep
  split
  · exact h
  · unfold logVal at h ⊢
    rw [List.find?_append]
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [he]

/-- **The map `∞` of the DH log keeps the invariant**: for a predicate `P` that gives a handle
at most one value, a handle `s` of the value `Z` with `P s Z` leaves a log with distinct handles
and distinct values, in which the representative of `s` has the value `Z`. -/
theorem repLog_dhRep {P : H → V → Prop} (hP : ∀ h Z Z', P h Z → P h Z' → Z = Z')
    {L : List (H × V)} {s : H} {Z : V} (hL : RepLog P L) (hs : P s Z) :
    RepLog P (dhRep L s Z).2 ∧ logVal (dhRep L s Z).2 (dhRep L s Z).1 = some Z := by
  obtain ⟨hf, hv, hp⟩ := hL
  unfold dhRep
  split
  · rename_i e he
    have he1 := List.mem_of_find?_eq_some he
    have he2 : e.2 = Z := by simpa using List.find?_some he
    refine ⟨⟨hf, hv, hp⟩, ?_⟩
    rw [← he2]
    exact logVal_of_mem hf he1
  · rename_i he
    have hno : ∀ e ∈ L, e.2 ≠ Z := by simpa using List.find?_eq_none.mp he
    have hs' : s ∉ L.map Prod.fst := by
      intro hm
      obtain ⟨e, he1, rfl⟩ := List.mem_map.mp hm
      exact hno e he1 (hP _ _ _ (hp e he1) hs)
    have hZ : Z ∉ L.map Prod.snd := by
      intro hm
      obtain ⟨e, he1, h2⟩ := List.mem_map.mp hm
      exact hno e he1 h2
    have hf' : ((L ++ [(s, Z)]).map Prod.fst).Nodup := by
      grind [List.nodup_append]
    refine ⟨⟨hf', by grind [List.nodup_append], ?_⟩, logVal_of_mem hf' (by simp)⟩
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hp e he
    · grind

end RepLog

variable [DecidableEq Sec]

/-! ## The salted oracle Diffie–Hellman source -/

section Sources

variable {Sc : Type} [Field Sc] [Fintype Sc] [DecidableEq W]

/-- The value of the handle `(i, Y)` under the generated exponents `xs`: `Y ^ xᵢ`. -/
def sodhP (G : DHGroup Sc W) (xs : List Sc) (h : ℕ × W) (Z : W) : Prop :=
  ∃ e, xs[h.1]? = some e ∧ Z = G.exp h.2 e

omit [Fintype Sc] [DecidableEq W] in
/-- A handle has at most one value under the generated exponents. -/
theorem sodhP_fun (G : DHGroup Sc W) (xs : List Sc) (h : ℕ × W) (Z Z' : W)
    (h₁ : sodhP G xs h Z) (h₂ : sodhP G xs h Z') : Z = Z' := by
  grind [sodhP]

omit [Fintype Sc] [DecidableEq W] in
/-- A new exponent keeps the values of the handles. -/
theorem sodhP_append (G : DHGroup Sc W) (xs : List Sc) (x : Sc) (h : ℕ × W) (Z : W)
    (h₁ : sodhP G xs h Z) : sodhP G (xs ++ [x]) h Z := by
  grind [sodhP]

/-- The state map from the ideal salted oracle Diffie–Hellman game to its DH package under
`idealExtL`: the table of sampled secrets is the state of the layer. -/
def sodhF (σ : SodhSt Sc W Sec) :
    ((ℕ × W) × Sec → Option Sec) × (List Sc × List ((ℕ × W) × W)) :=
  (σ.2.2, (σ.1, σ.2.1))

/-- The ideal salted oracle Diffie–Hellman game is its DH package under `idealExtL`; the two
games have the same lazy table at the sorted handle and the salt. -/
theorem sodhSource_factors [Nonempty Sc] (G : DHGroup Sc W) (xhs : Sec → W → Sec)
    (u : PMF Sec) : (sodhSource G xhs u).Factors u xhs := by
  intro B
  have hO : ∀ (σ : SodhSt Sc W Sec) q,
      (sodhStep G xhs u true σ q).map (Prod.map id sodhF) =
        OracleAdv.simOracle (idealExtL u xhs).impl
          ((sodhSource G xhs u).dh.oracle ()) (sodhF σ) q := by
    intro σ q
    obtain ⟨xs, L, t⟩ := σ
    rcases q with _ | ⟨⟨i, Y⟩, salt⟩
    · simp [sodhStep, sodhF, OracleAdv.simOracle, OProt.impl, idealExtL, sodhSource,
        OracleAdv.bind, PMF.map]
    · simp only [sodhStep, sodhF, OracleAdv.simOracle, OProt.impl, idealExtL, sodhSource,
        OracleAdv.bind, OracleAdv.run_query]
      rcases h1 : xs[i]? with _ | e
      · simp [sodhF, PMF.map]
      · rcases h2 : xs.findIdx? (fun y => decide (G.pub y = Y)) with _ | j
        · simp [sodhF, PMF.map]
        · rcases h3 : t (sortH G (i, Y) e j, salt) with _ | v
          · simp [h3, sodhF, PMF.map, OracleAdv.bind, PMF.bind_bind]
          · simp [h3, sodhF, PMF.map]
  have hrun := OracleAdv.run_map_state_of_inv (fun σ q => sodhStep G xhs u true σ q)
    (((sodhSource G xhs u).dh.over (idealExtL u xhs)).oracle ()) sodhF (fun _ => True)
    (by simp) (fun σ q _ => hO σ q) B ([], [], fun _ => none) trivial
  have h2 := congrArg (fun p => (PMF.map Prod.fst p) true) hrun
  simp only [PMF.map_comp] at h2
  unfold KeyedGame.accept
  simp only [sodhSource, KeyedGame.over, PMF.pure_bind]
  exact h2

/-- The real salted oracle Diffie–Hellman game logs each dishonest handle with its value, the
values distinct, and answers `xhs` of the salt and the value of the representative. -/
theorem sodh_rinv [Nonempty Sc] (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) :
    RepInv (([], [], fun _ => none) : SodhSt Sc W Sec)
      (fun σ q => sodhStep G xhs u false σ q) (fun σ r => logVal σ.2.1 r)
      fun q a σ' => ∀ s salt r v, q = .inr (s, salt) → a = .inr (some (r, v, false)) →
        ∃ Z, logVal σ'.2.1 r = some Z ∧ v = xhs salt Z := by
  refine ⟨fun σ => RepLog (sodhP G σ.1) σ.2.1, by simp [RepLog],
    fun σ hσ r r' Z h₁ h₂ => logVal_inj hσ.2.1 h₁ h₂, ?_⟩
  intro σ q hσ x hx
  rcases q with _ | ⟨⟨i, Y⟩, salt⟩
  · simp only [sodhStep, PMF.support_map, Set.mem_image] at hx
    obtain ⟨e, -, rfl⟩ := hx
    exact ⟨hσ.mono (sodhP_append G _ e), fun _ _ h => h, by simp⟩
  · simp only [sodhStep] at hx
    split at hx
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨hσ, fun _ _ h => h, by simp⟩
    · rename_i e he
      split at hx
      · simp only [Bool.false_eq_true, ite_false,PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨hσ, fun _ _ h => h, by simp⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        have hP : sodhP G σ.1 (i, Y) (G.exp Y e) := ⟨e, he, rfl⟩
        obtain ⟨h1, h2⟩ := repLog_dhRep (sodhP_fun G σ.1) hσ hP
        refine ⟨h1, fun r Z h => logVal_dhRep h, ?_⟩
        intro s salt' r v hq ha
        simp only [Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq] at hq ha
        obtain ⟨rfl, rfl⟩ := hq
        obtain ⟨rfl, rfl, -⟩ := ha
        exact ⟨_, h2, rfl⟩

/-- The DH package of the salted oracle Diffie–Hellman source logs each dishonest handle with
its value, the values distinct, and answers the value of the representative. -/
theorem sodh_dinv [Nonempty Sc] (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) :
    RepInv (sodhSource G xhs u).dh.init ((sodhSource G xhs u).dh.oracle ())
      (fun (σ : List Sc × List ((ℕ × W) × W)) r => logVal σ.2 r)
      fun _ a σ' => ∀ r Z, a = .inr (some (r, some Z)) → logVal σ'.2 r = some Z := by
  refine ⟨fun (σ : List Sc × List ((ℕ × W) × W)) => RepLog (sodhP G σ.1) σ.2,
    by simp [RepLog, sodhSource], fun σ hσ r r' Z h₁ h₂ => logVal_inj hσ.2.1 h₁ h₂, ?_⟩
  intro (σ : List Sc × List ((ℕ × W) × W)) q hσ
    (x : (W ⊕ Option ((ℕ × W) × Option W)) × (List Sc × List ((ℕ × W) × W))) hx
  rcases q with _ | ⟨i, Y⟩ <;> dsimp only [sodhSource] at hx
  · simp only [PMF.support_map] at hx
    obtain ⟨e, -, rfl⟩ := hx
    exact ⟨hσ.mono (sodhP_append G _ e), fun _ _ h => h, by simp⟩
  · split at hx
    · simp only [PMF.support_pure] at hx
      subst hx
      exact ⟨hσ, fun _ _ h => h, by simp⟩
    · rename_i e he
      split at hx
      · simp only [PMF.support_pure] at hx
        subst hx
        exact ⟨hσ, fun _ _ h => h, by simp⟩
      · simp only [PMF.support_pure] at hx
        subst hx
        have hP : sodhP G σ.1 (i, Y) (G.exp Y e) := ⟨e, he, rfl⟩
        obtain ⟨h1, h2⟩ := repLog_dhRep (sodhP_fun G σ.1) hσ hP
        refine ⟨h1, fun r Z h => logVal_dhRep h, ?_⟩
        intro r Z ha
        simp only [Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        exact h2

/-- The values of the dishonest representatives of the salted oracle Diffie–Hellman source:
the log of dishonest handles. -/
noncomputable def sodhReps [Nonempty Sc] (G : DHGroup Sc W) (xhs : Sec → W → Sec)
    (u : PMF Sec) : SrcReps (sodhSource G xhs u) xhs where
  rval := fun (σ : SodhSt Sc W Sec) r => logVal σ.2.1 r
  dval := fun (σ : List Sc × List ((ℕ × W) × W)) r => logVal σ.2 r
  rinv := fun _ => sodh_rinv G xhs u
  dinv := fun _ => sodh_dinv G xhs u

end Sources

/-! ## The KEM source -/

section Kem

variable {PK SK CT : Type} [DecidableEq CT] [DecidableEq W]

/-- The value of the handle `(i, c)` under the key pairs `ks`: the decapsulation of `c` under
the secret key `i`. -/
def kemP (dec : SK → CT → W) (ks : List (PK × SK)) (h : ℕ × CT) (Z : W) : Prop :=
  ∃ k, ks[h.1]? = some k ∧ Z = dec k.2 h.2

omit [DecidableEq CT] [DecidableEq W] in
/-- A handle has at most one value under the key pairs. -/
theorem kemP_fun (dec : SK → CT → W) (ks : List (PK × SK)) (h : ℕ × CT) (Z Z' : W)
    (h₁ : kemP dec ks h Z) (h₂ : kemP dec ks h Z') : Z = Z' := by
  grind [kemP]

omit [DecidableEq CT] [DecidableEq W] in
/-- A new key pair keeps the values of the handles. -/
theorem kemP_append (dec : SK → CT → W) (ks : List (PK × SK)) (k : PK × SK) (h : ℕ × CT)
    (Z : W) (h₁ : kemP dec ks h Z) : kemP dec (ks ++ [k]) h Z := by
  grind [kemP]

/-- The state map from the ideal KEM game to its DH package under `idealExtL`: the table of
sampled secrets is the state of the layer. -/
def kemF (σ : KemSt PK SK CT W Sec) :
    ((ℕ × CT) × Sec → Option Sec) × (List (PK × SK) × List (ℕ × CT) × List ((ℕ × CT) × W)) :=
  (σ.2.2.2, (σ.1, σ.2.1, σ.2.2.1))

/-- The ideal KEM source is its DH package under `idealExtL` (deviation B10: no
numbered statement of BDEFKK covers a KEM). -/
theorem kemSource_factors (gen : PMF (PK × SK)) (enc : PK → PMF (CT × W))
    (dec : SK → CT → W) (xhs : Sec → W → Sec) (u : PMF Sec) :
    (kemSource gen enc dec xhs u).Factors u xhs := by
  intro B
  have hO : ∀ (σ : KemSt PK SK CT W Sec) q,
      (kemStep gen enc dec xhs u true σ q).map (Prod.map id kemF) =
        OracleAdv.simOracle (idealExtL u xhs).impl
          ((kemSource gen enc dec xhs u).dh.oracle ()) (kemF σ) q := by
    intro σ q
    obtain ⟨ks, cs, L, t⟩ := σ
    rcases q with (_ | i) | ⟨⟨i, c⟩, salt⟩
    · simp [kemStep, kemF, OracleAdv.simOracle, OProt.impl, idealExtL, kemSource,
        OracleAdv.bind, PMF.map]
    · simp only [kemStep, kemF, OracleAdv.simOracle, OProt.impl, idealExtL, kemSource,
        OracleAdv.bind, OracleAdv.run_query]
      rcases h1 : ks[i]? with _ | k
      · simp [kemF, PMF.map]
      · simp [kemF, PMF.map]
    · simp only [kemStep, kemF, OracleAdv.simOracle, OProt.impl, idealExtL, kemSource,
        OracleAdv.bind, OracleAdv.run_query]
      rcases h1 : ks[i]? with _ | k
      · simp [kemF, PMF.map]
      · by_cases h2 : (i, c) ∈ cs
        · rcases h3 : t ((i, c), salt) with _ | v
          · simp [h2, h3, kemF, PMF.map, OracleAdv.bind, PMF.bind_bind]
          · simp [h2, h3, kemF, PMF.map]
        · simp [h2, kemF, PMF.map]
  have hrun := OracleAdv.run_map_state_of_inv (fun σ q => kemStep gen enc dec xhs u true σ q)
    (((kemSource gen enc dec xhs u).dh.over (idealExtL u xhs)).oracle ()) kemF (fun _ => True)
    (by simp) (fun σ q _ => hO σ q) B ([], [], [], fun _ => none) trivial
  have h2 := congrArg (fun p => (PMF.map Prod.fst p) true) hrun
  simp only [PMF.map_comp] at h2
  unfold KeyedGame.accept
  simp only [kemSource, KeyedGame.over, PMF.pure_bind]
  exact h2

/-- The real KEM game logs each dishonest handle with its value, the values distinct, and
answers `xhs` of the salt and the value of the representative. -/
theorem kem_rinv (gen : PMF (PK × SK)) (enc : PK → PMF (CT × W)) (dec : SK → CT → W)
    (xhs : Sec → W → Sec) (u : PMF Sec) :
    RepInv (([], [], [], fun _ => none) : KemSt PK SK CT W Sec)
      (fun σ q => kemStep gen enc dec xhs u false σ q) (fun σ r => logVal σ.2.2.1 r)
      fun q a σ' => ∀ s salt r v, q = .inr (s, salt) → a = .inr (some (r, v, false)) →
        ∃ Z, logVal σ'.2.2.1 r = some Z ∧ v = xhs salt Z := by
  refine ⟨fun σ => RepLog (kemP dec σ.1) σ.2.2.1, by simp [RepLog],
    fun σ hσ r r' Z h₁ h₂ => logVal_inj hσ.2.1 h₁ h₂, ?_⟩
  intro σ q hσ x hx
  rcases q with (_ | i) | ⟨⟨i, c⟩, salt⟩
  · simp only [kemStep, PMF.support_map, Set.mem_image] at hx
    obtain ⟨k, -, rfl⟩ := hx
    exact ⟨hσ.mono (kemP_append dec _ k), fun _ _ h => h, by simp⟩
  · simp only [kemStep] at hx
    split at hx
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨hσ, fun _ _ h => h, by simp⟩
    · simp only [PMF.support_map, Set.mem_image] at hx
      obtain ⟨c, -, rfl⟩ := hx
      exact ⟨hσ, fun _ _ h => h, by simp⟩
  · simp only [kemStep] at hx
    split at hx
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨hσ, fun _ _ h => h, by simp⟩
    · rename_i k hk
      split at hx
      · simp only [Bool.false_eq_true, ite_false, PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨hσ, fun _ _ h => h, by simp⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        have hP : kemP dec σ.1 (i, c) (dec k.2 c) := ⟨k, hk, rfl⟩
        obtain ⟨h1, h2⟩ := repLog_dhRep (kemP_fun dec σ.1) hσ hP
        refine ⟨h1, fun r Z h => logVal_dhRep h, ?_⟩
        intro s salt' r v hq ha
        simp only [Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq] at hq ha
        obtain ⟨rfl, rfl⟩ := hq
        obtain ⟨rfl, rfl, -⟩ := ha
        exact ⟨_, h2, rfl⟩

/-- The DH package of the KEM source logs each dishonest handle with its value, the values
distinct, and answers the value of the representative. -/
theorem kem_dinv (gen : PMF (PK × SK)) (enc : PK → PMF (CT × W)) (dec : SK → CT → W)
    (xhs : Sec → W → Sec) (u : PMF Sec) :
    RepInv (kemSource gen enc dec xhs u).dh.init ((kemSource gen enc dec xhs u).dh.oracle ())
      (fun (σ : List (PK × SK) × List (ℕ × CT) × List ((ℕ × CT) × W)) r => logVal σ.2.2 r)
      fun _ a σ' => ∀ r Z, a = .inr (some (r, some Z)) → logVal σ'.2.2 r = some Z := by
  refine ⟨fun (σ : List (PK × SK) × List (ℕ × CT) × List ((ℕ × CT) × W)) =>
      RepLog (kemP dec σ.1) σ.2.2,
    by simp [RepLog, kemSource], fun σ hσ r r' Z h₁ h₂ => logVal_inj hσ.2.1 h₁ h₂, ?_⟩
  intro (σ : List (PK × SK) × List (ℕ × CT) × List ((ℕ × CT) × W)) q hσ
    (x : ((PK ⊕ CT) ⊕ Option ((ℕ × CT) × Option W)) ×
      (List (PK × SK) × List (ℕ × CT) × List ((ℕ × CT) × W))) hx
  rcases q with (_ | i) | ⟨i, c⟩ <;> dsimp only [kemSource] at hx
  · simp only [PMF.support_map] at hx
    obtain ⟨k, -, rfl⟩ := hx
    exact ⟨hσ.mono (kemP_append dec _ k), fun _ _ h => h, by simp⟩
  · split at hx
    · simp only [PMF.support_pure] at hx
      subst hx
      exact ⟨hσ, fun _ _ h => h, by simp⟩
    · simp only [PMF.support_map] at hx
      obtain ⟨c, -, rfl⟩ := hx
      exact ⟨hσ, fun _ _ h => h, by simp⟩
  · split at hx
    · simp only [PMF.support_pure] at hx
      subst hx
      exact ⟨hσ, fun _ _ h => h, by simp⟩
    · rename_i k hk
      split at hx
      · simp only [PMF.support_pure] at hx
        subst hx
        exact ⟨hσ, fun _ _ h => h, by simp⟩
      · simp only [PMF.support_pure] at hx
        subst hx
        have hP : kemP dec σ.1 (i, c) (dec k.2 c) := ⟨k, hk, rfl⟩
        obtain ⟨h1, h2⟩ := repLog_dhRep (kemP_fun dec σ.1) hσ hP
        refine ⟨h1, fun r Z h => logVal_dhRep h, ?_⟩
        intro r Z ha
        simp only [Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        exact h2

/-- The values of the dishonest representatives of the KEM source: the log of dishonest
handles. -/
noncomputable def kemReps (gen : PMF (PK × SK)) (enc : PK → PMF (CT × W))
    (dec : SK → CT → W) (xhs : Sec → W → Sec) (u : PMF Sec) :
    SrcReps (kemSource gen enc dec xhs u) xhs where
  rval := fun (σ : KemSt PK SK CT W Sec) r => logVal σ.2.2.1 r
  dval := fun (σ : List (PK × SK) × List (ℕ × CT) × List ((ℕ × CT) × W)) r => logVal σ.2.2 r
  rinv := fun _ => kem_rinv gen enc dec xhs u
  dinv := fun _ => kem_dinv gen enc dec xhs u

end Kem

end Reps

/-! ## Collisions of the hash, the extract and the expand functions -/

section Coll

open CatCrypt.Crypto.Assumptions (HashScheme)

variable {SH SQ SA W A Hs Sec : Type}

section Defs

variable [DecidableEq A] [DecidableEq Hs]

/-- A colliding pair of a list of hashed arguments: the first element with a later distinct
element of the same hash, or `(a0, a0)`. -/
def findColl (th : A → Hs) (a0 : A) : List A → A × A
  | [] => (a0, a0)
  | a :: l =>
    match l.find? (fun a' => decide (a' ≠ a) && decide (th a' = th a)) with
    | some a' => (a, a')
    | none => findColl th a0 l

/-- The hash of the expand arguments as an unkeyed hash scheme. -/
abbrev thScheme [Fintype Hs] [Nonempty Hs] (F : KSF W A Hs Sec) : HashScheme where
  Key := Unit
  Input := A
  Output := Hs
  hash _ := F.th

variable [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]

/-- The extract functions as one unkeyed hash scheme on their inputs: a PSK, a salt with a
value of the source, or a salt (BDEFKK Lemma A.1 with repair R4: the key has the fixed
length). -/
abbrev xtrScheme [DecidableEq W] (F : KSF W A Hs Sec) : HashScheme where
  Key := Unit
  Input := Sec ⊕ (Sec × W) ⊕ Sec
  Output := Sec
  hash _ x :=
    match x with
    | .inl k => F.xes k
    | .inr (.inl y) => F.xhs y.1 y.2
    | .inr (.inr s) => F.xas s

/-- The expand functions as one unkeyed hash scheme on the key with a label and a digest, or
the key with a digest for the binder; the mode separation of BDEFKK Def. 4.1 is the sum type
(repair R4). -/
abbrev xpdScheme (F : KSF W A Hs Sec) : HashScheme where
  Key := Unit
  Input := (Sec × String × Hs) ⊕ (Sec × Hs)
  Output := Sec
  hash _ x :=
    match x with
    | .inl y => F.xpd y.1 y.2.1 y.2.2
    | .inr y => F.mac y.1 y.2

end Defs

section HashLog

variable [DecidableEq A] [DecidableEq Hs]

/-- The list of hashed arguments holds two distinct arguments with one hash. -/
def hasColl (th : A → Hs) : List A → Bool
  | [] => false
  | a :: l => l.any (fun a' => decide (a' ≠ a) && decide (th a' = th a)) || hasColl th l

/-- `findColl` finds a collision of a list that holds one. -/
theorem findColl_spec (th : A → Hs) (a0 : A) (l : List A) (hl : hasColl th l = true) :
    th (findColl th a0 l).1 = th (findColl th a0 l).2 ∧
      (findColl th a0 l).1 ≠ (findColl th a0 l).2 := by
  induction l with
  | nil => simp [hasColl] at hl
  | cons a l ih =>
    simp only [findColl]
    split
    · rename_i a' ha'
      have := List.find?_some ha'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨this.2.symm, fun e => this.1 e.symm⟩
    · rename_i hn
      apply ih
      simp only [hasColl, Bool.or_eq_true] at hl
      rcases hl with hl | hl
      · rw [List.find?_eq_none] at hn
        obtain ⟨x, hx, hx'⟩ := List.any_eq_true.1 hl
        exact absurd hx' (hn x hx)
      · exact hl

end HashLog

end Coll

end CatCrypt.Crypto.TLS.KeySchedule

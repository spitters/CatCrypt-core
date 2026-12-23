/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Structural
public import CatCryptCore.Squirrel.CryptoRule.Rule
public import CatCryptCore.Squirrel.CryptoRule.Games.EncKP
public import CatCryptCore.Crypto.PKE.Games
public import CatCryptCore.Crypto.UCOracleGame
public import CatCryptCore.Crypto.TraceEqLaws

/-!
# The `cca1` rule of Squirrel's logic with a concrete bound

## The game

`cca1Game S kg b` is the IND-CCA1 game of the public-key scheme `S` as an oracle game: the key
is a uniform key seed `v`, with key pair `kg v`, and uniform encryption coins `w`. The oracle
answers the public key, decrypts until the challenge, and answers the first challenge `(m₀, m₁)`
with the encryption of `m₀` (if `b`) or `m₁` under the coins `w`; after the challenge it refuses
decryption and the challenge.

`ccaSplit` turns an oracle adversary of this game, with at most `q` queries, into a two-stage
adversary of `CatCryptCore.Crypto.PKE.Games.indccaGame` with at most `q` decryption queries in
the first stage and none in the second, and `advantage_cca1Game` states that the two
advantages are equal when the key generation of `S` is `kg` of a uniform seed. The core game
is `indccaGame` with second-stage bound `0`, which is IND-CCA1.

## The rule

The rule is an instance of the `crypto` rule (`crypto_rule`) at the game equivalence
`cca1Equiv`, with the templates `pk := fpk(sk[isk])`, `dec(c) := hdec(c, sk[isk])` and
`chal(m₀, m₁) := henc(m_b, ⟨fpk(sk[isk]), r[ir]⟩)`. Each side is the replicated package of a slot
specification over the raw interface: the names `sk[isk]`, `r[ir]`, one slot per oracle, and one
cell, the flag of the asked challenge, which the conditions of `dec` and `chal` read. Against
every adversary whose queries are calls within the call bound, the sides accept as the IND-CCA1
oracle games with queries decoded and answers encoded (`accept_cca1Side`), a refused query
encoded as no value. One simulator `SqProto.ccaSim` computes both challenge protocols: it asks
the public key and the decryptions as calls and the challenge instance as the call `chal(m, m')`;
its raw form deduces them, with the flag in the replayed cells (`SqProto.ccaSim_replay_cells`).

## Main results

* `CCASpot` — the shapes: the public key `fpk(sk[isk])`, decryption `hdec(c, sk[isk])` and the
  challenge encryption `henc(m, ⟨fpk(sk[isk]), r[ir]⟩)` (`CCASpot.encT`).
* `CCASpot.SkPos`, `CCASpot.hasDec`, `CCASpot.qCount` — the key seed only in the shapes and the
  coins absent; the presence of a decryption; a bound on the oracle queries. All are Boolean.
* `ccaIface`, `ccaRawIface`, `ccaEnc` — the query interface of the simulator, the raw interface
  of the sides and the raw encoding of the answers.
* `ccaSpec`, `cca1Side`, `cca1Equiv` — the slot specification of a side with its flag cell, the
  sides `EquivSide.ofTmpl` and the equivalence of `cca1`.
* `ccaSpec_pre_iff`, `ccaSpec_next_abs` — the user precondition is the precondition `ccaPre` of
  the game at the flag, and an answered call moves the flag as `ccaNext`.
* `accept_cca1Side`, `cca1Equiv_adv` — the sides accept as the oracle games, and the advantage of
  the equivalence is the IND-CCA advantage of `ccaSplit` against every adversary whose queries
  are calls within the call bound.
* `CCASpot.simT` — the simulator term of a protocol term.
* `SqProto.ccaAt P d a₀ i₀ t` — `P` with the output of the instance `(a₀, i₀)` replaced by the
  challenge encryption of `t`.
* `SqProto.CCAPos` — the side conditions, among them that every instance with a decryption
  precedes `(a₀, i₀)` in the dependency relation, so that no decryption happens after the
  challenge.
* `SqProto.ccaSim`, `SqProto.ccaOProt` — the simulator and its oracle protocol.
* `SqProto.ccaSim_deduces` — the raw form of the simulator deduces
  `P.ccaAt d a₀ i₀ (if b then m else m')` against the side of challenge bit `b` at a call bound
  of at least its budget, under the invariant `SqProto.ChalInv`, which carries the ordering of
  decryptions and challenge.
* `cca1_rule` — `Indist (P.ccaAt d a₀ i₀ m).sys (P.ccaAt d a₀ i₀ m').sys` with bound
  `indccaAdvantage S (ccaSplit …)` of the reduction of the environment.

The section `Examples` instantiates the rule at a protocol with a decryption service and a
challenge (`cProto_cca1`), and checks the bound at a scheme whose encryption does not read the
message, where every IND-CCA advantage is `0` (`indccaAdvantage_of_enc_const`,
`cProto_cca1_const`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.PKE.Games
open CatCrypt.GameLang (Val CellId TKey tkeyDist)
open scoped ENNReal

/-! ## The IND-CCA1 oracle game -/

/-- Queries of the IND-CCA1 oracle game: the public key, a decryption, a challenge. -/
inductive CCAQuery (M C : Type)
  /-- The public key. -/
  | pk
  /-- Decryption of a ciphertext. -/
  | dec (c : C)
  /-- The challenge on two messages. -/
  | chal (m₀ m₁ : M)

/-- Answers of the IND-CCA1 oracle game. -/
inductive CCAAns (PK M C : Type)
  /-- A public key. -/
  | pk (p : PK)
  /-- A decryption result. -/
  | dec (o : Option M)
  /-- A ciphertext. -/
  | chal (c : C)
  /-- A refused query. -/
  | refused

variable {PK SK M C R V : Type} [Fintype R] [Nonempty R] [Fintype V] [Nonempty V]

/-- The oracle of the IND-CCA1 game with challenge bit `b`, key seed `κ.1` and coins `κ.2`; the
state records whether the challenge has been asked. After the challenge, decryption and the
challenge are refused. -/
noncomputable def cca1Oracle (S : Scheme PK SK M C R) (kg : V → PK × SK) (b : Bool)
    (κ : V × R) : Bool → CCAQuery M C → PMF (CCAAns PK M C × Bool)
  | s, .pk => PMF.pure (.pk (kg κ.1).1, s)
  | false, .dec c => PMF.pure (.dec (S.dec (kg κ.1).2 c), false)
  | true, .dec _ => PMF.pure (.refused, true)
  | false, .chal m₀ m₁ => PMF.pure (.chal (S.enc (kg κ.1).1 (if b then m₀ else m₁) κ.2), true)
  | true, .chal _ _ => PMF.pure (.refused, true)

/-- The IND-CCA1 game with challenge bit `b` as a keyed oracle game: a uniform key seed and
uniform coins, and the oracle `cca1Oracle` from the state before the challenge. -/
noncomputable def cca1Game (S : Scheme PK SK M C R) (kg : V → PK × SK) (b : Bool) :
    KeyedGame (CCAQuery M C) (CCAAns PK M C) where
  Key := V × R
  State := Bool
  keyDist := PMF.uniformFintype (V × R)
  oracle := cca1Oracle S kg b
  init := false

/-- The oracle after the challenge, with the public key `pk`: decryption and the challenge are
refused. -/
noncomputable def postOracle (pk : PK) (_ : Unit) : CCAQuery M C → PMF (CCAAns PK M C × Unit)
  | .pk => PMF.pure (.pk pk, ())
  | .dec _ => PMF.pure (.refused, ())
  | .chal _ _ => PMF.pure (.refused, ())

/-- The first stage of `ccaSplit`: the adversary `B` run with the public key `pk` answered
directly and decryptions asked to the decryption oracle, up to the first challenge; its output
is the two challenge messages and the distribution of the bit of `B` after the challenge, as a
function of the challenge ciphertext. Without a challenge, the messages are `m` and `m`. -/
noncomputable def ccaChoose (pk : PK) (m : M) :
    OracleAdv (CCAQuery M C) (CCAAns PK M C) Bool →
      OracleAdv C (Option M) (M × M × (C → PMF Bool))
  | .ret x => .ret (m, m, fun _ => PMF.pure x)
  | .rand p k => .rand p fun y => ccaChoose pk m (k y)
  | .query .pk k => ccaChoose pk m (k (.pk pk))
  | .query (.dec c) k => .query c fun o => ccaChoose pk m (k (.dec o))
  | .query (.chal m₀ m₁) k =>
    .ret (m₀, m₁, fun c => (OracleAdv.run (postOracle pk) (k (.chal c)) ()).map Prod.fst)

/-- The first stage asks at most as many queries as the adversary. -/
theorem isQueryBound_ccaChoose (pk : PK) (m : M)
    (B : OracleAdv (CCAQuery M C) (CCAAns PK M C) Bool) (q : ℕ) (hB : B.IsQueryBound q) :
    (ccaChoose pk m B).IsQueryBound q := by
  induction B generalizing q with
  | ret x => trivial
  | rand p k ih => exact fun y => ih y q (hB y)
  | query d k ih =>
    cases q with
    | zero => exact hB.elim
    | succ q =>
      cases d with
      | pk => exact (ih _ q (hB _)).mono (Nat.le_succ q)
      | dec c => exact fun o => ih _ q (hB _)
      | chal m₀ m₁ => trivial

/-- **Split at the challenge.** An oracle adversary of the IND-CCA1 game with at most `q`
queries as a two-stage IND-CCA adversary: the first stage is `ccaChoose`, the second samples the
bit from the distribution the first stage returns and asks no query. The scheme `_S` fixes the
types of the keys and coins of the IND-CCA game. -/
noncomputable def ccaSplit (_S : Scheme PK SK M C R) (m : M)
    (B : OracleAdv (CCAQuery M C) (CCAAns PK M C) Bool) (q : ℕ) (hB : B.IsQueryBound q) :
    INDCCAAdversary PK M C q 0 where
  St := C → PMF Bool
  choose pk := ccaChoose pk m B
  guess st c := .rand (st c) .ret
  isQueryBound₁ pk := isQueryBound_ccaChoose pk m B q hB
  isQueryBound₂ _ _ := fun _ => trivial

omit [Fintype R] [Nonempty R] [Fintype V] [Nonempty V] in
/-- After the challenge, the oracle of the game answers as `postOracle`. -/
theorem run_cca1Oracle_post (S : Scheme PK SK M C R) (kg : V → PK × SK) (b : Bool) (κ : V × R)
    (B : OracleAdv (CCAQuery M C) (CCAAns PK M C) Bool) :
    (OracleAdv.run (cca1Oracle S kg b κ) B true).map Prod.fst =
      (OracleAdv.run (postOracle (kg κ.1).1) B ()).map Prod.fst := by
  induction B with
  | ret x => simp [PMF.pure_map]
  | rand p k ih => simp only [OracleAdv.run_rand, PMF.map_bind, ih]
  | query d k ih => cases d <;> simp [cca1Oracle, postOracle, ih]

omit [Fintype V] [Nonempty V] in
/-- The game with a fixed key seed, averaged over the coins, is the IND-CCA game with that key
pair run against `ccaSplit`. -/
theorem cca1_seed_eq [DecidableEq C] (S : Scheme PK SK M C R) (kg : V → PK × SK) (b : Bool)
    (m : M) (v : V) (B : OracleAdv (CCAQuery M C) (CCAAns PK M C) Bool) :
    (PMF.uniformFintype R).bind (fun w =>
        (OracleAdv.run (cca1Oracle S kg b (v, w)) B false).map Prod.fst) =
      (OracleAdv.run (decOracle S (kg v).2) (ccaChoose (kg v).1 m B) none).bind fun x =>
        (S.encDist (kg v).1 (if b then x.1.1 else x.1.2.1)).bind fun c => x.1.2.2 c := by
  induction B with
  | ret x => simp [ccaChoose, PMF.pure_map]
  | rand p k ih =>
    simp only [ccaChoose, OracleAdv.run_rand, PMF.map_bind, PMF.bind_bind]
    rw [PMF.bind_comm]
    simp only [ih]
  | query d k ih =>
    cases d with
    | pk => simpa [ccaChoose, cca1Oracle] using ih (.pk (kg v).1)
    | dec c => simp [ccaChoose, cca1Oracle, decOracle, ih]
    | chal m₀ m₁ =>
      simp [ccaChoose, cca1Oracle, run_cca1Oracle_post, Scheme.encDist, PMF.bind_map]
      rfl

/-- **The oracle game is IND-CCA1.** When the key generation of `S` is `kg` of a uniform seed,
the advantage of an oracle adversary `B` with at most `q` queries between the IND-CCA1 games is
the IND-CCA advantage of `ccaSplit S m B q hB`, which asks no decryption after the
challenge. -/
theorem advantage_cca1Game [DecidableEq C] (S : Scheme PK SK M C R) (kg : V → PK × SK)
    (hkg : S.keygen = (PMF.uniformFintype V).map kg) (m : M)
    (B : OracleAdv (CCAQuery M C) (CCAAns PK M C) Bool) (q : ℕ) (hB : B.IsQueryBound q) :
    KeyedGame.advantage (cca1Game S kg true) (cca1Game S kg false) B =
      indccaAdvantage S (ccaSplit S m B q hB) := by
  have hacc : ∀ b, KeyedGame.accept (cca1Game S kg b) B =
      indccaGame S (ccaSplit S m B q hB) b true := by
    intro b
    simp only [KeyedGame.accept, cca1Game, PMF.uniform_prod_eq_bind, PMF.bind_bind,
      PMF.bind_map, Function.comp_def, cca1_seed_eq S kg b m, indccaGame, hkg]
    simp only [ccaSplit, OracleAdv.run_rand, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map,
      PMF.bind_pure]
  simp only [KeyedGame.advantage, indccaAdvantage, Advantage, prTrue_liftPMF, hacc, absDiff]

/-! ## The IND-CCA1 query interface -/

/-- The oracles of the IND-CCA1 game: the public key, decryption and the challenge. -/
inductive CCAOrc
  /-- The public key, of no argument. -/
  | pk
  /-- Decryption, of one argument. -/
  | dec
  /-- The challenge, of two arguments. -/
  | chal
  deriving DecidableEq

/-- The number of arguments of an oracle of the IND-CCA1 game. -/
abbrev CCAOrc.arity : CCAOrc → ℕ
  | .pk => 0
  | .dec => 1
  | .chal => 2

/-- The query of a call of an oracle of the IND-CCA1 game on its arguments. -/
def CCAOrc.query {M' : Type} : (o : CCAOrc) → (Fin o.arity → M') → CCAQuery M' M'
  | .pk, _ => .pk
  | .dec, args => .dec (args 0)
  | .chal, args => .chal (args 0) (args 1)

/-- The message an answer of the IND-CCA1 game stands for: a public key read by `pkMsg`, a
decryption result read by `decMsg`, a ciphertext as itself, a refusal as the empty message. -/
def ccaRead {M' : Type} (pkMsg : PK → M') (decMsg : Option M' → M') (empty : M') :
    CCAAns PK M' M' → M'
  | .pk p => pkMsg p
  | .dec o => decMsg o
  | .chal c => c
  | .refused => empty

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-- The raw answer of an answer of the IND-CCA1 game: the value of the message of a public key, a
decryption result or a ciphertext, and no value for a refusal. -/
noncomputable def ccaEnc (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F) :
    CCAAns PK (SqMsg F) (SqMsg F) → List (Val (sqSig N F))
  | .pk p => [msgVal (pkMsg p)]
  | .dec o => [msgVal (decMsg o)]
  | .chal c => [msgVal c]
  | .refused => []

/-- The raw answer of an answer reads as the message the answer stands for. -/
theorem ansMsg_ccaEnc (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F)
    (a : CCAAns PK (SqMsg F) (SqMsg F)) :
    ansMsg SqExt.none (ccaEnc pkMsg decMsg a) = ccaRead pkMsg decMsg .empty a := by
  cases a <;> rfl

/-- The query interface of `cca1` over the messages of `F`: the oracles `pk`, `dec`, `chal`
with no offset, the queries of the IND-CCA1 game, and the answers read by `ccaRead`. -/
abbrev ccaIface (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F) : GameIface N F where
  Orc := CCAOrc
  arity := CCAOrc.arity
  Ix _ := Unit
  Q := CCAQuery (SqMsg F) (SqMsg F)
  A := CCAAns PK (SqMsg F) (SqMsg F)
  query o _ args := o.query args
  read := ccaRead pkMsg decMsg .empty

/-- The raw interface of the IND-CCA1 equivalence, the raw form of `ccaIface`: the oracles of
`CCAOrc` with no offset, a query a list of values and an answer a list of values. -/
abbrev ccaRawIface : GameIface N F :=
  GameIface.raw (SqExt.none (N := N) (F := F)) CCAOrc CCAOrc.arity fun _ => Unit

/-! ## Encryption shapes -/

/-- The encryption shapes over `F`: the function symbol `fpk` of the public key, the hash symbols
`hdec` of decryption (`hdec(c, sk)`) and `henc` of encryption (`henc(m, ⟨pk, r⟩)`), the key
seed name `sk[isk]` and the coin name `r[ir]`. -/
structure CCASpot (N : NameSig) (F : FunSig N) where
  /-- The public key of a key seed. -/
  fpk : F.Fn
  /-- Decryption. -/
  hdec : F.Hs
  /-- Encryption. -/
  henc : F.Hs
  /-- Symbol of the key seed. -/
  sk : N.Sym
  /-- Index of the key seed. -/
  isk : N.Idx sk
  /-- Symbol of the coins. -/
  r : N.Sym
  /-- Index of the coins. -/
  ir : N.Idx r

namespace CCASpot

/-- The challenge encryption `henc(t, ⟨fpk(sk[isk]), r[ir]⟩)`. -/
def encT (d : CCASpot N F) (t : STm N F Empty) : STm N F Empty :=
  .hash d.henc t (.pair (.fn d.fpk (.name d.sk d.isk)) (.name d.r d.ir))

/-- Whether the term is the key seed name `sk[isk]`. -/
def isSk (d : CCASpot N F) : STm N F Empty → Bool
  | .name s i => decide ((⟨s, i⟩ : (s : N.Sym) × N.Idx s) = ⟨d.sk, d.isk⟩)
  | _ => false

/-- A term passing `isSk` is the key seed name. -/
theorem eq_of_isSk (d : CCASpot N F) {t : STm N F Empty} (h : d.isSk t = true) :
    t = .name d.sk d.isk := by
  cases t <;> simp only [isSk, Bool.false_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
  cases h
  rfl

/-- The valuation with the key seed set to `κ.1` and the coins set to `κ.2`. -/
def setKey (d : CCASpot N F) (ν : NameVal N) (κ : N.Val d.sk × N.Val d.r) : NameVal N :=
  (ν.set d.sk d.isk κ.1).set d.r d.ir κ.2

/-- `setKey` leaves every name other than the key seed and the coins. -/
theorem setKey_apply_of_ne (d : CCASpot N F) (ν : NameVal N) (κ : N.Val d.sk × N.Val d.r)
    (s : N.Sym) (y : N.Idx s) (h₁ : (⟨s, y⟩ : (s : N.Sym) × N.Idx s) ≠ ⟨d.sk, d.isk⟩)
    (h₂ : (⟨s, y⟩ : (s : N.Sym) × N.Idx s) ≠ ⟨d.r, d.ir⟩) : d.setKey ν κ s y = ν s y := by
  have key : ∀ (μ : NameVal N) (s₀ : N.Sym) (y₀ : N.Idx s₀) (w : N.Val s₀),
      (⟨s, y⟩ : (s : N.Sym) × N.Idx s) ≠ ⟨s₀, y₀⟩ → μ.set s₀ y₀ w s y = μ s y := by
    intro μ s₀ y₀ w h
    by_cases hs : s = s₀
    · subst hs
      have hy : y ≠ y₀ := fun hy => h (by rw [hy])
      simp [NameVal.set, hy]
    · simp [NameVal.set, hs]
  rw [setKey, key _ _ _ _ h₂, key _ _ _ _ h₁]

/-- `setKey` sets the key seed, when its symbol is not that of the coins. -/
theorem setKey_sk (d : CCASpot N F) (hskr : d.sk ≠ d.r) (ν : NameVal N)
    (κ : N.Val d.sk × N.Val d.r) : d.setKey ν κ d.sk d.isk = κ.1 := by
  simp [setKey, NameVal.set, hskr]

/-- `setKey` sets the coins. -/
theorem setKey_r (d : CCASpot N F) (ν : NameVal N) (κ : N.Val d.sk × N.Val d.r) :
    d.setKey ν κ d.r d.ir = κ.2 := by
  simp [setKey, NameVal.set]

/-- Two valuations that agree on the key seed, on the coins and on every other name are
equal. -/
theorem valuation_ext (d : CCASpot N F) {μ μ' : NameVal N}
    (h₁ : μ d.sk d.isk = μ' d.sk d.isk) (h₂ : μ d.r d.ir = μ' d.r d.ir)
    (h₃ : ∀ s y, (⟨s, y⟩ : (s : N.Sym) × N.Idx s) ≠ ⟨d.sk, d.isk⟩ →
      (⟨s, y⟩ : (s : N.Sym) × N.Idx s) ≠ ⟨d.r, d.ir⟩ → μ s y = μ' s y) : μ = μ' := by
  funext s y
  by_cases e₁ : (⟨s, y⟩ : (s : N.Sym) × N.Idx s) = ⟨d.sk, d.isk⟩
  · obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.mp e₁
    cases e
    exact h₁
  · by_cases e₂ : (⟨s, y⟩ : (s : N.Sym) × N.Idx s) = ⟨d.r, d.ir⟩
    · obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.mp e₂
      cases e
      exact h₂
    · exact h₃ s y e₁ e₂

/-- The lens onto the key seed `sk[isk]` and the coins `r[ir]`, of distinct symbols. -/
def lens (d : CCASpot N F) (hskr : d.sk ≠ d.r) : NameLens N (N.Val d.sk × N.Val d.r) where
  get ν := (ν d.sk d.isk, ν d.r d.ir)
  set := d.setKey
  owns s i := decide ((⟨s, i⟩ : (s : N.Sym) × N.Idx s) = ⟨d.sk, d.isk⟩) ||
    decide ((⟨s, i⟩ : (s : N.Sym) × N.Idx s) = ⟨d.r, d.ir⟩)
  get_set ν κ := by simp [d.setKey_sk hskr, d.setKey_r]
  set_get ν := d.valuation_ext (d.setKey_sk hskr _ _) (d.setKey_r _ _)
    fun s y h₁ h₂ => d.setKey_apply_of_ne _ _ s y h₁ h₂
  set_set ν κ κ' := d.valuation_ext (by simp only [d.setKey_sk hskr])
    (by simp only [d.setKey_r])
    fun s y h₁ h₂ => by simp only [d.setKey_apply_of_ne _ _ s y h₁ h₂]
  set_other ν κ s i h := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    exact d.setKey_apply_of_ne ν κ s i h.1 h.2

/-- The templates of the side with challenge bit `b`: `pk := fpk(sk[isk])`,
`dec(c) := hdec(c, sk[isk])` and `chal(m₀, m₁) := henc(m_b, ⟨fpk(sk[isk]), r[ir]⟩)`, with `m_b`
the left argument if `b` and the right one otherwise. -/
def tmpl (d : CCASpot N F) (b : Bool) : (o : CCAOrc) → STm N F (Fin o.arity)
  | .pk => .fn d.fpk (.name d.sk d.isk)
  | .dec => .hash d.hdec (.var 0) (.name d.sk d.isk)
  | .chal => .hash d.henc (.var (if b then 0 else 1))
      (.pair (.fn d.fpk (.name d.sk d.isk)) (.name d.r d.ir))

variable [DecidableEq F.Fn] [DecidableEq F.Hs]

/-- The key seed occurs in the term only as `fpk(sk[isk])` or as the key of `hdec`, and the
coins do not occur. -/
def SkPos (d : CCASpot N F) : STm N F Empty → Bool
  | .name s i => !decide ((⟨s, i⟩ : (s : N.Sym) × N.Idx s) = ⟨d.sk, d.isk⟩) &&
      !decide ((⟨s, i⟩ : (s : N.Sym) × N.Idx s) = ⟨d.r, d.ir⟩)
  | .cst _ => true
  | .bool _ => true
  | .fn f t => if (decide (f = d.fpk) && d.isSk t) = true then true else SkPos d t
  | .hash h t u =>
    if (decide (h = d.hdec) && d.isSk u) = true then SkPos d t else SkPos d t && SkPos d u
  | .pair t u => SkPos d t && SkPos d u
  | .fst t => SkPos d t
  | .snd t => SkPos d t
  | .ite c t e => SkPos d c && SkPos d t && SkPos d e
  | .eq t u => SkPos d t && SkPos d u
  | .input => true
  | .var x => x.elim

/-- Whether a decryption `hdec(_, sk[isk])` occurs in the term. -/
def hasDec (d : CCASpot N F) : STm N F Empty → Bool
  | .name _ _ => false
  | .cst _ => false
  | .bool _ => false
  | .fn f t => if (decide (f = d.fpk) && d.isSk t) = true then false else hasDec d t
  | .hash h t u =>
    if (decide (h = d.hdec) && d.isSk u) = true then true else hasDec d t || hasDec d u
  | .pair t u => hasDec d t || hasDec d u
  | .fst t => hasDec d t
  | .snd t => hasDec d t
  | .ite c t e => hasDec d c || hasDec d t || hasDec d e
  | .eq t u => hasDec d t || hasDec d u
  | .input => false
  | .var x => x.elim

/-- An upper bound on the oracle calls of `simT`: one per public key and per decryption. -/
def qCount (d : CCASpot N F) : STm N F Empty → ℕ
  | .name _ _ => 0
  | .cst _ => 0
  | .bool _ => 0
  | .fn f t => if (decide (f = d.fpk) && d.isSk t) = true then 1 else qCount d t
  | .hash h t u =>
    if (decide (h = d.hdec) && d.isSk u) = true then qCount d t + 1
    else qCount d t + qCount d u
  | .pair t u => qCount d t + qCount d u
  | .fst t => qCount d t
  | .snd t => qCount d t
  | .ite c t e => qCount d c + (qCount d t + qCount d e)
  | .eq t u => qCount d t + qCount d u
  | .input => 0
  | .var x => x.elim

/-- The simulator term of a protocol term for `cca1`: the public key `fpk(sk[isk])` becomes the
call of `pk`, and each decryption `hdec(t, sk[isk])` the call of `dec` on the simulator term of
`t`. -/
def simT (d : CCASpot N F) (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F) :
    STm N F Empty → DTm (ccaIface pkMsg decMsg) A
  | .name s i => .name s i
  | .cst x => .cst x
  | .bool x => .bool x
  | .fn f t =>
    if (decide (f = d.fpk) && d.isSk t) = true then .call CCAOrc.pk () Fin.elim0
    else .fn f (simT d pkMsg decMsg t)
  | .hash h t u =>
    if (decide (h = d.hdec) && d.isSk u) = true then
      .call CCAOrc.dec () fun _ => simT d pkMsg decMsg t
    else .hash h (simT d pkMsg decMsg t) (simT d pkMsg decMsg u)
  | .pair t u => .pair (simT d pkMsg decMsg t) (simT d pkMsg decMsg u)
  | .fst t => .fst (simT d pkMsg decMsg t)
  | .snd t => .snd (simT d pkMsg decMsg t)
  | .ite c t e => .ite (simT d pkMsg decMsg c) (simT d pkMsg decMsg t) (simT d pkMsg decMsg e)
  | .eq t u => .eq (simT d pkMsg decMsg t) (simT d pkMsg decMsg u)
  | .input => .input
  | .var x => x.elim

/-- The simulator term of a protocol term, over the raw interface, has no `prev` node. -/
theorem prevFree_simT (d : CCASpot N F) (pkMsg : PK → SqMsg F)
    (decMsg : Option (SqMsg F) → SqMsg F) (t : STm N F Empty) :
    ((d.simT (A := A) pkMsg decMsg t).toRaw SqExt.none).PrevFree := by
  induction t with
  | fn f t ih =>
    unfold simT
    split
    · exact fun j => j.elim0
    · exact ih
  | hash h t u iht ihu => unfold simT; split <;> simp_all [DTm.toRaw, DTm.PrevFree]
  | var x => exact x.elim
  | _ => simp_all [simT, DTm.toRaw, DTm.PrevFree]

/-- The simulator term of a protocol term makes at most `qCount` calls. -/
theorem calls_simT (d : CCASpot N F) (pkMsg : PK → SqMsg F)
    (decMsg : Option (SqMsg F) → SqMsg F) (t : STm N F Empty) :
    (d.simT (A := A) pkMsg decMsg t).calls ≤ d.qCount t := by
  induction t with
  | fn f t ih => unfold simT qCount; split <;> simp_all [DTm.calls, ccaIface]
  | hash h t u iht ihu =>
    unfold simT qCount
    by_cases h1 : (decide (h = d.hdec) && d.isSk u) = true
    · simp only [h1, ↓reduceIte]
      change (∑ _j : Fin 1, (d.simT (A := A) pkMsg decMsg t).calls) + 1 ≤ d.qCount t + 1
      simp only [Finset.univ_unique, Finset.sum_singleton]
      omega
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, DTm.calls]
      omega
  | ite c t e ihc iht ihe => simp only [simT, qCount, DTm.calls]; omega
  | pair t u iht ihu => simp only [simT, qCount, DTm.calls]; omega
  | eq t u iht ihu => simp only [simT, qCount, DTm.calls]; omega
  | var x => exact x.elim
  | _ => simp_all [simT, qCount, DTm.calls]

end CCASpot

/-! ## The IND-CCA1 equivalence -/

namespace CCASpot

open CatCrypt.GameLang

variable (d : CCASpot N F)

/-- The names drawn by the sides: `sk[isk]` and `r[ir]`, at the variables `0` and `1`. -/
def names : List ((s : N.Sym) × N.Idx s) := [⟨d.sk, d.isk⟩, ⟨d.r, d.ir⟩]

/-- The public key `fpk(sk)` of the key seed drawn at the variable `0`, as an expression. -/
noncomputable def pkE : Exp (sqSig N F) :=
  .app (SqFn.fn d.fpk) [.app (SqFn.nameMsg d.sk) [.var 0 []]]

/-- The condition of a slot: `true` at `pk`; at `dec` and `chal`, the cell `0` holds `false`. -/
noncomputable def condE (_ : CCASpot N F) : CCAOrc → Exp (sqSig N F)
  | .pk => .app (SqFn.bool true) []
  | _ => .app SqFn.eq [.cell 0, .app (SqFn.bool false) []]

/-- The cell writes of a slot: the flag `true` at `chal`, none at `pk` and `dec`. -/
noncomputable def writesE (_ : CCASpot N F) : CCAOrc → List (CellId × Exp (sqSig N F))
  | .chal => [(0, .app (SqFn.bool true) [])]
  | _ => []

/-- The returned term of a slot of the side `b`: its template over the drawn names and the
arguments at the variables `2` and `3`. -/
noncomputable def retE (b : Bool) : CCAOrc → Exp (sqSig N F)
  | .pk => d.pkE
  | .dec => .app (SqFn.hash d.hdec) [.var 2 [.idx 0], .app (SqFn.nameMsg d.sk) [.var 0 []]]
  | .chal => .app (SqFn.hash d.henc) [.var (if b then 2 else 3) [.idx 0],
      .app SqFn.pair [d.pkE, .app (SqFn.nameMsg d.r) [.var 1 []]]]

end CCASpot

/-- The precondition of an IND-CCA1 call: the public key always, decryption and the challenge
before the challenge. -/
def ccaPre (s : Bool) : CCAOrc → Prop
  | .pk => True
  | _ => s = false

/-- The game state after an IND-CCA1 call: the challenge sets it. -/
def ccaNext (s : Bool) : CCAOrc → Bool
  | .chal => true
  | _ => s

section Spec

open CatCrypt.GameLang

variable (d : CCASpot N F) (hskr : d.sk ≠ d.r)

/-- Unfolding lemma of `CvSig.boolVal` at `sqSig`: the value of the message `b`. -/
private theorem boolVal_sq (b : Bool) : (sqSig N F).boolVal b = msgVal (.bool b) :=
  rfl

include hskr in
/-- **The slot specification of the side `b`** of the IND-CCA1 equivalence: the names `sk[isk]`
and `r[ir]`, the slots of `pk`, `dec` and `chal`, each answered at most `q` times, the flag cell
`0` of the asked challenge, initially `false`, the conditions `condE`, the writes `writesE`, and
the templates `tmpl b` returned by `retE b`. -/
noncomputable def ccaSpec (b : Bool) (q : ℕ) :
    SlotSpec (SqExt.none (N := N) (F := F)) CCAOrc CCAOrc.arity (fun _ => Unit) where
  names := d.names
  names_nodup := by
    simp [CCASpot.names, hskr]
  ops := [⟨.pk, ()⟩, ⟨.dec, ()⟩, ⟨.chal, ()⟩]
  mem_ops := by rintro ⟨_ | _ | _, ⟨⟩⟩ <;> simp
  q _ := q
  cells := [(0, SqTy.msg, .app (SqFn.bool false) [])]
  cond o _ := d.condE o
  writes o _ := d.writesE o
  ret o _ := d.retE b o
  tmpl o _ := d.tmpl b o
  argOk _ _ _ := True
  ret_eval := by
    intro o ix ν args M n _ hM hA
    have h0 := hM ⟨0, by simp [CCASpot.names]⟩
    have h1 := hM ⟨1, by simp [CCASpot.names]⟩
    simp only [CCASpot.names, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ] at h0 h1
    have hA' : ∀ j : Fin o.arity, M.arr (2 + j) [n] = some (msgVal (args j)) := hA
    cases o
    · simp only [CCASpot.retE, CCASpot.pkE, CCASpot.tmpl, Exp.eval, Exp.evalList,
        Mem.env, h0, STm.eval, sqSig_interp, List.map_nil, Option.getD_some]
      rfl
    · have a0 : M.arr 2 [n] = some (msgVal (args 0)) := hA' 0
      simp [CCASpot.retE, CCASpot.tmpl, Exp.eval, Exp.evalList, Mem.env, STm.eval, IdxEnv.get,
        h0, a0]
      rfl
    · have a0 : M.arr 2 [n] = some (msgVal (args 0)) := hA' 0
      have a1 : M.arr 3 [n] = some (msgVal (args 1)) := hA' 1
      cases b <;>
        simp [CCASpot.retE, CCASpot.pkE, CCASpot.tmpl, Exp.eval, Exp.evalList, Mem.env,
          STm.eval, IdxEnv.get, h0, h1, a0, a1] <;>
        rfl

/-- **The condition of a slot against the flag in the cells.** At a memory whose cell `0` holds
the flag `s`, the condition of a slot holds exactly under `ccaPre s`. -/
theorem CCASpot.condE_eval_iff (o : CCAOrc) (M : Mem (sqSig N F)) (ι : IdxEnv) (s : Bool)
    (h0 : M.cell 0 = msgVal (.bool s)) :
    (d.condE o).eval (M.env ι) = (sqSig N F).boolVal true ↔ ccaPre s o := by
  cases o
  · exact iff_of_true rfl trivial
  · cases s <;>
      simp [CCASpot.condE, Exp.eval, Exp.evalList, Mem.env, h0, ccaPre, sqInterp, boolVal_sq]
  · cases s <;>
      simp [CCASpot.condE, Exp.eval, Exp.evalList, Mem.env, h0, ccaPre, sqInterp, boolVal_sq]

/-- **The side of challenge bit `b`** of the IND-CCA1 equivalence at the call bound `q`: the
replication of the package of `ccaSpec b q`, each slot parameter at `q`. -/
noncomputable def cca1Side (b : Bool) (q : ℕ) : EquivSide (ccaRawIface (N := N) (F := F)) :=
  EquivSide.ofTmpl (ccaSpec d hskr b q) (fun _ => q) (fun _ => 0) fun _ => le_rfl

/-- **The IND-CCA1 equivalence** at the call bound `q`: the side of challenge bit `true` on the
left and of `false` on the right, on the raw interface `ccaRawIface`. -/
noncomputable def cca1Equiv (q : ℕ) : GameEquiv N F where
  I := ccaRawIface
  L := cca1Side d hskr true q
  R := cca1Side d hskr false q

variable (b : Bool) (q : ℕ)

/-- A call of `pk` or `dec` keeps the cells, within the bound or not. -/
theorem ccaSpec_cellsOf_next_ne (k : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names))
    (s : (ccaSpec d hskr b q).St (fun _ => q) (fun _ => 0)) (o : CCAOrc) (ho : o ≠ .chal)
    (args : Fin o.arity → SqMsg F) :
    (ccaSpec d hskr b q).cellsOf (fun _ => q) (fun _ => 0)
        ((ccaSpec d hskr b q).next (fun _ => q) (fun _ => 0) k s o () args) =
      (ccaSpec d hskr b q).cellsOf (fun _ => q) (fun _ => 0) s := by
  by_cases hlt : s.1 ⟨o, ()⟩ < (ccaSpec d hskr b q).q o
  · by_cases hc : ((ccaSpec d hskr b q).cond o ()).eval
        (((ccaSpec d hskr b q).callMem k s.2.st.1 (s.1 ⟨o, ()⟩) args).env [(0, s.1 ⟨o, ()⟩)]) =
        (sqSig N F).boolVal true
    · rw [(ccaSpec d hskr b q).cellsOf_next_of_cond (fun _ => q) (fun _ => 0) k s _ ()
        args hlt hc]
      cases o
      · exact (ccaSpec d hskr b q).callMem_cell k s.2.st.1 (s.1 ⟨_, ()⟩) args
      · exact (ccaSpec d hskr b q).callMem_cell k s.2.st.1 (s.1 ⟨_, ()⟩) args
      · exact absurd rfl ho
    · exact (ccaSpec d hskr b q).cellsOf_next_of_cond_ne (fun _ => q) (fun _ => 0) k s _ ()
        args hc
  · simp only [SlotSpec.next, hlt, ↓reduceDIte]

/-- A call of `chal` leaves a flag in the cell `0` when there is one. -/
theorem ccaSpec_cell_next_chal (k : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names))
    (s : (ccaSpec d hskr b q).St (fun _ => q) (fun _ => 0))
    (args : Fin (CCAOrc.arity .chal) → SqMsg F) (st : Bool)
    (h0 : (ccaSpec d hskr b q).cellsOf (fun _ => q) (fun _ => 0) s 0 = msgVal (.bool st)) :
    ∃ st' : Bool, (ccaSpec d hskr b q).cellsOf (fun _ => q) (fun _ => 0)
        ((ccaSpec d hskr b q).next (fun _ => q) (fun _ => 0) k s .chal () args) 0 =
      msgVal (.bool st') := by
  by_cases hlt : s.1 ⟨.chal, ()⟩ < (ccaSpec d hskr b q).q .chal
  · by_cases hc : ((ccaSpec d hskr b q).cond .chal ()).eval
        (((ccaSpec d hskr b q).callMem k s.2.st.1 (s.1 ⟨.chal, ()⟩) args).env
          [(0, s.1 ⟨.chal, ()⟩)]) = (sqSig N F).boolVal true
    · refine ⟨true, ?_⟩
      rw [(ccaSpec d hskr b q).cellsOf_next_of_cond (fun _ => q) (fun _ => 0) k s .chal ()
        args hlt hc]
      have hw : (ccaSpec d hskr b q).writes .chal () = [(0, .app (SqFn.bool true) [])] := rfl
      rw [hw]
      simp [SlotSpec.writeMem, Exp.eval, Exp.evalList, sqInterp]
    · exact ⟨st, by rw [(ccaSpec d hskr b q).cellsOf_next_of_cond_ne (fun _ => q) (fun _ => 0)
        k s .chal () args hc]; exact h0⟩
  · exact ⟨st, by simp only [SlotSpec.next, hlt, ↓reduceDIte]; exact h0⟩

/-- **The condition of a call against the flag in the cells.** From a state whose cell `0` holds
the flag `st`, the user part of the precondition of a call holds exactly under `ccaPre st`. -/
theorem ccaSpec_pre_iff (k : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names))
    (s : (ccaSpec d hskr b q).St (fun _ => q) (fun _ => 0)) (o : CCAOrc)
    (args : Fin o.arity → SqMsg F) (st : Bool)
    (h0 : (ccaSpec d hskr b q).cellsOf (fun _ => q) (fun _ => 0) s 0 = msgVal (.bool st)) :
    (ccaSpec d hskr b q).preU (fun _ => q) (fun _ => 0) k s o () args ↔ ccaPre st o := by
  have hc := (ccaSpec d hskr b q).callMem_cell k s.2.st.1 (s.1 ⟨o, ()⟩) args
  refine (and_iff_right trivial).trans (d.condE_eval_iff o _ _ st ?_)
  rw [hc]
  exact h0

/-- **The cell after an answered call** holds the flag `ccaNext` of the flag it held. -/
theorem ccaSpec_next_abs (k : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names))
    (s : (ccaSpec d hskr b q).St (fun _ => q) (fun _ => 0)) (o : CCAOrc)
    (args : Fin o.arity → SqMsg F) (st : Bool) (hlt : s.1 ⟨o, ()⟩ < q)
    (h0 : (ccaSpec d hskr b q).cellsOf (fun _ => q) (fun _ => 0) s 0 = msgVal (.bool st))
    (hpre : ccaPre st o) :
    (ccaSpec d hskr b q).cellsOf (fun _ => q) (fun _ => 0)
        ((ccaSpec d hskr b q).next (fun _ => q) (fun _ => 0) k s o () args) 0 =
      msgVal (.bool (ccaNext st o)) := by
  cases o
  · rw [ccaSpec_cellsOf_next_ne d hskr b q k s _ (by simp) args]
    exact h0
  · rw [ccaSpec_cellsOf_next_ne d hskr b q k s _ (by simp) args]
    exact h0
  · have hU := (ccaSpec_pre_iff d hskr b q k s .chal args st h0).2 hpre
    rw [(ccaSpec d hskr b q).cellsOf_next_of_cond (fun _ => q) (fun _ => 0) _ s .chal ()
      args hlt hU.2]
    have hw : (ccaSpec d hskr b q).writes .chal () = [(0, .app (SqFn.bool true) [])] := rfl
    rw [hw]
    simp [SlotSpec.writeMem, Exp.eval, Exp.evalList, ccaNext, sqInterp]

/-- The user precondition of a call of `pk` holds at every state. -/
theorem ccaSpec_preU_pk (k : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names))
    (s : (ccaSpec d hskr b q).St (fun _ => q) (fun _ => 0)) (args : Fin 0 → SqMsg F) :
    (ccaSpec d hskr b q).preU (fun _ => q) (fun _ => 0) k s .pk () args :=
  ⟨trivial, rfl⟩

/-- The user precondition of every call holds at a state whose flag is `false`. -/
theorem ccaSpec_preU_of_false (k : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names))
    (s : (ccaSpec d hskr b q).St (fun _ => q) (fun _ => 0)) (o : CCAOrc)
    (args : Fin o.arity → SqMsg F)
    (h0 : (ccaSpec d hskr b q).cellsOf (fun _ => q) (fun _ => 0) s 0 = msgVal (.bool false)) :
    (ccaSpec d hskr b q).preU (fun _ => q) (fun _ => 0) k s o () args :=
  (ccaSpec_pre_iff d hskr b q k s o args false h0).2 (by cases o <;> trivial)

end Spec

/-! ### The sides as the oracle game -/

section Side

variable (d : CCASpot N F) (hskr : d.sk ≠ d.r)
  (S : Scheme PK SK (SqMsg F) (SqMsg F) (N.Val d.r)) (kg : N.Val d.sk → PK × SK)
  (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F)
  (hpk : ∀ v, F.fn d.fpk (.name d.sk v) = pkMsg (kg v).1)
  (hdec : ∀ v c, F.hash d.hdec c (.name d.sk v) = decMsg (S.dec (kg v).2 c))
  (henc : ∀ v x w, F.hash d.henc x (.pair (pkMsg (kg v).1) (.name d.r w)) =
    S.enc (kg v).1 x w)

/-- The key of the oracle game of a typed key of the names: the key seed of `sk[isk]` and the
coins of `r[ir]`. -/
def ccaKey (t : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names)) : N.Val d.sk × N.Val d.r :=
  (t.1, t.2.1)

/-- The key of the oracle game is distributed as the image of the initial draws. -/
theorem ccaKey_dist :
    PMF.uniformFintype (N.Val d.sk × N.Val d.r) =
      (tkeyDist (nameKeys SqExt.none 0 d.names)).map (ccaKey d) := by
  rw [tkeyDist_nameKeys]
  let e : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names) ≃ N.Val d.sk × N.Val d.r :=
    { toFun := ccaKey d
      invFun := fun p => (p.1, p.2, ())
      left_inv := fun t => by
        rcases t with ⟨x, y, ⟨⟩⟩
        rfl
      right_inv := fun _ => rfl }
  exact (PMF.uniformFintype_map_equiv e).symm

open Classical in
include hpk hdec henc in
/-- **A side accepts as the oracle game.** Against every adversary whose queries are calls within
`q` calls of each slot, the side `b` accepts as `cca1Game S kg b` accepts the adversary with its
raw queries decoded and its answers encoded by `ccaEnc`. -/
theorem accept_cca1Side (b : Bool) (q : ℕ)
    (B : OracleAdv (ccaRawIface (N := N) (F := F)).Q (ccaRawIface (N := N) (F := F)).A Bool)
    (hwf : B.IsSlotBound (wfSlot (SqExt.none (N := N) (F := F)) CCAOrc.arity
      (Ix := fun _ => Unit)) (wfBudget fun _ => q)) :
    (cca1Side d hskr b q).game.accept B =
      (cca1Game S kg b).accept (OracleAdv.mapQueryAnswer
        ((ccaIface (N := N) pkMsg decMsg).rawDec SqExt.none) (ccaEnc pkMsg decMsg) B) := by
  refine (ccaSpec d hskr b q).accept_repl_stateMap (fun _ => q) (fun _ => 0)
    (fun _ => le_rfl) (cca1Game S kg b) (ccaKey d) (ccaKey_dist d)
    ((ccaIface (N := N) pkMsg decMsg).rawDec SqExt.none) (ccaEnc pkMsg decMsg)
    (fun _ c => kpAbs c) (fun _ c => KpCells c) (fun _ => ⟨⟨false, rfl⟩, kpAbs_eq rfl⟩) ?_ B hwf
  intro k s o ix args hR hJ hlt
  obtain ⟨ν, rfl⟩ : ∃ ν, (ccaSpec d hskr b q).lens.get ν = k :=
    ⟨(ccaSpec d hskr b q).lens.set (fun _ _ => Classical.arbitrary _) k,
      (ccaSpec d hskr b q).lens.get_set _ _⟩
  cases ix
  obtain ⟨st, h0⟩ := hJ
  have habs := kpAbs_eq h0
  have hq : (ccaIface (N := N) pkMsg decMsg).rawDec SqExt.none
      (⟨o, ()⟩, SlotSpec.argVals SqExt.none args) = o.query args :=
    GameIface.rawDec_query SqExt.none (ccaIface (N := N) pkMsg decMsg) o () args
  by_cases hp : ccaPre st o
  · have hU := (ccaSpec_pre_iff d hskr b q ((ccaSpec d hskr b q).lens.get ν) s o args st
      h0).2 hp
    have n0 := ccaSpec_next_abs d hskr b q ((ccaSpec d hskr b q).lens.get ν) s o args st
      hlt h0 hp
    rw [(ccaSpec d hskr b q).callAns_of_preU (fun _ => q) (fun _ => 0) ν s o () args
      hR hU, kpAbs_eq n0, habs, hq]
    refine ⟨?_, ⟨_, n0⟩⟩
    have hk : ccaKey d ((ccaSpec d hskr b q).lens.get ν) = (ν d.sk d.isk, ν d.r d.ir) := rfl
    have ht : (ccaSpec d hskr b q).tmpl o () = d.tmpl b o := rfl
    change (cca1Oracle S kg b _ st (o.query args)).map _ = _
    rw [hk, ht]
    cases o <;> cases b <;> cases st <;>
      simp_all only [CCAOrc.query, Fin.isValue, CCASpot.tmpl, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte, ccaPre, ccaNext, cca1Oracle, STm.eval] <;>
      exact PMF.pure_map _ _
  · have hc : ((ccaSpec d hskr b q).cond o ()).eval
        (((ccaSpec d hskr b q).callMem ((ccaSpec d hskr b q).lens.get ν)
          s.2.st.1 (s.1 ⟨o, ()⟩) args).env [(0, s.1 ⟨o, ()⟩)]) ≠ (sqSig N F).boolVal true :=
      fun h => hp ((ccaSpec_pre_iff d hskr b q _ s o args st h0).1 ⟨trivial, h⟩)
    rw [(ccaSpec d hskr b q).callAns_of_cond_ne (fun _ => q) (fun _ => 0) _ s o ()
      args hc, (ccaSpec d hskr b q).cellsOf_next_of_cond_ne (fun _ => q) (fun _ => 0) _
      s o () args hc, habs, hq]
    refine ⟨?_, ⟨st, h0⟩⟩
    change (cca1Oracle S kg b _ st (o.query args)).map _ = _
    obtain ⟨ho, rfl⟩ : o ≠ .pk ∧ st = true := by
      cases o <;> cases st <;> simp_all [ccaPre]
    cases o
    · exact absurd rfl ho
    · exact PMF.pure_map _ _
    · exact PMF.pure_map _ _

open Classical in
include hpk hdec henc in
/-- **The advantage of the IND-CCA1 equivalence** at an adversary `B` whose queries are calls
and that asks at most `q` queries is the IND-CCA advantage of `ccaSplit S m` of the adversary
`B'` with its raw queries decoded and its answers encoded by `ccaEnc`, at any query bound `q'` of
`B'`, when the key generation of `S` is `kg` of a uniform seed. -/
theorem cca1Equiv_adv [DecidableEq (SqMsg F)]
    (hkg : S.keygen = (PMF.uniformFintype (N.Val d.sk)).map kg) (m : SqMsg F) (q : ℕ)
    (B : OracleAdv (ccaRawIface (N := N) (F := F)).Q (ccaRawIface (N := N) (F := F)).A Bool)
    (hwf : B.IsQueryBoundBy (fun x => if wfSlot (SqExt.none (N := N) (F := F)) CCAOrc.arity
      (Ix := fun _ => Unit) x = none then 1 else 0) 0)
    (hq : B.IsQueryBound q)
    (B' : OracleAdv (CCAQuery (SqMsg F) (SqMsg F)) (CCAAns PK (SqMsg F) (SqMsg F)) Bool)
    (hB' : OracleAdv.mapQueryAnswer ((ccaIface (N := N) pkMsg decMsg).rawDec SqExt.none)
      (ccaEnc pkMsg decMsg) B = B') (q' : ℕ) (h' : B'.IsQueryBound q') :
    (cca1Equiv d hskr q).adv B = indccaAdvantage S (ccaSplit S m B' q' h') := by
  subst hB'
  have hB : B.IsSlotBound (wfSlot (SqExt.none (N := N) (F := F)) CCAOrc.arity
      (Ix := fun _ => Unit)) (wfBudget fun _ => q) := by
    intro s
    cases s with
    | none => exact hwf
    | some op => exact OracleAdv.isQueryBoundBy_of_isQueryBound (fun d => by split <;> omega) hq
  change absDiff ((cca1Side d hskr true q).game.accept B)
    ((cca1Side d hskr false q).game.accept B) = _
  rw [accept_cca1Side d hskr S kg pkMsg decMsg hpk hdec henc true q B hB,
    accept_cca1Side d hskr S kg pkMsg decMsg hpk hdec henc false q B hB]
  exact advantage_cca1Game S kg hkg m _ q' h'

end Side

namespace CCASpot

variable (d : CCASpot N F) (hskr : d.sk ≠ d.r)
  (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F) (b : Bool) (q : ℕ)

/-- The templates of the sides do not read the input. -/
theorem tmplInputFree_cca1Side : DTm.TmplInputFree (cca1Side d hskr b q) := by
  intro o ix ν inp ρ
  cases o <;> rfl

variable [DecidableEq F.Fn] [DecidableEq F.Hs]

/-- The calls of a simulator term ask only the public key and decryptions, which leave the
cells. -/
theorem cellsOf_post_simT (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F)
    (env : List (SqMsg F)) (t : STm N F Empty) (s : (cca1Side d hskr b q).game.State) :
    (ccaSpec d hskr b q).cellsOf (fun _ => q) (fun _ => 0)
        (((d.simT (A := A) pkMsg decMsg t).toRaw SqExt.none).post (cca1Side d hskr b q)
          ν h inp env s) =
      (ccaSpec d hskr b q).cellsOf (fun _ => q) (fun _ => 0) s := by
  induction t generalizing s with
  | fn f t ih =>
    unfold simT
    split
    · exact ccaSpec_cellsOf_next_ne d hskr b q _ s .pk (by decide) _
    · exact ih s
  | hash g t u iht ihu =>
    unfold simT
    split
    · exact (ccaSpec_cellsOf_next_ne d hskr b q _ _ .dec (by decide) _).trans (iht s)
    · simp only [DTm.toRaw, DTm.post, iht, ihu]
  | ite c t e ihc iht ihe =>
    simp only [simT, DTm.toRaw, DTm.post]
    split <;> simp only [ihc, iht, ihe]
  | var x => exact x.elim
  | _ => simp_all [simT, DTm.toRaw, DTm.post]

/-- A simulator term meets the user precondition of the side at a state whose flag is `false`,
and at every state when the term has no decryption. -/
theorem preP_simT (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F) (env : List (SqMsg F))
    (t : STm N F Empty) (s : (cca1Side d hskr b q).game.State)
    (hs : d.hasDec t = true →
      (ccaSpec d hskr b q).cellsOf (fun _ => q) (fun _ => 0) s 0 = msgVal (.bool false)) :
    ((d.simT (A := A) pkMsg decMsg t).toRaw SqExt.none).PreP (cca1Side d hskr b q)
      ((ccaSpec d hskr b q).preU (fun _ => q) (fun _ => 0)) ν h inp env s := by
  induction t generalizing s with
  | fn f t ih =>
    unfold simT
    unfold hasDec at hs
    split
    · exact ⟨trivial, ccaSpec_preU_pk d hskr b q _ s _⟩
    · rename_i h1
      simp only [h1, Bool.false_eq_true, ite_false] at hs
      exact ih s hs
  | hash g t u iht ihu =>
    unfold simT
    unfold hasDec at hs
    split
    · rename_i h1
      simp only [h1, ite_true, forall_const] at hs
      exact ⟨⟨iht s fun _ => hs, trivial⟩, ccaSpec_preU_of_false d hskr b q _ _ .dec _
        ((congrFun (cellsOf_post_simT d hskr pkMsg decMsg b q ν h inp env t s) 0).trans hs)⟩
    · rename_i h1
      simp only [h1, Bool.false_eq_true, ite_false, Bool.or_eq_true] at hs
      refine ⟨iht s fun h => hs (Or.inl h), ihu _ fun h' => ?_⟩
      rw [cellsOf_post_simT]
      exact hs (Or.inr h')
  | ite c t e ihc iht ihe =>
    simp only [hasDec, Bool.or_eq_true] at hs
    simp only [simT, DTm.toRaw, DTm.PreP]
    refine ⟨ihc s fun h => hs (Or.inl (Or.inl h)), ?_⟩
    split
    · exact iht _ fun h' => by rw [cellsOf_post_simT]; exact hs (Or.inl (Or.inr h'))
    · exact ihe _ fun h' => by rw [cellsOf_post_simT]; exact hs (Or.inr h')
  | pair t u iht ihu =>
    simp only [hasDec, Bool.or_eq_true] at hs
    simp only [simT, DTm.toRaw, DTm.PreP]
    exact ⟨iht s fun h => hs (Or.inl h),
      ihu _ fun h' => by rw [cellsOf_post_simT]; exact hs (Or.inr h')⟩
  | eq t u iht ihu =>
    simp only [hasDec, Bool.or_eq_true] at hs
    simp only [simT, DTm.toRaw, DTm.PreP]
    exact ⟨iht s fun h => hs (Or.inl h),
      ihu _ fun h' => by rw [cellsOf_post_simT]; exact hs (Or.inr h')⟩
  | fst t ih => exact ih s hs
  | snd t ih => exact ih s hs
  | var x => exact x.elim
  | _ => simp [simT, DTm.toRaw, DTm.PreP]

/-- On a side, the simulator term of a term in which the key seed occurs only in the shapes and
the coins do not occur denotes the term. -/
theorem proj_simT (t : STm N F Empty) (ht : d.SkPos t = true) :
    ((d.simT (A := A) pkMsg decMsg t).toRaw SqExt.none).proj (cca1Side d hskr b q) [] = t := by
  induction t with
  | fn f t ih =>
    unfold SkPos at ht
    unfold simT
    split
    · rename_i h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨rfl, h2⟩ := h1
      obtain rfl := d.eq_of_isSk h2
      rfl
    · rename_i h1
      simp only [h1, Bool.false_eq_true, ite_false] at ht
      simp only [DTm.toRaw, DTm.proj, ih ht]
  | hash g t u iht ihu =>
    unfold SkPos at ht
    unfold simT
    split
    · rename_i h1
      simp only [h1, ite_true] at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨rfl, h2⟩ := h1
      obtain rfl := d.eq_of_isSk h2
      change (d.tmpl b CCAOrc.dec).bind
        (fun _ => DTm.proj _ [] ((d.simT pkMsg decMsg t).toRaw SqExt.none)) = _
      simp only [tmpl, STm.bind, iht ht]
    · rename_i h1
      simp only [h1, Bool.false_eq_true, ite_false, Bool.and_eq_true] at ht
      simp only [DTm.toRaw, DTm.proj, iht ht.1, ihu ht.2]
  | var x => exact x.elim
  | _ => simp_all [SkPos, simT, DTm.toRaw, DTm.proj]

/-- On a side, the simulator term of a term in which the key seed occurs only in the shapes and
the coins do not occur samples no name of the side. -/
theorem simNames_simT (t : STm N F Empty) (ht : d.SkPos t = true) :
    ((d.simT (A := A) pkMsg decMsg t).toRaw SqExt.none).SimNames (cca1Side d hskr b q) := by
  induction t with
  | fn f t ih =>
    unfold SkPos at ht
    unfold simT
    split
    · exact fun j => j.elim0
    · rename_i h1
      simp only [h1, Bool.false_eq_true, ite_false] at ht
      exact ih ht
  | hash g t u iht ihu =>
    unfold SkPos at ht
    unfold simT
    split
    · rename_i h1
      simp only [h1, ite_true] at ht
      exact fun _ => iht ht
    · rename_i h1
      simp only [h1, Bool.false_eq_true, ite_false, Bool.and_eq_true] at ht
      exact ⟨iht ht.1, ihu ht.2⟩
  | name s i =>
    simp only [SkPos, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at ht
    simp [simT, DTm.toRaw, DTm.SimNames, cca1Side, EquivSide.ofTmpl, SlotSpec.lens, nameLens,
      ccaSpec, names, ht.1, ht.2]
  | var x => exact x.elim
  | _ => simp_all [SkPos, simT, DTm.toRaw, DTm.SimNames]

end CCASpot

/-! ## The simulator of `cca1` -/

namespace SqProto

open Classical in
/-- The protocol `P` with the output of the instance `(a₀, i₀)` replaced by the challenge
encryption `henc(t, ⟨fpk(sk[isk]), r[ir]⟩)`. -/
noncomputable def ccaAt (P : SqProto N F A) (d : CCASpot N F) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (t : STm N F Empty) : SqProto N F A :=
  P.withOut a₀ (Function.update (P.out a₀) i₀ (d.encT t))

open Classical in
/-- The outputs of `P.ccaAt d a₀ i₀ t`. -/
theorem ccaAt_out (P : SqProto N F A) (d : CCASpot N F) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (t : STm N F Empty) (a : A.Act) (i : A.Ix a) :
    (P.ccaAt d a₀ i₀ t).out a i =
      if (⟨a, i⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ then d.encT t else P.out a i := by
  by_cases ha : a = a₀
  · subst ha
    by_cases hi : i = i₀
    · subst hi
      simp [ccaAt, withOut]
    · simp [ccaAt, withOut, hi]
  · simp [ccaAt, withOut, ha]

/-- After the challenge instance `(a₀, i₀)` has run, every other instance of `P` whose condition
or output has a decryption has run. -/
def ChalInv [DecidableEq F.Fn] [DecidableEq F.Hs] (P : SqProto N F A) (d : CCASpot N F)
    (a₀ : A.Act) (i₀ : A.Ix a₀) (h : SqHist F A) : Prop :=
  (⟨a₀, i₀⟩ : (a : A.Act) × A.Ix a) ∈ h.map Entry.key →
    ∀ b j, (⟨b, j⟩ : (a : A.Act) × A.Ix a) ≠ ⟨a₀, i₀⟩ →
      (d.hasDec (P.cond b j) || d.hasDec (P.out b j)) = true →
        (⟨b, j⟩ : (a : A.Act) × A.Ix a) ∈ h.map Entry.key

variable [DecidableEq F.Fn] [DecidableEq F.Hs]

/-- **The invariant.** If every instance other than `(a₀, i₀)` with a decryption precedes
`(a₀, i₀)`, a step of `P.ccaAt d a₀ i₀ t` preserves `ChalInv`. -/
theorem chalInv_stepK (P : SqProto N F A) (d : CCASpot N F) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (hdep : ∀ b j, (⟨b, j⟩ : (a : A.Act) × A.Ix a) ≠ ⟨a₀, i₀⟩ →
      (d.hasDec (P.cond b j) || d.hasDec (P.out b j)) = true → P.dep a₀ i₀ b j = true)
    (t : STm N F Empty) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (hI : P.ChalInv d a₀ i₀ h) : P.ChalInv d a₀ i₀ ((P.ccaAt d a₀ i₀ t).stepK ν h e).1 := by
  rcases e with ⟨act, ix, inp⟩
  unfold stepK
  by_cases he : (P.ccaAt d a₀ i₀ t).Enabled h act ix
  · simp only [he, ↓reduceIte]
    intro hmem b j hne hd
    simp only [List.map_cons, List.mem_cons] at hmem ⊢
    rcases hmem with heq | hmem
    · right
      have he' : P.Enabled h act ix := he
      have heq' : (⟨a₀, i₀⟩ : (a : A.Act) × A.Ix a) = ⟨act, ix⟩ := heq
      obtain ⟨rfl, hix⟩ := Sigma.mk.inj_iff.mp heq'
      cases hix
      exact he'.2 b j (hdep b j hne hd)
    · exact Or.inr (hI hmem b j hne hd)
  · simp only [he, ↓reduceIte]
    exact hI

open Classical in
/-- **The simulator of `cca1`.** The simulator terms `CCASpot.simT` of the conditions and the
outputs of `P`, except at the challenge instance `(a₀, i₀)`, whose output is the call
`chal(m, m')` on the simulator terms of the challenge messages. -/
noncomputable def ccaSim (P : SqProto N F A) (d : CCASpot N F) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (m m' : STm N F Empty) (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F) :
    SimProto (ccaIface pkMsg decMsg) A where
  cond a i := d.simT pkMsg decMsg (P.cond a i)
  out a i := if (⟨a, i⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ then
      .call CCAOrc.chal () ![d.simT pkMsg decMsg m, d.simT pkMsg decMsg m']
    else d.simT pkMsg decMsg (P.out a i)
  dep := P.dep

/-- **The protocol over the IND-CCA1 oracle**: the oracle protocol of the simulator
`P.ccaSim d a₀ i₀ m m' pkMsg decMsg`. -/
noncomputable def ccaOProt (P : SqProto N F A) (d : CCASpot N F) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (m m' : STm N F Empty) (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F) :
    OProt (Option (NameVal N) × SqHist F A) (SqEv F A) (SqOut F)
      (CCAQuery (SqMsg F) (SqMsg F)) (CCAAns PK (SqMsg F) (SqMsg F)) :=
  (P.ccaSim d a₀ i₀ m m' pkMsg decMsg).oprot

/-- The reduction of an environment against `ccaOProt` asks at most `rounds * q` queries. -/
theorem isQueryBound_ccaReduction (P : SqProto N F A) (d : CCASpot N F) (a₀ : A.Act)
    (i₀ : A.Ix a₀) (m m' : STm N F Empty) (pkMsg : PK → SqMsg F)
    (decMsg : Option (SqMsg F) → SqMsg F) (q : ℕ)
    (hq : ∀ a i, d.qCount (P.cond a i) + d.qCount (P.out a i) + d.qCount m +
      d.qCount m' + 1 ≤ q) {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    ((P.ccaOProt d a₀ i₀ m m' pkMsg decMsg).reduction Z).IsQueryBound (Z.input.rounds * q) := by
  refine (P.ccaSim d a₀ i₀ m m' pkMsg decMsg).isQueryBound_reduction q (fun a i => ?_) Z
  have hc := d.calls_simT (A := A) pkMsg decMsg (P.cond a i)
  have hqa := hq a i
  simp only [ccaSim]
  split
  · have h1 := d.calls_simT (A := A) pkMsg decMsg m
    have h2 := d.calls_simT (A := A) pkMsg decMsg m'
    change (d.simT pkMsg decMsg (P.cond a i)).calls +
      ((∑ j : Fin 2, (![d.simT pkMsg decMsg m, d.simT pkMsg decMsg m'] j).calls) + 1) ≤ q
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · have ho := d.calls_simT (A := A) pkMsg decMsg (P.out a i)
    omega

/-- The side conditions of `cca1`: the key seed and the coins have distinct symbols; the key
seed occurs in the conditions, in the outputs other than that of `(a₀, i₀)` and in the challenge
messages `m`, `m'` only as the public key or as the key of decryptions, and the coins do not
occur there; every instance other than `(a₀, i₀)` with a decryption precedes `(a₀, i₀)`. -/
structure CCAPos (P : SqProto N F A) (d : CCASpot N F) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (m m' : STm N F Empty) : Prop where
  /-- Distinct symbols of key seed and coins. -/
  skr : d.sk ≠ d.r
  /-- Conditions and outputs. -/
  pos : ∀ a i, d.SkPos (P.cond a i) = true ∧
    ((⟨a, i⟩ : (a : A.Act) × A.Ix a) ≠ ⟨a₀, i₀⟩ → d.SkPos (P.out a i) = true)
  /-- The left challenge message. -/
  posL : d.SkPos m = true
  /-- The right challenge message. -/
  posR : d.SkPos m' = true
  /-- Decryptions precede the challenge. -/
  dep : ∀ b j, (⟨b, j⟩ : (a : A.Act) × A.Ix a) ≠ ⟨a₀, i₀⟩ →
    (d.hasDec (P.cond b j) || d.hasDec (P.out b j)) = true → P.dep a₀ i₀ b j = true

section Deduce

variable (P : SqProto N F A) (d : CCASpot N F) (a₀ : A.Act) (i₀ : A.Ix a₀)
  (m m' : STm N F Empty) (hskr : d.sk ≠ d.r)
  (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F) (b : Bool) (q : ℕ)

/-- **The flag in the replayed cells.** Replayed against a side, the raw form of the simulator
leaves a flag in the cell `0`, which is `true` only in a history that contains the challenge
instance. -/
theorem ccaSim_replay_cells (ν : NameVal N) : ∀ h : SqHist F A, ∃ st : Bool,
    (ccaSpec d hskr b q).cellsOf (fun _ => q) (fun _ => 0)
        (((P.ccaSim d a₀ i₀ m m' pkMsg decMsg).toRaw SqExt.none).replay (cca1Side d hskr b q)
          ν h) 0 = msgVal (.bool st) ∧
      (st = true → (⟨a₀, i₀⟩ : (a : A.Act) × A.Ix a) ∈ h.map Entry.key)
  | [] => ⟨false, rfl, fun h => absurd h Bool.false_ne_true⟩
  | x :: h => by
    obtain ⟨st, h0, hk⟩ := ccaSim_replay_cells ν h
    have hc := fun s => CCASpot.cellsOf_post_simT d hskr pkMsg decMsg b q ν h x.inp []
      (P.cond x.act x.ix) s
    rw [SimProto.replay]
    unfold SimProto.stepPost
    dsimp only
    by_cases hkx : (⟨x.act, x.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩
    · have hmem : (⟨a₀, i₀⟩ : (a : A.Act) × A.Ix a) ∈ (x :: h).map Entry.key :=
        List.mem_map.mpr ⟨x, List.mem_cons_self .., hkx⟩
      split
      · have hout : ((P.ccaSim d a₀ i₀ m m' pkMsg decMsg).toRaw SqExt.none).out x.act x.ix =
            .call CCAOrc.chal () fun j =>
              (![d.simT pkMsg decMsg m, d.simT pkMsg decMsg m'] j).toRaw SqExt.none := by
          simp only [SimProto.toRaw, ccaSim, hkx, ↓reduceIte, DTm.toRaw]
        rw [hout]
        have e1 := CCASpot.cellsOf_post_simT d hskr pkMsg decMsg b q ν h x.inp [] m
        have e2 := CCASpot.cellsOf_post_simT d hskr pkMsg decMsg b q ν h x.inp [] m'
        obtain ⟨st', h0'⟩ := ccaSpec_cell_next_chal d hskr b q _ _ _ st
          ((congrFun (e2 _) 0).trans ((congrFun (e1 _) 0).trans ((congrFun (hc _) 0).trans h0)))
        exact ⟨st', h0', fun _ => hmem⟩
      · exact ⟨st, (congrFun (hc _) 0).trans h0, fun _ => hmem⟩
    · have hout : ((P.ccaSim d a₀ i₀ m m' pkMsg decMsg).toRaw SqExt.none).out x.act x.ix =
          (d.simT pkMsg decMsg (P.out x.act x.ix)).toRaw SqExt.none := by
        simp only [SimProto.toRaw, ccaSim, hkx, ↓reduceIte]
      have hk' : st = true → (⟨a₀, i₀⟩ : (a : A.Act) × A.Ix a) ∈ (x :: h).map Entry.key :=
        fun hs => by
          obtain ⟨y, hy, hky⟩ := List.mem_map.mp (hk hs)
          exact List.mem_map.mpr ⟨y, List.mem_cons_of_mem _ hy, hky⟩
      split
      · rw [hout]
        exact ⟨st, (congrFun (CCASpot.cellsOf_post_simT d hskr pkMsg decMsg b q ν h x.inp [] _ _)
          0).trans ((congrFun (hc _) 0).trans h0), hk'⟩
      · exact ⟨st, (congrFun (hc _) 0).trans h0, hk'⟩

/-- **The precondition of an activation.** Under `ChalInv`, every enabled activation of the raw
form of the simulator meets the user precondition of the side: no decryption and no challenge is
asked after the challenge. -/
theorem ccaSim_stepPreP (ν : NameVal N) (h : SqHist F A)
    (e : SqEv F A) (hI : P.ChalInv d a₀ i₀ h)
    (hen : (P.ccaAt d a₀ i₀ (if b then m else m')).Enabled h e.act e.ix) :
    ((P.ccaSim d a₀ i₀ m m' pkMsg decMsg).toRaw SqExt.none).StepPreP (cca1Side d hskr b q)
      ((ccaSpec d hskr b q).preU (fun _ => q) (fun _ => 0)) ν h e := by
  have hen' : P.Enabled h e.act e.ix := hen
  obtain ⟨st, h0, hk⟩ := P.ccaSim_replay_cells d a₀ i₀ m m' hskr pkMsg decMsg b q ν h
  have hst : ((⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∨
      (d.hasDec (P.cond e.act e.ix) || d.hasDec (P.out e.act e.ix)) = true) → st = false := by
    intro hx
    cases st
    · rfl
    · by_cases hne : (⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩
      · exact absurd (hne ▸ hk rfl) hen'.1
      · exact absurd (hI (hk rfl) e.act e.ix hne (hx.resolve_left hne)) hen'.1
  have hf : ((⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∨
      (d.hasDec (P.cond e.act e.ix) || d.hasDec (P.out e.act e.ix)) = true) →
      (ccaSpec d hskr b q).cellsOf (fun _ => q) (fun _ => 0)
        (((P.ccaSim d a₀ i₀ m m' pkMsg decMsg).toRaw SqExt.none).replay (cca1Side d hskr b q)
          ν h) 0 = msgVal (.bool false) := fun hx => hst hx ▸ h0
  refine ⟨CCASpot.preP_simT d hskr pkMsg decMsg b q ν h e.inp [] (P.cond e.act e.ix) _
    fun hd => hf (Or.inr (by simp [hd])), fun _ => ?_⟩
  have hc := CCASpot.cellsOf_post_simT d hskr pkMsg decMsg b q ν h e.inp [] (P.cond e.act e.ix)
    (((P.ccaSim d a₀ i₀ m m' pkMsg decMsg).toRaw SqExt.none).replay (cca1Side d hskr b q) ν h)
  by_cases hk' : (⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩
  · have hout : ((P.ccaSim d a₀ i₀ m m' pkMsg decMsg).toRaw SqExt.none).out e.act e.ix =
        .call CCAOrc.chal () fun j =>
          (![d.simT pkMsg decMsg m, d.simT pkMsg decMsg m'] j).toRaw SqExt.none := by
      simp only [SimProto.toRaw, ccaSim, hk', ↓reduceIte, DTm.toRaw]
    rw [hout]
    have h0' := (congrFun hc 0).trans (hf (Or.inl hk'))
    have e1 := CCASpot.cellsOf_post_simT d hskr pkMsg decMsg b q ν h e.inp [] m
    have e2 := CCASpot.cellsOf_post_simT d hskr pkMsg decMsg b q ν h e.inp [] m'
    refine ⟨⟨CCASpot.preP_simT d hskr pkMsg decMsg b q ν h e.inp [] m _ fun _ => h0',
      CCASpot.preP_simT d hskr pkMsg decMsg b q ν h e.inp [] m' _
        fun _ => (congrFun (e1 _) 0).trans h0', trivial⟩,
      ccaSpec_preU_of_false d hskr b q _ _ .chal _
        ((congrFun (e2 _) 0).trans ((congrFun (e1 _) 0).trans h0'))⟩
  · have hout : ((P.ccaSim d a₀ i₀ m m' pkMsg decMsg).toRaw SqExt.none).out e.act e.ix =
        (d.simT pkMsg decMsg (P.out e.act e.ix)).toRaw SqExt.none := by
      simp only [SimProto.toRaw, ccaSim, hk', ↓reduceIte]
    rw [hout]
    exact CCASpot.preP_simT d hskr pkMsg decMsg b q ν h e.inp [] (P.out e.act e.ix) _
      fun hd => (congrFun hc 0).trans (hf (Or.inr (by simp [hd])))

/-- **The simulator deduces the challenge protocols.** Under the side conditions of `cca1`, the
raw form of the simulator `P.ccaSim d a₀ i₀ m m'` deduces `P.ccaAt d a₀ i₀ (if b then m else m')`
against the side of challenge bit `b` at a call bound `q` of at least its budget. The invariant is
`ChalInv` with the counters and the reachability facts of the replayed state
(`SimProto.budgetInv`). -/
theorem ccaSim_deduces (hc : P.CCAPos d a₀ i₀ m m')
    (hq : (P.ccaSim d a₀ i₀ m m' pkMsg decMsg).budget ≤ q) :
    ((P.ccaSim d a₀ i₀ m m' pkMsg decMsg).toRaw SqExt.none).Deduces (cca1Side d hc.skr b q)
      (P.ccaAt d a₀ i₀ (if b then m else m'))
      (((P.ccaSim d a₀ i₀ m m' pkMsg decMsg).toRaw SqExt.none).budgetInv (cca1Side d hc.skr b q)
        (fun ν => (ccaSpec d hc.skr b q).Reach (fun _ => q) (fun _ => 0)
          ((ccaSpec d hc.skr b q).lens.get ν))
        ((ccaSpec d hc.skr b q).cntSum (fun _ => q) (fun _ => 0))
        ((P.ccaSim d a₀ i₀ m m' pkMsg decMsg).toRaw SqExt.none).budget
        fun _ h => P.ChalInv d a₀ i₀ h) := by
  refine SimProto.deduces_of_proj_budget (ccaSpec d hc.skr b q) (fun _ => q) (fun _ => 0)
    (fun _ => le_rfl) _ _ _ (fun _ => (SimProto.budget_toRaw _ _).trans_le hq)
    (CCASpot.tmplInputFree_cca1Side d hc.skr b q) ?_ ?_ ?_ rfl ?_ (fun _ h => by simp at h)
    (fun ν h e hI => P.chalInv_stepK d a₀ i₀ hc.dep _ ν h e hI)
    (fun ν h e hI hen => P.ccaSim_stepPreP d a₀ i₀ m m' hc.skr pkMsg decMsg b q ν h e hI hen)
  · intro a i
    refine ⟨CCASpot.prevFree_simT d pkMsg decMsg _, ?_⟩
    simp only [SimProto.toRaw, ccaSim]
    split
    · intro j
      fin_cases j <;> exact CCASpot.prevFree_simT d pkMsg decMsg _
    · exact CCASpot.prevFree_simT d pkMsg decMsg _
  · intro a i
    exact CCASpot.proj_simT d hc.skr pkMsg decMsg b q _ (hc.pos a i).1
  · intro a i
    rw [ccaAt_out]
    by_cases hk : (⟨a, i⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩
    · have hout : ((P.ccaSim d a₀ i₀ m m' pkMsg decMsg).toRaw SqExt.none).out a i =
          .call CCAOrc.chal () fun j =>
            (![d.simT pkMsg decMsg m, d.simT pkMsg decMsg m'] j).toRaw SqExt.none := by
        simp only [SimProto.toRaw, ccaSim, hk, ↓reduceIte, DTm.toRaw]
      simp only [hk, ↓reduceIte, hout]
      change (d.tmpl b CCAOrc.chal).bind (fun j => DTm.proj (cca1Side d hc.skr b q) []
        ((![d.simT (A := A) pkMsg decMsg m, d.simT pkMsg decMsg m'] j).toRaw SqExt.none)) = _
      cases b <;> simp [CCASpot.tmpl, STm.bind, CCASpot.encT,
        CCASpot.proj_simT d hc.skr pkMsg decMsg _ q _ hc.posL,
        CCASpot.proj_simT d hc.skr pkMsg decMsg _ q _ hc.posR]
    · have hout : ((P.ccaSim d a₀ i₀ m m' pkMsg decMsg).toRaw SqExt.none).out a i =
          (d.simT pkMsg decMsg (P.out a i)).toRaw SqExt.none := by
        simp only [SimProto.toRaw, ccaSim, hk, ↓reduceIte]
      simp only [hk, ↓reduceIte, hout]
      exact CCASpot.proj_simT d hc.skr pkMsg decMsg b q _ ((hc.pos a i).2 hk)
  · intro a i
    refine ⟨CCASpot.simNames_simT d hc.skr pkMsg decMsg b q _ (hc.pos a i).1, ?_⟩
    simp only [SimProto.toRaw, ccaSim]
    split
    · intro j
      fin_cases j
      · exact CCASpot.simNames_simT d hc.skr pkMsg decMsg b q _ hc.posL
      · exact CCASpot.simNames_simT d hc.skr pkMsg decMsg b q _ hc.posR
    · rename_i hk
      exact CCASpot.simNames_simT d hc.skr pkMsg decMsg b q _ ((hc.pos a i).2 hk)

end Deduce

end SqProto

omit [Fintype V] [Nonempty V] in
/-- **The `cca1` rule.** Under the side conditions `CCAPos` (the key seed `sk[isk]` occurs only
as the public key `fpk(sk[isk])` or as the key of decryptions, the coins `r[ir]` only in the
challenge, and every instance with a decryption precedes the challenge instance `(a₀, i₀)`),
when the interpretations of `fpk`, `hdec` and `henc` are those of the scheme `S` with key pair
`kg` of the key seed and the key generation of `S` is `kg` of a uniform seed, the protocols with
the challenge encryption of `m` and of `m'` at `(a₀, i₀)` are equivalent with bound, at the
environment `Z`, the IND-CCA advantage of the reduction `ccaSplit` of `P.ccaOProt … reduction Z`,
which asks at most `rounds * q` decryptions before the challenge and none after it. -/
theorem cca1_rule [DecidableEq F.Fn] [DecidableEq F.Hs] [DecidableEq (SqMsg F)]
    (P : SqProto N F A) (d : CCASpot N F) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (m m' : STm N F Empty) (hc : P.CCAPos d a₀ i₀ m m')
    (S : Scheme PK SK (SqMsg F) (SqMsg F) (N.Val d.r)) (kg : N.Val d.sk → PK × SK)
    (hkg : S.keygen = (PMF.uniformFintype (N.Val d.sk)).map kg)
    (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F)
    (hpk : ∀ v, F.fn d.fpk (.name d.sk v) = pkMsg (kg v).1)
    (hdec : ∀ v c, F.hash d.hdec c (.name d.sk v) = decMsg (S.dec (kg v).2 c))
    (henc : ∀ v x w, F.hash d.henc x (.pair (pkMsg (kg v).1) (.name d.r w)) =
      S.enc (kg v).1 x w)
    (q : ℕ) (hq : ∀ a i, d.qCount (P.cond a i) + d.qCount (P.out a i) + d.qCount m +
      d.qCount m' + 1 ≤ q) :
    Indist (P.ccaAt d a₀ i₀ m).sys (P.ccaAt d a₀ i₀ m').sys fun _ Z =>
      indccaAdvantage S (ccaSplit S .empty ((P.ccaOProt d a₀ i₀ m m' pkMsg decMsg).reduction Z)
        (Z.input.rounds * q) (P.isQueryBound_ccaReduction d a₀ i₀ m m' pkMsg decMsg q hq Z)) := by
  have h := crypto_rule (cca1Equiv d hc.skr (P.ccaSim d a₀ i₀ m m' pkMsg decMsg).budget)
    (P.ccaAt d a₀ i₀ m) (P.ccaAt d a₀ i₀ m') _
    (P.ccaSim_deduces d a₀ i₀ m m' pkMsg decMsg true _ hc le_rfl)
    (P.ccaSim_deduces d a₀ i₀ m m' pkMsg decMsg false _ hc le_rfl)
  have hw : ∀ (o : CCAOrc) (ix : Unit) (ms : Fin o.arity → SqMsg F),
      (fun x => if wfSlot (SqExt.none (N := N) (F := F)) CCAOrc.arity (Ix := fun _ => Unit) x =
        none then 1 else 0) ((ccaRawIface (N := N) (F := F)).query o ix ms) = 0 := by
    intro o ix ms
    have := wfSlot_argVals (SqExt.none (N := N) (F := F)) CCAOrc.arity
      (⟨o, ix⟩ : (_ : CCAOrc) × Unit) ms
    change (if wfSlot (SqExt.none (N := N) (F := F)) CCAOrc.arity
      ((⟨o, ix⟩ : (_ : CCAOrc) × Unit), SlotSpec.argVals SqExt.none ms) = none
      then 1 else 0) = 0
    erw [this]
    rfl
  intro ζ
  refine DistC.mono (h ζ) fun Z => le_of_eq ?_
  exact cca1Equiv_adv d hc.skr S kg pkMsg decMsg hpk hdec henc hkg .empty _ _
    (((P.ccaSim d a₀ i₀ m m' pkMsg decMsg).toRaw SqExt.none).isQueryBoundBy_reduction_zero _ hw Z)
    (by simpa using ((P.ccaSim d a₀ i₀ m m' pkMsg decMsg).toRaw
      SqExt.none).isQueryBound_reduction_budget Z) _
    (SimProto.reduction_toRaw_enc SqExt.none (P.ccaSim d a₀ i₀ m m' pkMsg decMsg)
      (ccaEnc pkMsg decMsg) (ansMsg_ccaEnc pkMsg decMsg) Z).symm _ _

/-- **Falsification gate, message-independent encryption.** A scheme whose encryption does not
read the message has IND-CCA advantage `0` against every adversary. -/
theorem indccaAdvantage_of_enc_const [DecidableEq C] {q₁ q₂ : ℕ} (S : Scheme PK SK M C R)
    (hS : ∀ pk x y w, S.enc pk x w = S.enc pk y w) (B : INDCCAAdversary PK M C q₁ q₂) :
    indccaAdvantage S B = 0 := by
  have hd : ∀ pk x y, S.encDist pk x = S.encDist pk y := fun pk x y => by
    simp only [Scheme.encDist]
    congr 1
    funext w
    exact hS pk x y w
  have h : indccaGame S B true = indccaGame S B false := by
    simp only [indccaGame]
    congr 1
    funext ks
    congr 1
    funext x
    grind
  simp [indccaAdvantage, Advantage, h]

/-! ## Examples -/

namespace Examples

/-- Name symbols of the example: the key seed, the coins and a nonce. -/
inductive CSym
  | sk
  | r
  | n
  deriving DecidableEq

/-- The three name symbols. -/
instance CSym.fintype : Fintype CSym :=
  ⟨{.sk, .r, .n}, fun x => by cases x <;> simp⟩

/-- Value types of the names: seeds in `V`, coins in `R`, a Boolean nonce. -/
abbrev cVal (V R : Type) : CSym → Type
  | .sk => V
  | .r => R
  | .n => Bool

/-- The value types are finite. -/
instance cVal.fintype (s : CSym) : Fintype (cVal V R s) := by
  cases s <;> infer_instance

/-- The value types are nonempty. -/
instance cVal.nonempty (s : CSym) : Nonempty (cVal V R s) := by
  cases s <;> infer_instance

/-- The names of the example: one name of each symbol. -/
noncomputable abbrev cNames (V R : Type) [Fintype V] [Nonempty V] [Fintype R] [Nonempty R] :
    NameSig where
  Sym := CSym
  Idx _ := Unit
  Val := cVal V R

/-- The function signature of the example over a scheme `S` on the messages with public keys as
data: `fpk(sk[v])` is the public key of `kg v`, `hdec(c, sk[v])` decrypts `c` (the empty message
on rejection), and `henc(x, ⟨pk, r[w]⟩)` encrypts `x` under `pk` with coins `w`. -/
abbrev cFun (S : Scheme PK SK (Msg (cNames V R) PK) (Msg (cNames V R) PK) R)
    (kg : V → PK × SK) : FunSig (cNames V R) where
  D := PK
  Fn := Unit
  Hs := Bool
  fn _ x := match x with
    | .name CSym.sk v => .dat (kg v).1
    | _ => .empty
  hash h x k := if h then
      (match k with
        | .pair (.dat pk) (.name CSym.r w) => S.enc pk x w
        | _ => .empty)
    else
      (match k with
        | .name CSym.sk v => (S.dec (kg v).2 x).getD .empty
        | _ => .empty)

/-- Actions of the example: publish the public key, decrypt the input, output the challenge. -/
inductive CAct
  | pub
  | decr
  | chal
  deriving DecidableEq

/-- The three actions of the example. -/
instance CAct.fintype : Fintype CAct :=
  ⟨{.pub, .decr, .chal}, fun x => by cases x <;> simp⟩

/-- The action signature of the example, one instance of each action. -/
abbrev cActs : ActSig where
  Act := CAct
  Ix _ := Unit

/-- **A decryption service and a challenge.** One party publishes its public key and decrypts
the input of the attacker once; the challenge action, enabled after the decryption, outputs
`true` (replaced by the challenge encryption through `SqProto.ccaAt`). -/
def cProto (S : Scheme PK SK (Msg (cNames V R) PK) (Msg (cNames V R) PK) R)
    (kg : V → PK × SK) : SqProto (cNames V R) (cFun S kg) cActs where
  cond _ _ := .bool true
  out a _ := match a with
    | .pub => .fn () (.name CSym.sk ())
    | .decr => .hash false .input (.name CSym.sk ())
    | .chal => .bool true
  dep a _ b _ := match a, b with
    | .chal, .decr => true
    | _, _ => false

/-- The encryption shapes of the example. -/
def cSpot (S : Scheme PK SK (Msg (cNames V R) PK) (Msg (cNames V R) PK) R)
    (kg : V → PK × SK) : CCASpot (cNames V R) (cFun S kg) :=
  ⟨(), false, true, CSym.sk, (), CSym.r, ()⟩

/-- The side conditions of `cca1` hold for the example with the challenge messages `n[()]` and
`false`. -/
theorem cProto_ccaPos (S : Scheme PK SK (Msg (cNames V R) PK) (Msg (cNames V R) PK) R)
    (kg : V → PK × SK) :
    (cProto S kg).CCAPos (cSpot S kg) CAct.chal () (.name CSym.n ()) (.bool false) where
  skr := by simp [cSpot]
  pos a i := by cases a <;> simp [cProto, cSpot, CCASpot.SkPos, CCASpot.isSk]
  posL := by simp [cSpot, CCASpot.SkPos]
  posR := by simp [CCASpot.SkPos]
  dep b j := by cases b <;> simp [cProto, cSpot, CCASpot.hasDec, CCASpot.isSk]

/-- Every instance of the example asks at most two queries with the challenge. -/
theorem cProto_qCount (S : Scheme PK SK (Msg (cNames V R) PK) (Msg (cNames V R) PK) R)
    (kg : V → PK × SK) (a : CAct) (i : Unit) :
    (cSpot S kg).qCount ((cProto S kg).cond a i) + (cSpot S kg).qCount ((cProto S kg).out a i) +
      (cSpot S kg).qCount (.name CSym.n ()) + (cSpot S kg).qCount (.bool false) + 1 ≤ 2 := by
  cases a <;> simp [cProto, cSpot, CCASpot.qCount, CCASpot.isSk]

/-- Unfolding lemma of `cFun` at the public key: the public key of the scheme. -/
theorem cFun_pk (S : Scheme PK SK (Msg (cNames V R) PK) (Msg (cNames V R) PK) R)
    (kg : V → PK × SK) (v : V) :
    (cFun S kg).fn (cSpot S kg).fpk (.name (cSpot S kg).sk v) =
      (fun pk => (.dat pk : Msg (cNames V R) PK)) (kg v).1 := rfl

/-- Unfolding lemma of `cFun` at decryption: decryption of the scheme. -/
theorem cFun_dec (S : Scheme PK SK (Msg (cNames V R) PK) (Msg (cNames V R) PK) R)
    (kg : V → PK × SK) (v : V) (c : Msg (cNames V R) PK) :
    (cFun S kg).hash (cSpot S kg).hdec c (.name (cSpot S kg).sk v) =
      (fun o => Option.getD o .empty) (S.dec (kg v).2 c) := rfl

/-- Unfolding lemma of `cFun` at encryption: encryption of the scheme. -/
theorem cFun_enc (S : Scheme PK SK (Msg (cNames V R) PK) (Msg (cNames V R) PK) R)
    (kg : V → PK × SK) (v : V) (x : Msg (cNames V R) PK) (w : R) :
    (cFun S kg).hash (cSpot S kg).henc x (.pair (.dat (kg v).1) (.name (cSpot S kg).r w)) =
      S.enc (kg v).1 x w := rfl

/-- **`cca1` on the example.** The protocol whose challenge action outputs the encryption of
the nonce `n[()]` and the one whose challenge action outputs the encryption of `false` are
equivalent with bound the IND-CCA advantage of the split reduction, which asks at most two
decryptions per round before the challenge. -/
theorem cProto_cca1 [DecidableEq (Msg (cNames V R) PK)]
    (S : Scheme PK SK (Msg (cNames V R) PK) (Msg (cNames V R) PK) R)
    (kg : V → PK × SK) (hkg : S.keygen = (PMF.uniformFintype V).map kg) :
    Indist ((cProto S kg).ccaAt (cSpot S kg) CAct.chal () (.name CSym.n ())).sys
      ((cProto S kg).ccaAt (cSpot S kg) CAct.chal () (.bool false)).sys fun _ Z =>
        indccaAdvantage S (ccaSplit S .empty
          (((cProto S kg).ccaOProt (cSpot S kg) CAct.chal () (.name CSym.n ()) (.bool false)
            (fun pk => .dat pk) fun o => o.getD .empty).reduction Z) (Z.input.rounds * 2)
          ((cProto S kg).isQueryBound_ccaReduction (cSpot S kg) CAct.chal () _ _ _ _ 2
            (cProto_qCount S kg) Z)) :=
  cca1_rule (cProto S kg) (cSpot S kg) CAct.chal () _ _ (cProto_ccaPos S kg) S kg hkg
    (fun pk => .dat pk) (fun o => o.getD .empty) (cFun_pk S kg) (cFun_dec S kg) (cFun_enc S kg)
    2 (cProto_qCount S kg)

/-- **Falsification gate, message-independent encryption.** With a scheme whose encryption does
not read the message, the two challenge protocols of the example are at distance `0`. -/
theorem cProto_cca1_const (S : Scheme PK SK (Msg (cNames V R) PK) (Msg (cNames V R) PK) R)
    (kg : V → PK × SK) (hkg : S.keygen = (PMF.uniformFintype V).map kg)
    (hS : ∀ pk x y w, S.enc pk x w = S.enc pk y w) :
    Indist ((cProto S kg).ccaAt (cSpot S kg) CAct.chal () (.name CSym.n ())).sys
      ((cProto S kg).ccaAt (cSpot S kg) CAct.chal () (.bool false)).sys fun _ _ => 0 := by
  classical
  intro ζ
  refine DistC.mono (cProto_cca1 S kg hkg ζ) fun Z => ?_
  exact (indccaAdvantage_of_enc_const S hS _).le

end Examples

end CatCrypt.Crypto.SquirrelLogic

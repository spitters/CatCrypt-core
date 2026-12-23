/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.DDH
public import CatCryptCore.Squirrel.CryptoRule.SideState
public import CatCryptCore.Squirrel.CryptoRule.SideRaw
public import CatCryptCore.Squirrel.Tactic.Attr
public import CatCryptCore.Crypto.OracleAdversaryTimed
public import CatCryptCore.Crypto.KeyedGames.SnPrfOdh
import CatCryptCore.Tactics.DeriveTimed

/-!
# The PRF-ODH game and the oracle Diffie-Hellman equivalence

The snPRF-ODH game in the classification of PRF-ODH variants by Brendel, Fischlin, Günther and
Janson (CRYPTO 2017): the PRF-ODH assumption of Jager, Kohlar, Schäge and Schwenk (CRYPTO 2012)
with a single query to the oracle `ODHu` and none to `ODHv`. The game samples two exponents `u`,
`v` and gives the adversary `g^u` and `g^v`; the adversary asks the challenge at one label `x*`
and receives `prf(g^(uv), x*)` (challenge bit `true`) or a uniform key (`false`); after the
challenge it may ask `ODHu` once at `(S, x) ≠ (g^v, x*)` and receives `prf(S^u, x)`. The single
query fits a key schedule in which `HKDF-Extract` is keyed by one Diffie-Hellman share per
session, so that the oracle answers the one partner session whose peer share differs from the
challenge share. The game is stated for any function `odh u S x`, read as `prf(S^u, x)`, and
any public map `pub`, read as `x ↦ g^x`. `SnPrfOdhAdversary`, `snPrfOdhGame` and
`snPrfOdhAdvantage` move to core `CatCryptCore.Crypto.Assumptions.PRFODH` in the next window
for low modules.

The equivalence `odhEquiv` has the oracles `gu := g^a`, `gv := g^b`, once
`chal(m) := prf(exp(g^b, a), m)` on the left and `femb(c)` on the right, and after the
challenge, once, `odhU(S, m) := prf(exp(S, a), m)` at an argument `(S, m)` other than
`(g^b, x*)`, `x*` the challenge label. Its sides are the replicated packages of the slot
specification `odhSpec` over the raw interface `odhRawIface`, with at most `q` calls of each
oracle: the cell `0` holds the challenge label (`false` before the challenge, `⟨true, x*⟩` after
it) and the cell `1` whether `ODHu` has answered; a call outside its condition answers no value.
The cells hold the state of the snPRF-ODH game, so a side accepts as the oracle game `odhGame`
with the raw queries decoded and the answers encoded by `odhEnc` (`accept_odhSide`), and the
advantage of the equivalence is the snPRF-ODH advantage of the reduction `snPrfOdhRed`.

## Main results

* `SnQuery`, `OdhAns`, `SnPrfOdhAdversary`, `snPrfOdhOracle`, `snPrfOdhGame`,
  `snPrfOdhAdvantage` — the snPRF-ODH game.
* `OdhQuery`, `odhOracle`, `odhGame` — the oracle game with the public values as oracles.
* `snPrfOdhRed` — the reduction; `run_odhOracle` — running against `odhOracle` is running the
  reduction against `snPrfOdhOracle`; `advantage_odhGame` — the advantage between the oracle
  games is the snPRF-ODH advantage of the reduction.
* `snPrfOdhRed.timed`, `snPrfOdhRed.erase_timed` — the costed reduction of `derive_timed` and
  its erasure; `snPrfOdhRed.timeBound_timed` — a costed adversary of time `T` is run in time
  `5 * T + 1`.
* `SimProto.reduction_toRaw_enc` — the reduction against a simulator is the reduction against
  its raw form with the answers encoded by any encoding that reads as the interface reads.
* `OdhSpot`, `odhPre`, `odhNext`, `odhSpec`, `odhSide`, `odhEquiv` — the equivalence;
  `odhSpec_pre_iff`, `odhSpec_next_abs` — the condition of a call and the cells after it against
  the state of the snPRF-ODH game held by the cells; `accept_odhSide` — a side accepts as the
  oracle game; `odhEquiv_adv` — the advantage of the equivalence at a well-formed adversary
  within the call bound.
* `odhExchange`, `odhExchange_odh` — the rule at a Diffie-Hellman exchange whose session key is
  `prf(g^(ab), ℓ)`: it is equivalent to the exchange whose session key is a fresh key.
* `Examples.odhExchange_kdf` — the rule at an exchange over a group `G` with the key derivation
  `kdf`, where every hypothesis of `odhExchange_odh` holds by evaluation.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.GameLang (Val CellId TKey tkeyDist)
open scoped ENNReal

/-! ## Raw answers read through the interface -/

section RawRead

variable {N : NameSig} {F : FunSig N} (X : SqExt N F) {A : ActSig} {I : GameIface N F}

/-- A simulator term over a raw interface is its own raw form. -/
theorem DTm.toRaw_raw {Orc : Type} {ar : Orc → ℕ} {Ix : Orc → Type}
    (d : DTm (GameIface.raw X Orc ar Ix) A) : d.toRaw X = d := by
  induction d with
  | call o ix args ih => simp only [DTm.toRaw, ih]
  | _ => simp only [DTm.toRaw, *]

/-- A simulator over a raw interface is its own raw form. -/
theorem SimProto.toRaw_raw {Orc : Type} {ar : Orc → ℕ} {Ix : Orc → Type}
    (D : SimProto (GameIface.raw X Orc ar Ix) A) : D.toRaw X = D := by
  cases D
  simp only [SimProto.toRaw, DTm.toRaw_raw]

/-- **The reduction against `D` with the answers encoded by `enc`.** If the raw answer `enc a` of
every answer reads as `a`, the reduction against `D` is the reduction against its raw form with
the raw queries decoded and the answers encoded by `enc`. -/
theorem SimProto.reduction_toRaw_enc (D : SimProto I A) (enc : I.A → (I.toRaw X).A)
    (henc : ∀ a, ansMsg X (enc a) = I.read a) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    D.oprot.reduction Z =
      OracleAdv.mapQueryAnswer (I.rawDec X) enc ((D.toRaw X).oprot.reduction Z) := by
  have hn := SimProto.oprot_toRaw X (D.toRaw X)
  rw [SimProto.toRaw_raw] at hn
  have hr : (D.toRaw X).oprot.reduction Z = OracleAdv.mapQueryAnswer
      ((I.toRaw X).rawDec X) ((I.toRaw X).rawEnc X) ((D.toRaw X).oprot.reduction Z) := by
    conv_lhs => rw [← hn]
    rw [OProt.reduction_mapQA, OracleAdv.mapQueryAnswer_eq_subst]
  rw [SimProto.reduction_toRaw X D Z, GameIface.subst_rawImpl, hr,
    OracleAdv.mapQueryAnswer_mapQueryAnswer, OracleAdv.mapQueryAnswer_mapQueryAnswer]
  congr 1
  funext a
  simp only [Function.comp_apply, GameIface.rawEnc, henc]
  rfl

end RawRead

/-! ## The equivalence -/

/-- The oracles of the PRF-ODH equivalence. -/
inductive OdhOrc
  /-- The public value `g^a`, of no argument. -/
  | gu
  /-- The public value `g^b`, of no argument. -/
  | gv
  /-- The challenge, of one argument. -/
  | chal
  /-- The oracle `ODHu`, of two arguments. -/
  | odhU
  deriving DecidableEq

/-- The number of arguments of an oracle of the PRF-ODH equivalence. -/
abbrev OdhOrc.arity : OdhOrc → ℕ
  | .gu => 0
  | .gv => 0
  | .chal => 1
  | .odhU => 2

/-- The query of a call of an oracle of the PRF-ODH equivalence on its arguments. -/
def OdhOrc.query {M' : Type} : (o : OdhOrc) → (Fin o.arity → M') → OdhQuery M' M'
  | .gu, _ => .gu
  | .gv, _ => .gv
  | .chal, args => .chal (args 0)
  | .odhU, args => .odhU (args 0) (args 1)

variable {N : NameSig} {F : FunSig N} {K : Type}

/-- The message an answer stands for: a group element as itself, a key read by `kMsg`, a
refusal as the empty message. -/
def odhRead (kMsg : K → SqMsg F) : OdhAns (SqMsg F) K → SqMsg F
  | .pt p => p
  | .key k => kMsg k
  | .refused => .empty

/-- The raw answer of an answer of the PRF-ODH games: the value of the message of a group element
or a key, and no value for a refusal. -/
noncomputable def odhEnc (kMsg : K → SqMsg F) : OdhAns (SqMsg F) K → List (Val (sqSig N F))
  | .pt p => [msgVal p]
  | .key k => [msgVal (kMsg k)]
  | .refused => []

/-- The raw answer of an answer reads as the message the answer stands for. -/
theorem ansMsg_odhEnc (kMsg : K → SqMsg F) (a : OdhAns (SqMsg F) K) :
    ansMsg SqExt.none (odhEnc kMsg a) = odhRead kMsg a := by
  cases a <;> rfl

/-- The query interface of `odh`: the oracles of `OdhOrc` with no offset; group elements and
labels are messages. -/
abbrev odhIface (kMsg : K → SqMsg F) : GameIface N F where
  Orc := OdhOrc
  arity := OdhOrc.arity
  Ix _ := Unit
  Q := OdhQuery (SqMsg F) (SqMsg F)
  A := OdhAns (SqMsg F) K
  query o _ args := o.query args
  read := odhRead kMsg

/-- The raw interface of the PRF-ODH equivalence, the raw form of `odhIface`: the oracles of
`OdhOrc` with no offset, a query a list of values and an answer a list of values. -/
abbrev odhRawIface : GameIface N F :=
  GameIface.raw (SqExt.none (N := N) (F := F)) OdhOrc OdhOrc.arity fun _ => Unit

/-- The shapes of `odh` over `F`: the function symbol `fexp` of exponentiation of the generator,
the hash symbol `hexp` of exponentiation (`hexp(S, a[x])` is `S^x`), the hash symbol `hprf` of
the PRF (`hprf(m, k)` is `prf(k, m)`), the function symbol `femb` of keys, the exponent names
`a[ia]`, `b[ib]` and the key name `c[ic]`. -/
structure OdhSpot (N : NameSig) (F : FunSig N) where
  /-- Exponentiation of the generator. -/
  fexp : F.Fn
  /-- Exponentiation of a group element. -/
  hexp : F.Hs
  /-- The PRF, keyed by its second argument. -/
  hprf : F.Hs
  /-- Embedding of keys. -/
  femb : F.Fn
  /-- Symbol of the first exponent. -/
  a : N.Sym
  /-- Index of the first exponent. -/
  ia : N.Idx a
  /-- Symbol of the second exponent. -/
  b : N.Sym
  /-- Index of the second exponent. -/
  ib : N.Idx b
  /-- Symbol of the key. -/
  c : N.Sym
  /-- Index of the key. -/
  ic : N.Idx c

/-! ### Expressions of the slots -/

section Exps

open CatCrypt.GameLang

/-- The Boolean constant `b` as an expression. -/
noncomputable abbrev odhBoolE (b : Bool) : Exp (sqSig N F) := .app (SqFn.bool b) []

/-- The name of symbol `s` drawn at the variable `j`, as a message. -/
noncomputable abbrev odhNameE (s : N.Sym) (j : ℕ) : Exp (sqSig N F) :=
  .app (SqFn.nameMsg s) [.var j []]

/-- The argument `j` of a call: the variable `3 + j` at the call index. -/
noncomputable abbrev odhArgE (j : ℕ) : Exp (sqSig N F) := .var (3 + j) [.idx 0]

/-- The equality test of two expressions. -/
noncomputable abbrev odhEqE (x y : Exp (sqSig N F)) : Exp (sqSig N F) := .app SqFn.eq [x, y]

/-- The conditional of three expressions. -/
noncomputable abbrev odhIteE (c x y : Exp (sqSig N F)) : Exp (sqSig N F) := .app SqFn.ite [c, x, y]

end Exps

namespace OdhSpot

open CatCrypt.GameLang

variable (d : OdhSpot N F)

/-- The public value `fexp(a[ia])`. -/
def gaT {V : Type} : STm N F V := .fn d.fexp (.name d.a d.ia)

/-- The public value `fexp(b[ib])`. -/
def gbT {V : Type} : STm N F V := .fn d.fexp (.name d.b d.ib)

/-- The PRF of the group element `S` raised to `a[ia]` at the label `m`:
`hprf(m, hexp(S, a[ia]))`. -/
def prfT {V : Type} (S m : STm N F V) : STm N F V :=
  .hash d.hprf m (.hash d.hexp S (.name d.a d.ia))

/-- The templates of the side `real`: the public values, the challenge `prf(g^(ab), m)`
(`real = true`) or `femb(c[ic])` (`real = false`), and `ODHu`. -/
def tmpl (real : Bool) : (o : OdhOrc) → STm N F (Fin o.arity)
  | .gu => d.gaT
  | .gv => d.gbT
  | .chal => if real then d.prfT d.gbT (.var 0) else .fn d.femb (.name d.c d.ic)
  | .odhU => d.prfT (.var 0) (.var 1)

/-- The Diffie-Hellman shapes of the exponents, whose lenses `odh` reuses. -/
def toDH : DHSpot N F := ⟨d.fexp, d.hexp, d.a, d.ia, d.b, d.ib⟩

/-- The names drawn by the sides: `a[ia]`, `b[ib]` and `c[ic]`, at the variables `0`, `1`,
`2`. -/
def names : List ((s : N.Sym) × N.Idx s) := [⟨d.a, d.ia⟩, ⟨d.b, d.ib⟩, ⟨d.c, d.ic⟩]

/-- The public value `fexp(b[ib])` as an expression. -/
noncomputable def gbE : Exp (sqSig N F) := .app (SqFn.fn d.fexp) [odhNameE d.b 1]

/-- The condition of a slot: `true` at `gu` and `gv`; at `chal`, the cell `0` holds `false`; at
`ODHu`, the cell `1` holds `false`, the cell `0` holds a label `⟨true, x*⟩`, and the arguments
are not `(g^b, x*)`. -/
noncomputable def condE : OdhOrc → Exp (sqSig N F)
  | .chal => odhEqE (.cell 0) (odhBoolE false)
  | .odhU => odhIteE (odhEqE (.cell 1) (odhBoolE false))
      (odhIteE (odhEqE (.cell 0) (odhBoolE false)) (odhBoolE false)
        (odhIteE (odhEqE (odhArgE 0) d.gbE)
          (odhIteE (odhEqE (odhArgE 1) (.app SqFn.snd [.cell 0])) (odhBoolE false)
            (odhBoolE true))
          (odhBoolE true)))
      (odhBoolE false)
  | _ => odhBoolE true

/-- The cell writes of a slot: the label `⟨true, m⟩` at `chal(m)`, the flag `true` at `ODHu`,
none at `gu` and `gv`. -/
noncomputable def writesE (_ : OdhSpot N F) : OdhOrc → List (CellId × Exp (sqSig N F))
  | .chal => [(0, .app SqFn.pair [odhBoolE true, odhArgE 0])]
  | .odhU => [(1, odhBoolE true)]
  | _ => []

/-- The returned term of a slot of the side `real`: its template over the drawn names and the
arguments. -/
noncomputable def retE (real : Bool) : OdhOrc → Exp (sqSig N F)
  | .gu => .app (SqFn.fn d.fexp) [odhNameE d.a 0]
  | .gv => d.gbE
  | .chal => if real then
      .app (SqFn.hash d.hprf) [odhArgE 0, .app (SqFn.hash d.hexp) [d.gbE, odhNameE d.a 0]]
    else .app (SqFn.fn d.femb) [odhNameE d.c 2]
  | .odhU =>
    .app (SqFn.hash d.hprf) [odhArgE 1, .app (SqFn.hash d.hexp) [odhArgE 0, odhNameE d.a 0]]

end OdhSpot

/-! ### The state of the snPRF-ODH game in the cells -/

/-- The challenge label as a message: `false` before the challenge, `⟨true, x⟩` after the
challenge at the label `x`. -/
def odhLab : Option (SqMsg F) → SqMsg F
  | none => .bool false
  | some x => .pair (.bool true) x

/-- The challenge label a message stands for: `x` at `⟨true, x⟩`, none otherwise. -/
def odhLabOf : SqMsg F → Option (SqMsg F)
  | .pair (.bool true) x => some x
  | _ => none

open Classical in
/-- The state of the snPRF-ODH game held by the cells: the label of the cell `0`, and whether the
cell `1` holds `true`. -/
noncomputable def odhAbs (c : CellId → Val (sqSig N F)) : Option (SqMsg F) × Bool :=
  (odhLabOf (ansMsg SqExt.none [c 0]), decide (ansMsg SqExt.none [c 1] = .bool true))

/-- The cells hold a state of the snPRF-ODH game: a label in the cell `0` and a flag in the
cell `1`. -/
def OdhCells (c : CellId → Val (sqSig N F)) : Prop :=
  ∃ s : Option (SqMsg F) × Bool, c 0 = msgVal (odhLab s.1) ∧ c 1 = msgVal (.bool s.2)

/-- Cells holding the state `s` hold `s`. -/
theorem odhAbs_eq {c : CellId → Val (sqSig N F)} {s : Option (SqMsg F) × Bool}
    (h0 : c 0 = msgVal (odhLab s.1)) (h1 : c 1 = msgVal (.bool s.2)) : odhAbs c = s := by
  obtain ⟨_ | x, _ | _⟩ := s <;> simp [odhAbs, h0, h1, odhLab, odhLabOf]

/-- The precondition of a PRF-ODH call from the state `s`, where `gb` is the public value `g^b`:
the challenge before the challenge, and `ODHu` once after the challenge at an argument other than
`(g^b, x*)`, `x*` the challenge label. -/
def odhPre {M : Type} (gb : M) (s : Option M × Bool) : (o : OdhOrc) → (Fin o.arity → M) → Prop
  | .chal, _ => s.1 = none
  | .odhU, args => s.2 = false ∧ ∃ x, s.1 = some x ∧ ¬(args 0 = gb ∧ args 1 = x)
  | _, _ => True

/-- The game state after a PRF-ODH call. -/
def odhNext {M : Type} (s : Option M × Bool) : (o : OdhOrc) → (Fin o.arity → M) →
    Option M × Bool
  | .chal, args => (some (args 0), s.2)
  | .odhU, _ => (s.1, true)
  | _, _ => s

/-- **The oracle game refuses outside the precondition**: a call outside `odhPre` at `g^v` is
refused and keeps the state. -/
theorem odhOracle_of_not_pre {X M K : Type} [DecidableEq M] (pub : X → M) (odh : X → M → M → K)
    (b : Bool) (κ : (X × X) × K) (s : Option M × Bool) (o : OdhOrc) (args : Fin o.arity → M)
    (h : ¬odhPre (pub κ.1.2) s o args) :
    odhOracle pub odh b κ s (o.query args) = PMF.pure (.refused, s) := by
  obtain ⟨_ | x, _ | _⟩ := s <;> cases o <;>
    simp_all [odhPre, odhOracle, snPrfOdhOracle, OdhOrc.query]

/-! ### The slot specification and the sides -/

section Spec

open CatCrypt.GameLang

variable (d : OdhSpot N F) (hab : d.a ≠ d.b) (hca : d.c ≠ d.a) (hcb : d.c ≠ d.b)

/-- Unfolding lemma of `asName` at the value of a name. -/
@[simp] private theorem asName_name_sq (s : N.Sym) (v : N.Val s) :
    asName (F := F) (⟨SqTy.name s, v⟩ : Val (sqSig N F)) = .name s v :=
  rfl

/-- Unfolding lemma of `CvSig.boolVal` at `sqSig`: the value of the message `b`. -/
private theorem boolVal_sq (b : Bool) : (sqSig N F).boolVal b = msgVal (.bool b) :=
  rfl

include hab hca hcb in
/-- **The slot specification of the side `real`** of the PRF-ODH equivalence: the names `a[ia]`,
`b[ib]`, `c[ic]`, the slots of `gu`, `gv`, `chal` and `ODHu`, each answered at most `q` times,
the label cell `0` and the flag cell `1`, both initially `false`, the conditions `condE`, the
writes `writesE`, and the templates `tmpl real` returned by `retE real`. -/
noncomputable def odhSpec (real : Bool) (q : ℕ) :
    SlotSpec (SqExt.none (N := N) (F := F)) OdhOrc OdhOrc.arity (fun _ => Unit) where
  names := d.names
  names_nodup := by
    simp [OdhSpot.names, hab, Ne.symm hca, Ne.symm hcb]
  ops := [⟨.gu, ()⟩, ⟨.gv, ()⟩, ⟨.chal, ()⟩, ⟨.odhU, ()⟩]
  mem_ops := by rintro ⟨_ | _ | _ | _, ⟨⟩⟩ <;> simp
  q _ := q
  cells := [(0, SqTy.msg, odhBoolE false), (1, SqTy.msg, odhBoolE false)]
  cond o _ := d.condE o
  writes o _ := d.writesE o
  ret o _ := d.retE real o
  tmpl o _ := d.tmpl real o
  argOk _ _ _ := True
  ret_eval := by
    intro o ix ν args M n _ hM hA
    have h0 := hM ⟨0, by simp [OdhSpot.names]⟩
    have h1 := hM ⟨1, by simp [OdhSpot.names]⟩
    have h2 := hM ⟨2, by simp [OdhSpot.names]⟩
    simp only [OdhSpot.names, List.get_eq_getElem, List.getElem_cons_zero,
      List.getElem_cons_succ] at h0 h1 h2
    have hA' : ∀ j : Fin o.arity, M.arr (3 + j) [n] = some (msgVal (args j)) := hA
    cases o
    · simp only [OdhSpot.retE, OdhSpot.tmpl, OdhSpot.gaT, Exp.eval, Exp.evalList, Mem.env, h0,
        STm.eval, sqSig_interp, List.map_nil, Option.getD_some]
      rfl
    · simp only [OdhSpot.retE, OdhSpot.tmpl, OdhSpot.gbE, OdhSpot.gbT, Exp.eval, Exp.evalList,
        Mem.env, h1, STm.eval, sqSig_interp, List.map_nil, Option.getD_some]
      rfl
    · have a0 : M.arr 3 [n] = some (msgVal (args 0)) := hA' 0
      cases real
      · simp only [OdhSpot.retE, OdhSpot.tmpl, Exp.eval, Exp.evalList, Mem.env, h2, STm.eval,
          sqSig_interp, List.map_nil, Option.getD_some, Bool.false_eq_true, ↓reduceIte]
        rfl
      · simp [OdhSpot.retE, OdhSpot.tmpl, OdhSpot.gbE, OdhSpot.gbT, OdhSpot.prfT, Exp.eval,
          Exp.evalList, Mem.env, STm.eval, IdxEnv.get, h0, h1, a0]
        rfl
    · have a0 : M.arr 3 [n] = some (msgVal (args 0)) := hA' 0
      have a1 : M.arr 4 [n] = some (msgVal (args 1)) := hA' 1
      simp [OdhSpot.retE, OdhSpot.tmpl, OdhSpot.prfT, Exp.eval, Exp.evalList, Mem.env,
        STm.eval, IdxEnv.get, h0, a0, a1]
      rfl

/-- **The condition of a slot against the state in the cells.** At a memory holding the name
`b[ib]` of `ν`, the arguments `args` at the call index `n` and the state `s` in its cells, the
condition of a slot holds exactly under `odhPre` at `g^b`. -/
theorem OdhSpot.condE_eval_iff (o : OdhOrc) (ν : NameVal N) (args : Fin o.arity → SqMsg F)
    (M : Mem (sqSig N F)) (n : ℕ) (s : Option (SqMsg F) × Bool)
    (hb : M.arr 1 [] = some ⟨SqTy.name d.b, ν d.b d.ib⟩)
    (ha : ∀ j : Fin o.arity, M.arr (3 + j) [n] = some (msgVal (args j)))
    (h0 : M.cell 0 = msgVal (odhLab s.1)) (h1 : M.cell 1 = msgVal (.bool s.2)) :
    (d.condE o).eval (M.env [(0, n)]) = (sqSig N F).boolVal true ↔
      odhPre (F.fn d.fexp (.name d.b (ν d.b d.ib))) s o args := by
  cases o
  · exact iff_of_true rfl trivial
  · exact iff_of_true rfl trivial
  · obtain ⟨_ | x, t⟩ := s <;>
      simp [OdhSpot.condE, Exp.eval, Exp.evalList, Mem.env, h0, odhPre, odhLab, sqInterp,
        boolVal_sq]
  · have a0 : M.arr 3 [n] = some (msgVal (args 0)) := ha 0
    have a1 : M.arr 4 [n] = some (msgVal (args 1)) := ha 1
    obtain ⟨_ | x, _ | _⟩ := s <;>
      simp [OdhSpot.condE, OdhSpot.gbE, Exp.eval, Exp.evalList, Mem.env, IdxEnv.get, h0, h1,
        a0, a1, hb, odhPre, odhLab, sqInterp, boolVal_sq, Msg.isTrue, Msg.snd]
    by_cases e0 : args 0 = F.fn d.fexp (.name d.b (ν d.b d.ib)) <;>
      by_cases e1 : args 1 = x <;> simp [e0, e1]

/-- **The side `real`** of the PRF-ODH equivalence at the call bound `q`: the replication of the
package of `odhSpec real q`, each slot parameter at `q`. -/
noncomputable def odhSide (real : Bool) (q : ℕ) : EquivSide (odhRawIface (N := N) (F := F)) :=
  EquivSide.ofTmpl (odhSpec d hab hca hcb real q) (fun _ => q) (fun _ => 0) fun _ => le_rfl

/-- **The PRF-ODH equivalence** (`odh`) at the call bound `q`: the challenge `prf(g^(ab), m)` on
the left and the key `femb(c[ic])` on the right, on the raw interface `odhRawIface`. -/
noncomputable def odhEquiv (q : ℕ) : GameEquiv N F where
  I := odhRawIface
  L := odhSide d hab hca hcb true q
  R := odhSide d hab hca hcb false q

/-- A call whose slot writes no cell keeps the cells, within the bound or not. -/
theorem odhSpec_cellsOf_next_pub (real : Bool) (q : ℕ)
    (k : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names)) (s : (odhSpec d hab hca hcb real q).St
      (fun _ => q) (fun _ => 0)) (o : OdhOrc) (ho : o = .gu ∨ o = .gv)
    (args : Fin o.arity → SqMsg F) :
    (odhSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0)
        ((odhSpec d hab hca hcb real q).next (fun _ => q) (fun _ => 0) k s o () args) =
      (odhSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s := by
  by_cases hlt : s.1 ⟨o, ()⟩ < (odhSpec d hab hca hcb real q).q o
  · rcases ho with rfl | rfl <;>
    · rw [(odhSpec d hab hca hcb real q).cellsOf_next_of_cond (fun _ => q) (fun _ => 0) k s _ ()
        args hlt rfl]
      exact (odhSpec d hab hca hcb real q).callMem_cell k s.2.st.1 (s.1 ⟨_, ()⟩) args
  · simp only [SlotSpec.next, hlt, ↓reduceDIte]

/-- **The condition of a call against the state in the cells.** From a reachable state whose
cells hold the state `st` of the snPRF-ODH game, the user part of the precondition of a call holds
exactly under `odhPre` at `g^b`. -/
theorem odhSpec_pre_iff (real : Bool) (q : ℕ) (ν : NameVal N)
    (s : (odhSpec d hab hca hcb real q).St (fun _ => q) (fun _ => 0)) (o : OdhOrc)
    (args : Fin o.arity → SqMsg F) (st : Option (SqMsg F) × Bool)
    (hR : (odhSpec d hab hca hcb real q).Reach (fun _ => q) (fun _ => 0)
      ((odhSpec d hab hca hcb real q).lens.get ν) s)
    (h0 : (odhSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s 0 =
      msgVal (odhLab st.1))
    (h1 : (odhSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s 1 =
      msgVal (.bool st.2)) :
    (odhSpec d hab hca hcb real q).preU (fun _ => q) (fun _ => 0)
        ((odhSpec d hab hca hcb real q).lens.get ν) s o () args ↔
      odhPre (F.fn d.fexp (.name d.b (ν d.b d.ib))) st o args := by
  have hc := (odhSpec d hab hca hcb real q).callMem_cell ((odhSpec d hab hca hcb real q).lens.get ν)
    s.2.st.1 (s.1 ⟨o, ()⟩) args
  refine (and_iff_right trivial).trans (d.condE_eval_iff o ν args _ _ st ?_ ?_ ?_ ?_)
  · exact ((odhSpec d hab hca hcb real q).callMem_key _ _ _ args 1).trans ((hR.2.2.2 1).trans
      ((odhSpec d hab hca hcb real q).keyMem_arr ν ⟨1, by simp [odhSpec, OdhSpot.names]⟩))
  · exact fun j => (odhSpec d hab hca hcb real q).callMem_arg _ _ _ args j
  · rw [hc]
    exact h0
  · rw [hc]
    exact h1

/-- **The cells after an answered call** hold the state `odhNext` of the state they held. -/
theorem odhSpec_next_abs (real : Bool) (q : ℕ) (ν : NameVal N)
    (s : (odhSpec d hab hca hcb real q).St (fun _ => q) (fun _ => 0)) (o : OdhOrc)
    (args : Fin o.arity → SqMsg F) (st : Option (SqMsg F) × Bool)
    (hR : (odhSpec d hab hca hcb real q).Reach (fun _ => q) (fun _ => 0)
      ((odhSpec d hab hca hcb real q).lens.get ν) s)
    (hlt : s.1 ⟨o, ()⟩ < q)
    (h0 : (odhSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s 0 =
      msgVal (odhLab st.1))
    (h1 : (odhSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s 1 =
      msgVal (.bool st.2))
    (hpre : odhPre (F.fn d.fexp (.name d.b (ν d.b d.ib))) st o args) :
    (odhSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0)
        ((odhSpec d hab hca hcb real q).next (fun _ => q) (fun _ => 0)
          ((odhSpec d hab hca hcb real q).lens.get ν) s o () args) 0 =
        msgVal (odhLab (odhNext st o args).1) ∧
      (odhSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0)
        ((odhSpec d hab hca hcb real q).next (fun _ => q) (fun _ => 0)
          ((odhSpec d hab hca hcb real q).lens.get ν) s o () args) 1 =
        msgVal (.bool (odhNext st o args).2) := by
  have hU := (odhSpec_pre_iff d hab hca hcb real q ν s o args st hR h0 h1).2 hpre
  have hc := (odhSpec d hab hca hcb real q).callMem_cell ((odhSpec d hab hca hcb real q).lens.get ν)
    s.2.st.1 (s.1 ⟨o, ()⟩) args
  rw [(odhSpec d hab hca hcb real q).cellsOf_next_of_cond (fun _ => q) (fun _ => 0) _ s o ()
    args hlt hU.2]
  have a0 := fun (j : Fin o.arity) => (odhSpec d hab hca hcb real q).callMem_arg
    ((odhSpec d hab hca hcb real q).lens.get ν) s.2.st.1 (s.1 ⟨o, ()⟩) args j
  change (_ : CellId → Val (sqSig N F)) = s.2.st.1.mem.cell at hc
  change s.2.st.1.mem.cell 0 = _ at h0
  change s.2.st.1.mem.cell 1 = _ at h1
  cases o
  · exact ⟨(congrFun hc 0).trans h0, (congrFun hc 1).trans h1⟩
  · exact ⟨(congrFun hc 0).trans h0, (congrFun hc 1).trans h1⟩
  · have b0 : ((odhSpec d hab hca hcb real q).callMem ((odhSpec d hab hca hcb real q).lens.get ν)
        s.2.st.1 (s.1 ⟨.chal, ()⟩) args).arr 3 [s.1 ⟨.chal, ()⟩] = some (msgVal (args 0)) :=
      a0 0
    have hw : (odhSpec d hab hca hcb real q).writes .chal () =
        [(0, .app SqFn.pair [odhBoolE true, odhArgE 0])] := rfl
    rw [hw]
    simp [SlotSpec.writeMem, Exp.eval, Exp.evalList, Mem.env, IdxEnv.get, hc, h1, b0, odhNext,
      odhLab, sqInterp]
  · have hw : (odhSpec d hab hca hcb real q).writes .odhU () = [(1, odhBoolE true)] := rfl
    rw [hw]
    simp [SlotSpec.writeMem, Exp.eval, Exp.evalList, hc, h0, odhNext, sqInterp]

end Spec

/-! ### The sides as the oracle game -/

section Side

variable {X : Type} [Fintype X] [Nonempty X] [SampleableType K]
  (d : OdhSpot N F) (hab : d.a ≠ d.b) (hca : d.c ≠ d.a) (hcb : d.c ≠ d.b)
  (ea : X ≃ N.Val d.a) (eb : X ≃ N.Val d.b) (ec : K ≃ N.Val d.c)
  (pub : X → SqMsg F) (odh : X → SqMsg F → SqMsg F → K) (kMsg : K → SqMsg F)
  (hA : ∀ x, F.fn d.fexp (.name d.a (ea x)) = pub x)
  (hB : ∀ y, F.fn d.fexp (.name d.b (eb y)) = pub y)
  (hO : ∀ x S m, F.hash d.hprf m (F.hash d.hexp S (.name d.a (ea x))) = kMsg (odh x S m))
  (hC : ∀ r, F.fn d.femb (.name d.c (ec r)) = kMsg r)

/-- The key of the oracle game of a typed key of the names: the exponents of `a[ia]` and
`b[ib]` and the key of `c[ic]`. -/
def odhKey (t : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names)) : (X × X) × K :=
  ((ea.symm t.1, eb.symm t.2.1), ec.symm t.2.2.1)

/-- The key of the oracle game is distributed as the image of the initial draws. -/
theorem odhKey_dist :
    PMF.uniformFintype ((X × X) × K) =
      (tkeyDist (nameKeys SqExt.none 0 d.names)).map (odhKey d ea eb ec) := by
  rw [tkeyDist_nameKeys]
  let e : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names) ≃ (X × X) × K :=
    { toFun := odhKey d ea eb ec
      invFun := fun p => (ea p.1.1, eb p.1.2, ec p.2, ())
      left_inv := fun t => by
        rcases t with ⟨x, y, z, ⟨⟩⟩
        exact Prod.ext (ea.apply_symm_apply x)
          (Prod.ext (eb.apply_symm_apply y) (Prod.ext (ec.apply_symm_apply z) rfl))
      right_inv := fun p => by simp [odhKey] }
  exact (PMF.uniformFintype_map_equiv e).symm

open Classical in
include hA hB hO hC in
/-- **A side accepts as the oracle game.** Against every adversary whose queries are calls within
`q` calls of each slot, the side `real` accepts as `odhGame pub odh real` accepts the adversary
with its raw queries decoded and its answers encoded by `odhEnc`. -/
theorem accept_odhSide (real : Bool) (q : ℕ)
    (B : OracleAdv (odhRawIface (N := N) (F := F)).Q (odhRawIface (N := N) (F := F)).A Bool)
    (hwf : B.IsSlotBound (wfSlot (SqExt.none (N := N) (F := F)) OdhOrc.arity
      (Ix := fun _ => Unit)) (wfBudget fun _ => q)) :
    (odhSide d hab hca hcb real q).game.accept B =
      (odhGame pub odh real).accept (OracleAdv.mapQueryAnswer
        ((odhIface (N := N) kMsg).rawDec SqExt.none) (odhEnc kMsg) B) := by
  refine (odhSpec d hab hca hcb real q).accept_repl_stateMap (fun _ => q) (fun _ => 0)
    (fun _ => le_rfl) (odhGame pub odh real) (odhKey d ea eb ec) (odhKey_dist d ea eb ec)
    ((odhIface (N := N) kMsg).rawDec SqExt.none) (odhEnc kMsg) (fun _ c => odhAbs c)
    (fun _ c => OdhCells c) (fun _ => ⟨⟨(none, false), rfl, rfl⟩, odhAbs_eq rfl rfl⟩) ?_ B hwf
  intro k s o ix args hR hJ hlt
  obtain ⟨ν, rfl⟩ : ∃ ν, (odhSpec d hab hca hcb real q).lens.get ν = k :=
    ⟨(odhSpec d hab hca hcb real q).lens.set (fun _ _ => Classical.arbitrary _) k,
      (odhSpec d hab hca hcb real q).lens.get_set _ _⟩
  cases ix
  obtain ⟨st, h0, h1⟩ := hJ
  have habs := odhAbs_eq h0 h1
  have hq : (odhIface (N := N) kMsg).rawDec SqExt.none (⟨o, ()⟩, SlotSpec.argVals SqExt.none args) =
      o.query args :=
    GameIface.rawDec_query SqExt.none (odhIface (N := N) kMsg) o () args
  have hgb : pub (odhKey d ea eb ec ((odhSpec d hab hca hcb real q).lens.get ν)).1.2 =
      F.fn d.fexp (.name d.b (ν d.b d.ib)) := by
    have h := hB (eb.symm (ν d.b d.ib))
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  by_cases hp : odhPre (F.fn d.fexp (.name d.b (ν d.b d.ib))) st o args
  · have hU := (odhSpec_pre_iff d hab hca hcb real q ν s o args st hR h0 h1).2 hp
    obtain ⟨n0, n1⟩ := odhSpec_next_abs d hab hca hcb real q ν s o args st hR hlt h0 h1 hp
    rw [(odhSpec d hab hca hcb real q).callAns_of_preU (fun _ => q) (fun _ => 0) ν s o () args
      hR hU, odhAbs_eq n0 n1, habs, hq]
    refine ⟨?_, ⟨_, n0, n1⟩⟩
    have hk : odhKey d ea eb ec ((odhSpec d hab hca hcb real q).lens.get ν) =
        ((ea.symm (ν d.a d.ia), eb.symm (ν d.b d.ib)), ec.symm (ν d.c d.ic)) := rfl
    have ht : (odhSpec d hab hca hcb real q).tmpl o () = d.tmpl real o := rfl
    rw [hk] at hgb
    have hA' := hA (ea.symm (ν d.a d.ia))
    have hC' := hC (ec.symm (ν d.c d.ic))
    have hO' := fun S m => hO (ea.symm (ν d.a d.ia)) S m
    simp only [Equiv.apply_symm_apply] at hA' hC' hO'
    change (odhOracle pub odh real _ st (o.query args)).map _ = _
    rw [hk, ht]
    obtain ⟨_ | x, t⟩ := st <;> cases o <;> cases real <;>
      simp_all only [OdhOrc.query, Fin.isValue, odhPre, OdhSpot.tmpl, OdhSpot.gaT, OdhSpot.gbT,
        OdhSpot.prfT, Bool.false_eq_true, ↓reduceIte, odhNext, odhOracle, snPrfOdhOracle,
        STm.eval, reduceCtorEq, not_and, false_and, exists_false, and_false, Option.some.injEq,
        exists_eq_left'] <;>
      (try split_ifs) <;> first | exact PMF.pure_map _ _ | (exfalso; tauto)
  · have hc : ((odhSpec d hab hca hcb real q).cond o ()).eval
        (((odhSpec d hab hca hcb real q).callMem ((odhSpec d hab hca hcb real q).lens.get ν)
          s.2.st.1 (s.1 ⟨o, ()⟩) args).env [(0, s.1 ⟨o, ()⟩)]) ≠ (sqSig N F).boolVal true :=
      fun h => hp ((odhSpec_pre_iff d hab hca hcb real q ν s o args st hR h0 h1).1 ⟨trivial, h⟩)
    rw [(odhSpec d hab hca hcb real q).callAns_of_cond_ne (fun _ => q) (fun _ => 0) _ s o ()
      args hc, (odhSpec d hab hca hcb real q).cellsOf_next_of_cond_ne (fun _ => q) (fun _ => 0) _
      s o () args hc, habs, hq]
    refine ⟨?_, ⟨st, h0, h1⟩⟩
    change (odhOracle pub odh real _ st (o.query args)).map _ = _
    rw [odhOracle_of_not_pre pub odh real _ st o args (hgb ▸ hp)]
    exact PMF.pure_map _ _

open Classical in
include hA hB hO hC in
/-- **The advantage of the PRF-ODH equivalence** at an adversary whose queries are calls and
that asks at most `q` queries is the snPRF-ODH advantage of `snPrfOdhRed` of the adversary with
its raw queries decoded and its answers encoded by `odhEnc`. -/
@[sq_equiv]
theorem odhEquiv_adv (q : ℕ)
    (B : OracleAdv (odhRawIface (N := N) (F := F)).Q (odhRawIface (N := N) (F := F)).A Bool)
    (hwf : B.IsQueryBoundBy (fun x => if wfSlot (SqExt.none (N := N) (F := F)) OdhOrc.arity
      (Ix := fun _ => Unit) x = none then 1 else 0) 0)
    (hq : B.IsQueryBound q) :
    (odhEquiv d hab hca hcb q).adv B = snPrfOdhAdvantage pub odh (fun pu pv => snPrfOdhRed pu pv
      (OracleAdv.mapQueryAnswer ((odhIface (N := N) kMsg).rawDec SqExt.none) (odhEnc kMsg) B)) := by
  have hB' : B.IsSlotBound (wfSlot (SqExt.none (N := N) (F := F)) OdhOrc.arity
      (Ix := fun _ => Unit)) (wfBudget fun _ => q) := by
    intro s
    cases s with
    | none => exact hwf
    | some op => exact OracleAdv.isQueryBoundBy_of_isQueryBound (fun d => by split <;> omega) hq
  change absDiff ((odhSide d hab hca hcb true q).game.accept B)
    ((odhSide d hab hca hcb false q).game.accept B) = _
  rw [accept_odhSide d hab hca hcb ea eb ec pub odh kMsg hA hB hO hC true q B hB',
    accept_odhSide d hab hca hcb ea eb ec pub odh kMsg hA hB hO hC false q B hB',
    ← advantage_odhGame]
  rfl

end Side

/-! ## The rule at a Diffie-Hellman exchange -/

section Rule

open CatCrypt.GameLang (Exp Mem)

variable (d : OdhSpot N F) (hab : d.a ≠ d.b) (hca : d.c ≠ d.a) (hcb : d.c ≠ d.b)
  (kMsg : K → SqMsg F)

/-- **A Diffie-Hellman exchange with a derived key.** The parties output `g^a` and `g^b`; once
both have, the session key `prf(g^(ab), ℓ)` (`real = true`) or the key `femb(c[ic])`
(`real = false`) is output. -/
def odhExchange (ℓ : F.D) (real : Bool) : SqProto N F Examples.dhActs where
  cond _ _ := .bool true
  out a _ := match a with
    | .sendA => d.gaT
    | .sendB => d.gbT
    | .key => if real then d.prfT d.gbT (.cst ℓ) else .fn d.femb (.name d.c d.ic)
  dep a _ a' _ := match a, a' with
    | .key, .sendA => true
    | .key, .sendB => true
    | _, _ => false

/-- The simulator of `odhExchange`: the calls of `gu`, `gv` and of `chal` at the label. -/
def odhExchangeSim (ℓ : F.D) : SimProto (odhIface (N := N) kMsg) Examples.dhActs where
  cond _ _ := .bool true
  out a _ := match a with
    | .sendA => .call OdhOrc.gu () Fin.elim0
    | .sendB => .call OdhOrc.gv () Fin.elim0
    | .key => .call OdhOrc.chal () ![.cst ℓ]
  dep a _ a' _ := match a, a' with
    | .key, .sendA => true
    | .key, .sendB => true
    | _, _ => false

/-- Before the key action, the replayed state of the raw form of `odhExchangeSim` against the
side `real` holds the initial cells. -/
theorem odhExchangeSim_replay_cells (ℓ : F.D) (real : Bool) (q : ℕ) (ν : NameVal N) :
    ∀ h : SqHist F Examples.dhActs,
      (⟨.key, ()⟩ : (_ : Examples.DHAct) × Unit) ∉ h.map Entry.key →
      (odhSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0)
          (((odhExchangeSim (N := N) kMsg ℓ).toRaw SqExt.none).replay
            (odhSide d hab hca hcb real q) ν h) =
        ((odhSpec d hab hca hcb real q).pkg (fun _ => 0)).initMem.cell
  | [], _ => rfl
  | x :: h, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    have ih := odhExchangeSim_replay_cells ℓ real q ν h hx.2
    rw [SimProto.replay]
    cases hxa : x.act
    · simp only [SimProto.stepPost, SimProto.toRaw, odhExchangeSim, DTm.toRaw, DTm.post,
        DTm.postSeq]
      split_ifs
      · exact (odhSpec_cellsOf_next_pub d hab hca hcb real q _ _ .gu (.inl rfl) _).trans ih
      · exact ih
    · simp only [SimProto.stepPost, SimProto.toRaw, odhExchangeSim, DTm.toRaw, DTm.post,
        DTm.postSeq]
      split_ifs
      · exact (odhSpec_cellsOf_next_pub d hab hca hcb real q _ _ .gv (.inr rfl) _).trans ih
      · exact ih
    · exact (hx.1 (by simp [Entry.key, hxa])).elim

/-- **The raw form of the simulator of `odhExchange` deduces the exchange of `real`** against
the side `real` at a call bound of at least its budget. -/
theorem odhExchangeSim_deduces (ℓ : F.D) (real : Bool) (q : ℕ)
    (hq : (odhExchangeSim (N := N) kMsg ℓ).budget ≤ q) :
    ∃ Inv, ((odhExchangeSim (N := N) kMsg ℓ).toRaw SqExt.none).Deduces
      (odhSide d hab hca hcb real q) (odhExchange d ℓ real) Inv := by
  refine ⟨_, SimProto.deduces_of_proj_budget (odhSpec d hab hca hcb real q) (fun _ => q)
    (fun _ => 0) (fun _ => le_rfl) _ _ (fun _ _ => True)
    (fun _ => (SimProto.budget_toRaw _ _).trans_le hq) ?_ ?_ ?_ ?_ rfl ?_ (fun _ => trivial)
    (fun _ _ _ _ => trivial) ?_⟩
  · intro o ix ν inp ρ
    cases o <;> cases real <;> rfl
  · intro a i
    cases a
    · exact ⟨trivial, fun j => j.elim0⟩
    · exact ⟨trivial, fun j => j.elim0⟩
    · exact ⟨trivial, fun j => by fin_cases j; trivial⟩
  · intro a i
    rfl
  · intro a i
    cases a <;> cases real <;> rfl
  · intro a i
    cases a
    · exact ⟨trivial, fun j => j.elim0⟩
    · exact ⟨trivial, fun j => j.elim0⟩
    · exact ⟨trivial, fun j => by fin_cases j; trivial⟩
  · intro ν h e _ hen
    rcases e with ⟨a, ⟨⟩, inp⟩
    cases a
    · exact ⟨trivial, fun _ => ⟨trivial, trivial, rfl⟩⟩
    · exact ⟨trivial, fun _ => ⟨trivial, trivial, rfl⟩⟩
    · have hr := odhExchangeSim_replay_cells d hab hca hcb kMsg ℓ real q ν h hen.1
      refine ⟨trivial, fun _ => ⟨⟨trivial, trivial⟩, trivial, ?_⟩⟩
      have hcond : ∀ (s : (odhSpec d hab hca hcb real q).St (fun _ => q) (fun _ => 0)) (n : ℕ)
          (args : Fin 1 → SqMsg F), (odhSpec d hab hca hcb real q).cellsOf (fun _ => q)
            (fun _ => 0) s = ((odhSpec d hab hca hcb real q).pkg (fun _ => 0)).initMem.cell →
          ((odhSpec d hab hca hcb real q).cond .chal ()).eval
            (((odhSpec d hab hca hcb real q).callMem ((odhSpec d hab hca hcb real q).lens.get ν)
              s.2.st.1 n (o := .chal) args).env [(0, n)]) = (sqSig N F).boolVal true := by
        intro s n args hs
        have hc := (odhSpec d hab hca hcb real q).callMem_cell
          ((odhSpec d hab hca hcb real q).lens.get ν) s.2.st.1 n (o := .chal) args
        have h0 : ((odhSpec d hab hca hcb real q).pkg (fun _ => 0)).initMem.cell 0 =
            msgVal (.bool false) := rfl
        change s.2.st.1.mem.cell = _ at hs
        change (odhEqE (.cell 0) (odhBoolE false)).eval _ = _
        simp [Exp.eval, Exp.evalList, Mem.env, hc, hs, h0, sqInterp, boolVal_sq]
      exact hcond _ _ _ hr

include hab hca hcb in
open Classical in
/-- **The rule at `odhExchange`.** The exchange whose session key is `prf(g^(ab), ℓ)` is
equivalent to the exchange whose session key is the fresh key `femb(c[ic])`, with bound at the
environment `Z` the snPRF-ODH advantage of `snPrfOdhRed` of the reduction of `Z`. -/
theorem odhExchange_odh {X : Type} [Fintype X] [Nonempty X] [SampleableType K]
    (ea : X ≃ N.Val d.a) (eb : X ≃ N.Val d.b) (ec : K ≃ N.Val d.c)
    (pub : X → SqMsg F) (odh : X → SqMsg F → SqMsg F → K)
    (hA : ∀ x, F.fn d.fexp (.name d.a (ea x)) = pub x)
    (hB : ∀ y, F.fn d.fexp (.name d.b (eb y)) = pub y)
    (hO : ∀ x S m, F.hash d.hprf m (F.hash d.hexp S (.name d.a (ea x))) = kMsg (odh x S m))
    (hC : ∀ r, F.fn d.femb (.name d.c (ec r)) = kMsg r) (ℓ : F.D) :
    Indist (odhExchange d ℓ true).sys (odhExchange d ℓ false).sys fun _ Z =>
      snPrfOdhAdvantage pub odh
        (fun pu pv => snPrfOdhRed pu pv ((odhExchangeSim kMsg ℓ).oprot.reduction Z)) := by
  obtain ⟨_, hL⟩ := odhExchangeSim_deduces d hab hca hcb kMsg ℓ true _ le_rfl
  obtain ⟨_, hR⟩ := odhExchangeSim_deduces d hab hca hcb kMsg ℓ false _ le_rfl
  have h := crypto_rule (odhEquiv d hab hca hcb (odhExchangeSim (N := N) kMsg ℓ).budget) _ _ _
    hL hR
  have hc : ∀ (o : OdhOrc) (ix : Unit) (ms : Fin o.arity → SqMsg F),
      (fun x => if wfSlot (SqExt.none (N := N) (F := F)) OdhOrc.arity (Ix := fun _ => Unit) x =
        none then 1 else 0) ((odhRawIface (N := N) (F := F)).query o ix ms) = 0 := by
    intro o ix ms
    have := wfSlot_argVals (SqExt.none (N := N) (F := F)) OdhOrc.arity
      (⟨o, ix⟩ : (_ : OdhOrc) × Unit) ms
    change (if wfSlot (SqExt.none (N := N) (F := F)) OdhOrc.arity
      ((⟨o, ix⟩ : (_ : OdhOrc) × Unit), SlotSpec.argVals SqExt.none ms) = none
      then 1 else 0) = 0
    erw [this]
    rfl
  intro ζ
  refine DistC.mono (h ζ) fun Z => le_of_eq ((odhEquiv_adv d hab hca hcb ea eb ec pub odh kMsg
    hA hB hO hC _ _
    (((odhExchangeSim (N := N) kMsg ℓ).toRaw SqExt.none).isQueryBoundBy_reduction_zero _ hc Z)
    (by simpa using ((odhExchangeSim (N := N) kMsg ℓ).toRaw
      SqExt.none).isQueryBound_reduction_budget Z)).trans ?_)
  dsimp only
  rw [SimProto.reduction_toRaw_enc SqExt.none (odhExchangeSim (N := N) kMsg ℓ) (odhEnc kMsg)
    (ansMsg_odhEnc kMsg) Z]

end Rule

/-! ## A Diffie-Hellman exchange with a key derivation -/

namespace Examples

variable {X G K : Type} [Fintype X] [Nonempty X] [SampleableType K] [Inhabited G]

/-- The group element a message stands for: the group element of a datum `inl g`, and the
default element otherwise. -/
def odhGrp : Msg (dhNames X K) (G ⊕ K) → G
  | .dat (.inl g) => g
  | _ => default

/-- The function signature of an exchange with key derivation over the group `G`, exponents
`X` and keys `K`: the function symbol maps `a[x]`, `b[x]` to `g^x = gpow x` and `c[r]` to the
key `r`; the hash symbol `false` maps `(S, a[x])` to `S^x = dh S x` and the hash symbol `true`
maps `(m, k)` to `kdf k m`. -/
abbrev odhFun (gpow : X → G) (dh : G → X → G) (kdf : G → Msg (dhNames X K) (G ⊕ K) → K) :
    FunSig (dhNames X K) where
  D := G ⊕ K
  Fn := Unit
  Hs := Bool
  fn _ m := match m with
    | .name DHSym.a x => .dat (.inl (gpow x))
    | .name DHSym.b y => .dat (.inl (gpow y))
    | .name DHSym.c r => .dat (.inr r)
    | _ => .empty
  hash h m k := if h then .dat (.inr (kdf (odhGrp k) m)) else match k with
    | .name DHSym.a x => .dat (.inl (dh (odhGrp m) x))
    | _ => .empty

/-- The shapes of the exchange: exponentiation, the two hash symbols, the key embedding and the
names `a[()]`, `b[()]`, `c[()]`. -/
def odhSpotEx (gpow : X → G) (dh : G → X → G) (kdf : G → Msg (dhNames X K) (G ⊕ K) → K) :
    OdhSpot (dhNames X K) (odhFun gpow dh kdf) :=
  ⟨(), false, true, (), DHSym.a, (), DHSym.b, (), DHSym.c, ()⟩

open Classical in
/-- **`odh` on an exchange with key derivation.** The exchange whose session key is
`kdf(g^(ab), ℓ)` is equivalent to the exchange whose session key is the fresh key `c[()]`, with
bound the snPRF-ODH advantage, for the public map `x ↦ g^x` and the function
`(u, S, m) ↦ kdf(S^u, m)`, of `snPrfOdhRed` of the reduction of the environment. -/
theorem odhExchange_kdf (gpow : X → G) (dh : G → X → G)
    (kdf : G → Msg (dhNames X K) (G ⊕ K) → K) (ℓ : G ⊕ K) :
    Indist (odhExchange (odhSpotEx gpow dh kdf) ℓ true).sys
      (odhExchange (odhSpotEx gpow dh kdf) ℓ false).sys fun _ Z =>
        snPrfOdhAdvantage (fun x => (.dat (.inl (gpow x)) : SqMsg (odhFun gpow dh kdf)))
          (fun u S m => kdf (dh (odhGrp S) u) m)
          (fun pu pv => snPrfOdhRed pu pv
            ((odhExchangeSim (fun r : K => .dat (Sum.inr r)) ℓ).oprot.reduction Z)) :=
  odhExchange_odh (K := K) (X := X) (odhSpotEx gpow dh kdf) (by simp [odhSpotEx])
    (by simp [odhSpotEx]) (by simp [odhSpotEx]) _ (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) _ _
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) ℓ

end Examples

end CatCrypt.Crypto.SquirrelLogic

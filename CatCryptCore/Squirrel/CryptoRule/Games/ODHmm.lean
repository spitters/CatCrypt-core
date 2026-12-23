/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Games.ODH

/-!
# The mmPRF-ODH game and the many-query oracle Diffie-Hellman equivalence

The mmPRF-ODH game in the classification of PRF-ODH variants by Brendel, Fischlin, Günther and
Janson (CRYPTO 2017): many queries to both oracles `ODHu` and `ODHv` on the same exponents `u`,
`v`. The game samples `u`, `v` and gives the adversary `g^u` and `g^v`; the adversary asks the
challenge once at a label `x*` and receives `prf(g^(uv), x*)` (challenge bit `true`) or a uniform
key (`false`). At any time it may ask `ODHu(S, x)`, answered by `prf(S^u, x)`, and `ODHv(T, y)`,
answered by `prf(T^v, y)`, any number of times; `ODHu` refuses `S = g^v` before the challenge and
`(S, x) = (g^v, x*)` after it, and `ODHv` refuses `T = g^u` before the challenge and
`(T, y) = (g^u, x*)` after it. As in the snPRF-ODH game of `Games/ODH`, `g^v` is public from the
start, so a query on the challenge share is refused before the challenge label is fixed. The
numbers of queries are bounds on the adversary (`MmQueryBound`), not on the game. The game fits
a key schedule in which one Diffie-Hellman share serves many sessions, as the signed prekey of
Signal serves every session of a pair, and a party computes Diffie-Hellman values on shares
chosen by the adversary. The game is stated for any function `odh u S x`, read as `prf(S^u, x)`,
and any public map `pub`, read as `x ↦ g^x`.

The snPRF-ODH game of `Games/ODH` is the restriction to one `ODHu` query and no `ODHv` query:
`snPrfOdhAdvantage_eq_mm` states the snPRF-ODH advantage of an adversary as the mmPRF-ODH
advantage of the adversary `snToMmRed` that answers the refusals of the snPRF-ODH game itself,
and `snToMmRed_queryBound` bounds its queries by one `ODHu` and no `ODHv` query.

The equivalence `odhMMEquiv` has the oracles `gu := g^a`, `gv := g^b`, once
`chal(m) := prf(exp(g^b, a), m)` on the left and `femb(c)` on the right, `odhU(S, m) :=
prf(exp(S, a), m)` and `odhV(T, m) := prf(exp(T, b), m)` under the conditions above. Its sides
are the replicated packages of the slot specification `odhMMSpec` over the raw interface
`odhMMRawIface`, with at most `q` calls of each oracle; the query counts of the game are the call
counts of the slots, and the cell `0` holds the challenge label (`false` before the challenge,
`⟨true, x*⟩` after it). A side accepts as the oracle game `odhMMGame` with the raw queries decoded
and the answers encoded by `odhEnc` (`accept_odhMMSide`), and the advantage of the equivalence is
the mmPRF-ODH advantage of the reduction `mmPrfOdhRed` (`odhMMEquiv_adv`).

## Main results

* `MmQuery`, `MmPrfOdhAdversary`, `mmPrfOdhOracle`, `mmPrfOdhGame`, `mmPrfOdhAdvantage` — the
  mmPRF-ODH game; `mmCostU`, `mmCostV`, `MmQueryBound` — the query bounds `q_u`, `q_v`.
* `snToMmRed`, `snPrfOdhAdvantage_eq_mm`, `snToMmRed_queryBound` — snPRF-ODH as the restriction.
* `MmOdhQuery`, `odhMMOracle`, `odhMMGame` — the oracle game with the public values as oracles.
* `mmPrfOdhRed` — the reduction; `run_odhMMOracle`, `advantage_odhMMGame` — the advantage between
  the oracle games is the mmPRF-ODH advantage of the reduction.
* `OdhMMOrc`, `odhMMSpec`, `odhMMSide`, `odhMMEquiv` — the equivalence; `accept_odhMMSide`,
  `odhMMEquiv_adv` — its sides and its advantage.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.GameLang (Val CellId TKey tkeyDist)
open scoped ENNReal

/-! ## The mmPRF-ODH game -/

/-- Queries of the mmPRF-ODH game: the challenge at a label, the oracle `ODHu` and the oracle
`ODHv`, each at a group element and a label. -/
inductive MmQuery (P M : Type)
  /-- The challenge at the label `x`. -/
  | chal (x : M)
  /-- The oracle `ODHu` at `(S, x)`. -/
  | odhU (S : P) (x : M)
  /-- The oracle `ODHv` at `(T, y)`. -/
  | odhV (T : P) (y : M)

/-- An mmPRF-ODH adversary: on the public values `g^u` and `g^v`, an oracle adversary of the
challenge, `ODHu` and `ODHv`. -/
abbrev MmPrfOdhAdversary (P M K : Type) := P → P → OracleAdv (MmQuery P M) (OdhAns P K) Bool

section Game

variable {X P M K : Type}

/-- The oracle of the mmPRF-ODH game with challenge bit `b`, exponents `κ.1` and random key `κ.2`.
The state is the challenge label, once asked. The challenge is answered once; `ODHu` refuses
`S = g^v` before the challenge and `(S, x) = (g^v, x*)` after it, `ODHv` refuses `T = g^u` before
the challenge and `(T, y) = (g^u, x*)` after it, and both answer every other query. -/
noncomputable def mmPrfOdhOracle [DecidableEq P] [DecidableEq M] (pub : X → P)
    (odh : X → P → M → K) (b : Bool) (κ : (X × X) × K) :
    Option M → MmQuery P M → PMF (OdhAns P K × Option M)
  | none, .chal x => PMF.pure (.key (if b then odh κ.1.1 (pub κ.1.2) x else κ.2), some x)
  | some x', .chal _ => PMF.pure (.refused, some x')
  | none, .odhU S x =>
    if S = pub κ.1.2 then PMF.pure (.refused, none) else PMF.pure (.key (odh κ.1.1 S x), none)
  | some x', .odhU S x =>
    if S = pub κ.1.2 ∧ x = x' then PMF.pure (.refused, some x')
    else PMF.pure (.key (odh κ.1.1 S x), some x')
  | none, .odhV T y =>
    if T = pub κ.1.1 then PMF.pure (.refused, none) else PMF.pure (.key (odh κ.1.2 T y), none)
  | some x', .odhV T y =>
    if T = pub κ.1.1 ∧ y = x' then PMF.pure (.refused, some x')
    else PMF.pure (.key (odh κ.1.2 T y), some x')

variable [Fintype X] [Nonempty X] [Fintype K] [Nonempty K] [DecidableEq P] [DecidableEq M]

/-- **The mmPRF-ODH experiment** with challenge bit `b`: uniform exponents `u`, `v` and a
uniform key, and the adversary on `(g^u, g^v)` against `mmPrfOdhOracle`. -/
noncomputable def mmPrfOdhGame (pub : X → P) (odh : X → P → M → K)
    (A : MmPrfOdhAdversary P M K) (b : Bool) : PMF Bool :=
  (PMF.uniformFintype ((X × X) × K)).bind fun κ =>
    (OracleAdv.run (mmPrfOdhOracle pub odh b κ) (A (pub κ.1.1) (pub κ.1.2)) none).map Prod.fst

/-- The mmPRF-ODH advantage: the distance between the two challenge bits. -/
noncomputable def mmPrfOdhAdvantage (pub : X → P) (odh : X → P → M → K)
    (A : MmPrfOdhAdversary P M K) : ℝ≥0∞ :=
  Advantage (liftPMF (mmPrfOdhGame pub odh A true)) (liftPMF (mmPrfOdhGame pub odh A false))

end Game

/-- The cost of a query in `ODHu` queries: one at `ODHu`, none otherwise. -/
def mmCostU {P M : Type} : MmQuery P M → ℕ
  | .odhU _ _ => 1
  | _ => 0

/-- The cost of a query in `ODHv` queries: one at `ODHv`, none otherwise. -/
def mmCostV {P M : Type} : MmQuery P M → ℕ
  | .odhV _ _ => 1
  | _ => 0

/-- The query bounds `q_u`, `q_v` of an mmPRF-ODH adversary: on all public values, every path asks
at most `qu` queries to `ODHu` and at most `qv` queries to `ODHv`. -/
def MmQueryBound {P M K : Type} (qu qv : ℕ) (A : MmPrfOdhAdversary P M K) : Prop :=
  ∀ pu pv, (A pu pv).IsQueryBoundBy mmCostU qu ∧ (A pu pv).IsQueryBoundBy mmCostV qv

/-! ## snPRF-ODH as a restriction -/

section Restrict

variable {X P M K : Type} [DecidableEq P] [DecidableEq M]

/-- **snPRF-ODH against the mmPRF-ODH oracle.** From the state `s` of the snPRF-ODH game and the
public value `pv = g^v`, it runs an snPRF-ODH adversary, answering itself every query the
snPRF-ODH game refuses and forwarding the others: the first challenge, and the first `ODHu`
query after the challenge at an argument other than `(g^v, x*)`. -/
def snToMmRed (pv : P) :
    Option M × Bool → OracleAdv (SnQuery P M) (OdhAns P K) Bool →
      OracleAdv (MmQuery P M) (OdhAns P K) Bool
  | _, .ret x => .ret x
  | s, .rand p k => .rand p fun y => snToMmRed pv s (k y)
  | (none, t), .query (.chal x) k => .query (.chal x) fun a => snToMmRed pv (some x, t) (k a)
  | (some x', t), .query (.chal _) k => snToMmRed pv (some x', t) (k .refused)
  | (none, t), .query (.odhU _ _) k => snToMmRed pv (none, t) (k .refused)
  | (some x', false), .query (.odhU S x) k =>
    if S = pv ∧ x = x' then snToMmRed pv (some x', false) (k .refused)
    else .query (.odhU S x) fun a => snToMmRed pv (some x', true) (k a)
  | (some x', true), .query (.odhU _ _) k => snToMmRed pv (some x', true) (k .refused)

/-- Running against the snPRF-ODH oracle from `s` returns what running `snToMmRed` from `s`
against the mmPRF-ODH oracle from the challenge label of `s` returns. -/
theorem run_snToMmRed (pub : X → P) (odh : X → P → M → K) (b : Bool) (κ : (X × X) × K)
    (A : OracleAdv (SnQuery P M) (OdhAns P K) Bool) (s : Option M × Bool) :
    (OracleAdv.run (snPrfOdhOracle pub odh b κ) A s).map Prod.fst =
      (OracleAdv.run (mmPrfOdhOracle pub odh b κ) (snToMmRed (pub κ.1.2) s A) s.1).map
        Prod.fst := by
  induction A generalizing s with
  | ret x => simp [snToMmRed, PMF.pure_map]
  | rand p k ih => simp [snToMmRed, PMF.map_bind, ih]
  | query d k ih =>
    obtain ⟨_ | x', _ | _⟩ := s <;> cases d <;>
      simp only [snToMmRed, snPrfOdhOracle, OracleAdv.run_query] <;> (try split_ifs) <;>
      simp_all [PMF.map_bind, mmPrfOdhOracle]
    split_ifs <;> simp_all

/-- **snPRF-ODH is mmPRF-ODH restricted.** The snPRF-ODH advantage of `A` is the mmPRF-ODH
advantage of `snToMmRed` of `A`. -/
theorem snPrfOdhAdvantage_eq_mm [Fintype X] [Nonempty X] [Fintype K] [Nonempty K]
    (pub : X → P) (odh : X → P → M → K) (A : SnPrfOdhAdversary P M K) :
    snPrfOdhAdvantage pub odh A =
      mmPrfOdhAdvantage pub odh (fun pu pv => snToMmRed pv (none, false) (A pu pv)) := by
  have hg : ∀ b, snPrfOdhGame pub odh A b =
      mmPrfOdhGame pub odh (fun pu pv => snToMmRed pv (none, false) (A pu pv)) b := by
    intro b
    simp only [snPrfOdhGame, mmPrfOdhGame, run_snToMmRed]
  simp only [snPrfOdhAdvantage, mmPrfOdhAdvantage, hg]

/-- **`snToMmRed` asks one `ODHu` query and no `ODHv` query**: from a state whose flag is `t`,
at most `0` `ODHu` queries if `t` and `1` otherwise. -/
theorem snToMmRed_queryBound (pv : P) (A : OracleAdv (SnQuery P M) (OdhAns P K) Bool)
    (s : Option M × Bool) :
    (snToMmRed pv s A).IsQueryBoundBy mmCostU (if s.2 then 0 else 1) ∧
      (snToMmRed pv s A).IsQueryBoundBy mmCostV 0 := by
  induction A generalizing s with
  | ret x => exact ⟨trivial, trivial⟩
  | rand p k ih => exact ⟨fun y => (ih y s).1, fun y => (ih y s).2⟩
  | query d k ih =>
    obtain ⟨_ | x', _ | _⟩ := s <;> cases d <;>
      simp only [snToMmRed] <;> (try split_ifs) <;>
      simp_all [OracleAdv.IsQueryBoundBy, mmCostU, mmCostV]

/-- The adversary `snToMmRed` of an snPRF-ODH adversary is within the query bounds `q_u = 1`,
`q_v = 0`. -/
theorem mmQueryBound_snToMmRed (A : SnPrfOdhAdversary P M K) :
    MmQueryBound 1 0 (fun pu pv => snToMmRed pv (none, false) (A pu pv)) :=
  fun _ pv => snToMmRed_queryBound pv _ (none, false)

end Restrict

/-! ## The oracle game and the reduction -/

/-- Queries of the oracle game: the public values `g^u`, `g^v`, the challenge, `ODHu` and
`ODHv`. -/
inductive MmOdhQuery (P M : Type)
  /-- The public value `g^u`. -/
  | gu
  /-- The public value `g^v`. -/
  | gv
  /-- The challenge at the label `x`. -/
  | chal (x : M)
  /-- The oracle `ODHu` at `(S, x)`. -/
  | odhU (S : P) (x : M)
  /-- The oracle `ODHv` at `(T, y)`. -/
  | odhV (T : P) (y : M)

section Red

variable {X P M K : Type}

/-- **The reduction to mmPRF-ODH.** On the public values `pu`, `pv`, it runs `B`, answering `gu`
and `gv` by `pu` and `pv` and forwarding the challenge, `ODHu` and `ODHv`. -/
def mmPrfOdhRed (pu pv : P) :
    OracleAdv (MmOdhQuery P M) (OdhAns P K) Bool → OracleAdv (MmQuery P M) (OdhAns P K) Bool
  | .ret x => .ret x
  | .rand p k => .rand p fun y => mmPrfOdhRed pu pv (k y)
  | .query .gu k => mmPrfOdhRed pu pv (k (.pt pu))
  | .query .gv k => mmPrfOdhRed pu pv (k (.pt pv))
  | .query (.chal x) k => .query (.chal x) fun a => mmPrfOdhRed pu pv (k a)
  | .query (.odhU S x) k => .query (.odhU S x) fun a => mmPrfOdhRed pu pv (k a)
  | .query (.odhV T y) k => .query (.odhV T y) fun a => mmPrfOdhRed pu pv (k a)

/-- The oracle of the oracle game: `gu` and `gv` answer the public values, the challenge, `ODHu`
and `ODHv` answer as in the mmPRF-ODH game. -/
noncomputable def odhMMOracle [DecidableEq P] [DecidableEq M] (pub : X → P)
    (odh : X → P → M → K) (b : Bool) (κ : (X × X) × K) :
    Option M → MmOdhQuery P M → PMF (OdhAns P K × Option M)
  | s, .gu => PMF.pure (.pt (pub κ.1.1), s)
  | s, .gv => PMF.pure (.pt (pub κ.1.2), s)
  | s, .chal x => mmPrfOdhOracle pub odh b κ s (.chal x)
  | s, .odhU S x => mmPrfOdhOracle pub odh b κ s (.odhU S x)
  | s, .odhV T y => mmPrfOdhOracle pub odh b κ s (.odhV T y)

/-- Running against `odhMMOracle` is running the reduction on the public values against
`mmPrfOdhOracle`. -/
theorem run_odhMMOracle [DecidableEq P] [DecidableEq M] (pub : X → P) (odh : X → P → M → K)
    (b : Bool) (κ : (X × X) × K) (B : OracleAdv (MmOdhQuery P M) (OdhAns P K) Bool)
    (s : Option M) :
    OracleAdv.run (odhMMOracle pub odh b κ) B s =
      OracleAdv.run (mmPrfOdhOracle pub odh b κ) (mmPrfOdhRed (pub κ.1.1) (pub κ.1.2) B) s := by
  induction B generalizing s with
  | ret x => rfl
  | rand p k ih => simp only [mmPrfOdhRed, OracleAdv.run_rand, ih]
  | query d k ih =>
    cases d with
    | gu => simp [mmPrfOdhRed, odhMMOracle, ih]
    | gv => simp [mmPrfOdhRed, odhMMOracle, ih]
    | chal x => simp only [mmPrfOdhRed, odhMMOracle, OracleAdv.run_query, ih]
    | odhU S x => simp only [mmPrfOdhRed, odhMMOracle, OracleAdv.run_query, ih]
    | odhV T y => simp only [mmPrfOdhRed, odhMMOracle, OracleAdv.run_query, ih]

variable [Fintype X] [Nonempty X] [Fintype K] [Nonempty K] [DecidableEq P] [DecidableEq M]

/-- **The oracle game** with challenge bit `b`: uniform exponents and key, and the oracle
`odhMMOracle` from the state before the challenge. -/
noncomputable def odhMMGame (pub : X → P) (odh : X → P → M → K) (b : Bool) :
    KeyedGame (MmOdhQuery P M) (OdhAns P K) where
  Key := (X × X) × K
  State := Option M
  keyDist := PMF.uniformFintype ((X × X) × K)
  oracle := odhMMOracle pub odh b
  init := none

/-- **The oracle game is mmPRF-ODH.** The advantage of an oracle adversary `B` between the
oracle games is the mmPRF-ODH advantage of `mmPrfOdhRed` of `B`. -/
theorem advantage_odhMMGame (pub : X → P) (odh : X → P → M → K)
    (B : OracleAdv (MmOdhQuery P M) (OdhAns P K) Bool) :
    KeyedGame.advantage (odhMMGame pub odh true) (odhMMGame pub odh false) B =
      mmPrfOdhAdvantage pub odh (fun pu pv => mmPrfOdhRed pu pv B) := by
  have hacc : ∀ b, KeyedGame.accept (odhMMGame pub odh b) B =
      mmPrfOdhGame pub odh (fun pu pv => mmPrfOdhRed pu pv B) b true := by
    intro b
    simp only [KeyedGame.accept, odhMMGame, mmPrfOdhGame, run_odhMMOracle]
  simp only [KeyedGame.advantage, mmPrfOdhAdvantage, Advantage, prTrue_liftPMF, hacc, absDiff]

end Red

/-! ## The equivalence -/

/-- The oracles of the mmPRF-ODH equivalence. -/
inductive OdhMMOrc
  /-- The public value `g^a`, of no argument. -/
  | gu
  /-- The public value `g^b`, of no argument. -/
  | gv
  /-- The challenge, of one argument. -/
  | chal
  /-- The oracle `ODHu`, of two arguments. -/
  | odhU
  /-- The oracle `ODHv`, of two arguments. -/
  | odhV
  deriving DecidableEq

/-- The number of arguments of an oracle of the mmPRF-ODH equivalence. -/
abbrev OdhMMOrc.arity : OdhMMOrc → ℕ
  | .gu => 0
  | .gv => 0
  | .chal => 1
  | .odhU => 2
  | .odhV => 2

/-- The query of a call of an oracle of the mmPRF-ODH equivalence on its arguments. -/
def OdhMMOrc.query {M' : Type} : (o : OdhMMOrc) → (Fin o.arity → M') → MmOdhQuery M' M'
  | .gu, _ => .gu
  | .gv, _ => .gv
  | .chal, args => .chal (args 0)
  | .odhU, args => .odhU (args 0) (args 1)
  | .odhV, args => .odhV (args 0) (args 1)

variable {N : NameSig} {F : FunSig N} {K : Type}

/-- The query interface of `odhMM`: the oracles of `OdhMMOrc` with no offset; group elements and
labels are messages. -/
abbrev odhMMIface (kMsg : K → SqMsg F) : GameIface N F where
  Orc := OdhMMOrc
  arity := OdhMMOrc.arity
  Ix _ := Unit
  Q := MmOdhQuery (SqMsg F) (SqMsg F)
  A := OdhAns (SqMsg F) K
  query o _ args := o.query args
  read := odhRead kMsg

/-- The raw interface of the mmPRF-ODH equivalence, the raw form of `odhMMIface`. -/
abbrev odhMMRawIface : GameIface N F :=
  GameIface.raw (SqExt.none (N := N) (F := F)) OdhMMOrc OdhMMOrc.arity fun _ => Unit

/-! ### Expressions and templates of the slots -/

section Exps

open CatCrypt.GameLang

/-- The condition of a call of `ODHu` (`g` the share `g^b`) or of `ODHv` (`g` the share `g^a`):
the first argument is not `g`, or the cell `0` holds a label `⟨true, x*⟩` and the second argument
is not `x*`. -/
noncomputable def odhMMGuardE (g : Exp (sqSig N F)) : Exp (sqSig N F) :=
  odhIteE (odhEqE (odhArgE 0) g)
    (odhIteE (odhEqE (.cell 0) (odhBoolE false)) (odhBoolE false)
      (odhIteE (odhEqE (odhArgE 1) (.app SqFn.snd [.cell 0])) (odhBoolE false) (odhBoolE true)))
    (odhBoolE true)

/-- The cell writes of a slot of `odhMM`: the label `⟨true, m⟩` at `chal(m)`, none otherwise. -/
noncomputable def odhMMWritesE : OdhMMOrc → List (CellId × Exp (sqSig N F))
  | .chal => [(0, .app SqFn.pair [odhBoolE true, odhArgE 0])]
  | _ => []

end Exps

namespace OdhSpot

open CatCrypt.GameLang

variable (d : OdhSpot N F)

/-- The PRF of the group element `T` raised to `b[ib]` at the label `m`:
`hprf(m, hexp(T, b[ib]))`. -/
def prfVT {V : Type} (T m : STm N F V) : STm N F V :=
  .hash d.hprf m (.hash d.hexp T (.name d.b d.ib))

/-- The templates of the side `real` of `odhMM`: the public values, the challenge
`prf(g^(ab), m)` (`real = true`) or `femb(c[ic])` (`real = false`), `ODHu` and `ODHv`. -/
def mmTmpl (real : Bool) : (o : OdhMMOrc) → STm N F (Fin o.arity)
  | .gu => d.gaT
  | .gv => d.gbT
  | .chal => if real then d.prfT d.gbT (.var 0) else .fn d.femb (.name d.c d.ic)
  | .odhU => d.prfT (.var 0) (.var 1)
  | .odhV => d.prfVT (.var 0) (.var 1)

/-- The public value `fexp(a[ia])` as an expression. -/
noncomputable def gaE : Exp (sqSig N F) := .app (SqFn.fn d.fexp) [odhNameE d.a 0]

/-- The condition of a slot of `odhMM`: `true` at `gu` and `gv`; at `chal`, the cell `0` holds
`false`; at `ODHu` and `ODHv`, the guard `odhMMGuardE` at `g^b` and `g^a`. -/
noncomputable def mmCondE : OdhMMOrc → Exp (sqSig N F)
  | .chal => odhEqE (.cell 0) (odhBoolE false)
  | .odhU => odhMMGuardE d.gbE
  | .odhV => odhMMGuardE d.gaE
  | _ => odhBoolE true

/-- The returned term of a slot of the side `real` of `odhMM`: its template over the drawn names
and the arguments. -/
noncomputable def mmRetE (real : Bool) : OdhMMOrc → Exp (sqSig N F)
  | .gu => d.gaE
  | .gv => d.gbE
  | .chal => if real then
      .app (SqFn.hash d.hprf) [odhArgE 0, .app (SqFn.hash d.hexp) [d.gbE, odhNameE d.a 0]]
    else .app (SqFn.fn d.femb) [odhNameE d.c 2]
  | .odhU =>
    .app (SqFn.hash d.hprf) [odhArgE 1, .app (SqFn.hash d.hexp) [odhArgE 0, odhNameE d.a 0]]
  | .odhV =>
    .app (SqFn.hash d.hprf) [odhArgE 1, .app (SqFn.hash d.hexp) [odhArgE 0, odhNameE d.b 1]]

end OdhSpot

/-! ### The state of the mmPRF-ODH game in the cells -/

/-- The challenge label held by the cells: the label of the cell `0`. -/
noncomputable def odhMMAbs (c : CellId → Val (sqSig N F)) : Option (SqMsg F) :=
  odhLabOf (ansMsg SqExt.none [c 0])

/-- The cells hold a state of the mmPRF-ODH game: a label in the cell `0`. -/
def OdhMMCells (c : CellId → Val (sqSig N F)) : Prop :=
  ∃ s : Option (SqMsg F), c 0 = msgVal (odhLab s)

/-- Cells holding the label `s` hold `s`. -/
theorem odhMMAbs_eq {c : CellId → Val (sqSig N F)} {s : Option (SqMsg F)}
    (h0 : c 0 = msgVal (odhLab s)) : odhMMAbs c = s := by
  cases s <;> simp [odhMMAbs, h0, odhLab, odhLabOf]

/-- The precondition of an mmPRF-ODH call from the state `s`, where `ga`, `gb` are the public
values: the challenge before the challenge; `ODHu` at a first argument other than `gb` before the
challenge and at an argument other than `(gb, x*)` after it; `ODHv` likewise at `ga`. -/
def odhMMPre {M : Type} (ga gb : M) : Option M → (o : OdhMMOrc) → (Fin o.arity → M) → Prop
  | s, .chal, _ => s = none
  | none, .odhU, args => args 0 ≠ gb
  | some x, .odhU, args => ¬(args 0 = gb ∧ args 1 = x)
  | none, .odhV, args => args 0 ≠ ga
  | some x, .odhV, args => ¬(args 0 = ga ∧ args 1 = x)
  | _, _, _ => True

/-- The game state after an mmPRF-ODH call. -/
def odhMMNext {M : Type} (s : Option M) : (o : OdhMMOrc) → (Fin o.arity → M) → Option M
  | .chal, args => some (args 0)
  | _, _ => s

/-- **The oracle game refuses outside the precondition**: a call outside `odhMMPre` is refused
and keeps the state. -/
theorem odhMMOracle_of_not_pre {X M : Type} [DecidableEq M] (pub : X → M) (odh : X → M → M → K)
    (b : Bool) (κ : (X × X) × K) (s : Option M) (o : OdhMMOrc) (args : Fin o.arity → M)
    (h : ¬odhMMPre (pub κ.1.1) (pub κ.1.2) s o args) :
    odhMMOracle pub odh b κ s (o.query args) = PMF.pure (.refused, s) := by
  cases s <;> cases o <;>
    simp_all [odhMMPre, odhMMOracle, mmPrfOdhOracle, OdhMMOrc.query]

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
/-- **The slot specification of the side `real`** of the mmPRF-ODH equivalence: the names
`a[ia]`, `b[ib]`, `c[ic]`, the slots of `gu`, `gv`, `chal`, `ODHu` and `ODHv`, each answered at
most `q` times, the label cell `0`, initially `false`, the conditions `mmCondE`, the writes
`odhMMWritesE`, and the templates `mmTmpl real` returned by `mmRetE real`. -/
noncomputable def odhMMSpec (real : Bool) (q : ℕ) :
    SlotSpec (SqExt.none (N := N) (F := F)) OdhMMOrc OdhMMOrc.arity (fun _ => Unit) where
  names := d.names
  names_nodup := by
    simp [OdhSpot.names, hab, Ne.symm hca, Ne.symm hcb]
  ops := [⟨.gu, ()⟩, ⟨.gv, ()⟩, ⟨.chal, ()⟩, ⟨.odhU, ()⟩, ⟨.odhV, ()⟩]
  mem_ops := by rintro ⟨_ | _ | _ | _ | _, ⟨⟩⟩ <;> simp
  q _ := q
  cells := [(0, SqTy.msg, odhBoolE false)]
  cond o _ := d.mmCondE o
  writes o _ := odhMMWritesE o
  ret o _ := d.mmRetE real o
  tmpl o _ := d.mmTmpl real o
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
    · simp only [OdhSpot.mmRetE, OdhSpot.mmTmpl, OdhSpot.gaE, OdhSpot.gaT, Exp.eval,
        Exp.evalList, Mem.env, h0, STm.eval, sqSig_interp, List.map_nil, Option.getD_some]
      rfl
    · simp only [OdhSpot.mmRetE, OdhSpot.mmTmpl, OdhSpot.gbE, OdhSpot.gbT, Exp.eval,
        Exp.evalList, Mem.env, h1, STm.eval, sqSig_interp, List.map_nil, Option.getD_some]
      rfl
    · have a0 : M.arr 3 [n] = some (msgVal (args 0)) := hA' 0
      cases real
      · simp only [OdhSpot.mmRetE, OdhSpot.mmTmpl, Exp.eval, Exp.evalList, Mem.env, h2,
          STm.eval, sqSig_interp, List.map_nil, Option.getD_some, Bool.false_eq_true, ↓reduceIte]
        rfl
      · simp [OdhSpot.mmRetE, OdhSpot.mmTmpl, OdhSpot.gbE, OdhSpot.gbT, OdhSpot.prfT, Exp.eval,
          Exp.evalList, Mem.env, STm.eval, IdxEnv.get, h0, h1, a0]
        rfl
    · have a0 : M.arr 3 [n] = some (msgVal (args 0)) := hA' 0
      have a1 : M.arr 4 [n] = some (msgVal (args 1)) := hA' 1
      simp [OdhSpot.mmRetE, OdhSpot.mmTmpl, OdhSpot.prfT, Exp.eval, Exp.evalList, Mem.env,
        STm.eval, IdxEnv.get, h0, a0, a1]
      rfl
    · have a0 : M.arr 3 [n] = some (msgVal (args 0)) := hA' 0
      have a1 : M.arr 4 [n] = some (msgVal (args 1)) := hA' 1
      simp [OdhSpot.mmRetE, OdhSpot.mmTmpl, OdhSpot.prfVT, Exp.eval, Exp.evalList, Mem.env,
        STm.eval, IdxEnv.get, h1, a0, a1]
      rfl

/-- **The condition of a slot against the state in the cells.** At a memory holding the names
`a[ia]`, `b[ib]` of `ν`, the arguments `args` at the call index `n` and the label `s` in its
cell, the condition of a slot holds exactly under `odhMMPre` at `g^a`, `g^b`. -/
theorem OdhSpot.mmCondE_eval_iff (o : OdhMMOrc) (ν : NameVal N) (args : Fin o.arity → SqMsg F)
    (M : Mem (sqSig N F)) (n : ℕ) (s : Option (SqMsg F))
    (ha : M.arr 0 [] = some ⟨SqTy.name d.a, ν d.a d.ia⟩)
    (hb : M.arr 1 [] = some ⟨SqTy.name d.b, ν d.b d.ib⟩)
    (hargs : ∀ j : Fin o.arity, M.arr (3 + j) [n] = some (msgVal (args j)))
    (h0 : M.cell 0 = msgVal (odhLab s)) :
    (d.mmCondE o).eval (M.env [(0, n)]) = (sqSig N F).boolVal true ↔
      odhMMPre (F.fn d.fexp (.name d.a (ν d.a d.ia))) (F.fn d.fexp (.name d.b (ν d.b d.ib)))
        s o args := by
  cases o
  · exact iff_of_true rfl trivial
  · exact iff_of_true rfl trivial
  · cases s <;>
      simp [OdhSpot.mmCondE, Exp.eval, Exp.evalList, Mem.env, h0, odhMMPre, odhLab, sqInterp,
        boolVal_sq]
  · have a0 : M.arr 3 [n] = some (msgVal (args 0)) := hargs 0
    have a1 : M.arr 4 [n] = some (msgVal (args 1)) := hargs 1
    cases s <;>
      simp [OdhSpot.mmCondE, odhMMGuardE, OdhSpot.gbE, Exp.eval, Exp.evalList, Mem.env,
        IdxEnv.get, h0, a0, a1, hb, odhMMPre, odhLab, sqInterp, boolVal_sq, Msg.isTrue, Msg.snd]
    all_goals grind only
  · have a0 : M.arr 3 [n] = some (msgVal (args 0)) := hargs 0
    have a1 : M.arr 4 [n] = some (msgVal (args 1)) := hargs 1
    cases s <;>
      simp [OdhSpot.mmCondE, odhMMGuardE, OdhSpot.gaE, Exp.eval, Exp.evalList, Mem.env,
        IdxEnv.get, h0, a0, a1, ha, odhMMPre, odhLab, sqInterp, boolVal_sq, Msg.isTrue, Msg.snd]
    all_goals grind only

/-- **The side `real`** of the mmPRF-ODH equivalence at the call bound `q`: the replication of
the package of `odhMMSpec real q`, each slot parameter at `q`. -/
noncomputable def odhMMSide (real : Bool) (q : ℕ) : EquivSide (odhMMRawIface (N := N) (F := F)) :=
  EquivSide.ofTmpl (odhMMSpec d hab hca hcb real q) (fun _ => q) (fun _ => 0) fun _ => le_rfl

/-- **The mmPRF-ODH equivalence** (`odhMM`) at the call bound `q`: the challenge
`prf(g^(ab), m)` on the left and the key `femb(c[ic])` on the right, with the oracles `ODHu` and
`ODHv` on both sides, on the raw interface `odhMMRawIface`. -/
noncomputable def odhMMEquiv (q : ℕ) : GameEquiv N F where
  I := odhMMRawIface
  L := odhMMSide d hab hca hcb true q
  R := odhMMSide d hab hca hcb false q

/-- **The condition of a call against the state in the cells.** From a reachable state whose
cell holds the label `st`, the user part of the precondition of a call holds exactly under
`odhMMPre` at `g^a`, `g^b`. -/
theorem odhMMSpec_pre_iff (real : Bool) (q : ℕ) (ν : NameVal N)
    (s : (odhMMSpec d hab hca hcb real q).St (fun _ => q) (fun _ => 0)) (o : OdhMMOrc)
    (args : Fin o.arity → SqMsg F) (st : Option (SqMsg F))
    (hR : (odhMMSpec d hab hca hcb real q).Reach (fun _ => q) (fun _ => 0)
      ((odhMMSpec d hab hca hcb real q).lens.get ν) s)
    (h0 : (odhMMSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s 0 =
      msgVal (odhLab st)) :
    (odhMMSpec d hab hca hcb real q).preU (fun _ => q) (fun _ => 0)
        ((odhMMSpec d hab hca hcb real q).lens.get ν) s o () args ↔
      odhMMPre (F.fn d.fexp (.name d.a (ν d.a d.ia))) (F.fn d.fexp (.name d.b (ν d.b d.ib)))
        st o args := by
  have hc := (odhMMSpec d hab hca hcb real q).callMem_cell
    ((odhMMSpec d hab hca hcb real q).lens.get ν) s.2.st.1 (s.1 ⟨o, ()⟩) args
  refine (and_iff_right trivial).trans (d.mmCondE_eval_iff o ν args _ _ st ?_ ?_ ?_ ?_)
  · exact ((odhMMSpec d hab hca hcb real q).callMem_key _ _ _ args 0).trans ((hR.2.2.2 0).trans
      ((odhMMSpec d hab hca hcb real q).keyMem_arr ν ⟨0, by simp [odhMMSpec, OdhSpot.names]⟩))
  · exact ((odhMMSpec d hab hca hcb real q).callMem_key _ _ _ args 1).trans ((hR.2.2.2 1).trans
      ((odhMMSpec d hab hca hcb real q).keyMem_arr ν ⟨1, by simp [odhMMSpec, OdhSpot.names]⟩))
  · exact fun j => (odhMMSpec d hab hca hcb real q).callMem_arg _ _ _ args j
  · rw [hc]
    exact h0

/-- **The cell after an answered call** holds the label `odhMMNext` of the label it held. -/
theorem odhMMSpec_next_abs (real : Bool) (q : ℕ) (ν : NameVal N)
    (s : (odhMMSpec d hab hca hcb real q).St (fun _ => q) (fun _ => 0)) (o : OdhMMOrc)
    (args : Fin o.arity → SqMsg F) (st : Option (SqMsg F))
    (hR : (odhMMSpec d hab hca hcb real q).Reach (fun _ => q) (fun _ => 0)
      ((odhMMSpec d hab hca hcb real q).lens.get ν) s)
    (hlt : s.1 ⟨o, ()⟩ < q)
    (h0 : (odhMMSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s 0 =
      msgVal (odhLab st))
    (hpre : odhMMPre (F.fn d.fexp (.name d.a (ν d.a d.ia))) (F.fn d.fexp (.name d.b (ν d.b d.ib)))
      st o args) :
    (odhMMSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0)
        ((odhMMSpec d hab hca hcb real q).next (fun _ => q) (fun _ => 0)
          ((odhMMSpec d hab hca hcb real q).lens.get ν) s o () args) 0 =
        msgVal (odhLab (odhMMNext st o args)) := by
  have hU := (odhMMSpec_pre_iff d hab hca hcb real q ν s o args st hR h0).2 hpre
  have hc := (odhMMSpec d hab hca hcb real q).callMem_cell
    ((odhMMSpec d hab hca hcb real q).lens.get ν) s.2.st.1 (s.1 ⟨o, ()⟩) args
  rw [(odhMMSpec d hab hca hcb real q).cellsOf_next_of_cond (fun _ => q) (fun _ => 0) _ s o ()
    args hlt hU.2]
  have a0 := fun (j : Fin o.arity) => (odhMMSpec d hab hca hcb real q).callMem_arg
    ((odhMMSpec d hab hca hcb real q).lens.get ν) s.2.st.1 (s.1 ⟨o, ()⟩) args j
  change (_ : CellId → Val (sqSig N F)) = s.2.st.1.mem.cell at hc
  change s.2.st.1.mem.cell 0 = _ at h0
  cases o
  · exact (congrFun hc 0).trans h0
  · exact (congrFun hc 0).trans h0
  · have b0 : ((odhMMSpec d hab hca hcb real q).callMem
        ((odhMMSpec d hab hca hcb real q).lens.get ν) s.2.st.1 (s.1 ⟨.chal, ()⟩) args).arr 3
          [s.1 ⟨.chal, ()⟩] = some (msgVal (args 0)) :=
      a0 0
    have hw : (odhMMSpec d hab hca hcb real q).writes .chal () =
        [(0, .app SqFn.pair [odhBoolE true, odhArgE 0])] := rfl
    rw [hw]
    simp [SlotSpec.writeMem, Exp.eval, Exp.evalList, Mem.env, IdxEnv.get, hc, b0, odhMMNext,
      odhLab, sqInterp]
  · exact (congrFun hc 0).trans h0
  · exact (congrFun hc 0).trans h0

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
  (hOv : ∀ y T m, F.hash d.hprf m (F.hash d.hexp T (.name d.b (eb y))) = kMsg (odh y T m))
  (hC : ∀ r, F.fn d.femb (.name d.c (ec r)) = kMsg r)

open Classical in
include hA hB hO hOv hC in
/-- **A side accepts as the oracle game.** Against every adversary whose queries are calls within
`q` calls of each slot, the side `real` accepts as `odhMMGame pub odh real` accepts the adversary
with its raw queries decoded and its answers encoded by `odhEnc`. -/
theorem accept_odhMMSide (real : Bool) (q : ℕ)
    (B : OracleAdv (odhMMRawIface (N := N) (F := F)).Q (odhMMRawIface (N := N) (F := F)).A Bool)
    (hwf : B.IsSlotBound (wfSlot (SqExt.none (N := N) (F := F)) OdhMMOrc.arity
      (Ix := fun _ => Unit)) (wfBudget fun _ => q)) :
    (odhMMSide d hab hca hcb real q).game.accept B =
      (odhMMGame pub odh real).accept (OracleAdv.mapQueryAnswer
        ((odhMMIface (N := N) kMsg).rawDec SqExt.none) (odhEnc kMsg) B) := by
  refine (odhMMSpec d hab hca hcb real q).accept_repl_stateMap (fun _ => q) (fun _ => 0)
    (fun _ => le_rfl) (odhMMGame pub odh real) (odhKey d ea eb ec) (odhKey_dist d ea eb ec)
    ((odhMMIface (N := N) kMsg).rawDec SqExt.none) (odhEnc kMsg) (fun _ c => odhMMAbs c)
    (fun _ c => OdhMMCells c) (fun _ => ⟨⟨none, rfl⟩, odhMMAbs_eq rfl⟩) ?_ B hwf
  intro k s o ix args hR hJ hlt
  obtain ⟨ν, rfl⟩ : ∃ ν, (odhMMSpec d hab hca hcb real q).lens.get ν = k :=
    ⟨(odhMMSpec d hab hca hcb real q).lens.set (fun _ _ => Classical.arbitrary _) k,
      (odhMMSpec d hab hca hcb real q).lens.get_set _ _⟩
  cases ix
  obtain ⟨st, h0⟩ := hJ
  have habs := odhMMAbs_eq h0
  have hq : (odhMMIface (N := N) kMsg).rawDec SqExt.none
      (⟨o, ()⟩, SlotSpec.argVals SqExt.none args) = o.query args :=
    GameIface.rawDec_query SqExt.none (odhMMIface (N := N) kMsg) o () args
  have hk : odhKey d ea eb ec ((odhMMSpec d hab hca hcb real q).lens.get ν) =
      ((ea.symm (ν d.a d.ia), eb.symm (ν d.b d.ib)), ec.symm (ν d.c d.ic)) := rfl
  have hga : pub (ea.symm (ν d.a d.ia)) = F.fn d.fexp (.name d.a (ν d.a d.ia)) := by
    have h := hA (ea.symm (ν d.a d.ia))
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  have hgb : pub (eb.symm (ν d.b d.ib)) = F.fn d.fexp (.name d.b (ν d.b d.ib)) := by
    have h := hB (eb.symm (ν d.b d.ib))
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm
  by_cases hp : odhMMPre (F.fn d.fexp (.name d.a (ν d.a d.ia)))
      (F.fn d.fexp (.name d.b (ν d.b d.ib))) st o args
  · have hU := (odhMMSpec_pre_iff d hab hca hcb real q ν s o args st hR h0).2 hp
    have n0 := odhMMSpec_next_abs d hab hca hcb real q ν s o args st hR hlt h0 hp
    rw [(odhMMSpec d hab hca hcb real q).callAns_of_preU (fun _ => q) (fun _ => 0) ν s o () args
      hR hU, odhMMAbs_eq n0, habs, hq]
    refine ⟨?_, ⟨_, n0⟩⟩
    have ht : (odhMMSpec d hab hca hcb real q).tmpl o () = d.mmTmpl real o := rfl
    have hC' := hC (ec.symm (ν d.c d.ic))
    have hO' := fun S m => hO (ea.symm (ν d.a d.ia)) S m
    have hOv' := fun T m => hOv (eb.symm (ν d.b d.ib)) T m
    simp only [Equiv.apply_symm_apply] at hC' hO' hOv'
    change (odhMMOracle pub odh real _ st (o.query args)).map _ = _
    rw [hk, ht]
    clear hA hB hO hOv hC n0 hU hR h0 habs hq hk ht hwf
    cases st <;> cases o <;> cases real <;>
      simp_all only [odhMMPre, Fin.isValue, ne_eq, not_and, reduceCtorEq, odhMMOracle,
        OdhMMOrc.query, mmPrfOdhOracle, Bool.false_eq_true, ↓reduceIte, OdhSpot.mmTmpl,
        OdhSpot.gaT, OdhSpot.gbT, OdhSpot.prfT, OdhSpot.prfVT, STm.eval, odhMMNext] <;>
      (try split_ifs) <;> first | exact PMF.pure_map _ _ | (exfalso; tauto)
  · have hc : ((odhMMSpec d hab hca hcb real q).cond o ()).eval
        (((odhMMSpec d hab hca hcb real q).callMem ((odhMMSpec d hab hca hcb real q).lens.get ν)
          s.2.st.1 (s.1 ⟨o, ()⟩) args).env [(0, s.1 ⟨o, ()⟩)]) ≠ (sqSig N F).boolVal true :=
      fun h => hp ((odhMMSpec_pre_iff d hab hca hcb real q ν s o args st hR h0).1 ⟨trivial, h⟩)
    rw [(odhMMSpec d hab hca hcb real q).callAns_of_cond_ne (fun _ => q) (fun _ => 0) _ s o ()
      args hc, (odhMMSpec d hab hca hcb real q).cellsOf_next_of_cond_ne (fun _ => q) (fun _ => 0)
      _ s o () args hc, habs, hq]
    refine ⟨?_, ⟨st, h0⟩⟩
    change (odhMMOracle pub odh real _ st (o.query args)).map _ = _
    rw [odhMMOracle_of_not_pre pub odh real _ st o args (by rw [hk]; simpa [hga, hgb] using hp)]
    exact PMF.pure_map _ _

open Classical in
include hA hB hO hOv hC in
/-- **The advantage of the mmPRF-ODH equivalence** at an adversary whose queries are calls and
that asks at most `q` queries is the mmPRF-ODH advantage of `mmPrfOdhRed` of the adversary with
its raw queries decoded and its answers encoded by `odhEnc`. -/
@[sq_equiv]
theorem odhMMEquiv_adv (q : ℕ)
    (B : OracleAdv (odhMMRawIface (N := N) (F := F)).Q (odhMMRawIface (N := N) (F := F)).A Bool)
    (hwf : B.IsQueryBoundBy (fun x => if wfSlot (SqExt.none (N := N) (F := F)) OdhMMOrc.arity
      (Ix := fun _ => Unit) x = none then 1 else 0) 0)
    (hq : B.IsQueryBound q) :
    (odhMMEquiv d hab hca hcb q).adv B = mmPrfOdhAdvantage pub odh (fun pu pv => mmPrfOdhRed pu pv
      (OracleAdv.mapQueryAnswer ((odhMMIface (N := N) kMsg).rawDec SqExt.none) (odhEnc kMsg)
        B)) := by
  have hB' : B.IsSlotBound (wfSlot (SqExt.none (N := N) (F := F)) OdhMMOrc.arity
      (Ix := fun _ => Unit)) (wfBudget fun _ => q) := by
    intro s
    cases s with
    | none => exact hwf
    | some op => exact OracleAdv.isQueryBoundBy_of_isQueryBound (fun d => by split <;> omega) hq
  change absDiff ((odhMMSide d hab hca hcb true q).game.accept B)
    ((odhMMSide d hab hca hcb false q).game.accept B) = _
  rw [accept_odhMMSide d hab hca hcb ea eb ec pub odh kMsg hA hB hO hOv hC true q B hB',
    accept_odhMMSide d hab hca hcb ea eb ec pub odh kMsg hA hB hO hOv hC false q B hB',
    ← advantage_odhMMGame]
  rfl

end Side

end CatCrypt.Crypto.SquirrelLogic

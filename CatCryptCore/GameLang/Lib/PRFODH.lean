/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.XOR
public import CatCryptCore.Crypto.KeyedGames.SnPrfOdh
public import CatCryptCore.Crypto.KeyedGames.DDH
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed
/-!
# The PRF-ODH game of the library as an equivalence of stateless sides

The Noise IK handshake derives its session key from the ephemeral-ephemeral Diffie-Hellman value
`g^(eI eR)` and a label that the earlier key schedule fixes. The step of the game language that
replaces that key by a fresh one is a `crypto` step at an equivalence, `CvEquiv`, of the PRF-ODH
assumption. The snPRF-ODH game of the Squirrel logic is stated over the Squirrel signature at a
fixed grade, so it is no equivalence of the library; this module states the
assumption over any signature, as an equivalence of stateless sides (`Side.game`, as the DDH
game `Lib/DDH.lean`), with the three oracles `ga`, `gb` of no argument and `gab` of one label
argument:

```
prfOdhReal:   x, y <-R xTy;        ga() := pub(x);  gb() := pub(y);  gab(m) := odh(m, x, y)
prfOdhIdeal:  x, y <-R xTy; r <-R kTy;  ga() := pub(x);  gb() := pub(y);  gab(m) := emb(r)
```

`odh(m, x, y)` is `prf(g^(xy), m)`. A stateless ideal side answers the same `r` at every call of
`gab`, so the sides are close only at grades with at most one call of `gab`: the bound of the
equivalence is the snPRF-ODH advantage (`snPrfOdhAdvantage`) of the reduction `prfOdhRed` (an
instance of `OracleAdv.mapQueryAnswer` into the oracle game `odhGame`), followed by
`snPrfOdhRed`, at those grades and `1` above (`prfOdh_adv`, `prfOdhLib`). The reduction asks no
query of `ODHu`, so the bound is the PRF-ODH advantage of an adversary of the weakest variant.

## Main results

* `PrfOdhSyms`, `prfOdhRealSide`, `prfOdhIdealSide`, `prfOdhReal`, `prfOdhIdeal` — the signature,
  the sides and the one-shot games.
* `prfOdhOrc` — the stateless oracle of a bit; `run_prfOdhOrc` — against an adversary with at
  most one call of `gab`, it runs as the oracle game `odhOracle` under the reduction.
* `prfOdhRed` — the reduction to the oracle game of the public values.
* `accept_prfOdhReal`, `accept_prfOdhIdeal` — the replications as the oracle games.
* `prfOdh_adv` — the advantage between the replications is the snPRF-ODH advantage.
* `prfOdhLib`, `prfOdhLib_bound` — the PRF-ODH equivalence of the library and its bound.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.SquirrelLogic
open scoped ENNReal

variable {S : CvSig} {X P M K : Type} [Fintype X] [Nonempty X] [Fintype K] [Nonempty K]

/-- **The signature of PRF-ODH** for the public map `pub` and the function `odh u S m`, read as
`prf(S^u, m)`: a type of exponents and a type of keys whose default distributions are uniform
under their decodings, the decoding of labels, the encodings of group elements and keys, and the
symbols `pub(x)`, `odh(m, x, y)` and `emb(r)`. -/
structure PrfOdhSyms (S : CvSig) (X P M K : Type) [Fintype X] [Nonempty X] [Fintype K]
    [Nonempty K] (pub : X → P) (odh : X → P → M → K) where
  /-- The type of exponents. -/
  xTy : S.Ty
  /-- The exponent of a value. -/
  xOf : Val S → X
  /-- Exponents are drawn uniformly. -/
  dist_x : (S.dist xTy).map (fun v => xOf ⟨xTy, v⟩) = PMF.uniformFintype X
  /-- The type of keys. -/
  kTy : S.Ty
  /-- The key of a value. -/
  kOf : Val S → K
  /-- Keys are drawn uniformly. -/
  dist_k : (S.dist kTy).map (fun v => kOf ⟨kTy, v⟩) = PMF.uniformFintype K
  /-- The label of a value. -/
  mOf : Val S → M
  /-- The type of group elements. -/
  pTy : S.Ty
  /-- The encoding of group elements. -/
  pVal : P → Val S
  /-- The encoding of keys. -/
  kVal : K → Val S
  /-- The symbol of exponentiation of the generator. -/
  pubFn : S.Fn
  /-- The symbol of the key derived from the shared value. -/
  odhFn : S.Fn
  /-- The symbol of the embedding of a key. -/
  embFn : S.Fn
  /-- `pub(x)` encodes `pub` of the decoded exponent. -/
  interp_pub : ∀ x, S.interp pubFn [x] = pVal (pub (xOf x))
  /-- `odh(m, x, y)` encodes the key of the decoded label at the shared value of the decoded
  exponents. -/
  interp_odh : ∀ m x y, S.interp odhFn [m, x, y] = kVal (odh (xOf x) (pub (xOf y)) (mOf m))
  /-- `emb(r)` encodes the decoded key. -/
  interp_emb : ∀ r, S.interp embFn [r] = kVal (kOf r)

variable {pub : X → P} {odh : X → P → M → K} (Y : PrfOdhSyms S X P M K pub odh)

/-- The three oracles of PRF-ODH: the public values `ga`, `gb` and the challenge `gab`. -/
def prfOdhOps : List DHVar := [.ga, .gb, .gab]

/-- Every oracle of PRF-ODH is listed. -/
theorem mem_prfOdhOps (o : DHVar) : o ∈ prfOdhOps := by cases o <;> simp [prfOdhOps]

/-- The argument types of PRF-ODH: the challenge takes a label of the type `mTy`. -/
abbrev prfOdhArgTy (mTy : S.Ty) : DHVar → List S.Ty
  | .gab => [mTy]
  | _ => []

/-- The argument variables of PRF-ODH: the label of the challenge is the variable `2`. -/
def prfOdhArgs : DHVar → List Var
  | .gab => [2]
  | _ => []

/-- **The real side**: the exponents `0` and `1`, and the oracles returning `pub(x)`, `pub(y)`
and `odh(m, x, y)`. -/
def prfOdhRealSide : Side S DHVar where
  keys := [(0, Y.xTy), (1, Y.xTy)]
  args := prfOdhArgs
  res
    | .ga => [.app Y.pubFn [.var 0 []]]
    | .gb => [.app Y.pubFn [.var 1 []]]
    | .gab => [.app Y.odhFn [.var 2 [], .var 0 [], .var 1 []]]

/-- **The ideal side**: the exponents `0` and `1` and the key `3`, and the oracles returning
`pub(x)`, `pub(y)` and `emb(r)`. -/
def prfOdhIdealSide : Side S DHVar where
  keys := [(0, Y.xTy), (1, Y.xTy), (3, Y.kTy)]
  args := prfOdhArgs
  res
    | .ga => [.app Y.pubFn [.var 0 []]]
    | .gb => [.app Y.pubFn [.var 1 []]]
    | .gab => [.app Y.embFn [.var 3 []]]

/-- The one-shot real game at the label type `mTy`. -/
def prfOdhReal (mTy : S.Ty) : Game S (slotIface S DHVar fun _ => 1) :=
  (prfOdhRealSide Y).game prfOdhOps (prfOdhArgTy mTy)

/-- The one-shot ideal game at the label type `mTy`. -/
def prfOdhIdeal (mTy : S.Ty) : Game S (slotIface S DHVar fun _ => 1) :=
  (prfOdhIdealSide Y).game prfOdhOps (prfOdhArgTy mTy)

/-- The query of the oracle game asked for a call: `ga` and `gb` as the public values and `gab`
as the challenge at the decoded label of its first argument. -/
def prfOdhQ (d : DHVar × List (Val S)) : OdhQuery P M :=
  match d.1 with
  | .ga => .gu
  | .gb => .gv
  | .gab => .chal (Y.mOf (d.2.getD 0 S.dfltVal))

/-- The answer of a call read from an answer of the oracle game: the encoding of a group element
or of a key, and no value at a refusal. -/
def prfOdhA : OdhAns P K → List (Val S)
  | .pt p => [Y.pVal p]
  | .key k => [Y.kVal k]
  | .refused => []

/-- **The reduction to the oracle game of the public values**: each call is asked as its query
of `odhGame` and each answer is read as its encoding. -/
def prfOdhRed (B : OracleAdv (DHVar × List (Val S)) (List (Val S)) Bool) :
    OracleAdv (OdhQuery P M) (OdhAns P K) Bool :=
  OracleAdv.mapQueryAnswer (prfOdhQ Y) (prfOdhA Y) B

/-- **The stateless oracle of the bit `b`** at the exponents `κ.1` and the key `κ.2`: the public
values, and at `gab` the key of the decoded label (`b = true`) or `κ.2` (`b = false`). -/
noncomputable def prfOdhOrc (b : Bool) (κ : (X × X) × K) :
    Unit → DHVar × List (Val S) → PMF (List (Val S) × Unit) :=
  fun _ d => PMF.pure (prfOdhA Y (match d.1 with
    | .ga => .pt (pub κ.1.1)
    | .gb => .pt (pub κ.1.2)
    | .gab => .key (if b then odh κ.1.1 (pub κ.1.2) (Y.mOf (d.2.getD 0 S.dfltVal)) else κ.2)), ())

/-- The cost of a call: `1` at the challenge, `0` elsewhere. -/
def gabCost (d : DHVar × List (Val S)) : ℕ := if d.1 = .gab then 1 else 0

/-- **The stateless oracle runs as the oracle game.** Against an adversary with at most `n ≤ 1`
calls of `gab`, from a state before the challenge when `n = 1`, the stateless oracle of the bit
`b` answers as `odhOracle` of `b` under the reduction. -/
theorem run_prfOdhOrc [DecidableEq P] [DecidableEq M] (b : Bool) (κ : (X × X) × K) :
    ∀ (B : OracleAdv (DHVar × List (Val S)) (List (Val S)) Bool) (n : ℕ) (s : Option M × Bool),
      n ≤ 1 → B.IsQueryBoundBy gabCost n → (n = 1 → s = (none, false)) →
        (OracleAdv.run (prfOdhOrc Y b κ) B ()).map Prod.fst =
          (OracleAdv.run (odhOracle pub odh b κ) (prfOdhRed Y B) s).map Prod.fst := by
  intro B
  induction B with
  | ret a =>
    intro n s _ _ _
    simp [prfOdhRed, OracleAdv.mapQueryAnswer, OracleAdv.run, PMF.pure_map]
  | rand p k ih =>
    intro n s hn hB hs
    simp only [prfOdhRed, OracleAdv.mapQueryAnswer, OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun x => ih x n s hn (hB x) hs)
  | query d k ih =>
    intro n s hn hB hs
    obtain ⟨o, vs⟩ := d
    cases o with
    | ga =>
      simp only [prfOdhRed, OracleAdv.mapQueryAnswer, OracleAdv.run_query, prfOdhOrc, prfOdhQ,
        odhOracle, PMF.pure_bind]
      exact ih _ n s hn (by simpa [gabCost] using hB.2 _) hs
    | gb =>
      simp only [prfOdhRed, OracleAdv.mapQueryAnswer, OracleAdv.run_query, prfOdhOrc, prfOdhQ,
        odhOracle, PMF.pure_bind]
      exact ih _ n s hn (by simpa [gabCost] using hB.2 _) hs
    | gab =>
      have h1 : n = 1 := by have := hB.1; simp [gabCost] at this; omega
      subst h1
      obtain rfl := hs rfl
      simp only [prfOdhRed, OracleAdv.mapQueryAnswer, OracleAdv.run_query, prfOdhOrc, prfOdhQ,
        odhOracle, snPrfOdhOracle, PMF.pure_bind]
      exact ih _ 0 _ (by omega) (by simpa [gabCost] using hB.2 _) (by simp)

/-- The real side satisfies the side conditions of its package. -/
theorem prfOdhRealSide_toPkgOk : (prfOdhRealSide Y).toPkgOk prfOdhOps = true := by
  simp [Side.toPkgOk, prfOdhRealSide, prfOdhOps, prfOdhArgs, Side.keyVars, Exp.simpleInList,
    Exp.simpleIn]

/-- The ideal side satisfies the side conditions of its package. -/
theorem prfOdhIdealSide_toPkgOk : (prfOdhIdealSide Y).toPkgOk prfOdhOps = true := by
  simp [Side.toPkgOk, prfOdhIdealSide, prfOdhOps, prfOdhArgs, Side.keyVars, Exp.simpleInList,
    Exp.simpleIn]

/-- The answer of the real side is the answer of the stateless oracle of `true`, at any key. -/
theorem prfOdhRealSide_answer (v₀ v₁ : S.Car Y.xTy) (r : K) (o : DHVar) (vs : List (Val S)) :
    PMF.pure ((prfOdhRealSide Y).answer [⟨Y.xTy, v₀⟩, ⟨Y.xTy, v₁⟩] o vs, ()) =
      prfOdhOrc Y true ((Y.xOf ⟨Y.xTy, v₀⟩, Y.xOf ⟨Y.xTy, v₁⟩), r) () (o, vs) := by
  cases o <;> rcases vs with _ | ⟨a, vs⟩ <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, prfOdhRealSide, prfOdhArgs, Mem.write,
      Mem.env, Exp.evalList, Exp.eval, Mem.empty, prfOdhOrc, prfOdhA, Y.interp_pub, Y.interp_odh]

/-- The answer of the ideal side is the answer of the stateless oracle of `false`. -/
theorem prfOdhIdealSide_answer (v₀ v₁ : S.Car Y.xTy) (u : S.Car Y.kTy) (o : DHVar)
    (vs : List (Val S)) :
    PMF.pure ((prfOdhIdealSide Y).answer [⟨Y.xTy, v₀⟩, ⟨Y.xTy, v₁⟩, ⟨Y.kTy, u⟩] o vs, ()) =
      prfOdhOrc Y false ((Y.xOf ⟨Y.xTy, v₀⟩, Y.xOf ⟨Y.xTy, v₁⟩), Y.kOf ⟨Y.kTy, u⟩) ()
        (o, vs) := by
  cases o <;> rcases vs with _ | ⟨a, vs⟩ <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, prfOdhIdealSide, prfOdhArgs, Mem.write,
      Mem.env, Exp.evalList, Exp.eval, Mem.empty, prfOdhOrc, prfOdhA, Y.interp_pub, Y.interp_emb]

variable (mTy : S.Ty) (nq : DHVar → ParamId)

/-- **The replication of the real game is the real oracle game** at grades with at most one call
of `gab`. -/
theorem accept_prfOdhReal [DecidableEq P] [DecidableEq M] (q : DHVar → ℕ) (hq : q .gab ≤ 1)
    (ρ : ParamVal) (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S))
    (B : OracleAdv (DHVar × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    (((prfOdhReal Y mTy).reuse q 0 nq).repl ρ dflt).accept B =
      (odhGame pub odh true).accept (prfOdhRed Y B) := by
  have hg : B.IsQueryBoundBy gabCost (q .gab) := hB .gab
  rw [prfOdhReal, Side.reuse_game, Side.accept_toPkg _ prfOdhOps _ _ q ρ hρ mem_prfOdhOps
    (prfOdhRealSide_toPkgOk Y) dflt B hB]
  simp only [KeyedGame.accept, Side.keyed, odhGame]
  rw [show (prfOdhRealSide Y).keys = [(0, Y.xTy), (1, Y.xTy)] from rfl]
  simp only [keyListDist, PMF.uniform_prod_eq_bind, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
    PMF.pure_map, PMF.pure_bind]
  simp only [Function.comp_apply, PMF.bind_map]
  obtain ⟨r₀⟩ := ‹Nonempty K›
  have hR : ∀ (a a₁ : X) (k : K), PMF.map Prod.fst (OracleAdv.run (odhOracle pub odh true
      ((a, a₁), k)) (prfOdhRed Y B) (none, false)) =
        PMF.map Prod.fst (OracleAdv.run (prfOdhOrc Y true ((a, a₁), r₀)) B ()) := by
    intro a a₁ k
    rw [← run_prfOdhOrc Y true _ B (q .gab) _ hq hg (fun _ => rfl)]
    rfl
  simp only [Function.comp_def, hR, PMF.bind_const]
  rw [← Y.dist_x, PMF.bind_map]
  congr 2
  funext v₀
  simp only [Function.comp_apply]
  rw [PMF.bind_map]
  congr 1
  funext v₁
  simp only [Function.comp_apply]
  congr 2
  funext u e
  exact prfOdhRealSide_answer Y v₀ v₁ r₀ e.1 e.2

/-- **The replication of the ideal game is the ideal oracle game** at grades with at most one
call of `gab`. -/
theorem accept_prfOdhIdeal [DecidableEq P] [DecidableEq M] (q : DHVar → ℕ) (hq : q .gab ≤ 1)
    (ρ : ParamVal) (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S))
    (B : OracleAdv (DHVar × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    (((prfOdhIdeal Y mTy).reuse q 0 nq).repl ρ dflt).accept B =
      (odhGame pub odh false).accept (prfOdhRed Y B) := by
  have hg : B.IsQueryBoundBy gabCost (q .gab) := hB .gab
  rw [prfOdhIdeal, Side.reuse_game, Side.accept_toPkg _ prfOdhOps _ _ q ρ hρ mem_prfOdhOps
    (prfOdhIdealSide_toPkgOk Y) dflt B hB]
  simp only [KeyedGame.accept, Side.keyed, odhGame]
  rw [show (prfOdhIdealSide Y).keys = [(0, Y.xTy), (1, Y.xTy), (3, Y.kTy)] from rfl]
  simp only [keyListDist, PMF.uniform_prod_eq_bind, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
    PMF.pure_map, PMF.pure_bind]
  simp only [Function.comp_apply, PMF.bind_map]
  have hR : ∀ κ : (X × X) × K, PMF.map Prod.fst (OracleAdv.run (odhOracle pub odh false κ)
      (prfOdhRed Y B) (none, false)) =
        PMF.map Prod.fst (OracleAdv.run (prfOdhOrc Y false κ) B ()) := fun κ =>
    (run_prfOdhOrc Y false κ B (q .gab) _ hq hg (fun _ => rfl)).symm
  simp only [Function.comp_def, hR]
  rw [← Y.dist_x, PMF.bind_map]
  congr 2
  funext v₀
  simp only [Function.comp_apply]
  rw [PMF.bind_map]
  congr 1
  funext v₁
  simp only [Function.comp_apply]
  rw [← Y.dist_k, PMF.bind_map]
  congr 1
  funext u
  simp only [Function.comp_apply]
  congr 2
  funext w e
  exact prfOdhIdealSide_answer Y v₀ v₁ u e.1 e.2

/-- **The advantage of the PRF-ODH game of the library.** Against every adversary within a grade
with at most one call of `gab`, admitted by the replication parameters, the advantage between
the replications of `prfOdhReal` and `prfOdhIdeal` is the snPRF-ODH advantage of `snPrfOdhRed`
of the reduction `prfOdhRed`. -/
theorem prfOdh_adv [DecidableEq P] [DecidableEq M] (q : DHVar → ℕ) (hq : q .gab ≤ 1)
    (ρ : ParamVal) (hρ : ∀ o, q o ≤ ρ (nq o))
    (dflt : List (Val S)) (B : OracleAdv (DHVar × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage (((prfOdhReal Y mTy).reuse q 0 nq).repl ρ dflt)
      (((prfOdhIdeal Y mTy).reuse q 0 nq).repl ρ dflt) B =
        snPrfOdhAdvantage pub odh fun pu pv => snPrfOdhRed pu pv (prfOdhRed Y B) := by
  rw [KeyedGame.advantage, accept_prfOdhReal Y mTy nq q hq ρ hρ dflt B hB,
    accept_prfOdhIdeal Y mTy nq q hq ρ hρ dflt B hB, ← advantage_odhGame]
  rfl

/-- **The PRF-ODH equivalence of the library**: the replications of `prfOdhReal` and
`prfOdhIdeal` at the label type `mTy` with the injective replication parameters `nq`, and the
bound the snPRF-ODH advantage of the reduction at the grades with at most one call of `gab`, `1`
above. -/
noncomputable def prfOdhLib [DecidableEq P] [DecidableEq M] (hnq : Function.Injective nq)
    (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (prfOdhArgTy mTy) (fun o : DHVar => if o = .gab then [Y.kTy] else [Y.pTy])
    (prfOdhReal Y mTy) (prfOdhIdeal Y mTy) 0 nq hnq dflt
    (fun _ => rfl) (fun o => by cases o <;> rfl) (fun _ => rfl) (fun o => by cases o <;> rfl)
    (fun (q : DHVar → ℕ) B => if q DHVar.gab ≤ 1 then
      snPrfOdhAdvantage pub odh (fun pu pv => snPrfOdhRed pu pv (prfOdhRed Y B)) else 1)
    (fun B q q' hqq' => by
      dsimp only
      split_ifs with h1 h2 h2
      · exact le_rfl
      · rw [← advantage_odhGame]; exact KeyedGame.advantage_le_one _ _ _
      · exact absurd ((hqq' DHVar.gab).trans h2) h1
      · exact le_rfl)
    fun q ρ hρ B hB => by
      dsimp only
      split_ifs with h1
      · exact (prfOdh_adv Y mTy nq q h1 ρ (fun o => (hρ o).ge) dflt B hB).le
      · exact KeyedGame.advantage_le_one _ _ _

/-- **The bound of the PRF-ODH equivalence** at a grade with at most one call of `gab` is the
snPRF-ODH advantage of the reduction. -/
theorem prfOdhLib_bound [DecidableEq P] [DecidableEq M] (hnq : Function.Injective nq)
    (dflt : List (Val S)) (q : DHVar → ℕ)
    (hq : q .gab ≤ 1) (B : OracleAdv (DHVar × List (Val S)) (List (Val S)) Bool) :
    (prfOdhLib Y mTy nq hnq dflt).bound q B =
      snPrfOdhAdvantage pub odh fun pu pv => snPrfOdhRed pu pv (prfOdhRed Y B) := by
  change (if q DHVar.gab ≤ 1 then
    snPrfOdhAdvantage pub odh (fun pu pv => snPrfOdhRed pu pv (prfOdhRed Y B)) else 1) = _
  exact ite_eq_left_of_eq_true _ _ (eq_true hq)

end CatCrypt.GameLang.Lib

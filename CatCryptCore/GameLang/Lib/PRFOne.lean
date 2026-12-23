/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.PRF
public import CatCryptCore.GameLang.Lib.XOR
/-!
# The PRF game of the library for one call

The PRF assumption of a keyed function `F : K → Off × D → R` at grades with at most one call of
`hash`, as an equivalence of stateless sides. The real side is the real side `prfSide` of the
PRF game (`Lib/PRF.lean`); the ideal side draws the answer once, with no table of a random
function:

```
prfReal:      k <-R kTy;  hash(i, x) := return enc(f(k, i, x))
prfOneIdeal:  r <-R rTy;  hash(i, x) := return enc(r)
```

A stateless ideal side answers the same `r` at every call, so the sides are close only at grades
with at most one call of `hash`. There the lazily sampled random function answers its one query
by a uniform draw (`run_prfOneOrc_one`), and the advantage between the replications is the PRF
advantage of `F` against the reduction `prfRed` of `Lib/PRF.lean` (`prfOne_adv`). The bodies of
both sides read no cell and no table, so the library is free of `find` and `get`.

## Main definitions

* `prfOneIdealSide`, `prfOneIdeal` — the ideal side and its one-shot game.
* `prfOneOrc` — the stateless oracle answering the encoding of a fixed answer.
* `prfOneLib` — the PRF equivalence of the library at one call, with the bound the PRF advantage
  at grades with at most one call and `1` above.

## Main results

* `run_prfOneOrc_zero`, `run_prfOneOrc_one` — against an adversary with no call, the stateless
  oracle runs as the random function; with at most one call, it does so after a uniform draw of
  the answer.
* `accept_prfOneIdeal` — the replication of the ideal game is the random-function game.
* `prfOne_adv` — the advantage between the replications is the PRF advantage at `prfRed`.
* `prfOneLib_bound` — the bound of `prfOneLib` at a grade with at most one call.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.SquirrelLogic
open scoped ENNReal

variable {S : CvSig} {Off D R K : Type} [DecidableEq Off] [DecidableEq D] [Fintype R]
  [Nonempty R] [Fintype K] [Nonempty K]

variable {F : K → Off × D → R} (Y : PrfSyms S Off D R K F)

/-- **The ideal side at one call**: the answer `3` drawn from the answer type, and the operation
`hash(0, 1)` returning `enc(r)`. -/
def prfOneIdealSide : Side S Unit where
  keys := [(3, Y.rTy)]
  args _ := [0, 1]
  res _ := [.app Y.encFn [.var 3 []]]

/-- **The one-shot ideal game at one call**: the one-shot game of `prfOneIdealSide`. -/
def prfOneIdeal : Game S (slotIface S Unit fun _ => 1) :=
  (prfOneIdealSide Y).game [()] (prfArgTy Y)

/-- The ideal side satisfies the side conditions of its package. -/
theorem prfOneIdealSide_toPkgOk : (prfOneIdealSide Y).toPkgOk [()] = true := by
  simp [Side.toPkgOk, prfOneIdealSide, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- The answer of the ideal side at an answer value: the encoding of the decoded answer. -/
theorem prfOneIdealSide_answer (v : S.Car Y.rTy) (vs : List (Val S)) :
    (prfOneIdealSide Y).answer [⟨Y.rTy, v⟩] () vs = [Y.encVal (Y.rOf ⟨Y.rTy, v⟩)] := by
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, prfOneIdealSide, Mem.write, Mem.env,
      Exp.evalList, Exp.eval, Mem.empty, Y.interp_enc]

/-- The key values of the ideal side: one value of the answer type. -/
theorem keyListDist_prfOneIdealSide :
    keyListDist (prfOneIdealSide Y).keys = (S.dist Y.rTy).map fun v => [⟨Y.rTy, v⟩] := by
  simp only [prfOneIdealSide, keyListDist, PMF.map, PMF.pure_bind]
  rfl

/-- The cost of a call of `hash` in the slot bound: `1` at every call. -/
def prfOneCost (d : Unit × List (Val S)) : ℕ := if d.1 = () then 1 else 0

/-- **The stateless oracle of a fixed answer** `r`: every call is answered by the encoding of
`r`. -/
noncomputable def prfOneOrc (r : R) : Unit → Unit × List (Val S) → PMF (List (Val S) × Unit) :=
  fun _ _ => PMF.pure (rfEncA Y.toRfSyms r, ())

/-- **No call: the stateless oracle runs as the random function.** Against an adversary with no
call of `hash`, the stateless oracle of any answer runs as the random function from any table
under the reduction `prfRed`. -/
theorem run_prfOneOrc_zero (r : R) :
    ∀ (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) (T : List ((Off × D) × R)),
      B.IsQueryBoundBy prfOneCost 0 →
        (OracleAdv.run (prfOneOrc Y r) B ()).map Prod.fst =
          (OracleAdv.run rfOracle (prfRed Y B) T).map Prod.fst := by
  intro B
  induction B with
  | ret a =>
    intro T _
    simp [prfRed, OracleAdv.mapQueryAnswer, OracleAdv.run, PMF.pure_map]
  | rand p k ih =>
    intro T hB
    simp only [prfRed, OracleAdv.mapQueryAnswer, OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun x => ih x T (hB x))
  | query d k _ =>
    intro T hB
    exact absurd hB.1 (by simp [prfOneCost])

/-- **One call: a uniform answer runs as the random function.** Against an adversary with at
most one call of `hash`, the stateless oracle of a uniform answer runs as the random function
from the empty table under the reduction `prfRed`. -/
theorem run_prfOneOrc_one :
    ∀ B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool,
      B.IsQueryBoundBy prfOneCost 1 →
        (PMF.uniformFintype R).bind (fun r => (OracleAdv.run (prfOneOrc Y r) B ()).map
          Prod.fst) = (OracleAdv.run rfOracle (prfRed Y B) []).map Prod.fst := by
  intro B
  induction B with
  | ret a =>
    intro _
    simp [prfRed, OracleAdv.mapQueryAnswer, OracleAdv.run, PMF.pure_map]
  | rand p k ih =>
    intro hB
    simp only [prfRed, OracleAdv.mapQueryAnswer, OracleAdv.run_rand, PMF.map_bind]
    rw [PMF.bind_comm]
    exact congrArg _ (funext fun x => ih x (hB x))
  | query d k _ =>
    intro hB
    have h0 : ∀ r : R, (k (rfEncA Y.toRfSyms r)).IsQueryBoundBy prfOneCost 0 := fun r => by
      simpa [prfOneCost] using hB.2 (rfEncA Y.toRfSyms r)
    simp only [prfRed, OracleAdv.mapQueryAnswer, OracleAdv.run_query, prfOneOrc, PMF.pure_bind,
      rfOracle, List.lookup, PMF.map_bind, PMF.bind_map]
    exact congrArg _ (funext fun r => run_prfOneOrc_zero Y r _ _ (h0 r))

variable (nq : ParamId)

/-- **The replication of the ideal game is the random-function game** at grades with at most one
call of `hash`: it accepts as the lazily sampled random function accepts the reduction
`prfRed`. -/
theorem accept_prfOneIdeal (q : Unit → ℕ) (hq : q () ≤ 1) (ρ : ParamVal) (hρ : q () ≤ ρ nq)
    (dflt : List (Val S)) (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    (((prfOneIdeal Y).reuse q 0 fun _ => nq).repl ρ dflt).accept B =
      (rfKeyedGame (Off × D) R).accept (prfRed Y B) := by
  have h1 : B.IsQueryBoundBy prfOneCost 1 := (hB ()).mono hq
  rw [prfOneIdeal, Side.reuse_game, Side.accept_toPkg _ [()] _ _ q ρ (fun _ => hρ)
    (fun _ => List.mem_singleton.2 rfl) (prfOneIdealSide_toPkgOk Y) dflt B hB]
  simp only [KeyedGame.accept, PMF.pure_bind]
  rw [← run_prfOneOrc_one Y B h1]
  rw [keyListDist_prfOneIdealSide, ← Y.dist_r, PMF.bind_map, PMF.bind_map]
  congr 2
  funext v
  simp only [Function.comp_apply]
  congr 2
  funext s e
  rw [prfOneIdealSide_answer]
  rfl

/-- **The advantage of the PRF game of the library at one call.** Against every adversary with
at most one call of `hash`, admitted by the replication parameter, the advantage between the
replications of `prfReal` and `prfOneIdeal` is the PRF advantage of `F` against the reduction
`prfRed`. -/
theorem prfOne_adv (q : Unit → ℕ) (hq : q () ≤ 1) (ρ : ParamVal) (hρ : q () ≤ ρ nq)
    (dflt : List (Val S)) (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage (((prfReal Y).reuse q 0 fun _ => nq).repl ρ dflt)
      (((prfOneIdeal Y).reuse q 0 fun _ => nq).repl ρ dflt) B =
        PRF_q_Advantage F (prfRed Y B) := by
  rw [KeyedGame.advantage, accept_prfReal Y nq q ρ hρ dflt B hB,
    accept_prfOneIdeal Y nq q hq ρ hρ dflt B hB, ← advantage_prfKeyedGame]
  rfl

/-- The replication of the ideal game at one call passes the side conditions. -/
theorem prfOneIdeal_reuse_sideOk (q : Unit → ℕ) :
    ((prfOneIdeal Y).reuse q 0 fun _ => nq).sideOk (fun _ => nq) = true := by
  simp [Pkg.sideOk, Pkg.reuse, OSet.reuse, prfOneIdeal, Side.game, Side.oneShot,
    prfOneIdealSide, Side.argDecl, Side.retTerms, argSubst, OSet.sideOk, OSet.sideDecls,
    Body.idxCur, Body.readsIn, Body.cellsIn, Body.cellIds, Body.defs, Exp.substList, Exp.subst,
    Exp.idxCurList, Exp.idxCur, Exp.readsInList, Exp.readsIn, Exp.cellIdsList, Exp.cellIds,
    List.lookup]

/-- **The PRF equivalence of the library at one call**: the replications of `prfReal` and
`prfOneIdeal` with the replication parameter `nq`, and the bound the PRF advantage of `F` at the
reduction `prfRed` at the grades with at most one call of `hash`, `1` above. -/
noncomputable def prfOneLib (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (prfArgTy Y) (fun _ => [Y.rTy]) (prfReal Y) (prfOneIdeal Y) 0 (fun _ => nq)
    (fun _ _ _ => rfl) dflt (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun q B => if q () ≤ 1 then PRF_q_Advantage F (prfRed Y B) else 1)
    (fun B q q' hqq' => by
      dsimp only
      split_ifs with h1 h2 h2
      · exact le_rfl
      · rw [← advantage_prfKeyedGame]; exact KeyedGame.advantage_le_one _ _ _
      · exact absurd ((hqq' ()).trans h2) h1
      · exact le_rfl)
    fun q ρ hρ B hB => by
      dsimp only
      split_ifs with h1
      · exact (prfOne_adv Y nq q h1 ρ (hρ ()).ge dflt B hB).le
      · exact KeyedGame.advantage_le_one _ _ _

/-- **The bound of the PRF equivalence at one call** at a grade with at most one call of `hash`
is the PRF advantage of `F` at the reduction `prfRed`. -/
theorem prfOneLib_bound (dflt : List (Val S)) (q : Unit → ℕ) (hq : q () ≤ 1)
    (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) :
    (prfOneLib Y nq dflt).bound q B = PRF_q_Advantage F (prfRed Y B) := by
  change (if q () ≤ 1 then PRF_q_Advantage F (prfRed Y B) else 1) = _
  exact ite_eq_left_of_eq_true _ _ (eq_true hq)

/-- A context with one call of `hash` on the terms `g()` and `h()`:
`7 <- hash(g(), h()); return(7)`. -/
def prfOneCtx {I : CvIface} (dflt : List (Val S)) (o : I.Orc) (g h : S.Fn) :
    CryptoCtx S (prfOneLib Y nq dflt) I where
  init := []
  cells := []
  oracles := .decl o [] (.call [7] () [.app g [], .app h []] (.ret [.var 7 []] 0))
  sites := []

/-- The `crypto` step at `prfOneLib` accepts the context of one call with the real side plugged
and returns it with the ideal side plugged. -/
example {I : CvIface} (dflt : List (Val S)) (o : I.Orc) (g h : S.Fn) :
    crypto (prfOneLib Y nq dflt) (prfOneCtx Y nq dflt o g h)
        ((prfOneCtx Y nq dflt o g h).plugPkg ((prfOneLib Y nq dflt).lhs 0)) =
      some ((prfOneCtx Y nq dflt o g h).plugPkg ((prfOneLib Y nq dflt).rhs 0)) :=
  crypto_eq_some rfl rfl rfl rfl (prfReal_reuse_sideOk Y nq 0) (prfOneIdeal_reuse_sideOk Y nq 0)
    rfl rfl

end CatCrypt.GameLang.Lib

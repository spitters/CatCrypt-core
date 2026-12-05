/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Equiv
public import CatCryptCore.GameLang.RandomFunction
public import CatCryptCore.Crypto.KeyedGames.PRF
/-!
# The PRF game of the library

The PRF assumption of a keyed function `F : K → Off × D → R` as an equivalence of side packages
through replication. A signature of the PRF (`PrfSyms`) extends the symbols of the random function
(`RfSyms`) by a key type, uniform under its decoding, and a symbol `f` interpreting `F`. The two
one-shot games have one oracle `hash(i, x)`:

```
prfReal:   k <-R kTy;  hash(i, x) := return enc(f(k, i, x))
prfIdeal:  cell 0 := empty;  hash(i, x) := the lazily sampled random function of the table in
           the cell 0 (`rfBody`)
```

Their replications are the package of the stateless side `prfSide` (`Side.toPkg`) and the package
of the random function `rfPkg`. Against every adversary within the grade, the advantage between
the replications is the PRF advantage of `F` against the reduction `prfRed`, which asks each call
`hash(i, x)` as the query `(i, x)` and reads the answer as its encoding (`prf_adv`); `prfLib` is
the equivalence, with that bound at every grade.

## Main results

* `PrfSyms`, `prfSide`, `prfReal`, `prfIdeal` — the signature, the real side and the one-shot
  games.
* `prfRed` — the reduction to the PRF game.
* `accept_prfReal`, `accept_prfIdeal` — the replications as the PRF games.
* `prf_adv` — the advantage between the replications is the PRF advantage at `prfRed`.
* `prfLib` — the PRF equivalence of the library.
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

/-- **The signature of a PRF** `F : K → Off × D → R`: the symbols of the random function on the
offsets `Off`, the arguments `D` and the answers `R`, a type of keys whose default distribution
is uniform under the decoding `kOf`, and a symbol `f` whose value decodes to `F` of the decoded
key, offset and argument. -/
structure PrfSyms (S : CvSig) (Off D R K : Type) [DecidableEq Off] [DecidableEq D] [Fintype R]
    [Nonempty R] [Fintype K] [Nonempty K] (F : K → Off × D → R) extends RfSyms S Off D R where
  /-- The type of keys. -/
  kTy : S.Ty
  /-- The key of a value. -/
  kOf : Val S → K
  /-- Keys are drawn uniformly. -/
  dist_k : (S.dist kTy).map (fun v => kOf ⟨kTy, v⟩) = PMF.uniformFintype K
  /-- The symbol of the keyed function. -/
  fFn : S.Fn
  /-- `f(k, i, x)` is `F` of the decoded key, offset and argument. -/
  interp_f : ∀ k i x, rOf (S.interp fFn [k, i, x]) = F (kOf k) (offOf i, dOf x)

variable {F : K → Off × D → R} (Y : PrfSyms S Off D R K F)

/-- The argument types of `hash`: an offset and an argument. -/
abbrev prfArgTy (_ : Unit) : List S.Ty := [Y.offTy, Y.dTy]

/-- **The real side**: the key `2` and the operation `hash(0, 1)` returning `enc(f(k, i, x))`. -/
def prfSide : Side S Unit where
  keys := [(2, Y.kTy)]
  args _ := [0, 1]
  res _ := [.app Y.encFn [.app Y.fFn [.var 2 [], .var 0 [], .var 1 []]]]

/-- **The one-shot real game**: the one-shot game of `prfSide` (`Side.game`), whose oracle `hash`
reads its arguments at the call index `0`. -/
def prfReal : Game S (slotIface S Unit fun _ => 1) := (prfSide Y).game [()] (prfArgTy Y)

/-- **The one-shot ideal game**: the table of the random function in the cell `0` and the oracle
`hash` of the random function. -/
def prfIdeal : Game S (slotIface S Unit fun _ => 1) where
  init := []
  cells := [(0, Y.tabTy, .app Y.emptyFn [])]
  oracles := .decl () (rfArgs Y.toRfSyms) (rfBody Y.toRfSyms)
  sites := []

/-- **The reduction to the PRF game**: each call `hash(vs)` is asked as the query `rfDec vs` and
each answer `r` is read as its encoding. -/
noncomputable def prfRed (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) :
    OracleAdv (Off × D) R Bool :=
  OracleAdv.mapQueryAnswer (rfDec Y.toRfSyms) (rfEncA Y.toRfSyms) B

/-- The real side satisfies the side conditions of its package. -/
theorem prfSide_toPkgOk : (prfSide Y).toPkgOk [()] = true := by
  simp [Side.toPkgOk, prfSide, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- The answer of the real side at a key value: the encoding of `F` at the decoded key and the
decoded call. -/
theorem prfSide_answer (v : S.Car Y.kTy) (vs : List (Val S)) :
    (prfSide Y).answer [⟨Y.kTy, v⟩] () vs =
      [Y.encVal (F (Y.kOf ⟨Y.kTy, v⟩) (rfDec Y.toRfSyms ((), vs)))] := by
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, prfSide, Mem.write, Mem.env, Exp.evalList,
      Exp.eval, Mem.empty, rfDec, Y.interp_enc, Y.interp_f]

/-- The key values of the real side: one value of the key type. -/
theorem keyListDist_prfSide :
    keyListDist (prfSide Y).keys = (S.dist Y.kTy).map fun v => [⟨Y.kTy, v⟩] := by
  simp only [prfSide, keyListDist, PMF.map, PMF.pure_bind]
  rfl

variable (nq : ParamId)

/-- **The replication of the real game is the real PRF game.** Against every adversary within a
grade admitted by the replication parameter, the replication of `prfReal` accepts as the real PRF
game of `F` accepts the reduction `prfRed`. -/
theorem accept_prfReal (q : Unit → ℕ) (ρ : ParamVal) (hρ : q () ≤ ρ nq) (dflt : List (Val S))
    (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    (((prfReal Y).reuse q 0 fun _ => nq).repl ρ dflt).accept B =
      (prfKeyedGame F).accept (prfRed Y B) := by
  rw [prfReal, Side.reuse_game, Side.accept_toPkg _ [()] _ _ q ρ (fun _ => hρ)
    (fun _ => List.mem_singleton.2 rfl) (prfSide_toPkgOk Y) dflt B hB]
  simp only [KeyedGame.accept, Side.keyed, keyListDist_prfSide, PMF.bind_map, prfRed,
    OracleAdv.run_mapQueryAnswer]
  rw [← Y.dist_k, PMF.bind_map]
  congr 2
  funext v
  simp only [Function.comp_apply]
  congr 2
  funext s e
  rw [prfSide_answer]
  simp only [keyedOracle, rfEncA, PMF.pure_map]

/-- **The replication of the ideal game is the random-function game.** Against every adversary
within a grade admitted by the replication parameter, the replication of `prfIdeal` accepts as
the lazily sampled random function accepts the reduction `prfRed`. -/
theorem accept_prfIdeal (q : Unit → ℕ) (ρ : ParamVal) (hρ : q () ≤ ρ nq) (dflt : List (Val S))
    (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    (((prfIdeal Y).reuse q 0 fun _ => nq).repl ρ dflt).accept B =
      (rfKeyedGame (Off × D) R).accept (prfRed Y B) := by
  change ((rfPkg Y.toRfSyms nq q).repl ρ dflt).accept B = _
  rw [accept_rfPkg_of_isSlotBound Y.toRfSyms hρ dflt B hB]
  simp [KeyedGame.accept, rfKeyedGame, prfRed]

/-- **The advantage of the PRF game of the library.** Against every adversary within a grade
admitted by the replication parameter, the advantage between the replications of `prfReal` and
`prfIdeal` is the PRF advantage of `F` against the reduction `prfRed`. -/
theorem prf_adv (q : Unit → ℕ) (ρ : ParamVal) (hρ : q () ≤ ρ nq) (dflt : List (Val S))
    (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage (((prfReal Y).reuse q 0 fun _ => nq).repl ρ dflt)
      (((prfIdeal Y).reuse q 0 fun _ => nq).repl ρ dflt) B = PRF_q_Advantage F (prfRed Y B) := by
  rw [KeyedGame.advantage, accept_prfReal Y nq q ρ hρ dflt B hB,
    accept_prfIdeal Y nq q ρ hρ dflt B hB, ← advantage_prfKeyedGame]
  rfl

/-- The replication of the real game passes the side conditions. -/
theorem prfReal_reuse_sideOk (q : Unit → ℕ) :
    ((prfReal Y).reuse q 0 fun _ => nq).sideOk (fun _ => nq) = true := by
  simp [Pkg.sideOk, Pkg.reuse, OSet.reuse, prfReal, Side.game, Side.oneShot, prfSide,
    Side.argDecl, Side.retTerms,
    argSubst, OSet.sideOk, OSet.sideDecls, Body.idxCur, Body.readsIn, Body.cellsIn, Body.cellIds,
    Body.defs, Exp.substList, Exp.subst, Exp.idxCurList, Exp.idxCur, Exp.readsInList,
    Exp.readsIn, Exp.cellIdsList, Exp.cellIds, List.lookup]

/-- The replication of the ideal game passes the side conditions. -/
theorem prfIdeal_reuse_sideOk (q : Unit → ℕ) :
    ((prfIdeal Y).reuse q 0 fun _ => nq).sideOk (fun _ => nq) = true := by
  simp [Pkg.sideOk, Pkg.reuse, OSet.reuse, prfIdeal, rfBody, rfArgs, rfArg, OSet.sideOk,
    OSet.sideDecls, Body.idxCur, Body.readsIn, Body.cellsIn, Body.cellIds, Body.defs,
    Exp.idxCurList, Exp.idxCur, Exp.readsInList, Exp.readsIn, Exp.cellIdsList, Exp.cellIds]

/-- The advantage between the reusable readings of the PRF games at an adversary within the
grade is the PRF advantage at `prfRed`. -/
theorem prf_adv_reading (q : Unit → ℕ) (ρ : ParamVal) (hρ : ∀ o, ρ nq = q o)
    (dflt : List (Val S)) (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage (((prfReal Y).reuse q 0 fun _ => nq).sideKeyed ρ dflt)
      (((prfIdeal Y).reuse q 0 fun _ => nq).sideKeyed ρ dflt) B =
        PRF_q_Advantage F (prfRed Y B) := by
  rw [KeyedGame.advantage, ← Pkg.accept_repl_sideKeyed ρ _ _ (prfReal_reuse_sideOk Y nq q) rfl hρ
      (fun _ => rfl) dflt B hB,
    ← Pkg.accept_repl_sideKeyed ρ _ _ (prfIdeal_reuse_sideOk Y nq q) rfl hρ (fun _ => rfl) dflt B
      hB]
  exact prf_adv Y nq q ρ (hρ ()).ge dflt B hB

/-- **The PRF equivalence of the library**: the replications of `prfReal` and `prfIdeal` with
the replication parameter `nq`, and the bound the PRF advantage of `F` at the reduction
`prfRed`, at every grade. -/
noncomputable def prfLib (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (prfArgTy Y) (fun _ => [Y.rTy]) (prfReal Y) (prfIdeal Y) 0 (fun _ => nq)
    (fun _ _ _ => rfl) dflt (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ B => PRF_q_Advantage F (prfRed Y B)) (fun _ => monotone_const)
    fun q ρ hρ B hB => (prf_adv Y nq q ρ (hρ ()).ge dflt B hB).le

end CatCrypt.GameLang.Lib

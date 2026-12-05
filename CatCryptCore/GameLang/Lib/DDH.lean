/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Equiv
public import CatCryptCore.Crypto.KeyedGames.DDH
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed
/-!
# The DDH game of the library

The decisional Diffie-Hellman assumption of a group given by exponentiation `pub`, the private
exponent `priv` and the shared value `ecdh`, as an equivalence of side packages through
replication. A signature of DDH (`DdhSyms`) has a type of exponents and a type of group elements,
each uniform under its decoding, the encoding of group elements as values, and the symbols of
`pub`, of the shared value and of the embedding of a group element. The two one-shot games are
the one-shot games of stateless sides (`Side.game`) with the three oracles `ga`, `gb`, `gab` of no
argument:

```
ddhReal:   x, y <-R xTy;      ga() := pub(x);  gb() := pub(y);  gab() := dh(x, y)
ddhIdeal:  x, y <-R xTy; w <-R wTy;  ga() := pub(x);  gb() := pub(y);  gab() := emb(w)
```

Against every adversary within the grade, the advantage between their replications is the DDH
advantage (`DDH_Advantage`) of the group of `expDDH` against the DDH adversary of the reduction
`ddhRed`, which asks each call as the query of its oracle and reads the answer as its encoding
(`ddh_adv`); `ddhLib` is the equivalence.

## Main results

* `DdhSyms`, `ddhRealSide`, `ddhIdealSide`, `ddhReal`, `ddhIdeal` — the signature, the sides and
  the one-shot games.
* `ddhRed` — the reduction to the DDH oracle games.
* `accept_ddhReal`, `accept_ddhIdeal` — the replications as the DDH oracle games.
* `ddh_adv` — the advantage between the replications is the DDH advantage.
* `ddhLib` — the DDH equivalence of the library.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.SquirrelLogic
open CatCrypt.Crypto.Assumptions
open scoped ENNReal

variable {S : CvSig} {X W : Type} [Fintype X] [Nonempty X] [SampleableType W]

/-- **The signature of DDH** for the exponentiation `pub`, the private exponent `priv` and the
shared value `ecdh`: a type of exponents and a type of group elements whose default
distributions are uniform under their decodings, the encoding of group elements, and the symbols
`pub(x)`, `dh(x, y)` and `emb(w)`. -/
structure DdhSyms (S : CvSig) (X W : Type) [Fintype X] [Nonempty X] [SampleableType W]
    (priv pub : X → W) (ecdh : W → W → W) where
  /-- The type of exponents. -/
  xTy : S.Ty
  /-- The exponent of a value. -/
  xOf : Val S → X
  /-- Exponents are drawn uniformly. -/
  dist_x : (S.dist xTy).map (fun v => xOf ⟨xTy, v⟩) = PMF.uniformFintype X
  /-- The type of group elements. -/
  wTy : S.Ty
  /-- The group element of a value. -/
  wOf : Val S → W
  /-- Group elements are drawn uniformly. -/
  dist_w : (S.dist wTy).map (fun v => wOf ⟨wTy, v⟩) = PMF.uniformFintype W
  /-- The encoding of group elements. -/
  wVal : W → Val S
  /-- The symbol of exponentiation of the generator. -/
  pubFn : S.Fn
  /-- The symbol of the shared value. -/
  dhFn : S.Fn
  /-- The symbol of the embedding of a group element. -/
  embFn : S.Fn
  /-- `pub(x)` encodes `pub` of the decoded exponent. -/
  interp_pub : ∀ x, S.interp pubFn [x] = wVal (pub (xOf x))
  /-- `dh(x, y)` encodes the shared value of the decoded exponents. -/
  interp_dh : ∀ x y, S.interp dhFn [x, y] = wVal (ecdh (priv (xOf x)) (pub (xOf y)))
  /-- `emb(w)` encodes the decoded group element. -/
  interp_emb : ∀ w, S.interp embFn [w] = wVal (wOf w)

variable {priv pub : X → W} {ecdh : W → W → W} (Y : DdhSyms S X W priv pub ecdh)

/-- The three oracles of DDH. -/
def ddhOps : List DHVar := [.ga, .gb, .gab]

/-- The oracles of DDH have no argument. -/
abbrev ddhArgTy (_ : DHVar) : List S.Ty := []

/-- Every oracle of DDH is listed. -/
theorem mem_ddhOps (o : DHVar) : o ∈ ddhOps := by cases o <;> simp [ddhOps]

/-- **The real side**: the exponents `0` and `1`, and the oracles returning `pub(x)`, `pub(y)`
and `dh(x, y)`. -/
def ddhRealSide : Side S DHVar where
  keys := [(0, Y.xTy), (1, Y.xTy)]
  args _ := []
  res
    | .ga => [.app Y.pubFn [.var 0 []]]
    | .gb => [.app Y.pubFn [.var 1 []]]
    | .gab => [.app Y.dhFn [.var 0 [], .var 1 []]]

/-- **The ideal side**: the exponents `0` and `1` and the group element `2`, and the oracles
returning `pub(x)`, `pub(y)` and `emb(w)`. -/
def ddhIdealSide : Side S DHVar where
  keys := [(0, Y.xTy), (1, Y.xTy), (2, Y.wTy)]
  args _ := []
  res
    | .ga => [.app Y.pubFn [.var 0 []]]
    | .gb => [.app Y.pubFn [.var 1 []]]
    | .gab => [.app Y.embFn [.var 2 []]]

/-- The one-shot real game. -/
def ddhReal : Game S (slotIface S DHVar fun _ => 1) := (ddhRealSide Y).game ddhOps ddhArgTy

/-- The one-shot ideal game. -/
def ddhIdeal : Game S (slotIface S DHVar fun _ => 1) := (ddhIdealSide Y).game ddhOps ddhArgTy

/-- **The reduction to the DDH oracle games**: each call of an oracle is asked as the query of
the oracle and each answer `w` is read as its encoding. -/
noncomputable def ddhRed (B : OracleAdv (DHVar × List (Val S)) (List (Val S)) Bool) :
    OracleAdv DHVar W Bool :=
  OracleAdv.mapQueryAnswer Prod.fst (fun w => [Y.wVal w]) B

/-- The real side satisfies the side conditions of its package. -/
theorem ddhRealSide_toPkgOk : (ddhRealSide Y).toPkgOk ddhOps = true := by
  simp [Side.toPkgOk, ddhRealSide, ddhOps, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- The ideal side satisfies the side conditions of its package. -/
theorem ddhIdealSide_toPkgOk : (ddhIdealSide Y).toPkgOk ddhOps = true := by
  simp [Side.toPkgOk, ddhIdealSide, ddhOps, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- The answer of the real side: the encoding of the answer of the real triple. -/
theorem ddhRealSide_answer (v₀ v₁ : S.Car Y.xTy) (o : DHVar) (vs : List (Val S)) :
    (ddhRealSide Y).answer [⟨Y.xTy, v₀⟩, ⟨Y.xTy, v₁⟩] o vs =
      [Y.wVal (ddhAns (pub (Y.xOf ⟨Y.xTy, v₀⟩), pub (Y.xOf ⟨Y.xTy, v₁⟩),
        ecdh (priv (Y.xOf ⟨Y.xTy, v₀⟩)) (pub (Y.xOf ⟨Y.xTy, v₁⟩))) o)] := by
  cases o <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, ddhRealSide, Mem.write, Mem.env, Exp.evalList,
      Exp.eval, Mem.empty, ddhAns, Y.interp_pub, Y.interp_dh]

/-- The answer of the ideal side: the encoding of the answer of the ideal triple. -/
theorem ddhIdealSide_answer (v₀ v₁ : S.Car Y.xTy) (u : S.Car Y.wTy) (o : DHVar)
    (vs : List (Val S)) :
    (ddhIdealSide Y).answer [⟨Y.xTy, v₀⟩, ⟨Y.xTy, v₁⟩, ⟨Y.wTy, u⟩] o vs =
      [Y.wVal (ddhAns (pub (Y.xOf ⟨Y.xTy, v₀⟩), pub (Y.xOf ⟨Y.xTy, v₁⟩), Y.wOf ⟨Y.wTy, u⟩) o)] := by
  cases o <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, ddhIdealSide, Mem.write, Mem.env,
      Exp.evalList, Exp.eval, Mem.empty, ddhAns, Y.interp_pub, Y.interp_emb]

variable (nq : DHVar → ParamId)

/-- **The replication of the real game is the real DDH oracle game.** -/
theorem accept_ddhReal (q : DHVar → ℕ) (ρ : ParamVal) (hρ : ∀ o, q o ≤ ρ (nq o))
    (dflt : List (Val S)) (B : OracleAdv (DHVar × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    (((ddhReal Y).reuse q 0 nq).repl ρ dflt).accept B =
      (ddhRealGame priv pub ecdh).accept (ddhRed Y B) := by
  rw [ddhReal, Side.reuse_game, Side.accept_toPkg _ ddhOps _ _ q ρ hρ mem_ddhOps
    (ddhRealSide_toPkgOk Y) dflt B hB]
  simp only [KeyedGame.accept, Side.keyed, ddhRed, OracleAdv.run_mapQueryAnswer]
  rw [show (ddhRealSide Y).keys = [(0, Y.xTy), (1, Y.xTy)] from rfl]
  simp only [keyListDist, PMF.uniform_prod_eq_bind, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
    PMF.pure_map, PMF.pure_bind]
  rw [← Y.dist_x, PMF.bind_map]
  congr 2
  funext v₀
  simp only [Function.comp_apply, PMF.bind_map]
  congr 1
  funext v₁
  simp only [Function.comp_apply]
  congr 2
  funext _ e
  rw [ddhRealSide_answer]
  simp [ddhTripleOracle, PMF.pure_map]

/-- **The replication of the ideal game is the ideal DDH oracle game.** -/
theorem accept_ddhIdeal (q : DHVar → ℕ) (ρ : ParamVal) (hρ : ∀ o, q o ≤ ρ (nq o))
    (dflt : List (Val S)) (B : OracleAdv (DHVar × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    (((ddhIdeal Y).reuse q 0 nq).repl ρ dflt).accept B =
      (ddhIdealGame (X := X) pub).accept (ddhRed Y B) := by
  rw [ddhIdeal, Side.reuse_game, Side.accept_toPkg _ ddhOps _ _ q ρ hρ mem_ddhOps
    (ddhIdealSide_toPkgOk Y) dflt B hB]
  simp only [KeyedGame.accept, Side.keyed, ddhRed, OracleAdv.run_mapQueryAnswer]
  rw [show (ddhIdealSide Y).keys = [(0, Y.xTy), (1, Y.xTy), (2, Y.wTy)] from rfl]
  simp only [keyListDist, PMF.uniform_prod_eq_bind, PMF.bind_bind, PMF.bind_map, PMF.map_bind,
    PMF.pure_map, PMF.pure_bind]
  rw [← Y.dist_x, ← Y.dist_w, PMF.bind_map]
  congr 2
  funext v₀
  simp only [Function.comp_apply, PMF.bind_map]
  congr 1
  funext v₁
  simp only [Function.comp_apply]
  congr 1
  funext u
  simp only [Function.comp_apply]
  congr 2
  funext _ e
  rw [ddhIdealSide_answer]
  simp [ddhTripleOracle, PMF.pure_map]

/-- **The advantage of the DDH game of the library.** Against every adversary within a grade
admitted by the replication parameters, the advantage between the replications of `ddhReal` and
`ddhIdeal` is the DDH advantage of the group of `expDDH` against the DDH adversary of the
reduction `ddhRed`. -/
theorem ddh_adv (q : DHVar → ℕ) (ρ : ParamVal) (hρ : ∀ o, q o ≤ ρ (nq o))
    (dflt : List (Val S)) (B : OracleAdv (DHVar × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage (((ddhReal Y).reuse q 0 nq).repl ρ dflt)
      (((ddhIdeal Y).reuse q 0 nq).repl ρ dflt) B =
        DDH_Advantage (expDDH X priv pub ecdh) (ddhOfOracle (ddhRed Y B)) := by
  rw [KeyedGame.advantage, accept_ddhReal Y nq q ρ hρ dflt B hB,
    accept_ddhIdeal Y nq q ρ hρ dflt B hB, accept_ddhRealGame priv pub ecdh,
    accept_ddhIdealGame priv pub ecdh]
  rfl

/-- **The DDH equivalence of the library**: the replications of `ddhReal` and `ddhIdeal` with the
injective replication parameters `nq`, and the bound the DDH advantage of the DDH adversary of
`ddhRed`, at every grade. -/
noncomputable def ddhLib (hnq : Function.Injective nq) (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse ddhArgTy (fun _ => [Y.wTy]) (ddhReal Y) (ddhIdeal Y) 0 nq hnq dflt
    (fun _ => rfl) (fun o => by cases o <;> rfl) (fun _ => rfl) (fun o => by cases o <;> rfl)
    (fun _ B => DDH_Advantage (expDDH X priv pub ecdh) (ddhOfOracle (ddhRed Y B)))
    (fun _ => monotone_const)
    fun q ρ hρ B hB => (ddh_adv Y nq q ρ (fun o => (hρ o).ge) dflt B hB).le

end CatCrypt.GameLang.Lib

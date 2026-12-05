/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Equiv
public import CatCryptCore.Crypto.KEM.Games
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed

/-!
# The KEM-CPA game of the library

The real-or-random IND-CPA assumption of a key encapsulation mechanism `S`, whose key generation
is `kg` of a uniform seed and whose encapsulation is `ec` of uniform coins, as an equivalence of
side packages through replication. A signature of the assumption (`KemSyms`) has a type of seeds,
a type of coins and a type of keys, each uniform under its decoding, the encodings of public keys,
encapsulations and keys, and the symbols of the public key of a seed, of the encapsulation and
the key of a seed and coins, and of the embedding of a key. The two one-shot games are the
one-shot games of stateless sides (`Side.game`) with the oracles `pk` and `chal` of no argument:

```
kemReal:   s <-R seedTy; r <-R coinTy;           pk() := pk(s);  chal() := (c(s, r), key(s, r))
kemIdeal:  s <-R seedTy; r <-R coinTy; k <-R kTy; pk() := pk(s);  chal() := (c(s, r), emb(k))
```

Against every adversary within the grade, the advantage between their replications is the IND-CPA
advantage (`KEM.Games.indcpaAdvantage`) of `S` against the reduction `kemRed`, which answers the
calls of `pk` and `chal` with the public key, the encapsulation and the key it is given
(`kemCpa_adv`); `kemCpaLib` is the equivalence.

## Main results

* `KemOp`, `KemSyms`, `kemRealSide`, `kemIdealSide`, `kemReal`, `kemIdeal` — the oracles, the
  signature, the sides and the one-shot games.
* `kemOracle`, `kemRed` — the oracle of a public key and a challenge, and the reduction to the
  IND-CPA game.
* `accept_kemReal`, `accept_kemIdeal` — the replications as the IND-CPA experiments.
* `kemCpa_adv` — the advantage between the replications is the IND-CPA advantage.
* `kemCpaLib` — the KEM-CPA equivalence of the library.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.KEM.Games
open scoped ENNReal

/-- The oracles of the KEM-CPA game: the public key and the challenge. -/
inductive KemOp
  /-- The public key. -/
  | pk
  /-- The challenge encapsulation and key. -/
  | chal
  deriving DecidableEq

variable {S : CvSig} {PK SK K C V R : Type} [Fintype K] [Nonempty K] [Fintype V] [Nonempty V]
  [Fintype R] [Nonempty R]

/-- **The signature of the KEM-CPA assumption** for the key generation `kg` of a seed and the
encapsulation `ec` of a public key and coins: types of seeds, coins and keys whose default
distributions are uniform under their decodings, the encodings of public keys, encapsulations and
keys, and the symbols `pk(s)`, `c(s, r)`, `key(s, r)` and `emb(k)`. -/
structure KemSyms (S : CvSig) (PK SK K C V R : Type) [Fintype K] [Nonempty K] [Fintype V]
    [Nonempty V] [Fintype R] [Nonempty R] (kg : V → PK × SK) (ec : PK → R → K × C) where
  /-- The type of seeds. -/
  sTy : S.Ty
  /-- The seed of a value. -/
  sOf : Val S → V
  /-- Seeds are drawn uniformly. -/
  dist_s : (S.dist sTy).map (fun v => sOf ⟨sTy, v⟩) = PMF.uniformFintype V
  /-- The type of coins. -/
  rTy : S.Ty
  /-- The coins of a value. -/
  rOf : Val S → R
  /-- Coins are drawn uniformly. -/
  dist_r : (S.dist rTy).map (fun v => rOf ⟨rTy, v⟩) = PMF.uniformFintype R
  /-- The type of keys. -/
  kTy : S.Ty
  /-- The key of a value. -/
  kOf : Val S → K
  /-- Keys are drawn uniformly. -/
  dist_k : (S.dist kTy).map (fun v => kOf ⟨kTy, v⟩) = PMF.uniformFintype K
  /-- The encoding of public keys. -/
  pkVal : PK → Val S
  /-- The encoding of encapsulations. -/
  cVal : C → Val S
  /-- The encoding of keys. -/
  kVal : K → Val S
  /-- The symbol of the public key of a seed. -/
  pkFn : S.Fn
  /-- The symbol of the encapsulation of a seed and coins. -/
  cFn : S.Fn
  /-- The symbol of the key of a seed and coins. -/
  keyFn : S.Fn
  /-- The symbol of the embedding of a key. -/
  embFn : S.Fn
  /-- `pk(s)` encodes the public key of the decoded seed. -/
  interp_pk : ∀ s, S.interp pkFn [s] = pkVal (kg (sOf s)).1
  /-- `c(s, r)` encodes the encapsulation of the decoded seed and coins. -/
  interp_c : ∀ s r, S.interp cFn [s, r] = cVal (ec (kg (sOf s)).1 (rOf r)).2
  /-- `key(s, r)` encodes the key of the decoded seed and coins. -/
  interp_key : ∀ s r, S.interp keyFn [s, r] = kVal (ec (kg (sOf s)).1 (rOf r)).1
  /-- `emb(k)` encodes the decoded key. -/
  interp_emb : ∀ k, S.interp embFn [k] = kVal (kOf k)

variable {kg : V → PK × SK} {ec : PK → R → K × C} (Y : KemSyms S PK SK K C V R kg ec)

/-- The two oracles. -/
def kemOps : List KemOp := [.pk, .chal]

/-- The oracles have no argument. -/
abbrev kemArgTy (_ : KemOp) : List S.Ty := []

/-- Every oracle is listed. -/
theorem mem_kemOps (o : KemOp) : o ∈ kemOps := by cases o <;> simp [kemOps]

/-- **The real side**: the seed `0` and the coins `1`; `pk` returns the public key and `chal` the
encapsulation and its key. -/
def kemRealSide : Side S KemOp where
  keys := [(0, Y.sTy), (1, Y.rTy)]
  args _ := []
  res
    | .pk => [.app Y.pkFn [.var 0 []]]
    | .chal => [.app Y.cFn [.var 0 [], .var 1 []], .app Y.keyFn [.var 0 [], .var 1 []]]

/-- **The ideal side**: the seed `0`, the coins `1` and the key `2`; `pk` returns the public key
and `chal` the encapsulation and the key `2`. -/
def kemIdealSide : Side S KemOp where
  keys := [(0, Y.sTy), (1, Y.rTy), (2, Y.kTy)]
  args _ := []
  res
    | .pk => [.app Y.pkFn [.var 0 []]]
    | .chal => [.app Y.cFn [.var 0 [], .var 1 []], .app Y.embFn [.var 2 []]]

/-- The one-shot real game. -/
def kemReal : Game S (slotIface S KemOp fun _ => 1) := (kemRealSide Y).game kemOps kemArgTy

/-- The one-shot ideal game. -/
def kemIdeal : Game S (slotIface S KemOp fun _ => 1) := (kemIdealSide Y).game kemOps kemArgTy

/-- The answers of the oracles at the public key `pk`, the encapsulation `c` and the key `k`. -/
def kemAns (pk : PK) (c : C) (k : K) : KemOp → List (Val S)
  | .pk => [Y.pkVal pk]
  | .chal => [Y.cVal c, Y.kVal k]

/-- The stateless oracle answering the calls at the public key `pk`, the encapsulation `c` and
the key `k`. -/
noncomputable def kemOracle (pk : PK) (c : C) (k : K) :
    Unit → KemOp × List (Val S) → PMF (List (Val S) × Unit) :=
  fun _ e => PMF.pure (kemAns Y pk c k e.1, ())

/-- **The reduction to the IND-CPA game**: on the public key, the challenge encapsulation and the
key it is given, the adversary `B` with its calls answered by `kemOracle`. -/
noncomputable def kemRed (B : OracleAdv (KemOp × List (Val S)) (List (Val S)) Bool)
    (pk : PK) (c : C) (k : K) : PMF Bool :=
  (OracleAdv.run (kemOracle Y pk c k) B ()).map Prod.fst

/-- The real side satisfies the side conditions of its package. -/
theorem kemRealSide_toPkgOk : (kemRealSide Y).toPkgOk kemOps = true := by
  simp [Side.toPkgOk, kemRealSide, kemOps, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- The ideal side satisfies the side conditions of its package. -/
theorem kemIdealSide_toPkgOk : (kemIdealSide Y).toPkgOk kemOps = true := by
  simp [Side.toPkgOk, kemIdealSide, kemOps, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- The answer of the real side: the answers at the public key, encapsulation and key of the
decoded seed and coins. -/
theorem kemRealSide_answer (s : S.Car Y.sTy) (r : S.Car Y.rTy) (o : KemOp) (vs : List (Val S)) :
    (kemRealSide Y).answer [⟨Y.sTy, s⟩, ⟨Y.rTy, r⟩] o vs =
      kemAns Y (kg (Y.sOf ⟨Y.sTy, s⟩)).1 (ec (kg (Y.sOf ⟨Y.sTy, s⟩)).1 (Y.rOf ⟨Y.rTy, r⟩)).2
        (ec (kg (Y.sOf ⟨Y.sTy, s⟩)).1 (Y.rOf ⟨Y.rTy, r⟩)).1 o := by
  cases o <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, kemRealSide, Mem.write, Mem.env, Exp.evalList,
      Exp.eval, Mem.empty, kemAns, Y.interp_pk, Y.interp_c, Y.interp_key]

/-- The answer of the ideal side: the answers at the public key and encapsulation of the decoded
seed and coins and at the decoded key. -/
theorem kemIdealSide_answer (s : S.Car Y.sTy) (r : S.Car Y.rTy) (u : S.Car Y.kTy) (o : KemOp)
    (vs : List (Val S)) :
    (kemIdealSide Y).answer [⟨Y.sTy, s⟩, ⟨Y.rTy, r⟩, ⟨Y.kTy, u⟩] o vs =
      kemAns Y (kg (Y.sOf ⟨Y.sTy, s⟩)).1 (ec (kg (Y.sOf ⟨Y.sTy, s⟩)).1 (Y.rOf ⟨Y.rTy, r⟩)).2
        (Y.kOf ⟨Y.kTy, u⟩) o := by
  cases o <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, kemIdealSide, Mem.write, Mem.env,
      Exp.evalList, Exp.eval, Mem.empty, kemAns, Y.interp_pk, Y.interp_c, Y.interp_emb]

variable (Sc : Scheme PK SK K C) (hkg : Sc.keygen = (PMF.uniformFintype V).map kg)
  (henc : ∀ pk, Sc.encaps pk = (PMF.uniformFintype R).map (ec pk)) (nq : KemOp → ParamId)

include hkg henc in
/-- **The replication of the real game is the IND-CPA experiment with the real key.** -/
theorem accept_kemReal (q : KemOp → ℕ) (ρ : ParamVal) (hρ : ∀ o, q o ≤ ρ (nq o))
    (dflt : List (Val S)) (B : OracleAdv (KemOp × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    (((kemReal Y).reuse q 0 nq).repl ρ dflt).accept B = indcpaGame Sc (kemRed Y B) true true := by
  rw [kemReal, Side.reuse_game, Side.accept_toPkg _ kemOps _ _ q ρ hρ mem_kemOps
    (kemRealSide_toPkgOk Y) dflt B hB]
  simp only [KeyedGame.accept, Side.keyed, indcpaGame, kemRed, hkg, henc]
  rw [show (kemRealSide Y).keys = [(0, Y.sTy), (1, Y.rTy)] from rfl]
  simp only [keyListDist, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.pure_bind,
    ite_true, PMF.bind_const]
  rw [← Y.dist_s, ← Y.dist_r, PMF.bind_map]
  congr 2
  funext s
  simp only [Function.comp_apply, PMF.bind_map]
  congr 1
  funext r
  simp only [Function.comp_apply]
  congr 2
  funext _ e
  rw [kemRealSide_answer]
  rfl

include hkg henc in
/-- **The replication of the ideal game is the IND-CPA experiment with a uniform key.** -/
theorem accept_kemIdeal (q : KemOp → ℕ) (ρ : ParamVal) (hρ : ∀ o, q o ≤ ρ (nq o))
    (dflt : List (Val S)) (B : OracleAdv (KemOp × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    (((kemIdeal Y).reuse q 0 nq).repl ρ dflt).accept B =
      indcpaGame Sc (kemRed Y B) false true := by
  rw [kemIdeal, Side.reuse_game, Side.accept_toPkg _ kemOps _ _ q ρ hρ mem_kemOps
    (kemIdealSide_toPkgOk Y) dflt B hB]
  simp only [KeyedGame.accept, Side.keyed, indcpaGame, kemRed, hkg, henc]
  rw [show (kemIdealSide Y).keys = [(0, Y.sTy), (1, Y.rTy), (2, Y.kTy)] from rfl]
  simp only [keyListDist, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.pure_map, PMF.pure_bind,
    Bool.false_eq_true, ite_false]
  rw [← Y.dist_s, ← Y.dist_r, ← Y.dist_k, PMF.bind_map]
  congr 2
  funext s
  simp only [Function.comp_apply, PMF.bind_map]
  congr 1
  funext r
  simp only [Function.comp_apply]
  congr 1
  funext u
  simp only [Function.comp_apply]
  congr 2
  funext _ e
  rw [kemIdealSide_answer]
  rfl

include hkg henc in
/-- **The advantage of the KEM-CPA game of the library.** Against every adversary within a grade
admitted by the replication parameters, the advantage between the replications of `kemReal` and
`kemIdeal` is the IND-CPA advantage of `S` against the reduction `kemRed`. -/
theorem kemCpa_adv (q : KemOp → ℕ) (ρ : ParamVal) (hρ : ∀ o, q o ≤ ρ (nq o))
    (dflt : List (Val S)) (B : OracleAdv (KemOp × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage (((kemReal Y).reuse q 0 nq).repl ρ dflt)
      (((kemIdeal Y).reuse q 0 nq).repl ρ dflt) B = indcpaAdvantage Sc (kemRed Y B) := by
  rw [KeyedGame.advantage, accept_kemReal Y Sc hkg henc nq q ρ hρ dflt B hB,
    accept_kemIdeal Y Sc hkg henc nq q ρ hρ dflt B hB]
  simp only [indcpaAdvantage, Advantage, prTrue_liftPMF]
  rfl

/-- **The KEM-CPA equivalence of the library**: the replications of `kemReal` and `kemIdeal` with
the injective replication parameters `nq`, and the bound the IND-CPA advantage of `S` at the
reduction `kemRed`, at every grade. -/
noncomputable def kemCpaLib (hnq : Function.Injective nq) (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse kemArgTy (fun _ => []) (kemReal Y) (kemIdeal Y) 0 nq hnq dflt
    (fun _ => rfl) (fun o => by cases o <;> rfl) (fun _ => rfl) (fun o => by cases o <;> rfl)
    (fun _ B => indcpaAdvantage Sc (kemRed Y B)) (fun _ => monotone_const)
    fun q ρ hρ B hB => (kemCpa_adv Y Sc hkg henc nq q ρ (fun o => (hρ o).ge) dflt B hB).le

end CatCrypt.GameLang.Lib

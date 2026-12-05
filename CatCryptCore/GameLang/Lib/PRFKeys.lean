/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Equiv
public import CatCryptCore.GameLang.Lib.MultiKey
public import CatCryptCore.GameLang.Lib.SideRelabel
public import CatCryptCore.Crypto.MultiKeyPRF
/-!
# CryptoVerif's `prf` of a key schedule as an equivalence of the library

The multi-key PRF pair `multikey_PRF2`: on the left, a family of `Nk` independent keys of `F`,
queried at pairs of a key index and an input; on the right, a lazily sampled random function on
those pairs. Their advantage is the multi-key PRF advantage of core, bounded by a hybrid over the
key indices against `PRF_q_Advantage` with the core reductions `mkHybRed`.

CryptoVerif's `prf` step on a key schedule `sched : K → Kd` with `n` keys, each evaluated at the
single input of the schedule (the fixed `mode` and `info`): the keys are one table `k1T` of `n`
uniform keys, read at the slot `j` by `at(k1T, j)`. The left side answers `prf(j)` by
`sched(at(k1T, j))`; the right side answers it by `at(rT, j)` for a table `rT` of `n` uniform
values of `Kd`, the eagerly sampled random function on the slots. Both sides are stateless, and
the equivalence is built by `CvEquiv.ofReuse` from the one-shot games of the sides
(`Side.game`).

The left side accepts as `mkPRF2L` against the relabelled adversary; the right side accepts as
the eager random function `romEager`, which accepts as the lazily sampled `mkPRF2R`
(`rom_eager_adv`). The bound of the equivalence is the advantage between `mkPRF2L` and `mkPRF2R`
at the relabelled adversary, which is the multi-key PRF advantage `PRF_q_Advantage (mkPRF ..)`
at that adversary, and which `mkPRF2_adv_le` bounds by single-key PRF advantages.

## Main results

* `mkPRF2L`, `mkPRF2R`, `advantage_mkPRF2`, `mkPRF2_adv_le` — the multi-key PRF pair, its
  advantage as `PRF_q_Advantage (mkPRF F)`, and its bound by the hybrid over the keys.
* `PrfKeysSyms` — a key schedule, its key tables and the tables of its random function in a
  signature.
* `PrfOp`, `prfKeysSide`, `prfKeysSide_toPkgOk` — the operation, the sides and their side
  conditions.
* `accept_prfSide_left`, `accept_prfSide_right` — the keyed games of the sides accept as
  `mkPRF2L` and `mkPRF2R` against the relabelled adversary.
* `keySchedPrfOne`, `keySchedPrfEquiv_adv_le` — the one-shot games of the sides, and the
  advantage between their replications.
* `keySchedPrfEquiv`, `keySchedPrfBound_eq`, `keySchedPrfBound_le` — the PRF of the key
  schedule as an equivalence of the library, its bound as the multi-key PRF advantage, and the
  bound by single-key PRF advantages.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.PRPPRF CatCrypt.Crypto.MultiKeyPRF CatCrypt.Crypto.SquirrelLogic
open CatCrypt.Crypto.CryptoVerifLogic
open scoped ENNReal

variable {K D R : Type} [Fintype K] [Nonempty K] [DecidableEq D] [Fintype R] [Nonempty R]

/-- The left side of `multikey_PRF2`: `Nk` keys of `F`, a query `(i, d)` answered by `F (φ i) d`. -/
noncomputable abbrev mkPRF2L (F : K → D → R) (Nk : ℕ) : KeyedGame (Fin Nk × D) R :=
  prfKeyedGame (mkPRF F)

/-- The right side of `multikey_PRF2`: a lazily sampled random function on the pairs. -/
noncomputable abbrev mkPRF2R (D R : Type) [DecidableEq D] [Fintype R] [Nonempty R] (Nk : ℕ) :
    KeyedGame (Fin Nk × D) R :=
  rfKeyedGame (Fin Nk × D) R

/-- The advantage between the sides of `multikey_PRF2` is the multi-key PRF advantage. -/
theorem advantage_mkPRF2 (F : K → D → R) (Nk : ℕ) (B : OracleAdv (Fin Nk × D) R Bool) :
    KeyedGame.advantage (mkPRF2L F Nk) (mkPRF2R D R Nk) B = PRF_q_Advantage (mkPRF F) B :=
  advantage_prfKeyedGame (mkPRF F) B

/-- An adversary over a finite index set asks at most `card N` distinct indices on every path. -/
theorem indexBound_card {N D' R' α : Type} [Fintype N] [DecidableEq N] (ι : D' → N)
    (B : OracleAdv D' R' α) (G : Finset N) : B.IndexBound ι G (Fintype.card N) := by
  induction B generalizing G with
  | ret _ => trivial
  | rand _ _ ih => exact fun b => ih b G
  | query d _ ih => exact ⟨Finset.card_le_univ _, fun r => ih r _⟩

/-- **Hybrid over the keys of `multikey_PRF2`.** The advantage of `B` is at most the sum over the
key indices of the single-key PRF advantages of `mkHybRed F B j`. -/
theorem mkPRF2_adv_le (F : K → D → R) (Nk : ℕ) (B : OracleAdv (Fin Nk × D) R Bool) :
    KeyedGame.advantage (mkPRF2L F Nk) (mkPRF2R D R Nk) B ≤
      ∑ j ∈ Finset.range Nk, PRF_q_Advantage F (mkHybRed F B j) := by
  classical
  rw [advantage_mkPRF2]
  have h := indexBound_card (N := Fin Nk) Prod.fst B ∅
  rw [Fintype.card_fin] at h
  exact mkPRF_advantage_le F B Nk h

end CatCrypt.GameLang.Lib

namespace CatCrypt.GameLang.Lib

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.CryptoVerifLogic.Deep
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.PRPPRF CatCrypt.Crypto.MultiKeyPRF
open scoped ENNReal

/-- **A key schedule `sched`, tables of `n` keys and tables of `n` values, in the signature
`S`.** Type codes of key tables, value tables, slots and values; the encodings of key tables,
value tables, keys and values, and the slot of a value; the function symbols `at(k1T, j)`,
`sched(k)` and `at(rT, j)`. Both kinds of tables are drawn uniformly. -/
structure PrfKeysSyms (S : CvSig) {K Kd : Type} [Fintype K] [Nonempty K] [Fintype Kd] [Nonempty Kd]
    (sched : K → Kd) (n : ℕ) where
  /-- The type of key tables. -/
  kTabTy : S.Ty
  /-- The type of value tables. -/
  rTabTy : S.Ty
  /-- The type of slots. -/
  slotTy : S.Ty
  /-- The type of values. -/
  kdTy : S.Ty
  /-- The encoding of key tables. -/
  kTabVal : (Fin n → K) → Val S
  /-- The encoding of value tables. -/
  rTabVal : (Fin n → Kd) → Val S
  /-- The encoding of keys. -/
  kVal : K → Val S
  /-- The encoding of values. -/
  kdVal : Kd → Val S
  /-- The slot of a value. -/
  slotOf : Val S → Fin n
  /-- Key tables are drawn uniformly. -/
  dist_kTab :
    (S.dist kTabTy).map (Sigma.mk kTabTy) = (PMF.uniformFintype (Fin n → K)).map kTabVal
  /-- Value tables are drawn uniformly. -/
  dist_rTab :
    (S.dist rTabTy).map (Sigma.mk rTabTy) = (PMF.uniformFintype (Fin n → Kd)).map rTabVal
  /-- The key of a key table at a slot. -/
  atKFn : S.Fn
  /-- The key schedule. -/
  schedFn : S.Fn
  /-- The value of a value table at a slot. -/
  atRFn : S.Fn
  /-- `at(k1T, j)` is the key of `k1T` at the slot of `j`. -/
  interp_atK : ∀ t v, S.interp atKFn [kTabVal t, v] = kVal (t (slotOf v))
  /-- `sched(k)` is the key schedule of `k`. -/
  interp_sched : ∀ k, S.interp schedFn [kVal k] = kdVal (sched k)
  /-- `at(rT, j)` is the value of `rT` at the slot of `j`. -/
  interp_atR : ∀ r v, S.interp atRFn [rTabVal r, v] = kdVal (r (slotOf v))

/-- The operation of the PRF of a key schedule: its evaluation at a slot. -/
inductive PrfOp
  /-- `prf(j)`. -/
  | prf
  deriving DecidableEq

variable {S : CvSig} {K Kd : Type} [Fintype K] [Nonempty K] [Fintype Kd] [Nonempty Kd]
  {sched : K → Kd} {n : ℕ} (Y : PrfKeysSyms S sched n) (vk vj : Var)

/-- **The sides of the PRF of a key schedule.** The key is the table `vk` and the argument of
`prf` is the slot `vj`. The left side (`ideal = false`) draws a key table and returns
`sched(at(vk, vj))`; the right side draws a value table and returns `at(vk, vj)`. -/
def prfKeysSide (ideal : Bool) : Side S PrfOp where
  keys := [(vk, if ideal then Y.rTabTy else Y.kTabTy)]
  args _ := [vj]
  res _ := if ideal then [.app Y.atRFn [.var vk [], .var vj []]]
    else [.app Y.schedFn [.app Y.atKFn [.var vk [], .var vj []]]]

/-- The query of the multi-key PRF games asked by `prf` on argument values. -/
def prfQ : PrfOp × List (Val S) → Fin n × Unit
  | (_, vs) => (Y.slotOf (vs.headD S.dfltVal), ())

/-- The answer of the multi-key PRF games as a list of values. -/
def prfA (x : Kd) : List (Val S) := [Y.kdVal x]

/-- The key values of a key table. -/
def prfKeysL (t : Fin n → K) : List (Val S) := [Y.kTabVal t]

/-- The key values of the eager random function on the slots. -/
def prfKeysR (f : Fin n × Unit → Kd) : List (Val S) := [Y.rTabVal fun j => f (j, ())]

/-- The keys of the left side are distributed as those of `mkPRF2L`. -/
theorem keyListDist_prfSide_left :
    keyListDist (prfKeysSide Y vk vj false).keys =
      (mkPRF2L (fun k (_ : Unit) => sched k) n).keyDist.map (prfKeysL Y) := by
  simp only [prfKeysSide, keyListDist, PMF.pure_map, Bool.false_eq_true, ↓reduceIte]
  exact (dist_bind_of_map Y.dist_kTab (fun a => PMF.pure [a])).trans (PMF.bind_pure_comp _ _)

/-- The keys of the right side are distributed as those of the eager random function. -/
theorem keyListDist_prfSide_right :
    keyListDist (prfKeysSide Y vk vj true).keys =
      (romEager (Fin n × Unit) Kd).keyDist.map (prfKeysR Y) := by
  simp only [prfKeysSide, keyListDist, PMF.pure_map, ↓reduceIte]
  rw [dist_bind_of_map Y.dist_rTab (fun a => PMF.pure [a]),
    ← PMF.uniformFintype_map_equiv (Equiv.arrowCongr (Equiv.prodPUnit (Fin n)) (Equiv.refl Kd)),
    PMF.bind_map]
  exact PMF.bind_pure_comp _ _

variable {vk vj}

/-- The answers of the left side are those of `mkPRF2L`, read through `prfA`. -/
theorem answer_prfSide_left (hkj : vk ≠ vj) (t : Fin n → K) (q : PrfOp × List (Val S)) :
    (prfKeysSide Y vk vj false).answer (prfKeysL Y t) q.1 q.2 =
      prfA Y (mkPRF (fun k (_ : Unit) => sched k) t (prfQ Y q)) := by
  obtain ⟨op, vs⟩ := q
  cases op
  rcases vs with _ | ⟨v0, vs⟩ <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, prfKeysSide, prfKeysL, prfQ, prfA, mkPRF,
      Exp.evalList, Exp.eval, Mem.env, Mem.write, Mem.empty, Function.update_of_ne, hkj,
      hkj.symm, Y.interp_atK, Y.interp_sched]

/-- The answers of the right side are those of the eager random function, read through
`prfA`. -/
theorem answer_prfSide_right (hkj : vk ≠ vj) (f : Fin n × Unit → Kd)
    (q : PrfOp × List (Val S)) :
    (prfKeysSide Y vk vj true).answer (prfKeysR Y f) q.1 q.2 = prfA Y (f (prfQ Y q)) := by
  obtain ⟨op, vs⟩ := q
  cases op
  rcases vs with _ | ⟨v0, vs⟩ <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, prfKeysSide, prfKeysR, prfQ, prfA,
      Exp.evalList, Exp.eval, Mem.env, Mem.write, Mem.empty, Function.update_of_ne, hkj,
      hkj.symm, Y.interp_atR]

/-- The left side accepts as `mkPRF2L` against the relabelled adversary. -/
theorem accept_prfSide_left (hkj : vk ≠ vj)
    (B : OracleAdv (PrfOp × List (Val S)) (List (Val S)) Bool) :
    (prfKeysSide Y vk vj false).keyed.accept B =
      (mkPRF2L (fun k (_ : Unit) => sched k) n).accept
        (OracleAdv.mapQueryAnswer (prfQ Y) (prfA Y) B) :=
  side_accept_eq_mapQueryAnswer _ (mkPRF2L (fun k (_ : Unit) => sched k) n) _
    (keyListDist_prfSide_left Y vk vj) (fun t q => mkPRF (fun k (_ : Unit) => sched k) t q)
    (fun _ _ _ => rfl) _ _ (fun t q => answer_prfSide_left Y hkj t q) B

/-- The right side accepts as `mkPRF2R` against the relabelled adversary: as the eager random
function, which accepts as the lazily sampled one. -/
theorem accept_prfSide_right (hkj : vk ≠ vj)
    (B : OracleAdv (PrfOp × List (Val S)) (List (Val S)) Bool) :
    (prfKeysSide Y vk vj true).keyed.accept B =
      (mkPRF2R Unit Kd n).accept (OracleAdv.mapQueryAnswer (prfQ Y) (prfA Y) B) := by
  refine (side_accept_eq_mapQueryAnswer _ (romEager (Fin n × Unit) Kd) _
    (keyListDist_prfSide_right Y vk vj) (fun f q => f q) (fun _ _ _ => rfl) _ _
    (fun f q => answer_prfSide_right Y hkj f q) B).trans ?_
  have h := rom_eager_adv (M := Fin n × Unit) (D := Kd)
    (OracleAdv.mapQueryAnswer (prfQ Y) (prfA Y) B)
  rw [KeyedGame.advantage] at h
  exact accept_eq_of_absDiff_zero h

/-- The side conditions of the package of a side of the PRF of a key schedule. -/
theorem prfKeysSide_toPkgOk (ideal : Bool) (hkj : vk ≠ vj) :
    (prfKeysSide Y vk vj ideal).toPkgOk [.prf] = true := by
  cases ideal <;>
    simp [Side.toPkgOk, prfKeysSide, Side.keyVars, Exp.simpleInList, Exp.simpleIn, hkj, hkj.symm]

/-- The bound of the PRF of a key schedule at an adversary of the sides: the advantage between
`mkPRF2L` and `mkPRF2R` at the relabelled adversary. -/
noncomputable def keySchedPrfBound (B : OracleAdv (PrfOp × List (Val S)) (List (Val S)) Bool) :
    ℝ≥0∞ :=
  KeyedGame.advantage (mkPRF2L (fun k (_ : Unit) => sched k) n) (mkPRF2R Unit Kd n)
    (OracleAdv.mapQueryAnswer (prfQ Y) (prfA Y) B)

/-- **The bound of the PRF of a key schedule is a multi-key PRF advantage**: the advantage of the
multi-key PRF `mkPRF` of the key schedule at the relabelled adversary. -/
theorem keySchedPrfBound_eq (B : OracleAdv (PrfOp × List (Val S)) (List (Val S)) Bool) :
    keySchedPrfBound Y B = PRF_q_Advantage (mkPRF fun k (_ : Unit) => sched k)
      (OracleAdv.mapQueryAnswer (prfQ Y) (prfA Y) B) :=
  advantage_mkPRF2 (fun k (_ : Unit) => sched k) n _

/-- The argument types of the operation of the PRF of a key schedule. -/
def prfKeysArgTy : PrfOp → List S.Ty := fun _ => [Y.slotTy]

variable (vk vj) in
/-- **The one-shot games of the PRF of a key schedule**: the one-shot games of the sides
`prfKeysSide`. -/
def keySchedPrfOne (ideal : Bool) : Game S (slotIface S PrfOp fun _ => 1) :=
  (prfKeysSide Y vk vj ideal).game [.prf] (prfKeysArgTy Y)

/-- The replications of the one-shot games of the PRF of a key schedule are side packages. -/
theorem keySchedPrfOne_sideB (ideal : Bool) (hkj : vk ≠ vj) (p : ParamId) (q : PrfOp → ℕ) :
    ((keySchedPrfOne Y vk vj ideal).reuse q 0 fun _ => p).SideB = true := by
  rw [keySchedPrfOne, Side.reuse_game]
  exact Side.sideB_toPkg _ _ _ _ _ (prfKeysSide_toPkgOk Y ideal hkj)

/-- The replications of the one-shot games of the PRF of a key schedule declare the
operation. -/
theorem keySchedPrfOne_sideDecl (ideal : Bool) (p : ParamId) (o : PrfOp) :
    (OSet.sideDecl? o ((keySchedPrfOne Y vk vj ideal).reuse 0 0 fun _ => p).oracles).isSome =
      true := by
  rw [keySchedPrfOne, Side.reuse_game]
  change (OSet.sideDecl? o ((prfKeysSide Y vk vj ideal).oset (prfKeysArgTy Y) (fun _ => p) 0
    [.prf])).isSome = true
  rw [Side.sideDecl?_oset _ _ _ 0 o [.prf] (by cases o; simp)]

/-- **The advantage of the PRF of a key schedule between the replications**: at a grade equal to
the replication parameter, the advantage of an adversary within the grade between the
replications of the one-shot games is at most `keySchedPrfBound`. -/
theorem keySchedPrfEquiv_adv_le (hkj : vk ≠ vj) (p : ParamId) (dflt : List (Val S))
    (q : PrfOp → ℕ) (ρ : ParamVal) (hρ : ∀ o, ρ ((fun _ : PrfOp => p) o) = q o)
    (B : OracleAdv (PrfOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage (((keySchedPrfOne Y vk vj false).reuse q 0 fun _ => p).repl ρ dflt)
      (((keySchedPrfOne Y vk vj true).reuse q 0 fun _ => p).repl ρ dflt) B ≤
        keySchedPrfBound Y B := by
  have hρ' : ∀ o, q o ≤ ρ ((fun _ : PrfOp => p) o) := fun o => (hρ o).ge
  simp only [KeyedGame.advantage, keySchedPrfOne, Side.reuse_game]
  rw [Side.accept_toPkg _ [.prf] (prfKeysArgTy Y) _ q ρ hρ' (fun o => by cases o; simp)
      (prfKeysSide_toPkgOk Y false hkj) dflt B hB,
    Side.accept_toPkg _ [.prf] (prfKeysArgTy Y) _ q ρ hρ' (fun o => by cases o; simp)
      (prfKeysSide_toPkgOk Y true hkj) dflt B hB,
    accept_prfSide_left Y hkj, accept_prfSide_right Y hkj]
  exact le_rfl

/-- **CryptoVerif's `prf` of a key schedule as an equivalence of the library**: the table `vk`
and the slot `vj` are distinct variables, `p` is the replication parameter of `prf` and `dflt`
the answer past the grade; the bound is `keySchedPrfBound`. -/
noncomputable def keySchedPrfEquiv (hkj : vk ≠ vj) (p : ParamId) (dflt : List (Val S)) :
    CvEquiv S :=
  CvEquiv.ofReuse (prfKeysArgTy Y) (fun _ => [Y.kdTy]) (keySchedPrfOne Y vk vj false)
    (keySchedPrfOne Y vk vj true) 0 (fun _ => p) (fun a b _ => by cases a; cases b; rfl) dflt
    (keySchedPrfOne_sideB Y false hkj p) (keySchedPrfOne_sideDecl Y false p)
    (keySchedPrfOne_sideB Y true hkj p) (keySchedPrfOne_sideDecl Y true p)
    (fun _ B => keySchedPrfBound Y B) (fun _ => monotone_const)
    fun q ρ hρ B hB => keySchedPrfEquiv_adv_le Y hkj p dflt q ρ hρ B hB

/-- **The bound of the PRF of a key schedule by single-key PRF advantages**: the sum over the
keys of the PRF advantages of the hybrid reductions `mkHybRed` at the relabelled adversary. -/
theorem keySchedPrfBound_le (B : OracleAdv (PrfOp × List (Val S)) (List (Val S)) Bool) :
    keySchedPrfBound Y B ≤ ∑ j ∈ Finset.range n, PRF_q_Advantage (fun k (_ : Unit) => sched k)
      (mkHybRed (fun k (_ : Unit) => sched k) (OracleAdv.mapQueryAnswer (prfQ Y) (prfA Y) B) j) :=
  mkPRF2_adv_le _ _ _

/-! ## Tests -/

section Test

variable (hkj : vk ≠ vj) (p : ParamId) (dflt : List (Val S))

/-- The 2-cell of the PRF of a key schedule at a grade within the replication parameter. -/
example (q : PrfOp → ℕ) (ρ : ParamVal) (hρ : ρ p = q .prf) :
    (gameTheory _ _).Realizes
      (((keySchedPrfEquiv Y hkj p dflt).lhs q).repl ρ dflt)
      (((keySchedPrfEquiv Y hkj p dflt).rhs q).repl ρ dflt)
      fun B => keySchedPrfBound Y (B.cap q Prod.fst dflt) :=
  (keySchedPrfEquiv Y hkj p dflt).realizes q ρ fun o => by cases o; exact hρ

/-- The right package of the PRF of a key schedule draws the value table as its key. -/
example (q : PrfOp → ℕ) : ((keySchedPrfEquiv Y hkj p dflt).rhs q).init = [(vk, Y.rTabTy)] :=
  rfl

/-- The sides of the PRF of a key schedule at a grade are, by definition, the packages of the
sides `prfKeysSide`. -/
example (q : PrfOp → ℕ) (ideal : Bool) :
    (if ideal then (keySchedPrfEquiv Y hkj p dflt).rhs q
      else (keySchedPrfEquiv Y hkj p dflt).lhs q) =
      (prfKeysSide Y vk vj ideal).toPkg [.prf] (prfKeysArgTy Y) (fun _ => p) q := by
  cases ideal <;> rfl

end Test

end CatCrypt.GameLang.Lib

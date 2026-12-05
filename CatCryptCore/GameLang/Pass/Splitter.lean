/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoEquiv
public import CatCryptCore.GameLang.Lib.Equiv

/-!
# The equivalence `splitter` of the game language

CryptoVerif's `random_split_2`: a random tuple drawn at once is indistinguishable, at bound `0`,
from its components drawn separately. The left side draws `r` of the tuple type `T` and answers the
operations `fst()` and `snd()` by the projections `π₁(r)` and `π₂(r)`; the right side draws
`r₁` of type `T₁` and `r₂` of type `T₂` and answers them by `r₁` and `r₂`. The certificate states
that the projections of a draw of `T` are distributed as two independent draws of `T₁` and `T₂`
(`SplitCert.split_dist`), so the keyed games of the two sides accept every adversary with the same
probability.

The equivalence is a `CvEquiv` of stateless sides (`CvEquiv.ofSides`): a `crypto` step at it
replaces a draw of the first activation read only through its projections by the draws of its
components (CryptoVerif's `crypto splitter(tuple)`).

## Main results

* `SplitCert` — the tuple type, the component types, the projection symbols with their meaning
  and the distribution of the projections.
* `SplitOp`, `SplitCert.splitL`, `SplitCert.splitR` — the operations and the two sides.
* `SplitCert.accept_splitL`, `SplitCert.accept_splitR`, `SplitCert.advantage_split_eq_zero` —
  the acceptance of both sides through the oracle of the component values, and the advantage `0`.
* `SplitCert.splitterEquiv` — the equivalence at bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig}

/-- **A certificate of the splitter.** The variable `r` of the tuple type `T` on the left, the
variables `r₁`, `r₂` of the component types `T₁`, `T₂` on the right, and the projection symbols
`fstF`, `sndF` interpreted by `π₁`, `π₂`, under which a draw of `T` is two independent draws of
`T₁` and `T₂`. -/
structure SplitCert (S : CvSig) where
  /-- The drawn tuple. -/
  r : Var
  /-- The drawn first component. -/
  r₁ : Var
  /-- The drawn second component. -/
  r₂ : Var
  /-- The components are distinct variables. -/
  r₁_ne_r₂ : r₁ ≠ r₂
  /-- The tuple type. -/
  T : S.Ty
  /-- The first component type. -/
  T₁ : S.Ty
  /-- The second component type. -/
  T₂ : S.Ty
  /-- The first projection symbol. -/
  fstF : S.Fn
  /-- The second projection symbol. -/
  sndF : S.Fn
  /-- The first projection. -/
  π₁ : S.Car T → S.Car T₁
  /-- The second projection. -/
  π₂ : S.Car T → S.Car T₂
  /-- The first projection symbol is `π₁` on the tuple type. -/
  fst_interp : ∀ x, S.interp fstF [⟨T, x⟩] = ⟨T₁, π₁ x⟩
  /-- The second projection symbol is `π₂` on the tuple type. -/
  snd_interp : ∀ x, S.interp sndF [⟨T, x⟩] = ⟨T₂, π₂ x⟩
  /-- The projections of a draw of the tuple type are independent draws of the components. -/
  split_dist : (S.dist T).map (fun x => (π₁ x, π₂ x)) =
    (S.dist T₁).bind fun a => (S.dist T₂).map fun b => (a, b)

/-- The operations of the splitter: the first and the second component. -/
inductive SplitOp
  /-- The first component. -/
  | fst
  /-- The second component. -/
  | snd
  deriving DecidableEq

namespace SplitCert

variable (c : SplitCert S)

/-- The left side of the splitter: the key `r`, and `fst() := π₁(r)`, `snd() := π₂(r)`. -/
def splitL : Side S SplitOp where
  keys := [(c.r, c.T)]
  args _ := []
  res
    | .fst => [.app c.fstF [.var c.r []]]
    | .snd => [.app c.sndF [.var c.r []]]

/-- The right side of the splitter: the keys `r₁`, `r₂`, and `fst() := r₁`, `snd() := r₂`. -/
def splitR : Side S SplitOp where
  keys := [(c.r₁, c.T₁), (c.r₂, c.T₂)]
  args _ := []
  res
    | .fst => [.var c.r₁ []]
    | .snd => [.var c.r₂ []]

/-- The oracle of both sides at the component values `a` and `b`. -/
noncomputable def splitOracle (a : S.Car c.T₁) (b : S.Car c.T₂) (_ : Unit) :
    SplitOp × List (Val S) → PMF (List (Val S) × Unit)
  | (.fst, _) => PMF.pure ([⟨c.T₁, a⟩], ())
  | (.snd, _) => PMF.pure ([⟨c.T₂, b⟩], ())

/-- The left side with the key `x` answers as the oracle of its projections. -/
theorem oracle_splitL (x : S.Car c.T) :
    c.splitL.keyed.oracle [⟨c.T, x⟩] = c.splitOracle (c.π₁ x) (c.π₂ x) := by
  funext u q
  obtain ⟨o, vs⟩ := q
  cases o <;>
    simp [splitOracle, Side.answer, Side.keyMem, Side.keyVars, splitL, Exp.evalList, Exp.eval,
      Mem.env, Mem.write, Mem.empty, c.fst_interp, c.snd_interp]

/-- The right side with the keys `a`, `b` answers as the oracle of `a` and `b`. -/
theorem oracle_splitR (a : S.Car c.T₁) (b : S.Car c.T₂) :
    c.splitR.keyed.oracle [⟨c.T₁, a⟩, ⟨c.T₂, b⟩] = c.splitOracle a b := by
  funext u q
  obtain ⟨o, vs⟩ := q
  have h₁₂ := c.r₁_ne_r₂
  cases o <;>
    simp [splitOracle, Side.answer, Side.keyMem, Side.keyVars, splitR, Exp.evalList, Exp.eval,
      Mem.env, Mem.write, Mem.empty, h₁₂, h₁₂.symm, Function.update]

/-- The acceptance of an adversary against the oracle of the component values `a` and `b`. -/
noncomputable def acceptAt (B : OracleAdv (SplitOp × List (Val S)) (List (Val S)) Bool)
    (a : S.Car c.T₁) (b : S.Car c.T₂) : PMF Bool :=
  (OracleAdv.run (c.splitOracle a b) B ()).map Prod.fst

/-- The left side accepts as the oracle of the projections of a draw of the tuple type. -/
theorem accept_splitL (B : OracleAdv (SplitOp × List (Val S)) (List (Val S)) Bool) :
    c.splitL.keyed.accept B = ((S.dist c.T).bind fun x => c.acceptAt B (c.π₁ x) (c.π₂ x)) true := by
  simp only [KeyedGame.accept, splitL, keyListDist, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  congr 2
  funext x
  rw [acceptAt, ← c.oracle_splitL x]
  rfl

/-- The right side accepts as the oracle of two independent draws of the component types. -/
theorem accept_splitR (B : OracleAdv (SplitOp × List (Val S)) (List (Val S)) Bool) :
    c.splitR.keyed.accept B =
      ((S.dist c.T₁).bind fun a => (S.dist c.T₂).bind fun b => c.acceptAt B a b) true := by
  simp only [KeyedGame.accept, splitR, keyListDist, PMF.pure_map, PMF.map_bind, PMF.bind_bind,
    PMF.pure_bind]
  congr 2
  funext a
  congr 1
  funext b
  rw [acceptAt, ← c.oracle_splitR a b]
  rfl

/-- **The advantage of the splitter is `0`.** Both sides accept every adversary with the same
probability. -/
theorem advantage_split_eq_zero (B : OracleAdv (SplitOp × List (Val S)) (List (Val S)) Bool) :
    KeyedGame.advantage c.splitL.keyed c.splitR.keyed B = 0 := by
  have h : c.splitL.keyed.accept B = c.splitR.keyed.accept B := by
    rw [c.accept_splitL, c.accept_splitR]
    have e : ((S.dist c.T).bind fun x => c.acceptAt B (c.π₁ x) (c.π₂ x)) =
        ((S.dist c.T).map fun x => (c.π₁ x, c.π₂ x)).bind fun p => c.acceptAt B p.1 p.2 := by
      rw [PMF.bind_map]
      rfl
    rw [e, c.split_dist, PMF.bind_bind]
    simp only [PMF.bind_map]
    rfl
  simp [KeyedGame.advantage, h, absDiff]

/-- The side conditions of the package of the left side. -/
theorem splitL_toPkgOk : c.splitL.toPkgOk [.fst, .snd] = true := by
  simp [Side.toPkgOk, splitL, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- The side conditions of the package of the right side. -/
theorem splitR_toPkgOk : c.splitR.toPkgOk [.fst, .snd] = true := by
  simp [Side.toPkgOk, splitR, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- The replication parameters of the operations of the splitter. -/
def splitNq : SplitOp → ParamId
  | .fst => 0
  | .snd => 1

/-- The replication parameters of the operations are distinct. -/
theorem splitNq_injective : Function.Injective splitNq := by
  intro o o' h
  cases o <;> cases o' <;> first | rfl | cases h

/-- The result types of the operations of the splitter. -/
def splitResTy : SplitOp → List S.Ty
  | .fst => [c.T₁]
  | .snd => [c.T₂]

/-- **The splitter.** The packages of the sides: the left side draws the tuple `r` and answers
its projections; the right side draws the components `r₁`, `r₂` and answers them. Its bound is
`0`. -/
noncomputable def splitterEquiv : CvEquiv S :=
  CvEquiv.ofSides (fun _ => []) c.splitResTy c.splitL c.splitR [.fst, .snd]
    (fun o => by cases o <;> simp) splitNq splitNq_injective []
    c.splitL_toPkgOk c.splitR_toPkgOk (fun _ => 0)
    fun B => (c.advantage_split_eq_zero B).le

end SplitCert

end CatCrypt.GameLang

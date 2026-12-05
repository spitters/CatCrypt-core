/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Numbered

/-!
# Tests of the numbering protocol and the call bound

A signature with Booleans and replication indices only, and the operation `()` on value lists.

* `t30` — at the grade `2`, the third call of the slot is answered `dflt` without a query.
* `t31` — an adversary with two queries of one slot is its own cut at the grade `2`.
* `t35`, `t35_par` — the call bound of a context with two call sites of the operation, one under
  `foreach i ≤ n`, is `n + 1`, and two such contexts in parallel have the sum.
* `tl1` — a package exported through the numbering: the second call of the slot reaches the
  instance `1`, which is not blocked.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.NumberedTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent

/-- Type codes of the test: Booleans and replication indices. -/
inductive NTy
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  deriving DecidableEq

/-- Carriers of the test. -/
def nCar : NTy → Type
  | .bool => Bool
  | .idx => ℕ

instance (t : NTy) : DecidableEq (nCar t) := by
  cases t <;> unfold nCar <;> infer_instance

instance (t : NTy) : Inhabited (nCar t) := by
  cases t <;> unfold nCar <;> infer_instance

/-- The signature of the test: no function symbols, events or tables. -/
noncomputable def nSig : CvSig where
  Ty := NTy
  Car := nCar
  dist := fun _ => PMF.pure default
  Fn := Empty
  dom := Empty.elim
  cod := Empty.elim
  interp f _ := f.elim
  boolTy := .bool
  ofBool := fun b => (b : Bool)
  idxTy := .idx
  ofIdx := fun n => (n : ℕ)
  toIdx := fun n => (n : ℕ)
  toIdx_ofIdx := fun _ => rfl
  EvName := Empty
  TblName := Empty
  tblTy := Empty.elim

/-- The import signature of the tests: one operation on value lists. -/
noncomputable abbrev nImp : ImpSig nSig :=
  slotImp nSig Unit (fun _ => [NTy.bool]) (fun _ => [NTy.bool])

/-- **T30.** At the grade `2`, the third call of the slot is answered `dflt` without a query and
leaves the counts and the configuration of the package. -/
theorem t30 (ρ : ParamVal) (dflt : List (Val nSig))
    (L : Game nSig (slotIface nSig Unit fun _ => 2)) (k : (L.repl ρ dflt).Key)
    (c : CvConf (L.game ρ (slotEnc nSig Unit fun _ => 2))) (x : List (Val nSig)) :
    (L.repl ρ dflt).oracle k (fun _ => 2, c) ((), x) = PMF.pure (dflt, (fun _ => 2, c)) :=
  Pkg.repl_oracle_of_le ρ dflt L k _ _ le_rfl

/-- An adversary with two queries of one slot. -/
noncomputable def t31Adv : OracleAdv (Unit × List (Val nSig)) (List (Val nSig)) Bool :=
  .query ((), []) fun a => .query ((), a) fun _ => .ret true

/-- **T31.** An adversary with two queries is its own cut at `q = 2`. -/
theorem t31 (d : List (Val nSig)) : t31Adv.cap (fun _ => 2) Prod.fst d = t31Adv :=
  OracleAdv.cap_eq_of_isSlotBound d fun _ => by
    simp [t31Adv, OracleAdv.IsQueryBoundBy]

/-- The interface of T35: the oracle `false` without replication, the oracle `true` with three
instances. -/
abbrev t35Iface : CvIface where
  Orc := Bool
  Idx b := if b then Fin 3 else Unit
  fin b := by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  decOrc := inferInstance
  decIdx b := by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  Arg _ := Unit
  Res _ := Unit
  Ev := Unit
  decEv := inferInstance

/-- The encodings of T35: an instance of `true` at its index, the instance of `false` at the
empty index list. -/
def t35Enc : ExportEnc nSig t35Iface where
  idx b j := match b, j with
    | true, j => [(j : Fin 3).val]
    | false, _ => []
  arg _ _ := []
  res _ _ := ()
  ev _ _ := ()

/-- The context of T35: two call sites of the operation, one under `foreach i ≤ n`. -/
def t35Ctx : Pkg nSig nImp t35Iface where
  init := []
  cells := []
  oracles := .par (.decl false [] (.call [] () [] (.ret [] 0)))
    (.repl 0 0 (.decl true [] (.call [] () [] (.ret [] 0))))
  sites := []

/-- **T35.** The call bound of a context with two call sites of the operation, one under
`foreach i ≤ n` with `n = 3`, is `n + 1`. -/
theorem t35 : t35Ctx.callBound (fun _ => 3) t35Enc () = 3 + 1 := by
  decide

/-- **T35, contraction.** Two such contexts in parallel have the call bound `2 * (n + 1)`. -/
theorem t35_par : (t35Ctx.par t35Ctx).callBound (fun _ => 3) t35Enc () = 8 := by
  grind [Pkg.callBound_par, t35]

/-- The package of TL1: `foreach i ≤ n do O(x₁) := return x₁`, exported at the grade `2`. -/
def tl1Pkg : Game nSig (slotIface nSig Unit fun _ => 2) where
  init := []
  cells := []
  oracles := .repl 0 0 (.decl () [(1, NTy.bool)] (.ret [.var 1 []] 0))
  sites := []

/-- **TL1.** The package of TL1 linked through the numbering: at the second call of the slot
(count `1`), after the instance `0` was used, the call reaches the instance `1`, which is not
blocked, so the package answers it. -/
theorem tl1 (dflt : List (Val nSig)) (st : DenSt nSig) (hav : st.avail = tl1Pkg.initSt.avail)
    (x : List (Val nSig)) :
    let c : CvConf (tl1Pkg.den (fun _ => 2) (slotEnc nSig Unit fun _ => 2)).skel :=
      ⟨st, fun _ j => decide (j.val = 0), [], false⟩
    (tl1Pkg.den (fun _ => 2) (slotEnc nSig Unit fun _ => 2)).skel.blocked c
        ⟨(), ⟨1, by decide⟩, x⟩ = false ∧
      (tl1Pkg.exportProt (Imp := nImp) (fun _ => 2) (slotEnc nSig Unit fun _ => 2)
          (OProt.number (fun _ => 2) dflt)).step (fun _ => 1, c) ((), x) =
        ((tl1Pkg.den (fun _ => 2) (slotEnc nSig Unit fun _ => 2)).prot.step c
            ⟨(), ⟨1, by decide⟩, x⟩).bind fun p =>
          .ret ((Function.update (fun _ => 1) () 2, p.1), numDecode dflt p.2) := by
  intro c
  refine ⟨?_, Pkg.exportProt_number_step _ _ _ dflt tl1Pkg _ c ((), x) (by decide)⟩
  simp [c, CvGame.blocked, Pkg.den, hav, Pkg.inst?, Pkg.guardOk, Pkg.guard?, Pkg.siteList,
    Pkg.initSt, OSet.inst?, OSet.guard?, Mem.guardHolds, Pkg.oset?, slotEnc, tl1Pkg]

end CatCrypt.GameLang.NumberedTest

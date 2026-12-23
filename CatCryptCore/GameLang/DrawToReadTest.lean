/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.DrawToRead
public import CatCryptCore.GameLang.PrimSigTot

/-!
# Tests of replicated draws as reads of a table

A signature `dPrim` with uniform Booleans, indices, tables of two Booleans drawn uniformly and the
symbol `get(t, i)`, the entry of `t` at the slot `i mod 2`. The game

```
foreach i₀ <= n₀ do O(x₅ : bool) := find [] else x₆ <-R bool; return x₆
```

draws `x₆[i₀]` under the replication. Its eager form draws a table `tab₇` in the first activation
and assigns `get(tab₇, i₀)` to `x₆` instead; the two realize one another with bound `0`
(`dGame_indist_eager`, an instance of `Pkg.indist_drawToRead`).

## Main results

* `dPrim`, `dSig`, `dIface`, `dEnc`, `dGame`, `dRead` — the fixture.
* `dGame_eagerArrOk` — the table is fresh in the game.
* `dGame_inst` — the instances of the game.
* `dTabRead` — the reads of the table by the draw.
* `dGame_indist_eager` — the game and its eager form realize one another with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.DrawToReadTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

/-- Type codes of the test: Booleans, replication indices and tables of two Booleans. -/
inductive DTy
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  /-- Tables of two Booleans. -/
  | tab
  deriving DecidableEq

/-- Carriers of the test. -/
def dCar : DTy → Type
  | .bool => Bool
  | .idx => ℕ
  | .tab => Fin 2 → Bool

/-- Decidable equality of the carriers. -/
instance dCar.instDecidableEq (t : DTy) : DecidableEq (dCar t) := by
  cases t <;> unfold dCar <;> infer_instance

/-- Default elements of the carriers. -/
instance dCar.instInhabited (t : DTy) : Inhabited (dCar t) := by
  cases t <;> unfold dCar <;> infer_instance

/-- The draws of the test: uniform Booleans and tables, the index `0`. -/
noncomputable def dDist : (t : DTy) → PMF (dCar t)
  | .bool => PMF.uniformFintype Bool
  | .idx => PMF.pure (0 : ℕ)
  | .tab => PMF.uniformFintype (Fin 2 → Bool)

/-- Function symbols of the test: the entry of a table at a slot. -/
inductive DFn
  /-- The entry of a table at the slot of an index. -/
  | get
  deriving DecidableEq

/-- The signature of the test. -/
noncomputable def dPrim : PrimSig where
  Ty := DTy
  Car := dCar
  dist := dDist
  Fn := DFn
  dom _ := [.tab, .idx]
  cod _ := .bool
  fn _ := fun (t : Fin 2 → Bool) (i : ℕ) => t ⟨i % 2, Nat.mod_lt _ (by decide)⟩
  boolTy := .bool
  ofBool b := (b : Bool)
  idxTy := .idx
  ofIdx n := (n : ℕ)
  toIdx n := (n : ℕ)
  toIdx_ofIdx _ := rfl
  EvName := Empty
  TblName := Empty
  tblTy := Empty.elim

/-- The signature of the test as a signature of games. -/
noncomputable abbrev dSig : CvSig := dPrim.toCvSigTot

/-- The interface of the test: one oracle with two instances, from Booleans to Booleans. -/
def dIface : CvIface where
  Orc := Unit
  Idx _ := Fin 2
  fin _ := inferInstance
  decOrc := inferInstance
  decIdx _ := inferInstance
  Arg _ := Bool
  Res _ := Bool
  Ev := Unit
  decEv := inferInstance

/-- The encodings of the test: an instance by its index, an argument as a Boolean value. -/
noncomputable def dEnc : ExportEnc dSig dIface where
  idx _ i := [i.val]
  arg _ b := [⟨DTy.bool, (b : Bool)⟩]
  res _ _ := false
  ev _ _ := ()

/-- The body of the oracle: a `find` without branches whose else branch draws `x₆`. -/
noncomputable def dBody : Body dSig (ImpSig.empty dSig) :=
  .find .nil (.sample 6 DTy.bool (.ret [.var 6 [.idx 0]] 0))

/-- The game: a replicated oracle drawing a Boolean. -/
noncomputable def dGame : Game dSig dIface where
  init := []
  cells := []
  oracles := .repl 0 0 (.decl () [(5, DTy.bool)] dBody)
  sites := []

/-- The read of the table at the slot of the replication index: `get(tab₇, i₀)`. -/
noncomputable def dRead : Exp dSig := .app DFn.get [.var 7 [], .idx 0]

/-- The table `7` is fresh in the game. -/
theorem dGame_eagerArrOk : dGame.eagerArrOk [(6, dRead)] 7 = true := by
  decide +kernel

/-- **The instances of the game**, under the availability discipline: the instance at `i` binds
the replication index `0` to `i`. -/
theorem dGame_inst (ρ : ParamVal) {av : AvailMap} (hav : AvailMap.Wf av) (i : ℕ)
    {r : IdxEnv × List (Var × dSig.Ty) × Body dSig (ImpSig.empty dSig)}
    (h : dGame.inst? ρ av () [i] = some r) : r = ([(0, i)], [(5, DTy.bool)], dBody) := by
  obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
  rcases sp with _ | n
  · simp only [Pkg.oset?, dGame, Option.some.injEq] at hQ
    subst hQ
    rcases pre with _ | ⟨i', _ | ⟨_, _⟩⟩
    · have hι0 : ι = [] := by
        have := hav _ _ _ hι
        simpa [IdxEnv.vals] using this
      subst hι0
      simp only [List.length_nil, List.drop_zero, OSet.inst?] at hQi
      split_ifs at hQi
      exact (Option.some.inj hQi).symm
    · simp [OSet.inst?] at hQi
    · simp at h2
  · simp [Pkg.oset?, dGame] at hQ

/-- **The reads of the table by the draw**: the slot of the instance `i` is `i`, and
`get(tab₇, i₀)` reads the entry of the table there. -/
noncomputable def dTabRead (ρ : ParamVal) :
    TabRead ρ dEnc dGame [(6, dRead)] 7 DTy.tab (Fin 2) Bool where
  tabV t := t
  dist_tab := (PMF.map_id _).symm
  slot _ i := some i
  slot_inj := by
    rintro ⟨⟩ i ⟨⟩ i' j h h'
    grind
  draw := by
    intro av hav o i ιe xs bs y t k m h hD
    have he := dGame_inst ρ hav i.val h
    unfold dBody at he
    cases he
    simp only [Body.drawsToRead, List.foldl_cons, List.foldl_nil, Body.drawToRead,
      ite_true, Body.find.injEq, Body.assign.injEq, true_and] at hD
    obtain ⟨rfl, -⟩ := hD
    refine ⟨i, rfl, id, (PMF.map_id _).symm, fun mem tv h7 => ?_⟩
    simp only [Exp.evalList, Exp.eval, dRead, Mem.env, h7, Option.getD_some, List.map_nil,
      List.headD_cons, id_eq]
    obtain ⟨n, hn⟩ := i
    interval_cases n <;> rfl

/-- **The game and its eager form realize one another** with bound `0`: the draw of `x₆[i₀]` is
the read `get(tab₇, i₀)` of a table drawn in the first activation. -/
theorem dGame_indist_eager (ρ : ParamVal) :
    Indist (dGame.game ρ dEnc).sys
      (((dGame.mapBody (Body.drawToRead 6 dRead)).withInit (dGame.init ++ [(7, DTy.tab)])).game
        ρ dEnc).sys fun _ _ => 0 :=
  Pkg.indist_drawToRead ρ dEnc dGame 6 7 DTy.tab dRead dGame_eagerArrOk (dTabRead ρ)

end CatCrypt.GameLang.DrawToReadTest

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Bridge
public import CatCryptCore.ForMathlib.PMFUniformDefs

/-!
# Tests of the bridge from packages to keyed games

A game with one oracle that draws a fair bit, stores it in a cell and returns it:

```
cell 0 : bool := false
flip() := x0 <-R bool; cell 0 := x0; return(x0) [site 1]
```

Its typed keyed game accepts every adversary as the hand-written keyed game `tbKeyed`, whose
state records whether `flip` has been called and whose oracle answers the first call with a fair
bit and refuses the others (test TB1, `tb_accept`). The proof is
`Pkg.accept_keyedGame_of_stateMap` with the state map `c ↦ c.used flip ()`; the call through
the body is `Pkg.keyedOracle_unblocked` followed by the run lemmas `Body.runL_lower_sample`,
`Body.runL_lower_setCell` and `Body.runL_lower_ret`, without unfolding `memH`. The game and the
system of `tbKeyed` over the forwarding protocol realize one another at distance `0` (test TB2,
`tb_realizes`).

The signature and the interface are reducible (`abbrev`), so that the run lemmas, whose type
and oracle arguments live in `S.Ty` and `I.Orc`, unify with the bodies of the game at reducible
transparency.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.BridgeTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCConcrete

/-- Type codes of the test: Booleans and replication indices. -/
inductive TbTy
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  deriving DecidableEq

/-- Carriers of the test. -/
def tbCar : TbTy → Type
  | .bool => Bool
  | .idx => ℕ

instance (t : TbTy) : DecidableEq (tbCar t) := by
  cases t <;> unfold tbCar <;> infer_instance

instance (t : TbTy) : Inhabited (tbCar t) := by
  cases t <;> unfold tbCar <;> infer_instance

/-- The coin of the test: a fair bit. -/
noncomputable def tbCoin : PMF Bool := PMF.uniformFintype Bool

/-- The default distributions of the test: a fair bit, and the index `0`. -/
noncomputable def tbDist : (t : TbTy) → PMF (tbCar t)
  | .bool => (tbCoin : PMF Bool)
  | .idx => (PMF.pure 0 : PMF ℕ)

/-- The signature of the test: the Boolean constants are the function symbols. -/
noncomputable abbrev tbSig : CvSig where
  Ty := TbTy
  Car := tbCar
  dist := tbDist
  Fn := Bool
  dom := fun _ => []
  cod := fun _ => .bool
  interp := fun c _ => ⟨.bool, (c : Bool)⟩
  boolTy := .bool
  ofBool := fun b => (b : Bool)
  idxTy := .idx
  ofIdx := fun n => (n : ℕ)
  toIdx := fun n => (n : ℕ)
  toIdx_ofIdx := fun _ => rfl
  EvName := Empty
  TblName := Empty
  tblTy := Empty.elim

/-- The oracle of the test. -/
inductive TbOrc
  /-- The oracle drawing a bit. -/
  | flip
  deriving DecidableEq

/-- The interface of the test: `flip` takes no argument and returns a Boolean. -/
abbrev tbIface : CvIface where
  Orc := TbOrc
  Idx := fun _ => Unit
  fin := fun _ => inferInstance
  decOrc := inferInstance
  decIdx := fun _ => inferInstance
  Arg := fun _ => Unit
  Res := fun _ => Bool
  Ev := Unit
  decEv := inferInstance

/-- The decoding of a returned Boolean. -/
def tbDecBool : List (Val tbSig) → Bool
  | [⟨.bool, b⟩] => b
  | _ => false

/-- The encodings of the test. -/
def tbEnc : ExportEnc tbSig tbIface where
  idx _ _ := []
  arg _ _ := []
  res _ vs := tbDecBool vs
  ev _ _ := ()

/-- The body of `flip`: draw the bit `x0`, store it in the cell `0`, return it. -/
noncomputable def tbBody : Body tbSig (ImpSig.empty tbSig) :=
  .sample 0 TbTy.bool (.setCell 0 (.var 0 []) (.ret [.var 0 []] 1))

/-- The game of the test. -/
noncomputable def tbGame : Game tbSig tbIface where
  init := []
  cells := [(0, TbTy.bool, .app false [])]
  oracles := .decl TbOrc.flip [] tbBody
  sites := []

/-- The parameter values of the test. -/
def tbRho : ParamVal := fun _ => 0

/-- **The hand-written keyed game of the test.** No key; the state records whether `flip` has
been called; the first call returns a fair bit, and every later call is refused. -/
noncomputable def tbKeyed : KeyedGame (CvCall tbIface) (CvOut tbIface) where
  Key := Unit
  State := Bool
  keyDist := PMF.pure ()
  oracle _ s _ :=
    if s then PMF.pure ((none, []), true)
    else tbCoin.map fun v =>
      ((some ⟨TbOrc.flip, CvRet.ret v⟩, []), true)
  init := false

/-- The invariant of the test: the game has not aborted and its initial oracle set is available
at the empty index list. -/
def TbInv (c : CvConf (tbGame.game tbRho tbEnc)) : Prop :=
  c.stopped = false ∧ c.st.1.avail none [] = some []

/-- At a configuration of the invariant, the instance of `flip` is the body `tbBody`. -/
theorem tb_inst (c : CvConf (tbGame.game tbRho tbEnc)) (h : TbInv c) (o : TbOrc) (i : Unit) :
    tbGame.inst? tbRho c.st.1.avail o (tbEnc.idx o i) = some ([], [], tbBody) := by
  cases o
  simp [Pkg.inst?, Pkg.siteList, tbGame, tbEnc, h.2, Pkg.oset?, OSet.inst?]

/-- At a configuration of the invariant, a call is refused exactly when its instance is used. -/
theorem tb_blocked (c : CvConf (tbGame.game tbRho tbEnc)) (h : TbInv c)
    (a : CvCall tbIface) : (tbGame.game tbRho tbEnc).blocked c a = c.used a.1 a.2.1 := by
  rcases a with ⟨⟨⟩, ⟨⟩, ⟨⟩⟩
  have hi : tbGame.inst? tbRho c.st.1.avail TbOrc.flip [] = some ([], [], tbBody) :=
    tb_inst c h TbOrc.flip ()
  have hg : tbGame.guardOk tbRho c.st.1.mem c.st.1.avail TbOrc.flip [] [] = true := by
    simp [Pkg.guardOk_nil, Pkg.guard?, Pkg.siteList, tbGame, h.2, Pkg.oset?, OSet.guard?,
      Mem.guardHolds]
  simp [CvGame.blocked, h.1, Pkg.den, hi, hg, tbEnc]

/-- **One call through the state map.** At a configuration of the invariant, a call of the typed
keyed game of `tbGame`, read through `c ↦ c.used flip ()`, is a call of `tbKeyed`. -/
theorem tb_step (k : TKey tbSig tbGame.init) (c : CvConf (tbGame.game tbRho tbEnc))
    (h : TbInv c) (a : CvCall tbIface) :
    ((tbGame.keyedGame tbRho tbEnc).oracle k c a).map
        (Prod.map id fun c' : CvConf (tbGame.game tbRho tbEnc) => c'.used TbOrc.flip ()) =
      tbKeyed.oracle () (c.used TbOrc.flip ()) a := by
  rcases a with ⟨⟨⟩, ⟨⟩, ⟨⟩⟩
  cases hu : c.used TbOrc.flip ()
  · have hb : (tbGame.game tbRho tbEnc).blocked c ⟨.flip, (), ()⟩ = false := by
      rw [tb_blocked c h]
      exact hu
    rw [tbGame.keyedOracle_unblocked tbRho tbEnc k c _ hb (tb_inst c h .flip ())]
    simp only [tbBody, Body.runL_lower_sample, Body.runL_lower_setCell, Body.runL_lower_ret]
    simp only [tbDist, tbKeyed, Bool.false_eq_true, ite_false]
    erw [PMF.map_comp, PMF.map_bind]
    simp only [Function.comp, PMF.pure_map]
    rw [← PMF.bind_pure_comp]
    congr 1
  · have hb : (tbGame.game tbRho tbEnc).blocked c ⟨.flip, (), ()⟩ = true := by
      rw [tb_blocked c h]
      exact hu
    change (tbGame.keyedOracle tbRho tbEnc k.toList c _).map _ = _
    simp [Pkg.keyedOracle, hb, tbKeyed, PMF.pure_map, hu]

/-- The calls of the typed keyed game of `tbGame` keep the invariant. -/
theorem tb_pres (k : TKey tbSig tbGame.init) (c : CvConf (tbGame.game tbRho tbEnc))
    (h : TbInv c) (a : CvCall tbIface) :
    ∀ z ∈ ((tbGame.keyedGame tbRho tbEnc).oracle k c a).support, TbInv z.2 := by
  intro z hz
  rcases a with ⟨⟨⟩, ⟨⟩, ⟨⟩⟩
  cases hu : c.used TbOrc.flip ()
  · have hb : (tbGame.game tbRho tbEnc).blocked c ⟨.flip, (), ()⟩ = false := by
      rw [tb_blocked c h]
      exact hu
    rw [tbGame.keyedOracle_unblocked tbRho tbEnc k c _ hb (tb_inst c h .flip ())] at hz
    simp only [tbBody, Body.runL_lower_sample, Body.runL_lower_setCell,
      Body.runL_lower_ret] at hz
    erw [PMF.mem_support_map_iff] at hz
    obtain ⟨r, hr, rfl⟩ := hz
    rw [PMF.mem_support_bind_iff] at hr
    obtain ⟨v, -, hr⟩ := hr
    rw [PMF.mem_support_pure_iff] at hr
    subst hr
    refine ⟨by simp [Pkg.ansOf, CvGame.ans, CvGame.next, h.1, CvRet.isAbort, CvRet.map], ?_⟩
    have h2 : (DenSt.fixKey tbGame.init k.toList c.st.1).avail none [] = some [] := by
      grind [DenSt.fixKey_avail, TbInv]
    simpa [Pkg.ansOf, CvGame.ans, CvGame.next, DenSt.after] using h2
  · have hb : (tbGame.game tbRho tbEnc).blocked c ⟨.flip, (), ()⟩ = true := by
      rw [tb_blocked c h]
      exact hu
    change z ∈ (tbGame.keyedOracle tbRho tbEnc k.toList c _).support at hz
    simp only [Pkg.keyedOracle, hb, ite_true, PMF.support_pure] at hz
    subst hz
    exact h

/-- The key distribution of `tbKeyed` is the image of the typed keys of `tbGame`. -/
theorem tb_keyDist : tbKeyed.keyDist = (tkeyDist tbGame.init).map fun _ => () :=
  (PMF.pure_map (fun _ : Unit => ()) ()).symm

/-- **Test TB1.** The typed keyed game of `tbGame` and `tbKeyed` accept every adversary with the
same probability. -/
theorem tb_accept (B : OracleAdv (CvCall tbIface) (CvOut tbIface) Bool) :
    (tbGame.keyedGame tbRho tbEnc).accept B = tbKeyed.accept B :=
  tbGame.accept_keyedGame_of_stateMap tbRho tbEnc tbKeyed (fun _ => ())
    tb_keyDist (fun _ c => c.used TbOrc.flip ())
    (fun _ => TbInv) (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun k c a h => tb_pres k c h a)
    (fun k c a h => tb_step k c h a) B

/-- **Test TB2.** The game `tbGame` and the system of `tbKeyed` over the forwarding protocol
realize one another at distance `0`. -/
theorem tb_realizes :
    Realizes (tbGame.game tbRho tbEnc).sys (OProt.oracle.sys tbKeyed) (fun _ _ => 0) ∧
      Realizes (OProt.oracle.sys tbKeyed) (tbGame.game tbRho tbEnc).sys (fun _ _ => 0) :=
  tbGame.realizes_of_stateMap tbRho tbEnc tbKeyed (fun _ => ())
    tb_keyDist (fun _ c => c.used TbOrc.flip ())
    (fun _ => TbInv) (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) (fun k c a h => tb_pres k c h a)
    (fun k c a h => tb_step k c h a)

end CatCrypt.GameLang.BridgeTest

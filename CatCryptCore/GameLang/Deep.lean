/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Denotation
public import CatCryptCore.Deep.Bridge

/-!
# The SSProve interface of the game language

The effects of a body are handled into SSProve's deep code `RawCode`: `rawH` maps each effect,
at a handler state holding the memory and the events of the call, to code returning its result
and the next handler state. A draw from a type with a uniform code (`UnifCode`) is
`RawCode.sample`; a draw from any other distribution, a `find` and a table `get` are `embed`ded
lifts of their distributions; reads, writes, cell updates, events, pattern matches and table
insertions return their result; a call of an imported operation is an `oracleCall`.
`Prog.runRaw` runs a program against such a handler by recursion on the program.

The memory of a package is threaded through the code, not stored at heap locations: a heap
location holds a value of a finite type, and the arrays, tables and event logs of a package
range over unbounded index lists and entry lists. The heap is left unchanged by the image.

A package becomes a `DeepPackage` with one exported operation (`Pkg.toDeep`), whose argument is
a state of the denotation with a call and whose result is the next state with the outcome of the
call. A game becomes the `CvGame` (`Pkg.deepGame`) whose calls evaluate that operation by
`DeepPackage.evalOp`; it is the reference game `Pkg.game`.

## Main results

* `UnifCode`, `rawH`, `Prog.runRaw` — uniform codes of types, the handler into `RawCode`, and
  the run of a program against it; `rawH_valid`, `runRaw_valid` — the image uses no location.
* `rawH_eval`, `runRaw_eval` — for a game, the evaluation of the image of an effect and of a
  program is the lift of its run under the memory handler `memH`.
* `Pkg.deepCall`, `Pkg.toDeep`, `Pkg.deepGame` — the code of a call, the package as a
  `DeepPackage`, and the game whose calls evaluate the exported operation of the package.
* `Pkg.deepCall_eval`, `Pkg.deepGame_eq`, `Pkg.toDeep_agree` — the evaluation of the code of a
  call is the lift of the body of the reference denotation; the game of the deep image is the
  reference game, and each realizes the other at distance `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCConcrete CatCrypt.Deep

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## The handler into `RawCode` -/

variable (S) in
/-- A uniform code of a type: its carrier is finite and nonempty, and its default distribution
is uniform. -/
structure UnifCode (t : S.Ty) where
  /-- The carrier is finite. -/
  [fin : Fintype (S.Car t)]
  /-- The carrier is nonempty. -/
  [ne : Nonempty (S.Car t)]
  /-- The default distribution is uniform. -/
  dist_eq : S.dist t = @PMF.uniformFintype (S.Car t) fin ne

variable (S) in
/-- The types of a signature with uniform codes; `none` for a type drawn from another
distribution. -/
abbrev UnifCodes := (t : S.Ty) → Option (UnifCode S t)

/-- The handler of the effects of a body into `RawCode`, at a handler state. A draw from a type
with a uniform code is `RawCode.sample`; other draws, `find` and table `get` are lifts of their
distributions; a call of the imported operation `q` is the oracle call numbered `num q`. -/
noncomputable def rawH (ρ : ParamVal) (u : UnifCodes S) (num : Imp.Op → ℕ) :
    (op : CvOp S Imp) → HSt S → RawCode.{0} (op.Res × HSt S)
  | .sample t, s =>
    match u t with
    | some d => .bind (@RawCode.sample (S.Car t) d.fin d.ne) fun v => .ret (v, s)
    | none => .embed (liftPMF ((S.dist t).map fun v => (v, s)))
  | .read ms ι, s => .ret (Exp.evalList (s.1.env ι) ms, s)
  | .write ĩ bs, s => .ret ((), (s.1.write ĩ bs, s.2))
  | .setCell c v, s => .ret ((), ({ s.1 with cell := Function.update s.1.cell c v }, s.2))
  | .event e vs, s => .ret ((), (s.1, s.2 ++ [(e, vs)]))
  | .matchPat p v ι, s => .ret (Pat.matchIn (s.1.env ι) p v, s)
  | .find q ι, s => .embed (liftPMF ((q.dist ρ s.1 ι).map fun r => (r, s)))
  | .insert t vs, s =>
    .ret ((), ({ s.1 with tbl := Function.update s.1.tbl t (s.1.tbl t ++ [vs]) }, s.2))
  | .get t ps c ι, s => .embed (liftPMF ((getDist s.1 ι t ps c).map fun r => (r, s)))
  | .call q vs, s =>
    .bind (.oracleCall (num q) Imp.Q Imp.A (Imp.query q vs)) fun a => .ret (Imp.answer q a, s)

/-- The run of a program against a handler of its effects into `RawCode` with a state. -/
def Prog.runRaw {σ : Type} (h : (op : CvOp S Imp) → σ → RawCode.{0} (op.Res × σ)) {α : Type} :
    Prog S Imp α → σ → RawCode.{0} (α × σ)
  | .pure a, s => .ret (a, s)
  | .liftBind op k, s => .bind (h op s) fun r => Prog.runRaw h (k r.1) r.2

/-- The image of an effect under `rawH` uses no heap location. -/
theorem rawH_valid (ρ : ParamVal) (u : UnifCodes S) (num : Imp.Op → ℕ) (L : LocSet)
    (op : CvOp S Imp) (s : HSt S) : ValidCode L _ (rawH ρ u num op s) := by
  cases op with
  | sample t =>
    rcases hu : u t with _ | d
    · simp only [rawH, hu]
      exact .embedUnchecked _
    · simp only [rawH, hu]
      exact .bind _ _ (@ValidCode.sample _ _ d.fin d.ne) fun _ => .ret _
  | find q ι => exact .embedUnchecked _
  | get t ps c ι => exact .embedUnchecked _
  | call q vs => exact .bind _ _ (.oracleCall _ _ _ _) fun _ => .ret _
  | _ => exact .ret _

/-- The run of a program against `rawH` uses no heap location. -/
theorem runRaw_valid (ρ : ParamVal) (u : UnifCodes S) (num : Imp.Op → ℕ) (L : LocSet)
    {α : Type} (p : Prog S Imp α) (s : HSt S) :
    ValidCode L _ (Prog.runRaw (rawH ρ u num) p s) := by
  induction p generalizing s with
  | pure a => exact .ret _
  | liftBind op k ih => exact .bind _ _ (rawH_valid ρ u num L op s) fun r => ih r.1 r.2

/-! ## Agreement with the memory handler -/

section RunFst

variable {D R α β : Type}

/-- The outputs of a run of a returned value. -/
theorem run_ret_fst (O : Unit → D → PMF (R × Unit)) (a : α) :
    (OracleAdv.run O (.ret a : OracleAdv D R α) ()).map Prod.fst = PMF.pure a := by
  rw [OracleAdv.run_ret, PMF.pure_map]

/-- The outputs of a run of a draw followed by a returned function of the draw. -/
theorem run_rand_fst (O : Unit → D → PMF (R × Unit)) (p : PMF β) (f : β → α) :
    (OracleAdv.run O (.rand p fun b => .ret (f b) : OracleAdv D R α) ()).map Prod.fst =
      p.map f := by
  rw [OracleAdv.run_rand, PMF.map_bind]
  simp only [OracleAdv.run_ret, PMF.pure_map]
  exact PMF.bind_pure_comp f p

/-- The outputs of a run of a composition against an oracle with the unit state. -/
theorem run_bind_fst (O : Unit → D → PMF (R × Unit)) (M : OracleAdv D R β)
    (F : β → OracleAdv D R α) :
    (OracleAdv.run O (M.bind F) ()).map Prod.fst =
      ((OracleAdv.run O M ()).map Prod.fst).bind fun b => (OracleAdv.run O (F b) ()).map Prod.fst
    := by
  rw [OracleAdv.run_bind, PMF.map_bind, PMF.bind_map]
  rfl

end RunFst

/-- For a game, the evaluation of the image of an effect is the lift of its run under the memory
handler. -/
theorem rawH_eval (ρ : ParamVal) (u : UnifCodes S) (num : (ImpSig.empty S).Op → ℕ)
    (op : CvOp S (ImpSig.empty S)) (s : HSt S) :
    (rawH ρ u num op s).eval =
      liftPMF ((OracleAdv.run (noOracle Unit) (memH ρ op s) ()).map Prod.fst) := by
  cases op with
  | sample t =>
    rcases hu : u t with _ | d
    · simp only [rawH, hu]
      exact congrArg liftPMF (run_rand_fst _ _ _).symm
    · simp only [rawH, hu, eval_bind, eval_sample, eval_ret]
      rw [@sample_eq_liftPMF _ d.fin d.ne, liftPMF_bind_pure]
      refine congrArg liftPMF ?_
      rw [← d.dist_eq]
      exact (run_rand_fst _ _ _).symm
  | find q ι => exact congrArg liftPMF (run_rand_fst _ _ _).symm
  | get t ps c ι => exact congrArg liftPMF (run_rand_fst _ _ _).symm
  | call q vs => exact q.elim
  | _ =>
    simp only [rawH, eval_ret, liftPMF_pure]
    exact congrArg liftPMF (run_ret_fst _ _).symm

/-- **Agreement of the handlers.** For a game, the evaluation of the run of a program against
`rawH` is the lift of its run under the memory handler; the heap is unchanged. -/
theorem runRaw_eval (ρ : ParamVal) (u : UnifCodes S) (num : (ImpSig.empty S).Op → ℕ)
    {α : Type} : (p : Prog S (ImpSig.empty S) α) → (s : HSt S) →
    (Prog.runRaw (rawH ρ u num) p s).eval = liftPMF ((runL ρ p s).map Prod.fst)
  | .pure a, s => (liftPMF_pure _).trans (congrArg liftPMF (run_ret_fst _ _).symm)
  | .liftBind op k, s => by
    simp only [Prog.runRaw, eval_bind, runRaw_eval]
    refine (congrArg (fun c => SPComp.bind c _) (rawH_eval ρ u num op s)).trans ?_
    rw [liftPMF_bind_liftPMF]
    exact congrArg liftPMF (run_bind_fst _ _ _).symm

/-! ## Packages as deep packages -/

/-- The code of a call of the instance of `o` at `i` on `a` of a package at the state `st` of its
denotation: the call program of the instance run against `rawH`, then the state after the call
with the decoded outcome and events; `yield` when there is no instance. -/
noncomputable def Pkg.deepCall (ρ : ParamVal) (u : UnifCodes S) (num : Imp.Op → ℕ)
    (enc : ExportEnc S I) (P : Pkg S Imp I) (st : DenSt S) (o : I.Orc) (i : I.Idx o)
    (a : I.Arg o) : RawCode.{0} (DenSt S × CvRet (I.Res o) × List I.Ev) :=
  match P.inst? ρ st.avail o (enc.idx o i) with
  | none => .ret (st, .yield, [])
  | some (ι, xs, b) =>
    .bind (Prog.runRaw (rawH ρ u num) (P.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, []))
      fun r => .ret (st.after ι r.1.2 r.2.1, r.1.1.map (enc.res o),
        r.2.2.map fun ev => enc.ev ev.1 ev.2)

/-- The code of a call uses no heap location. -/
theorem Pkg.deepCall_valid (ρ : ParamVal) (u : UnifCodes S) (num : Imp.Op → ℕ)
    (enc : ExportEnc S I) (P : Pkg S Imp I) (L : LocSet) (st : DenSt S) (o : I.Orc)
    (i : I.Idx o) (a : I.Arg o) : ValidCode L _ (P.deepCall ρ u num enc st o i a) := by
  unfold Pkg.deepCall
  split
  · exact .ret _
  · exact .bind _ _ (runRaw_valid ρ u num L _ _) fun _ => .ret _

variable (S I) in
/-- The argument of the exported operation of `Pkg.toDeep`: a state of the denotation and a
call. -/
abbrev DeepDom := DenSt S × CvCall I

variable (S I) in
/-- The result of the exported operation of `Pkg.toDeep`: the next state, the oracle with the
outcome of its call, and the events of the call. -/
abbrev DeepCod := DenSt S × ((o : I.Orc) × CvRet (I.Res o)) × List I.Ev

/-- The code of the exported operation of `Pkg.toDeep`. -/
noncomputable def Pkg.deepOp (ρ : ParamVal) (u : UnifCodes S) (num : Imp.Op → ℕ)
    (enc : ExportEnc S I) (P : Pkg S Imp I) (x : DeepDom S I) : ValidCodeBundle ∅ (DeepCod S I) :=
  ⟨.bind (P.deepCall ρ u num enc x.1 x.2.1 x.2.2.1 x.2.2.2) fun r =>
      .ret (r.1, ⟨x.2.1, r.2.1⟩, r.2.2),
    .bind _ _ (P.deepCall_valid ρ u num enc ∅ _ _ _ _) fun _ => .ret _⟩

/-- **A package as a `DeepPackage`.** It uses no heap location and exports one operation,
numbered `0`, from a state of the denotation and a call to the next state and the outcome of the
call; the memory of the package is threaded through the code. -/
noncomputable def Pkg.toDeep (ρ : ParamVal) (u : UnifCodes S) (num : Imp.Op → ℕ)
    (enc : ExportEnc S I) (P : Pkg S Imp I) : DeepPackage.{0} where
  locs := ∅
  imports := ⟨[]⟩
  exports := ⟨[(0, DeepDom S I, DeepCod S I)]⟩
  impl _ _ _ h :=
    Eq.rec (motive := fun p _ => p.2.1 → ValidCodeBundle ∅ p.2.2) (P.deepOp ρ u num enc)
      (List.mem_singleton.1 h).symm

/-- The exported operation of `Pkg.toDeep`. -/
theorem Pkg.toDeep_mem (ρ : ParamVal) (u : UnifCodes S) (num : Imp.Op → ℕ)
    (enc : ExportEnc S I) (P : Pkg S Imp I) :
    (0, DeepDom S I, DeepCod S I) ∈ (P.toDeep ρ u num enc).exports.ops :=
  List.mem_singleton_self _

/-- Unfolding lemma of `Pkg.toDeep` at its exported operation: its evaluation is the evaluation of
the code of the call, tagged with the oracle called. -/
theorem Pkg.evalOp_toDeep (ρ : ParamVal) (u : UnifCodes S) (num : Imp.Op → ℕ)
    (enc : ExportEnc S I) (P : Pkg S Imp I) (x : DeepDom S I) :
    (P.toDeep ρ u num enc).evalOp 0 _ _ (P.toDeep_mem ρ u num enc) x =
      SPComp.bind (P.deepCall ρ u num enc x.1 x.2.1 x.2.2.1 x.2.2.2).eval
        fun r => SPComp.pure (r.1, ⟨x.2.1, r.2.1⟩, r.2.2) := by
  rfl

/-- The outcome of a call of the oracle `o` from a result of the exported operation of
`Pkg.toDeep`; `yield` when the result is of another oracle. -/
def deepDec (o : I.Orc) (r : DeepCod S I) : (DenSt S × Unit) × CvRet (I.Res o) × List I.Ev :=
  ((r.1, ()), if h : r.2.1.1 = o then h ▸ r.2.1.2 else .yield, r.2.2)

/-- Decoding the tagged outcomes of a lifted distribution of calls of `o`. -/
theorem map_deepDec_tag (o : I.Orc) (R : PMF (DenSt S × CvRet (I.Res o) × List I.Ev)) :
    SPComp.map (deepDec o) (SPComp.bind (liftPMF R) fun r => SPComp.pure (r.1, ⟨o, r.2.1⟩, r.2.2))
      = liftPMF (R.map fun r => ((r.1, ()), r.2.1, r.2.2)) := by
  unfold SPComp.map
  rw [liftPMF_bind_pure, liftPMF_bind_pure, PMF.map_comp]
  refine congrArg liftPMF (congrArg₂ PMF.map (funext fun x => ?_) rfl)
  simp [deepDec]

/-- **The game of the deep image of a game**: the states, availability and argument checks of the
reference denotation over the empty oracle, and calls evaluating the exported operation of `Pkg.toDeep` by
`DeepPackage.evalOp`. -/
noncomputable def Pkg.deepGame (ρ : ParamVal) (u : UnifCodes S) (num : (ImpSig.empty S).Op → ℕ)
    (enc : ExportEnc S I) (G : Game S I) : CvGame I where
  State := (G.den ρ enc).State × Unit
  init := ((G.den ρ enc).init, ())
  avail s := (G.den ρ enc).avail s.1
  acc s := (G.den ρ enc).acc s.1
  call s o i a := SPComp.map (deepDec o)
    ((G.toDeep ρ u num enc).evalOp 0 _ _ (G.toDeep_mem ρ u num enc) (s.1, ⟨o, i, a⟩))

/-- For a game, the evaluation of the code of a call is the lift of the body of the reference
denotation run over the empty oracle. -/
theorem Pkg.deepCall_eval (ρ : ParamVal) (u : UnifCodes S) (num : (ImpSig.empty S).Op → ℕ)
    (enc : ExportEnc S I) (G : Game S I) (st : DenSt S) (o : I.Orc) (i : I.Idx o)
    (a : I.Arg o) :
    (G.deepCall ρ u num enc st o i a).eval =
      liftPMF ((OracleAdv.run (noOracle Unit) ((G.den ρ enc).body st o i a) ()).map Prod.fst) := by
  rcases h : G.inst? ρ st.avail o (enc.idx o i) with _ | ⟨ι, xs, b⟩
  · simp only [Pkg.deepCall, Pkg.den, h]
    exact (liftPMF_pure _).trans (congrArg liftPMF (run_ret_fst _ _).symm)
  · simp only [Pkg.deepCall, Pkg.den, h, eval_bind, eval_ret, runRaw_eval, liftPMF_bind_pure]
    refine congrArg liftPMF (Eq.trans ?_ (run_bind_fst (noOracle Unit)
      (Prog.run (memH ρ) (G.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, [])) _).symm)
    refine Eq.trans ?_ (congrArg _ (funext fun _ => (run_ret_fst _ _).symm))
    exact (PMF.bind_pure_comp _ _).symm

/-- The game of the deep image of a game is its reference game. -/
theorem Pkg.deepGame_eq (ρ : ParamVal) (u : UnifCodes S) (num : (ImpSig.empty S).Op → ℕ)
    (enc : ExportEnc S I) (G : Game S I) : G.deepGame ρ u num enc = G.game ρ enc := by
  simp only [Pkg.deepGame, Pkg.game, CvCtx.over, pGame]
  congr 1
  funext s o i a
  rw [Pkg.evalOp_toDeep, deepCall_eval]
  exact (map_deepDec_tag o _).trans (congrArg liftPMF (PMF.map_comp _ _ _))

/-- **Agreement of the SSProve image.** The game of the deep image of a game and its reference
game realize one another at distance `0`. -/
theorem Pkg.toDeep_agree (ρ : ParamVal) (u : UnifCodes S) (num : (ImpSig.empty S).Op → ℕ)
    (enc : ExportEnc S I) (G : Game S I) :
    Realizes (G.game ρ enc).sys (G.deepGame ρ u num enc).sys (fun _ _ => 0) ∧
      Realizes (G.deepGame ρ u num enc).sys (G.game ρ enc).sys (fun _ _ => 0) := by
  rw [Pkg.deepGame_eq]
  exact realizes_zero_of_step_eq _ _ rfl fun _ _ => rfl

end CatCrypt.GameLang

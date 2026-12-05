/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.CollTerm.DrawVal
public import CatCryptCore.GameLang.Pass.CollTerm.Law

/-!
# Collision elimination with several terms

CryptoVerif's `simplify` removes the equality tests that a collision term of the model makes
improbable. A collision term (`CollTerm`) names the kind of collision: a test `eq(f(x[ĩ]), M)` of
a function of a draw `x` against a term `M` that does not read `x` (`drawVal`), a test between the
function at two draws of one array (`drawDraw`), or a `collision` statement of the model with its
own probability (`law`). The pass `simplifyColls` removes the tests of a list of terms in turn,
and its bound (`collBound`) is the sum over the terms of the number of tests of the term times its
collision probability.

For `drawVal`, the draws of `x` may be under replications in oracle bodies. The check of the term
(`drawValOk`) requires that `x` is defined only by draws of its type, is call-local (read only in
the body of its draws, after a draw on the path, at the current indices: `Pkg.locB`), and is read
only in tests. The step is proved in three parts over a keyed game `K` of the imports:

* the context (`collTCtx`) turns each draw of `x` into a call `draw(ĩ)` and each test into a call
  `test(ĩ, M)` of the test import (`collTImp`); over the sum of `K` with the test game
  `collTReal`, whose state holds the drawn values at their indices, it realizes the package with
  bound `0` (`Pkg.realizes_collTCtx_real`);
* the test game and the failing test game `collTIdeal` differ by at most the number of tests of a
  reduction times the collision probability (`advantage_collTReal_le`); the number of tests of
  every reduction is bounded by the call bound of the context (`Pkg.callBound`), the sum over the
  test sites of the product of the replication bounds above them
  (`Pkg.realizes_sysOver_sum_collT`);
* the context over the failing test game realizes the package with the draws of `x` removed and
  the tests replaced by `false()` (`Pkg.realizes_collTCtx_ideal`).

For `law xs lhs rhs p`, the draws `xs` are the first draws of the first activation, and the
check (`lawOk`) requires that they are distinct, that no later draw of the first activation and
no argument or definition of a declaration is among them, and that both sides are closed terms
over them (`Exp.lawClosed`). The result replaces each test `eq(lhs, rhs)` by `false()`
(`Body.lawFalse`). The step is an identical-until-bad argument on the memory, stated for every
map of the bodies (`Pkg.realizes_sysOver_mapBody_upToBadMem`): the event is a started state whose
memory satisfies the test of the law (`lawL`). The runs of a body and of its result agree up to
the event (`Body.gateEq_lawFalse`, the case of `Body.gateEq_mapTest` at a body defining no draw):
off the event the test is `false()`, and since the arrays of the draws are never written again,
on it both runs end on the event. The event is reached only at the first activation, with
probability at most `p` by the statement of the law (`toOuterMeasure_run_initFold_le`,
`Pkg.prBad_law_le`). The count of a `law` term is `1`. Reads of the draws outside the test need no
restriction.

The term `drawDraw` is declared; its check refuses.

The development is in five modules below `CollTerm/`, imported by this one: `Defs` (the terms, the
contexts and results, the pass, its count and bound), `TestGames` (the test games, the middle
step, packages related by their activations), `DrawVal` (the coupled runs and the two outer
steps of a `drawVal` term), `UpToBad` (identical until bad on the memory and the equal runs up
to an event) and `Law` (the runs, the probability and the soundness of a `law` term). This module
holds the soundness over imports, the game form and the maps along signature maps.

## Main results

* `CollSyms`, `CollSyms.Valid`, `CollTerm`, `CollTerm.Valid`, `CollTerm.prob` — the symbols of
  equality and `false`, the collision terms and their probabilities.
* `CollSyms.EqAt`, `CollSyms.EqOn`, `CollSyms.EqFn`, `CollSyms.ValidOn`, `CollTerm.EqValid` — the
  values and terms at which `eqF` decides equality; valid symbols decide it at values of the
  argument types of `eqF` (`CollSyms.Valid.eqAt`, `CollSyms.Valid.eqOn`).
* `collTImp`, `collTCtx`, `collTFalse`, `drawValOk`, `drawValRefusal` — the test import, the
  context, the result and the check of a `drawVal` term.
* `simplifyCollTerm`, `CollTerm.count`, `simplifyColls`, `collBound` — the pass of one term and of
  a list of terms, and their counts and bounds.
* `collTReal`, `collTIdeal`, `advantage_collTReal_le` — the test games of a family of draws.
* `Pkg.realizes_sysOver_of_act` — packages over different keyed games related by their
  activations realize each other at distance `0`.
* `RunEqT`, `Body.runEqT_real`, `Body.runEqT_ideal`, `actDistK_collTCtx` — coupled runs of a
  body and of its context against a test game, and the coupled activations.
* `Pkg.realizes_collTCtx_real`, `Pkg.realizes_collTCtx_ideal` — the two outer steps.
* `Body.mapTest`, `Branches.query_mapTest`, `Body.defs_mapTest` — the body with the term of each
  assignment passing a test replaced by a fixed term.
* `gateMem`, `Pkg.prot_step_gateAt`, `Pkg.realizes_sysOver_mapBody_upToBadAt` — identical until
  bad at an event of the state of the denotation that after a call is an event of the memory,
  for a package and the package with its bodies mapped; `Pkg.prot_step_gateMem`,
  `Pkg.realizes_sysOver_mapBody_upToBadMem` — the case of a started state.
* `GateEq`, `Body.lawIdxOk`, `Body.drawTailOk`, `Body.gateEq_mapTest` — runs with equal images
  under `gateMem L` from a state, and the runs of a body and of its `mapTest` up to an event that
  depends on the arrays of a list of variables only.
* `lawOk`, `Body.lawFalse`, `Body.gateEq_lawFalse`, `runMapEq_callTail` — the check and the
  result of a `law` term, and the equal runs up to its event.
* `Mem.slotEnv`, `drawsAt`, `toOuterMeasure_run_drawsAt_le` — the draws of a law written at a
  slot, and the probability that its sides are equal there.
* `OProt.prTrue_sys_step_le`, `toOuterMeasure_run_initFold_le`, `Pkg.prBad_law_le` — the
  probability of the event of a law.
* `Pkg.realizes_lawFalse` — soundness of a valid law over imports.
* `simplifyCollTerm_sound_over`, `simplifyColls_sound_over` — soundness over a keyed game of the
  imports.
* `PassCert.simplifyColls`, `Step.simplifyColls`, `simplifyColls_sound` — the game form.
* `CollTerm.mapSig`, `simplifyColls_mapSig`, `Step.mapsTo_simplifyColls` — along signature maps.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig}

/-! ## Soundness over imports -/

section Sound

variable {Imp : ImpSig S} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc]
  (sy : CollSyms S)

/-- **Soundness of collision elimination for one term over imports**, for a term whose statement
holds and whose tests `eqF` decides. -/
theorem simplifyCollTerm_sound_over (hsy : sy.Valid) (c : CollTerm S) (hc : c.Valid)
    (he : c.EqValid sy) (hImp : Imp.WellSized) {P P' : Pkg S Imp I} (henc : enc.ArgsSized P)
    (h : simplifyCollTerm sy c P = some P') (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K)
      fun _ _ => (c.count ρ enc sy P : ℝ≥0∞) * c.prob := by
  cases c with
  | drawDraw => cases h
  | law xs lhs rhs p =>
    simp only [simplifyCollTerm] at h
    split_ifs at h with hok
    cases h
    intro ζ
    simpa [CollTerm.count, CollTerm.prob] using
      Pkg.realizes_lawFalse ρ enc sy hsy he hok hc K ζ
  | drawVal x t f =>
    simp only [simplifyCollTerm] at h
    split_ifs at h with hok
    cases h
    obtain ⟨r, he⟩ := he
    have h₁ := Pkg.realizes_collTCtx_real ρ enc sy x t f he P hok hImp henc K
    have h₂ := Pkg.realizes_sysOver_sum_collT ρ enc (collTCtx sy x f P) K (S.dist t) (fnVal t f) r
    have h₃ := Pkg.realizes_collTCtx_ideal ρ enc sy x t f hsy P hok K
    intro ζ
    simpa [CollTerm.count, CollTerm.prob] using ((h₁ ζ).triangle (h₂ ζ)).triangle (h₃ ζ)

omit [Fintype I.Orc] in
/-- The result of one term keeps the sizes of the arguments of the exported calls. -/
theorem argsSized_simplifyCollTerm (c : CollTerm S) {P P' : Pkg S Imp I}
    (henc : enc.ArgsSized P) (h : simplifyCollTerm sy c P = some P') : enc.ArgsSized P' := by
  cases c with
  | drawDraw => cases h
  | law xs lhs rhs p =>
    simp only [simplifyCollTerm] at h
    split_ifs at h
    cases h
    exact ExportEnc.argsSized_mapBody _ henc
  | drawVal x t f =>
    simp only [simplifyCollTerm] at h
    split_ifs at h
    cases h
    intro o xs b hd a
    rw [collTFalse, Pkg.decls_mapBody] at hd
    obtain ⟨d, hd', he⟩ := List.mem_map.1 hd
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    exact henc d.1 d.2.1 d.2.2 hd' a

/-- **Soundness of collision elimination for a list of terms over imports**, for terms whose
statements hold and whose tests `eqF` decides. -/
theorem simplifyColls_sound_over (hsy : sy.Valid) (hImp : Imp.WellSized) :
    ∀ (cs : List (CollTerm S)), (∀ c ∈ cs, c.Valid) → (∀ c ∈ cs, c.EqValid sy) →
      ∀ {P P' : Pkg S Imp I}, enc.ArgsSized P →
      simplifyColls sy cs P = some P' → ∀ K : KeyedGame Imp.Q Imp.A,
      Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => collBound ρ enc sy cs P
  | [], _, _, P, P', _, h, K => by
    simp only [simplifyColls, Option.some.injEq] at h
    subst h
    intro ζ
    simpa [collBound] using DistC.refl _
  | c :: cs, hcs, hes, P, P', henc, h, K => by
    simp only [simplifyColls, Option.bind_eq_some_iff] at h
    obtain ⟨P₁, h₁, h₂⟩ := h
    have e₁ := simplifyCollTerm_sound_over ρ enc sy hsy c (hcs c (by simp)) (hes c (by simp))
      hImp henc h₁ K
    have e₂ := simplifyColls_sound_over hsy hImp cs (fun c' hc' => hcs c' (by simp [hc']))
      (fun c' hc' => hes c' (by simp [hc'])) (argsSized_simplifyCollTerm enc sy c henc h₁) h₂ K
    intro ζ
    simpa [collBound, h₁] using (e₁ ζ).triangle (e₂ ζ)

end Sound

/-! ## The game form -/

section GameForm

variable {I : CvIface}

variable (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc] (sy : CollSyms S)

/-- **Soundness of collision elimination on games.** -/
theorem simplifyColls_sound (hsy : sy.Valid) (cs : List (CollTerm S)) (hcs : ∀ c ∈ cs, c.Valid)
    (hes : ∀ c ∈ cs, c.EqValid sy) {G G' : Game S I} (henc : enc.ArgsSized G)
    (h : simplifyColls sy cs G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => collBound ρ enc sy cs G := by
  have h₁ := Pkg.toGame_den ρ enc G emptyImpKeyed
  have h₂ := simplifyColls_sound_over ρ enc sy hsy ImpSig.wellSized_empty cs hcs hes henc h
    emptyImpKeyed
  have h₃ := Pkg.toGame_den ρ enc G' emptyImpKeyed
  rw [Pkg.toGame_game] at h₁ h₃
  intro ζ
  simpa using ((h₁ ζ).symm.triangle (h₂ ζ)).triangle (h₃ ζ)

/-- **Collision elimination as a certified pass**, with the meaning of the symbols, the
statements of the terms and the sizes of the exported arguments as its hypothesis. -/
noncomputable def PassCert.simplifyColls (cs : List (CollTerm S)) : PassCert S I where
  pass := GameLang.simplifyColls sy cs
  Hyp _ enc G := sy.Valid ∧ (∀ c ∈ cs, c.Valid) ∧ (∀ c ∈ cs, c.EqValid sy) ∧ enc.ArgsSized G
  bound ρ enc G _ _ := collBound ρ enc sy cs G
  sound ρ enc _ _ _ hH h := simplifyColls_sound ρ enc sy hH.1 cs hH.2.1 hH.2.2.1 hH.2.2.2 h

/-- **The step `simplifyColls sy cs`**: collision elimination for the terms `cs`. -/
noncomputable def Step.simplifyColls {Sd : Exp S → Exp S → PathFacts S → Prop}
    (cs : List (CollTerm S)) : Step S I Sd :=
  .cert (.simplifyColls sy cs)

end GameForm

/-! ## Along signature maps -/

section Maps

variable {S' : CvSig} (m : CvSig.Map S S')

/-- The symbols along a signature map. -/
def CollSyms.mapSig (sy : CollSyms S) : CollSyms S' := ⟨m.fn sy.eqF, m.fn sy.falseF⟩

/-- A collision term along a signature map. -/
def CollTerm.mapSig : CollTerm S → CollTerm S'
  | .drawVal x t f => .drawVal x (m.ty t) (f.map m.fn)
  | .drawDraw x t f n => .drawDraw x (m.ty t) (f.map m.fn) n
  | .law xs lhs rhs p => .law (xs.map (mapTyPair m)) (lhs.mapSig m) (rhs.mapSig m) p

/-- The tests of a mapped term are the mapped tests. -/
theorem testArg?_mapSig (sy : CollSyms S) (x : Var) (f : Option S.Fn) (e : Exp S) :
    testArg? (sy.mapSig m) x (f.map m.fn) (e.mapSig m) =
      (testArg? sy x f e).map fun p => (Exp.mapSigList m p.1, p.2.mapSig m) := by
  rcases e with _ | _ | _ | _ | ⟨g, _ | ⟨a, _ | ⟨M, _ | ⟨b, l⟩⟩⟩⟩
  all_goals try rfl
  simp only [Exp.mapSig, Exp.mapSigList, testArg?, CollSyms.mapSig, m.fn_inj.eq_iff]
  split_ifs with hg
  · rcases f with _ | fF
    · rcases a with ⟨y, ix⟩ | _ | _ | _ | _ <;> simp only [Exp.mapSig, Option.map_none]
      · split_ifs <;> rfl
    · rcases a with _ | _ | _ | _ | ⟨h, _ | ⟨c, _ | ⟨_, _⟩⟩⟩
      all_goals try rfl
      on_goal 2 => simp [Exp.mapSig, Exp.mapSigList]
      rcases c with ⟨y, ix⟩ | _ | _ | _ | _
      all_goals try rfl
      simp only [Exp.mapSig, Exp.mapSigList, Option.map_some, m.fn_inj.eq_iff]
      split_ifs <;> rfl
  · rfl

variable {Imp : ImpSig S} {Imp' : ImpSig S'} (mi : ImpSig.Map m Imp Imp') {I I' : CvIface}
  (mo : I.Orc → I'.Orc)

section CheckMap

variable (sy : CollSyms S) (x : Var) (f : Option S.Fn) (t : S.Ty)

mutual

/-- The side condition of a mapped body. -/
theorem Body.collTOk_mapSig : ∀ b : Body S Imp,
    (b.mapSig m mi).collTOk (sy.mapSig m) x (f.map m.fn) (m.ty t) = b.collTOk sy x f t
  | .ret ms _ => by simp only [Body.mapSig, Body.collTOk, Exp.occursList_mapSig]
  | .yield => rfl
  | .abort _ => rfl
  | .sample y u k => by
    simp only [Body.mapSig, Body.collTOk, Body.collTOk_mapSig k,
      beq_map_of_injective m.ty_inj]
  | .assign z e k => by
    simp only [Body.mapSig, Body.collTOk, Body.collTOk_mapSig k, testArg?_mapSig]
    rcases testArg? sy x f e with _ | ⟨ix, M⟩ <;>
      simp [Exp.occurs_mapSig, Exp.occursList_mapSig]
  | .letPat p e k₁ k₂ => by
    simp only [Body.mapSig, Body.collTOk, Body.collTOk_mapSig k₁, Body.collTOk_mapSig k₂,
      Pat.occurs_mapSig, Pat.vars_mapSig, Exp.occurs_mapSig]
  | .setCell _ e k => by
    simp only [Body.mapSig, Body.collTOk, Body.collTOk_mapSig k, Exp.occurs_mapSig]
  | .ite c k₁ k₂ => by
    simp only [Body.mapSig, Body.collTOk, Body.collTOk_mapSig k₁, Body.collTOk_mapSig k₂,
      Exp.occurs_mapSig]
  | .find bs k => by
    simp only [Body.mapSig, Body.collTOk, Branches.collTOk_mapSig bs, Body.collTOk_mapSig k]
  | .event _ ms k => by
    simp only [Body.mapSig, Body.collTOk, Body.collTOk_mapSig k, Exp.occursList_mapSig]
  | .insert _ ms k => by
    simp only [Body.mapSig, Body.collTOk, Body.collTOk_mapSig k, Exp.occursList_mapSig]
  | .get _ ps c k₁ k₂ => by
    simp only [Body.mapSig, Body.collTOk, Body.collTOk_mapSig k₁, Body.collTOk_mapSig k₂,
      Pat.any_occurs_mapSigList, Pat.varsList_mapSig, Exp.occurs_mapSig]
  | .call _ _ ms k => by
    simp only [Body.mapSig, Body.collTOk, Body.collTOk_mapSig k, Exp.occursList_mapSig]
  | .hybrid _ _ b₁ b₀ => by
    simp only [Body.mapSig, Body.collTOk, Body.collTOk_mapSig b₁, Body.collTOk_mapSig b₀]

/-- The side condition of mapped branches. -/
theorem Branches.collTOk_mapSig : ∀ bs : Branches S Imp,
    (bs.mapSig m mi).collTOk (sy.mapSig m) x (f.map m.fn) (m.ty t) = bs.collTOk sy x f t
  | .nil => rfl
  | .cons us defd c k rest => by
    simp only [Branches.mapSig, Branches.collTOk, Body.collTOk_mapSig k,
      Branches.collTOk_mapSig rest, Exp.occurs_mapSig, Facts.mapSig, List.any_map,
      Function.comp_def, mapFact, Exp.occursList_mapSig]

end

mutual

/-- The result on a mapped body is the mapped result. -/
theorem Body.collTFalse_mapSig : ∀ b : Body S Imp,
    (b.mapSig m mi).collTFalse (sy.mapSig m) x (f.map m.fn) = (b.collTFalse sy x f).mapSig m mi
  | .ret _ _ | .yield | .abort _ => rfl
  | .sample y u k => by
    simp only [Body.mapSig, Body.collTFalse, Body.collTFalse_mapSig k]
    split_ifs <;> rfl
  | .assign z e k => by
    simp only [Body.mapSig, Body.collTFalse, Body.collTFalse_mapSig k, testArg?_mapSig]
    rcases testArg? sy x f e with _ | _ <;> rfl
  | .letPat p e k₁ k₂ => by
    simp only [Body.mapSig, Body.collTFalse, Body.collTFalse_mapSig k₁,
      Body.collTFalse_mapSig k₂]
  | .setCell _ e k | .event _ e k | .insert _ e k | .call _ _ e k => by
    simp only [Body.mapSig, Body.collTFalse, Body.collTFalse_mapSig k]
  | .ite c k₁ k₂ | .hybrid _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.collTFalse, Body.collTFalse_mapSig k₁,
      Body.collTFalse_mapSig k₂]
  | .get _ _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.collTFalse, Body.collTFalse_mapSig k₁,
      Body.collTFalse_mapSig k₂]
  | .find bs k => by
    simp only [Body.mapSig, Body.collTFalse, Branches.collTFalse_mapSig bs,
      Body.collTFalse_mapSig k]

/-- The result on mapped branches is the mapped result. -/
theorem Branches.collTFalse_mapSig : ∀ bs : Branches S Imp,
    (bs.mapSig m mi).collTFalse (sy.mapSig m) x (f.map m.fn) =
      (bs.collTFalse sy x f).mapSig m mi
  | .nil => rfl
  | .cons us defd c k rest => by
    simp only [Branches.mapSig, Branches.collTFalse, Body.collTFalse_mapSig k,
      Branches.collTFalse_mapSig rest]

end

/-- The check of a `drawVal` term along a signature map. -/
theorem drawValOk_mapSig (P : Pkg S Imp I) :
    drawValOk (sy.mapSig m) x (f.map m.fn) (m.ty t) (P.mapSig m mi mo) =
      drawValOk sy x f t P := by
  have hd : (P.mapSig m mi mo).allDecl (collTDeclOk (sy.mapSig m) x (f.map m.fn) (m.ty t)) =
      P.allDecl (collTDeclOk sy x f t) :=
    Pkg.allDecl_mapSig m mi mo _ _ (fun xs b g => by
      simp only [collTDeclOk, Body.collTOk_mapSig, List.any_map, Function.comp_def, mapTyPair,
        Exp.occursList_mapSig]) P
  simp only [drawValOk, hd, Pkg.wfB_mapSig, Pkg.locB_mapSig]
  simp [Pkg.mapSig, List.all_map, Function.comp_def, mapTyPair, Exp.occurs_mapSig]

mutual

/-- A mapped term is closed over `X` exactly when the term is. -/
theorem Exp.lawClosed_mapSig (X : List Var) :
    ∀ e : Exp S, (e.mapSig m).lawClosed X = e.lawClosed X
  | .var _ [] => rfl
  | .var _ (_ :: _) => rfl
  | .idx _ => rfl
  | .cell _ => rfl
  | .isDef _ _ => rfl
  | .app _ args => by
    simp only [Exp.mapSig, Exp.lawClosed, Exp.lawClosedList_mapSig X args]

/-- `Exp.lawClosed_mapSig` on a list of terms. -/
theorem Exp.lawClosedList_mapSig (X : List Var) :
    ∀ es : List (Exp S), Exp.lawClosedList X (Exp.mapSigList m es) = Exp.lawClosedList X es
  | [] => rfl
  | e :: es => by
    simp only [Exp.mapSigList, Exp.lawClosedList, Exp.lawClosed_mapSig X e,
      Exp.lawClosedList_mapSig X es]

end

variable {lhs rhs : Exp S}

mutual

/-- The `mapTest` of a mapped body, at a test and a replacement that commute with the map, is the
mapped `mapTest`. -/
theorem Body.mapTest_mapSig {tst : Exp S → Bool} {tst' : Exp S' → Bool} (r : Exp S)
    (ht : ∀ e, tst' (e.mapSig m) = tst e) : ∀ b : Body S Imp,
    (b.mapSig m mi).mapTest tst' (r.mapSig m) = (b.mapTest tst r).mapSig m mi
  | .ret _ _ | .yield | .abort _ => rfl
  | .sample y u k => by
    simp only [Body.mapSig, Body.mapTest, Body.mapTest_mapSig r ht k]
  | .assign z e k => by
    cases h : tst e <;>
      simp only [Body.mapSig, Body.mapTest, ht, h, Bool.false_eq_true, ↓reduceIte,
        Body.mapTest_mapSig r ht k]
  | .letPat p e k₁ k₂ => by
    simp only [Body.mapSig, Body.mapTest, Body.mapTest_mapSig r ht k₁,
      Body.mapTest_mapSig r ht k₂]
  | .setCell _ e k | .event _ e k | .insert _ e k | .call _ _ e k => by
    simp only [Body.mapSig, Body.mapTest, Body.mapTest_mapSig r ht k]
  | .ite c k₁ k₂ | .hybrid _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.mapTest, Body.mapTest_mapSig r ht k₁,
      Body.mapTest_mapSig r ht k₂]
  | .get _ _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.mapTest, Body.mapTest_mapSig r ht k₁,
      Body.mapTest_mapSig r ht k₂]
  | .find bs k => by
    simp only [Body.mapSig, Body.mapTest, Branches.mapTest_mapSig r ht bs,
      Body.mapTest_mapSig r ht k]

/-- `Body.mapTest_mapSig` on the branches of a `find`. -/
theorem Branches.mapTest_mapSig {tst : Exp S → Bool} {tst' : Exp S' → Bool} (r : Exp S)
    (ht : ∀ e, tst' (e.mapSig m) = tst e) : ∀ bs : Branches S Imp,
    (bs.mapSig m mi).mapTest tst' (r.mapSig m) = (bs.mapTest tst r).mapSig m mi
  | .nil => rfl
  | .cons us defd c k rest => by
    simp only [Branches.mapSig, Branches.mapTest, Body.mapTest_mapSig r ht k,
      Branches.mapTest_mapSig r ht rest]

end

/-- The result of a mapped law on a mapped body is the mapped result. -/
theorem Body.lawFalse_mapSig : ∀ b : Body S Imp,
    (b.mapSig m mi).lawFalse (sy.mapSig m) (lhs.mapSig m) (rhs.mapSig m) =
      (b.lawFalse sy lhs rhs).mapSig m mi :=
  Body.mapTest_mapSig m mi (.app sy.falseF []) fun e =>
    decide_eq_decide.2 (Exp.mapSig_eq_iff m e (Exp.app sy.eqF [lhs, rhs]))

/-- The result of a mapped law on mapped branches is the mapped result. -/
theorem Branches.lawFalse_mapSig : ∀ bs : Branches S Imp,
    (bs.mapSig m mi).lawFalse (sy.mapSig m) (lhs.mapSig m) (rhs.mapSig m) =
      (bs.lawFalse sy lhs rhs).mapSig m mi :=
  Branches.mapTest_mapSig m mi (.app sy.falseF []) fun e =>
    decide_eq_decide.2 (Exp.mapSig_eq_iff m e (Exp.app sy.eqF [lhs, rhs]))

/-- The check of a `law` term along a signature map. -/
theorem lawOk_mapSig (xs : List (Var × S.Ty)) (P : Pkg S Imp I) :
    lawOk (xs.map (mapTyPair m)) (lhs.mapSig m) (rhs.mapSig m) (P.mapSig m mi mo) =
      lawOk xs lhs rhs P := by
  have hfst : (xs.map (mapTyPair m)).map Prod.fst = xs.map Prod.fst := by
    simp [mapTyPair, Function.comp_def]
  have hinj : Function.Injective (mapTyPair m : Var × S.Ty → Var × S'.Ty) := fun a b h => by
    simp only [mapTyPair, Prod.mk.injEq] at h
    exact Prod.ext h.1 (m.ty_inj h.2)
  have hd : (P.mapSig m mi mo).allDecl (lawDeclOk (xs.map Prod.fst)) =
      P.allDecl (lawDeclOk (xs.map Prod.fst)) :=
    Pkg.allDecl_mapSig m mi mo _ _ (fun xs' b g => by
      simp only [lawDeclOk, Body.defs_mapSig, List.all_map, Function.comp_def, mapTyPair]) P
  have ht : List.take xs.length (P.init.map (mapTyPair m)) = xs.map (mapTyPair m) ↔
      P.init.take xs.length = xs := by
    rw [← List.map_take, (List.map_injective_iff.2 hinj).eq_iff]
  simp only [lawOk, hfst, hd, Exp.lawClosed_mapSig, List.length_map]
  simp only [Pkg.mapSig]
  simp [List.all_map, Function.comp_def, mapTyPair, ← List.map_drop, ht]
  rfl

end CheckMap

/-- **One term along a signature map.** -/
theorem simplifyCollTerm_mapSig (sy : CollSyms S) (c : CollTerm S) (P : Pkg S Imp I) :
    simplifyCollTerm (sy.mapSig m) (c.mapSig m) (P.mapSig m mi mo) =
      (simplifyCollTerm sy c P).map (Pkg.mapSig m mi mo) := by
  cases c with
  | drawDraw => rfl
  | law xs lhs rhs p =>
    simp only [CollTerm.mapSig, simplifyCollTerm, lawOk_mapSig]
    split_ifs
    · simp only [Option.map_some]
      rw [Pkg.mapBody_mapSig m mi mo _ _ (Body.lawFalse_mapSig m mi sy)]
    · rfl
  | drawVal x t f =>
    simp only [CollTerm.mapSig, simplifyCollTerm, drawValOk_mapSig]
    split_ifs
    · simp only [Option.map_some, collTFalse]
      rw [Pkg.mapBody_mapSig m mi mo _ _ (Body.collTFalse_mapSig m mi sy x f)]
    · rfl

/-- **Collision elimination along a signature map.** -/
theorem simplifyColls_mapSig (sy : CollSyms S) :
    ∀ (cs : List (CollTerm S)) (P : Pkg S Imp I),
      simplifyColls (sy.mapSig m) (cs.map (CollTerm.mapSig m)) (P.mapSig m mi mo) =
        (simplifyColls sy cs P).map (Pkg.mapSig m mi mo)
  | [], P => rfl
  | c :: cs, P => by
    simp only [List.map_cons, simplifyColls, simplifyCollTerm_mapSig]
    cases simplifyCollTerm sy c P with
    | none => rfl
    | some P₁ => exact simplifyColls_mapSig sy cs P₁

/-- `simplifyColls` as a step along a signature map. -/
theorem Step.mapsTo_simplifyColls [Fintype I.Orc] [Fintype I'.Orc]
    {Sd : Exp S → Exp S → PathFacts S → Prop} {Sd' : Exp S' → Exp S' → PathFacts S' → Prop}
    (sy : CollSyms S) (cs : List (CollTerm S)) :
    Step.MapsTo (Sd := Sd) (Sd' := Sd') m mo (Step.simplifyColls sy cs)
      (Step.simplifyColls (sy.mapSig m) (cs.map (CollTerm.mapSig m))) :=
  Step.mapsTo_cert m mo fun G G' h => by
    have h' : GameLang.simplifyColls sy cs G = some G' := h
    change GameLang.simplifyColls _ _ _ = _
    rw [simplifyColls_mapSig m (ImpSig.Map.empty m) mo sy cs G, h']
    rfl

end Maps

end CatCrypt.GameLang

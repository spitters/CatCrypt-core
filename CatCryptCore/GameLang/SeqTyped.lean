/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.SimplifySoundTyped
public import CatCryptCore.GameLang.Seq

/-!
# Typed game sequences

A step list whose `simplify` steps carry rules sound at well-typed instances
(`Step S I Rule.SoundTyped`, `GameLang/Pass/SimplifySoundTyped.lean`) is checked by the same
checker as a step list of rules sound at every environment (`Seq.run`, core `GameLang/Seq.lean`,
whose step type takes the soundness of the rules as a parameter). Every game a checked sequence
reaches is well formed, hence well typed under the types it infers (`Seq.run_wf`,
`Seq.run_wellTyped`), so the memories of its denotation are well typed (`Pkg.den_wellTyped`) and
the `simplify` steps are sound at typed rules (`simplify_sound_typed`).

The hypothesis of a `simplify` step at typed rules (`Step.HypTyped`) is that of
`simplify_sound_typed` at the game it simplifies: sized and typed encoded arguments, initial
values of the cells typed without cells, and guards kept by the rewriting; every other step has
its hypothesis `Step.Hyp`. The soundness of the checker (`Seq.sound`) then holds for such step
lists (`Seq.sound_typed`), with the bound `Seq.bound`.

## Main results

* `Seq.run_append`, `Seq.run_singleton` — the checker on an appended step list and on one step.
* `Seq.run_wf`, `Seq.run_wellTyped` — the games of a checked sequence are well formed and well
  typed.
* `Step.HypTyped`, `Seq.HypTyped` — the hypotheses of a step and of a step list at typed rules.
* `Step.sound_typed`, `Seq.sound_typed` — soundness of the checker for step lists whose
  `simplify` steps carry rules sound at well-typed instances.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete

variable {S : CvSig} {I : CvIface}

/-! ## Appended step lists -/

/-- **The checker on an appended step list** runs the two lists in sequence. -/
theorem Seq.run_append {Sd : Exp S → Exp S → PathFacts S → Prop} (ss ss' : List (Step S I Sd))
    (G : Game S I) : Seq.run (ss ++ ss') G = (Seq.run ss G).bind (Seq.run ss') := by
  induction ss generalizing G with
  | nil => simp [Seq.run]
  | cons st ss ih => simp only [List.cons_append, Seq.run, ih, Option.bind_assoc]

/-- **The checker on one step** is the step of the checker. -/
theorem Seq.run_singleton {Sd : Exp S → Exp S → PathFacts S → Prop} (st : Step S I Sd)
    (G : Game S I) : Seq.run [st] G = st.run G := by
  simp [Seq.run]

/-! ## Typed game sequences -/

/-- **The games of a checked sequence are well formed**, at every soundness of rules. -/
theorem Seq.run_wf {Sd : Exp S → Exp S → PathFacts S → Prop} :
    ∀ (ss : List (Step S I Sd)) {G G' : Game S I}, G.WF → Seq.run ss G = some G' → G'.WF
  | [], _, _, hG, h => by
    cases h
    exact hG
  | st :: ss, G, G', _, h => by
    simp only [Seq.run, Option.bind_eq_some_iff] at h
    obtain ⟨G₁, h₁, h₂⟩ := h
    exact Seq.run_wf ss (Step.run_wf h₁) h₂

/-- **The games of a checked sequence are well typed** under the types they infer, at every
soundness of rules. -/
theorem Seq.run_wellTyped {Sd : Exp S → Exp S → PathFacts S → Prop} (ss : List (Step S I Sd))
    {G G' : Game S I} (hG : G.WF)
    (h : Seq.run ss G = some G') : G'.WellTyped G'.tyEnv :=
  Pkg.wellTyped_of_wf (Seq.run_wf ss hG h)

/-! ## Soundness of typed game sequences -/

section Sound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **The hypothesis of a step at typed rules** at the game `G`: for `simplify R h`, sized and
typed encoded arguments, initial values of the cells typed without cells, and guards kept by the
rewriting of `R`, and the facts over array reads kept along the system (the hypotheses of
`simplify_sound_typed`); for every other step, its hypothesis
`Step.Hyp`. -/
def Step.HypTyped : Step S I Rule.SoundTyped → Game S I → Prop
  | .simplify R h, G => enc.ArgsSized G ∧ enc.ArgsTyped G ∧
      (∀ c ∈ G.cells, Exp.HasTy ⟨G.tyEnv.var, []⟩ c.2.2 c.2.1) ∧
      G.mapGuard (simpGuard R h.fuel) = G ∧ G.DenArrKept ρ enc
  | st, G => st.Hyp ρ enc G

/-- The hypotheses of the steps of a typed sequence, each at the game the sequence reaches before
it. -/
def Seq.HypTyped : List (Step S I Rule.SoundTyped) → Game S I → Prop
  | [], _ => True
  | st :: ss, G => st.HypTyped ρ enc G ∧ ∀ G' : Game S I, st.run G = some G' → Seq.HypTyped ss G'

/-- The hypothesis of a step at typed rules gives its hypothesis `Step.Hyp`. -/
theorem Step.hyp_of_hypTyped {st : Step S I Rule.SoundTyped} {G : Game S I}
    (h : st.HypTyped ρ enc G) : st.Hyp ρ enc G := by
  cases st <;> first | exact h | trivial

/-- **Soundness of a step at typed rules.** A well-formed game and the game a step whose
`simplify` carries rules sound at well-typed instances returns are indistinguishable with the
bound of the step, under its hypothesis at typed rules. -/
theorem Step.sound_typed (TS : S.Typed) (st : Step S I Rule.SoundTyped) {G G' : Game S I}
    (hG : G.WF) (hH : st.HypTyped ρ enc G) (h : st.run G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys (st.bound ρ enc G) := by
  refine Step.pass_sound_of ρ enc st hG (Step.hyp_of_hypTyped ρ enc hH) (fun R hs hst h' => ?_)
    (Step.run_eq_some h).1
  subst hst
  obtain ⟨hS, hT, hc, hg, hA⟩ := hH
  exact simplify_sound_typed ρ TS enc hs hG hc hS hT hg hA h'

/-- **Soundness of the checker at typed rules.** A well-formed game and the game a step list
whose `simplify` steps carry rules sound at well-typed instances returns are indistinguishable
with the bound of the sequence, under the hypotheses of its steps at typed rules. -/
theorem Seq.sound_typed (TS : S.Typed) :
    ∀ (ss : List (Step S I Rule.SoundTyped)) {G G' : Game S I}, G.WF →
    Seq.HypTyped ρ enc ss G → Seq.run ss G = some G' →
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys (Seq.bound ρ enc ss G)
  | [], G, G', _, _, h => by
    cases h
    exact fun ζ => DistC.refl _
  | st :: ss, G, G', hG, hH, h => by
    simp only [Seq.run, Option.bind_eq_some_iff] at h
    obtain ⟨G₁, h₁, h₂⟩ := h
    have hs := (Step.sound_typed ρ enc TS st hG hH.1 h₁).trans
      (Seq.sound_typed TS ss (Step.run_wf h₁) (hH.2 G₁ h₁) h₂)
    simp only [Seq.bound, h₁]
    exact hs

end Sound

end CatCrypt.GameLang

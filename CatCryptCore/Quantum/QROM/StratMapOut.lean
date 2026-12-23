/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SigGameStrat

/-!
# The output map on strategies

An environment `QStrat` whose outputs are of type `O'` becomes an environment with outputs of
type `O` by a map `f : O → O'` applied before each observation (`stratMapOut`). A challenger
step that factors through another step followed by a map `φ` of the state and `f` of the output
runs every environment as the other step runs the environment with mapped outputs
(`cloop_mapOut`). The challenger with fresh coins at a signer whose outputs are encoded by
`enc` is such a step: it is the challenger at the signer followed by the map `recMap g` of the
record and `outMap g` of the answer, where `g` is the encoding of the answers
(`coinStep_bind_enc`).

## Main definitions

* `stratMapOut` — an environment with its outputs mapped before each observation
* `outMap` — the output of the QROM interface with the answer of a round mapped
* `recMap` — the state of an adaptive signer with its recorded answers mapped

## Main results

* `cloop_mapOut` — a step that factors through another step and two maps runs every
  environment as the other step runs the environment with mapped outputs
* `coinStep_bind_enc` — the challenger with fresh coins at an encoded signer factors through
  the challenger at the signer
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum CatCrypt.Quantum.ReactiveUC

noncomputable section

namespace CatCrypt.Quantum.QROM

/-- The environment `Z` with each output mapped by `f` before `Z` observes it. -/
def stratMapOut {ζ E O O' : Type} {d : ℕ} (f : O → O') (Z : QStrat ζ E O' d) :
    QStrat ζ E O d :=
  { Z with obs := fun z o => Z.obs z (f o) }

/-- The output of the QROM interface with the answer of a round mapped by `g`. -/
def outMap {a a' : ℕ} (g : Fin a → Fin a') : QROMOut a → QROMOut a'
  | .done => .done
  | .answer x => .answer (g x)

/-- The state of an adaptive signer with each recorded answer mapped by `g`. -/
def recMap {c a a' : ℕ} (g : Fin a → Fin a') (s : SignerState c a) : SignerState c a' :=
  (fun y => (s.1 y).map g, s.2)

/-- A challenger step that is another step followed by maps `φ` of the state and `f` of the
output runs a strategy as the other step runs the strategy with its outputs mapped by `f`. -/
theorem cloop_mapOut {τ τ' ζ E O O' : Type} {d : ℕ} (st : τ → E → CPComp d (τ × O))
    (st' : τ' → E → CPComp d (τ' × O')) (φ : τ → τ') (f : O → O')
    (h : ∀ t e, st' (φ t) e = CPComp.qbind (st t e) fun p => CPComp.qpure (φ p.1, f p.2))
    (Z : QStrat ζ E O' d) : ∀ (k : ℕ) (z : ζ) (t : τ),
      cloop st' Z k (z, φ t) =
        CPComp.qbind (cloop st (stratMapOut f Z) k (z, t)) fun c => CPComp.qpure (c.1, φ c.2) := by
  intro k
  induction k with
  | zero => intro z t; simp only [cloop, CPComp.qpure_qbind]
  | succ k ih =>
    intro z t
    simp only [cloop, h, ih, stratMapOut, CPComp.qbind_assoc, CPComp.qpure_qbind]

/-- **The challenger with fresh coins at an encoded signer.** The step at the outputs of the
signer encoded by `enc` and the record mapped by `g` is the step at the outputs of the signer,
followed by the maps `recMap g` of the state and `outMap g` of the output, where `g` is the
encoding of the answers. -/
theorem coinStep_bind_enc {m n w c a a' T : ℕ} [NeZero n] {Msg β β' Co : Type} [Fintype Co]
    [Nonempty Co] (H : Fin m → Fin n) (eQ : Msg × Fin T ≃ Fin c) (eA : Option β ≃ Fin a)
    (eA' : Option β' ≃ Fin a') (out : Msg → Co → Option β) (enc : β → Option β')
    (s : SignerState c a) (e : QROMEvent c) :
    coinStep (w := w) H eQ eA' (fun μ ω => (out μ ω).bind enc)
        (recMap (fun x => eA' ((eA.symm x).bind enc)) s) e =
      CPComp.qbind (coinStep (w := w) H eQ eA out s e) fun p =>
        CPComp.qpure (recMap (fun x => eA' ((eA.symm x).bind enc)) p.1,
          outMap (fun x => eA' ((eA.symm x).bind enc)) p.2) := by
  cases e with
  | query => simp [coinStep, outMap, CPComp.qbind_assoc, CPComp.qpure_qbind]
  | round y =>
    rcases hs : s.1 y with _ | b
    · by_cases h0 : s.2 = 0
      · simp [coinStep, signerRound, recMap, outMap, hs, h0, CPComp.qpure_qbind]
      · simp only [coinStep, signerRound, recMap, outMap, hs, h0, ↓reduceIte, CPComp.qbind,
          CPComp.qpure, Quantum.SubInstrument.bind_assoc, Quantum.SubInstrument.pure_bind,
          Equiv.symm_apply_apply, Option.map_none]
        congr 1
        funext ω
        congr 3
        funext y'
        by_cases hy : y' = y <;> simp [hy]
    · simp [coinStep, signerRound, recMap, outMap, hs, CPComp.qpure_qbind]

end CatCrypt.Quantum.QROM

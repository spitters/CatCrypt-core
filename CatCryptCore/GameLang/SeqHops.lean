/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Corr

/-!
# Game sequences as chains of hops

An imported CryptoVerif proof is a sequence of games `G 0, G 1, …, G n` with a hop between
consecutive games. A hop that the checker accepts is a realization by `Seq.sound` (core
`GameLang/Seq.lean`); a hop it refuses (a gap of the import or a step listed open) is a
realization stated as a hypothesis. Either way the hop `i` is a realization of `G (i + 1)` by
`G i` at a bound `ε i`, and the chain composes to a realization of the last game by the first at
the sum of the bounds (`Seq.realizes_hops`). An event bound or a bound of a query on the log at
the last game then holds at the first game, with the sum of the hop bounds at the environment of
the query (`Seq.event_hops`, `Seq.corr_hops`). A query of an import is thus stated over its whole
sequence, conditional only on the hops the checker does not accept and on the conclusion that
CryptoVerif draws at the last game.

## Main results

* `Seq.realizes_hops` — a chain of realizations composes, at the sum of the bounds.
* `Seq.event_hops` — an event bound at the last game of a chain holds at the first game.
* `Seq.corr_hops` — a bound of a query on the log at the last game holds at the first game.
* `Seq.realizes_hop_run` — a hop accepted by the checker is a hop of a chain.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.CryptoVerifLogic
open scoped ENNReal

variable {S : CvSig} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)

/-- **A chain of hops composes.** If each game `G i`, `i < n`, realizes the next one at the bound
`ε i`, the first game realizes the game `G n` at the sum of the bounds. -/
theorem Seq.realizes_hops (G : ℕ → Game S I) (ε : ℕ → CvBound I) :
    ∀ n : ℕ, (∀ i < n, Realizes ((G i).game ρ enc).sys ((G (i + 1)).game ρ enc).sys (ε i)) →
      Realizes ((G 0).game ρ enc).sys ((G n).game ρ enc).sys
        fun ζ Z => ∑ i ∈ Finset.range n, ε i ζ Z
  | 0, _ => by
    simp only [Finset.range_zero, Finset.sum_empty]
    exact fun ζ => DistC.refl _
  | n + 1, h => by
    have hn := Seq.realizes_hops G ε n fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hs := Realizes.trans hn (h n (Nat.lt_succ_self n))
    simp only [Finset.sum_range_succ]
    exact hs

/-- **A hop accepted by the checker.** The steps of the checker that reach the next game, with
their hypotheses, give the hop at the bound of the steps. -/
theorem Seq.realizes_hop_run {ss : List (Step S I)} {G G' : Game S I} (hG : G.WF)
    (hH : Seq.Hyp ρ enc ss G) (h : Seq.run ss G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys (Seq.bound ρ enc ss G) :=
  Seq.sound ρ enc ss hG hH h

/-- **An event along a chain of hops.** If the event `e` has probability at most `δ` in the last
game of a chain, it has probability at most `δ` plus the sum of the hop bounds, at the environment
that watches `e`, in the first game. -/
theorem Seq.event_hops (G : ℕ → Game S I) (ε : ℕ → CvBound I) (n : ℕ)
    (h : ∀ i < n, Realizes ((G i).game ρ enc).sys ((G (i + 1)).game ρ enc).sys (ε i))
    {e : I.Ev} {δ : CvBound I} (hδ : CvEventBound ((G n).game ρ enc) e δ) :
    CvEventBound ((G 0).game ρ enc) e fun ζ Z =>
      δ ζ Z + ∑ i ∈ Finset.range n, ε i (ζ × Bool) (watchEnv Z (cvWatch e)) :=
  CvEventBound.transport (Seq.realizes_hops ρ enc G ε n h) hδ

/-- **A query on the log along a chain of hops.** If the query `φ` is violated with probability
at most `δ` in the last game of a chain, it is violated with probability at most `δ` plus the sum
of the hop bounds, at the environment that keeps the observed events, in the first game. -/
theorem Seq.corr_hops (G : ℕ → Game S I) (ε : ℕ → CvBound I) (n : ℕ)
    (h : ∀ i < n, Realizes ((G i).game ρ enc).sys ((G (i + 1)).game ρ enc).sys (ε i))
    {φ : CvCorr I} {δ : CvBound I} (hδ : CvCorrBound ((G n).game ρ enc) φ δ) :
    CvCorrBound ((G 0).game ρ enc) φ fun ζ Z =>
      δ ζ Z + ∑ i ∈ Finset.range n, ε i (ζ × List I.Ev) (corrEnv Z φ) :=
  CvCorrBound.transport (Seq.realizes_hops ρ enc G ε n h) hδ

end CatCrypt.GameLang

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.PassSquare
public import CatCryptCore.GameLang.Pass.LinkOver

/-!
# Horizontal pasting of squares of protocols: link at constant grades

The objects of the level `linkLevel` are oracle interfaces `(Q, A)`. A program from `(Q', A')` to
`(Q, A)` is a protocol over the oracle `(Q', A')` exporting `(Q, A)`, of any state type; the
composite of `R` from `a` to `b` and `P` from `b` to `c` is the link `P.link R` (core
`GameLang/Link.lean`). The square of grade `g : ℝ≥0∞` with top `P` and bottom `P'` states that,
over every keyed game `K` of the imports, the keyed games `K.over P` and `K.over P'` are at
advantage at most `g` for every adversary. Identity squares, monotonicity and vertical pasting
are the laws of the metric theory of oracle games (`gameTheory_metric`). Horizontal pasting adds
the grades: the link of the bottoms is compared with the link of the tops through the link of the
bottom of the second square with the top of the first, by the reductions through a link
(`KeyedGame.accept_over_link`, `KeyedGame.accept_over`).

The grades are constants, uniform over the adversaries: the squares of `linkLevel` are
statistical squares. A computational square, whose bound depends on the adversary, is reindexed
by the reduction through the context when it is pasted with a context (`OProt.indist_link`,
`Pkg.indist_sysOver`, `cryptoBound`); this grade depends on the context, which a grade map of
`GradedLevelH` does not see.

The link of packages `Pkg.link` is a composite of this level, so a square of the importing
package and a square of the exported package paste to a square of the link
(`Pkg.link_sq_linkLevel`). A square of the level gives the realization of the systems of every
protocol over the two keyed games at the same constant bound (`linkLevel_indist_sys`).

The hybrid argument over a parameter (`hybrid_sound`, core `GameLang/Pass/Hybrid.lean`) is a
vertical chain at the level `gameValLevel S I H enc`, whose programs are the valuations of one
game `H`; the chain is built by `wrp_hybrid_upto` (`hybrid_sound_upto`).

## Main definitions

* `linkLevel`: the graded level with horizontal composition of protocols under link.
* `gameValLevel S I H enc`: the level of realization at the valuations of the game `H`.

## Main results

* `Pkg.link_sq_linkLevel`: squares of two packages paste to a square of their link.
* `linkLevel_indist_sys`: a square of `linkLevel` is a realization of systems.
* `hybrid_sound_upto`: the hybrid argument over a parameter by `wrp_hybrid_upto`.

## Search words

graded level, horizontal pasting, horizontal composition, link, context, protocol, keyed game,
statistical square, hybrid argument, valuation, game hop
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
  CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Refinement.WRPGradedLevel
open scoped ENNReal

/-! ## Protocols under link -/

/-- The advantage between two keyed games seen through links with the same imported protocol `R`
is the advantage between `K.over R` seen through the two importing protocols. -/
theorem KeyedGame.advantage_over_link_left {τ τ' υ E O Q A Q' A' : Type}
    (K : KeyedGame Q' A') (P : OProt τ E O Q A) (P' : OProt τ' E O Q A)
    (R : OProt υ Q A Q' A') (B : OracleAdv E O Bool) :
    KeyedGame.advantage (K.over (P.link R)) (K.over (P'.link R)) B =
      KeyedGame.advantage ((K.over R).over P) ((K.over R).over P') B := by
  grind [KeyedGame.advantage, KeyedGame.accept_over_link, KeyedGame.accept_over]

/-- The advantage between two keyed games seen through links with the same importing protocol
`P` is the advantage of the reduction of the adversary through `P` between `K` seen through the
two imported protocols. -/
theorem KeyedGame.advantage_over_link_right {τ υ υ' E O Q A Q' A' : Type}
    (K : KeyedGame Q' A') (P : OProt τ E O Q A) (R : OProt υ Q A Q' A')
    (R' : OProt υ' Q A Q' A') (B : OracleAdv E O Bool) :
    KeyedGame.advantage (K.over (P.link R)) (K.over (P.link R')) B =
      KeyedGame.advantage (K.over R) (K.over R') (P.simRed B) := by
  grind [KeyedGame.advantage, KeyedGame.accept_over_link]

/-- **The level of protocols under link, at constant grades.** Objects are oracle interfaces; a
program from `a` to `b` is a protocol over the oracle `a` exporting `b`; the composite of `R` and
`P` is the link `P.link R`. The square of grade `g` with top `P` and bottom `P'` states that over
every keyed game `K` of the imports, `K.over P` realizes `K.over P'` in the theory of oracle games
at the constant bound `g`. Horizontal pasting adds the grades. -/
noncomputable def linkLevel :
    GradedLevelH (fun a b : Type × Type => Σ υ : Type, OProt υ b.1 b.2 a.1 a.2) ℝ≥0∞ where
  Sq {a b} g P P' := ∀ K : KeyedGame a.1 a.2,
    (gameTheory b.1 b.2).Realizes (K.over P.2) (K.over P'.2) fun _ => g
  id P K B := AdvTheory.Realizes.refl (K.over P.2) B
  mono h hg K := (h K).mono fun _ => hg
  vcomp h₁ h₂ K := (h₁ K).trans (h₂ K)
  comp R P := ⟨_, P.2.link R.2⟩
  hgrade g₁ g₂ := g₁ + g₂
  hcomp {_ _ _ g₁ g₂ R R' P P'} h₁ h₂ K B := by
    change KeyedGame.advantage (K.over (P.2.link R.2)) (K.over (P'.2.link R'.2)) B ≤ g₁ + g₂
    calc KeyedGame.advantage (K.over (P.2.link R.2)) (K.over (P'.2.link R'.2)) B
        ≤ KeyedGame.advantage (K.over (P.2.link R.2)) (K.over (P'.2.link R.2)) B +
            KeyedGame.advantage (K.over (P'.2.link R.2)) (K.over (P'.2.link R'.2)) B :=
          AdvTheory.Metric.adv_triangle (T := gameTheory _ _) _ _ _ B
      _ ≤ g₂ + g₁ := add_le_add
          ((KeyedGame.advantage_over_link_left K P.2 P'.2 R.2 B).trans_le
            (h₂ (K.over R.2) B))
          ((KeyedGame.advantage_over_link_right K P'.2 R.2 R'.2 B).trans_le
            (h₁ K (P'.2.simRed B)))
      _ = g₁ + g₂ := add_comm _ _

/-- **A square of the level is a realization of systems.** If `P` and `P'` form a square of
`linkLevel` of grade `g`, the system of every protocol `C` over `K.over P` realizes its system
over `K.over P'` at the constant bound `g`. -/
theorem linkLevel_indist_sys {a b : Type × Type} {g : ℝ≥0∞}
    {P P' : Σ υ : Type, OProt υ b.1 b.2 a.1 a.2} (h : linkLevel.Sq g P P')
    (K : KeyedGame a.1 a.2) {τ E O : Type} (C : OProt τ E O b.1 b.2) :
    Indist (C.sys (K.over P.2)) (C.sys (K.over P'.2)) fun _ _ => g :=
  Realizes.mono (Realizes.ofOracleGame C _ _) fun _ Z => h K (C.reduction Z)

variable {S : CvSig} {Imp Imp₂ : ImpSig S} {I I₂ : CvIface}

/-- **Squares of two packages paste to a square of their link.** If the protocols of the contexts
of `P₁` and `P₁'` form a square of grade `g₁`, and the packages `P₂` and `P₂'` with the import
encoding `N` form a square of grade `g₂` as protocols exporting the imports, then the links
`Pkg.link P₁ P₂ N` and `Pkg.link P₁' P₂' N` form a square of grade `g₂ + g₁`. -/
theorem Pkg.link_sq_linkLevel {σ : Type} (ρ : ParamVal) (enc₁ : ExportEnc S I)
    {P₁ P₁' : Pkg S Imp I} (enc₂ : ExportEnc S I₂) {P₂ P₂' : Pkg S Imp₂ I₂}
    (N : OProt σ Imp.Q Imp.A (CvCall I₂) (CvOut I₂)) {g₁ g₂ : ℝ≥0∞}
    (h₁ : linkLevel.Sq (a := (Imp.Q, Imp.A)) (b := (CvCall I, CvOut I)) g₁
      ⟨_, (P₁.den ρ enc₁).prot⟩ ⟨_, (P₁'.den ρ enc₁).prot⟩)
    (h₂ : linkLevel.Sq (a := (Imp₂.Q, Imp₂.A)) (b := (Imp.Q, Imp.A)) g₂
      ⟨_, P₂.exportProt ρ enc₂ N⟩ ⟨_, P₂'.exportProt ρ enc₂ N⟩) :
    linkLevel.Sq (a := (Imp₂.Q, Imp₂.A)) (b := (CvCall I, CvOut I)) (g₂ + g₁)
      ⟨_, Pkg.link ρ enc₁ P₁ enc₂ P₂ N⟩ ⟨_, Pkg.link ρ enc₁ P₁' enc₂ P₂' N⟩ := by
  intro K
  exact linkLevel.hcomp (a := (Imp₂.Q, Imp₂.A)) (b := (Imp.Q, Imp.A))
    (c := (CvCall I, CvOut I)) h₂ h₁ K

/-! ## The hybrid argument at the valuations of a game -/

/-- **The level of realization at the valuations of a game** `H` of signature `S` and interface
`I` with the encoding `enc`: a program is a valuation, and the square of grade `b` from `ρ` down
to `ρ'` is `Indist (H.game ρ enc).sys (H.game ρ' enc).sys b`. The laws are those of
`realizesLevel`. -/
def gameValLevel (S : CvSig) (I : CvIface) (H : Game S I) (enc : ExportEnc S I) :
    GradedLevel (fun _ _ : Unit => ParamVal) (CvBound I) where
  Sq b ρ ρ' := Indist (H.game ρ enc).sys (H.game ρ' enc).sys b
  id ρ := realizes_self (H.game ρ enc).sys
  mono h hb := h.mono fun ζ => hb ζ
  vcomp h₁ h₂ := h₁.trans h₂

attribute [graded_level] gameValLevel

/-- **Hybrid argument over a parameter, by the level of valuations.** If the game at `ρ[k ↦ j]`
realizes the game at `ρ[k ↦ j + 1]` with bound `ε j` for each `j < N`, the game at `ρ[k ↦ 0]`
realizes the game at `ρ[k ↦ N]` with bound `∑_{j<N} ε j`: each step of the induction on `N` is
the vertical pasting of `wrp_hybrid_upto` through `ρ[k ↦ N]`. -/
theorem hybrid_sound_upto (ρ : ParamVal) (enc : ExportEnc S I) (H : Game S I) (k : ParamId)
    (N : ℕ) (ε : ℕ → (ζ : Type) → Env (Strat ζ (CvCall I) (CvOut I)) ζ → ℝ≥0∞)
    (hstep : ∀ j < N, Indist (H.game (Function.update ρ k j) enc).sys
      (H.game (Function.update ρ k (j + 1)) enc).sys (ε j)) :
    Indist (H.game (Function.update ρ k 0) enc).sys (H.game (Function.update ρ k N) enc).sys
      fun ζ Z => ∑ j ∈ Finset.range N, ε j ζ Z := by
  induction N with
  | zero => simpa using realizes_self (H.game (Function.update ρ k 0) enc).sys
  | succ N ih =>
    have h₁ := ih fun j hj => hstep j (by omega)
    have h₂ := hstep N (by omega)
    simp only [Finset.sum_range_succ]
    wrp_hybrid_upto [Function.update ρ k N]

end CatCrypt.GameLang

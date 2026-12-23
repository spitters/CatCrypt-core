/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCOracleGame
public import CatCryptCore.Crypto.UCTransparentMulti

/-!
# Advantage theories and their pullbacks

An *advantage theory* (`AdvTheory`) consists of systems, tests and the advantage of a test
between two systems; `x` realizes `y` with bound `b` (`AdvTheory.Realizes`) when every test `t`
has advantage at most `b t`. A *pullback* between advantage theories (`AdvPullback T T'`) is a
relation `Rel` from the systems of `T` to the systems of `T'` (the graph of a possibly partial
map of systems) and a map `pull` from the tests of `T'` to the tests of `T` such that, for related
pairs, the advantage of `t` between the images is the advantage of `pull t` between the sources.

**Pullback law** (`AdvPullback.realizes_rel`): a realization with bound `b` in `T` gives a
realization with bound `b ∘ pull` in `T'` between related systems. Pullbacks compose
(`AdvPullback.comp`, with `pull` composed contravariantly) with unit `AdvPullback.id`.

Two advantage theories are defined here: the environment theory `envTheory E O` of reactive
systems tested by environments, and the oracle-game theory `gameTheory Q A` of keyed games tested
by oracle adversaries. A protocol `P` over an oracle interface gives the pullback
`OProt.toAdvPullback` from oracle games to reactive systems, which pulls an environment `Z` back
to the oracle adversary `P.reduction Z`.

## Main definitions

* `AdvTheory`, `AdvTheory.Realizes`, `envTheory`, `gameTheory`
* `AdvPullback`, `AdvPullback.id`, `AdvPullback.comp`
* `OProt.toAdvPullback`

## Main results

* `AdvPullback.realizes_rel`: the pullback law.
* `envTheory_realizes_iff`: realization in `envTheory` is `Realizes`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open scoped ENNReal

universe u v u' v' u'' v''

/-! ## Advantage theories and their pullbacks -/

/-- An advantage theory: systems, tests, and the advantage of a test between two systems. -/
structure AdvTheory where
  /-- The systems. -/
  System : Type u
  /-- The tests. -/
  Test : Type v
  /-- The advantage of a test between two systems. -/
  adv : System → System → Test → ℝ≥0∞

/-- `x` realizes `y` with bound `b` in the advantage theory `T`: every test `t` has advantage at
most `b t`. -/
def AdvTheory.Realizes (T : AdvTheory.{u, v}) (x y : T.System) (b : T.Test → ℝ≥0∞) : Prop :=
  ∀ t, T.adv x y t ≤ b t

/-- A pullback from the advantage theory `T` to `T'`: a relation `Rel` from systems of `T` to
systems of `T'` and a map `pull` from tests of `T'` to tests of `T`, such that the advantage of a
test between related images is the advantage of the pulled-back test between the sources. -/
structure AdvPullback (T : AdvTheory.{u, v}) (T' : AdvTheory.{u', v'}) where
  /-- The relation from source systems to image systems. -/
  Rel : T.System → T'.System → Prop
  /-- The map of tests. -/
  pull : T'.Test → T.Test
  /-- The advantage of `t` between related images is the advantage of `pull t`. -/
  adv_rel : ∀ {x x' y y'}, Rel x x' → Rel y y' → ∀ t, T'.adv x' y' t = T.adv x y (pull t)

namespace AdvPullback

variable {T : AdvTheory.{u, v}} {T' : AdvTheory.{u', v'}} {T'' : AdvTheory.{u'', v''}}

/-- **Pullback law.** A realization with bound `b` gives a realization of the related images
with bound `b` at the pulled-back test. -/
theorem realizes_rel (F : AdvPullback T T') {x y : T.System} {x' y' : T'.System}
    (hx : F.Rel x x') (hy : F.Rel y y') {b : T.Test → ℝ≥0∞} (h : T.Realizes x y b) :
    T'.Realizes x' y' (fun t => b (F.pull t)) := fun t => by
  rw [F.adv_rel hx hy t]
  exact h _

/-- The identity pullback: equality on systems, the identity on tests. -/
def id (T : AdvTheory.{u, v}) : AdvPullback T T where
  Rel := Eq
  pull t := t
  adv_rel := by
    rintro _ _ _ _ rfl rfl t
    rfl

/-- The composite of pullbacks: the relational composite on systems, `F.pull` after `G.pull`
on tests. -/
def comp (F : AdvPullback T T') (G : AdvPullback T' T'') : AdvPullback T T'' where
  Rel x z := ∃ y, F.Rel x y ∧ G.Rel y z
  pull t := F.pull (G.pull t)
  adv_rel := by
    rintro _ _ _ _ ⟨_, hx, hx'⟩ ⟨_, hy, hy'⟩ t
    rw [G.adv_rel hx' hy' t, F.adv_rel hx hy]

end AdvPullback

/-! ## The environment theory -/

/-- The advantage theory of reactive systems with interface `(E, O)`, tested by environments
with the advantage `adv`. -/
noncomputable def envTheory (E O : Type) : AdvTheory.{1, 1} where
  System := Σ τ : Type, Sys τ E O
  Test := Σ ζ : Type, Env (Strat ζ E O) ζ
  adv X Y Z := adv X.2 Y.2 Z.2

/-- Realization in the environment theory is `Realizes`. -/
theorem envTheory_realizes_iff {τ υ E O : Type} {X : Sys τ E O} {Y : Sys υ E O}
    {b : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞} :
    (envTheory E O).Realizes ⟨τ, X⟩ ⟨υ, Y⟩ (fun Z => b Z.1 Z.2) ↔ Realizes X Y b :=
  ⟨fun h ζ Z => h ⟨ζ, Z⟩, fun h Z => h Z.1 Z.2⟩

/-! ## Oracle games -/

/-- The advantage theory of oracle games with queries `Q` and answers `A`, tested by oracle
adversaries with the game advantage. -/
noncomputable def gameTheory (Q A : Type) : AdvTheory.{1, 1} where
  System := KeyedGame Q A
  Test := OracleAdv Q A Bool
  adv := KeyedGame.advantage

/-- The oracle-game semantics of the protocol `P` as a pullback from oracle games to the
environment theory: a game `G` is related to the system `P.sys G`, and an environment `Z` is
pulled back to the oracle adversary `P.reduction Z`. -/
noncomputable def OProt.toAdvPullback {τ E O Q A : Type} (P : OProt τ E O Q A) :
    AdvPullback (gameTheory Q A) (envTheory E O) where
  Rel G X := X = ⟨_, P.sys G⟩
  pull Z := P.reduction Z.2
  adv_rel := by
    rintro G _ G' _ rfl rfl ⟨_, Z⟩
    exact P.adv_sys G G' Z

end CatCrypt.Crypto.UCTransparent

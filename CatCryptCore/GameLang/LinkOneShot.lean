/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Link
public import CatCryptCore.Crypto.SPCompPMF

/-!
# One-shot games as keyed games

A distribution `p` on views `V` is the keyed game `KeyedGame.ofPMF p`: the key is a view drawn
from `p`, and the oracle answers every query `()` with the key. An oracle adversary `B` of that
game is the one-shot distinguisher `KeyedGame.oneShotDist B`, which runs `B` with every query
answered by the view. The advantage of `B` between `ofPMF p₀` and `ofPMF p₁` is the advantage of
`oneShotDist B` between the lifted views (`KeyedGame.advantage_ofPMF`), so a game hop through
a protocol `R` over `ofPMF` (`KeyedGame.over`) is bounded by a one-shot advantage at the
distinguisher `oneShotDist (R.simRed B)`.

## Main results

* `KeyedGame.ofPMF`, `KeyedGame.oneShotDist` — the keyed game of a view distribution and the
  one-shot distinguisher of an oracle adversary.
* `KeyedGame.accept_ofPMF`, `KeyedGame.advantage_ofPMF` — acceptance and advantage as those of
  the one-shot distinguisher.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

namespace KeyedGame

variable {V : Type}

/-- **The keyed game of a view distribution.** The key is a view drawn from `p`; the oracle
answers every query with the key. -/
noncomputable def ofPMF (p : PMF V) : KeyedGame Unit V where
  Key := V
  State := Unit
  keyDist := p
  oracle k s _ := PMF.pure (k, s)
  init := ()

/-- **The one-shot distinguisher of an oracle adversary.** The output bit of `B` with every
query answered by the view `v`. -/
noncomputable def oneShotDist (B : OracleAdv Unit V Bool) (v : V) : SPComp Bool :=
  liftPMF ((OracleAdv.run (fun s (_ : Unit) => PMF.pure (v, s)) B ()).map Prod.fst)

/-- The acceptance probability of `B` in `ofPMF p` is the probability that the one-shot
distinguisher of `B` outputs `true` on a view drawn from `p`. -/
theorem accept_ofPMF (p : PMF V) (B : OracleAdv Unit V Bool) (h₀ : Heap) :
    (ofPMF p).accept B = prTrue ((liftPMF p).bind (oneShotDist B)) h₀ := by
  unfold oneShotDist
  rw [liftPMF_bind_liftPMF, prTrue_liftPMF]
  rfl

/-- The advantage of `B` between `ofPMF p₀` and `ofPMF p₁` is the advantage of the one-shot
distinguisher of `B` between the lifted view distributions. -/
theorem advantage_ofPMF (p₀ p₁ : PMF V) (B : OracleAdv Unit V Bool) :
    advantage (ofPMF p₀) (ofPMF p₁) B =
      AdvantageA (liftPMF p₀) (liftPMF p₁) (oneShotDist B) := by
  rw [advantage, AdvantageA, Advantage, accept_ofPMF p₀ B Heap.empty,
    accept_ofPMF p₁ B Heap.empty]
  rfl

end KeyedGame

namespace OProt

variable {V S Q A : Type}

/-- **The protocol of an oracle family indexed by views.** Each activation reads the view `v`
from the one-shot oracle and answers the event by the oracle `G v`. -/
def ofFamily (G : V → S → Q → PMF (A × S)) (s₀ : S) : OProt S Q A Unit V where
  init := s₀
  step s a := .query () fun v => .rand (G v s a) fun p => .ret (p.2, p.1)

/-- Against the oracle of `KeyedGame.ofPMF p` with key `v`, the oracle of `ofFamily G s₀` is
the oracle `G v`. -/
theorem run_simOracle_ofFamily (G : V → S → Q → PMF (A × S)) (s₀ : S) (p : PMF V) (v : V)
    {α : Type} (B : OracleAdv Q A α) (s : S) :
    OracleAdv.run (OracleAdv.simOracle (ofFamily G s₀).impl ((KeyedGame.ofPMF p).oracle v)) B
        (s, ()) = (OracleAdv.run (G v) B s).map fun x => (x.1, (x.2, ())) := by
  induction B generalizing s with
  | ret a => simp only [OracleAdv.run_ret, PMF.pure_map]; rfl
  | rand q k ih => simp only [OracleAdv.run_rand, PMF.map_bind, ih]; rfl
  | query d k ih =>
    have hs : OracleAdv.simOracle (ofFamily G s₀).impl ((KeyedGame.ofPMF p).oracle v) (s, ()) d =
        (G v s d).map fun x => (x.1, (x.2, ())) := by
      simp only [OracleAdv.simOracle, OProt.impl, ofFamily, OracleAdv.bind, KeyedGame.ofPMF,
        OracleAdv.run_query, OracleAdv.run_rand, OracleAdv.run_ret, PMF.pure_bind, PMF.map_bind,
        PMF.pure_map]
      rw [← PMF.bind_pure_comp]
      rfl
    simp only [OracleAdv.run_query, hs, PMF.map_bind]
    erw [PMF.bind_map]
    exact congrArg _ (funext fun a : A × S => ih a.1 a.2)

/-- The acceptance probability of `B` in `KeyedGame.ofPMF p` seen through `ofFamily G s₀` is
the probability that `B` outputs `true` against `G v` from `s₀`, with `v` drawn from `p`. -/
theorem accept_over_ofFamily (G : V → S → Q → PMF (A × S)) (s₀ : S) (p : PMF V)
    (B : OracleAdv Q A Bool) :
    ((KeyedGame.ofPMF p).over (ofFamily G s₀)).accept B =
      (p.bind fun v => (OracleAdv.run (G v) B s₀).map Prod.fst) true := by
  unfold KeyedGame.accept KeyedGame.over
  change (p.bind fun v => (OracleAdv.run (OracleAdv.simOracle (ofFamily G s₀).impl
      ((KeyedGame.ofPMF p).oracle v)) B (s₀, ())).map Prod.fst) true = _
  simp only [run_simOracle_ofFamily]
  refine congrArg (fun q => PMF.bind p q true) (funext fun v => ?_)
  exact PMF.map_comp _ _ _

end OProt

end CatCrypt.Crypto.UCTransparent

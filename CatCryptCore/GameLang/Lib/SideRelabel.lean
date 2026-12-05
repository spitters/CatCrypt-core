/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoEquiv
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed

/-!
# Keyed games of sides along encodings

The keyed game of a side of the game language (`Side.keyed`) answers as a stateless keyed game
through a relabelling of queries and answers.

## Main results

* `side_accept_eq_mapQueryAnswer` — the keyed game of a side whose keys and answers are those of
  a stateless keyed game, along encodings, accepts as that game against the relabelled adversary.
* `dist_bind_of_map` — a draw at a type whose values are distributed as `μ` along an encoding,
  followed by a continuation of the value.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Deep

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Op Q' A' : Type}

/-- Runs against two stateless oracles that answer each query alike return the same values. -/
theorem run_fst_eq_of_pure {σ₁ σ₂ Q A : Type} (O₁ : σ₁ → Q → PMF (A × σ₁))
    (O₂ : σ₂ → Q → PMF (A × σ₂)) (a : Q → A) (h₁ : ∀ s q, O₁ s q = PMF.pure (a q, s))
    (h₂ : ∀ s q, O₂ s q = PMF.pure (a q, s)) (B : OracleAdv Q A Bool) :
    ∀ (s₁ : σ₁) (s₂ : σ₂),
      (OracleAdv.run O₁ B s₁).map Prod.fst = (OracleAdv.run O₂ B s₂).map Prod.fst := by
  induction B with
  | ret b => intro s₁ s₂; simp [PMF.pure_map]
  | rand p k ih => intro s₁ s₂; simp only [OracleAdv.run_rand, PMF.map_bind, ih _ s₁ s₂]
  | query d k ih =>
    intro s₁ s₂
    simp only [OracleAdv.run_query, h₁, h₂, PMF.pure_bind]
    exact ih _ s₁ s₂

/-- **A side as a stateless keyed game.** When the keys of the side `s` are distributed as the
keys of `G` along `κ`, the oracle of `G` answers `ans` without changing its state, and the side
answers a query `q` as `G` answers `g q`, read through `h`, then the keyed game of `s` accepts
`B` as `G` accepts `B` with its queries relabelled by `g` and its answers by `h`. -/
theorem side_accept_eq_mapQueryAnswer (s : Side S Op) (G : KeyedGame Q' A')
    (κ : G.Key → List (Val S)) (hkey : keyListDist s.keys = G.keyDist.map κ)
    (ans : G.Key → Q' → A') (hor : ∀ k st q, G.oracle k st q = PMF.pure (ans k q, st))
    (g : Op × List (Val S) → Q') (h : A' → List (Val S))
    (hans : ∀ k q, s.answer (κ k) q.1 q.2 = h (ans k (g q)))
    (B : OracleAdv (Op × List (Val S)) (List (Val S)) Bool) :
    s.keyed.accept B = G.accept (OracleAdv.mapQueryAnswer g h B) := by
  simp only [KeyedGame.accept, Side.keyed, hkey, PMF.bind_map, Function.comp_def,
    OracleAdv.run_mapQueryAnswer]
  congr 2
  funext k
  exact run_fst_eq_of_pure _ _ (fun q => h (ans k (g q))) (fun _ q => by rw [hans k q])
    (fun st q => by rw [hor, PMF.pure_map]) B () G.init

/-- The distribution of a draw at a type whose values are distributed as `μ` along `enc`, followed
by a continuation of the value. -/
theorem dist_bind_of_map {S : CvSig} {α β : Type} {t : S.Ty} {μ : PMF α} {enc : α → Val S}
    (h : (S.dist t).map (Sigma.mk t) = μ.map enc) (F : Val S → PMF β) :
    (S.dist t).bind (fun v => F ⟨t, v⟩) = μ.bind fun a => F (enc a) := by
  have := congrArg (fun p => p.bind F) h
  simpa only [PMF.bind_map, Function.comp_def] using this

end CatCrypt.Crypto.CryptoVerifLogic.Deep

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.CKATape
public import CatCryptCore.Crypto.OracleCollision

/-!
# Eager sampling on a uniform tape for adversaries with a query bound

For an oracle in normal form (`OracleAdv.nfOracle`) over a uniform distribution on a finite
type `E`, an index `ix` on the states that grows by at most one at each step, and an adversary
asking at most `k` queries from a state of index `i` with `i + k ≤ N`, the values the steps
read can be drawn in advance as a uniform function `Fin N → E` (eager sampling; Bellare and
Rogaway, EUROCRYPT 2006). A second lemma draws in advance a uniform component of the coin that
the steps read at most once, before a flag on the states is set.

## Main definitions

* `OracleAdv.extTape` — the extension of a tape `Fin N → E` by a constant from `N` on.

## Main results

* `OracleAdv.extTape_update` — updating a coordinate below `N` commutes with the extension.
* `OracleAdv.run_nf_eq_unifTape` — eager sampling of a step in normal form on a uniform tape,
  for an adversary with a query bound.
* `OracleAdv.run_nf_prod_eq_bind` — a uniform coin component that is read at most once, before
  a flag is set, can be drawn in advance.
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto

namespace OracleAdv

variable {S D R E C β : Type}

/-- The extension of a tape `f` of length `N` by the value `e₀` from `N` on. -/
def extTape {N : ℕ} (f : Fin N → E) (e₀ : E) (i : ℕ) : E :=
  if h : i < N then f ⟨i, h⟩ else e₀

/-- Updating a coordinate below `N` commutes with the extension. -/
theorem extTape_update {N : ℕ} (f : Fin N → E) (e₀ : E) (i : Fin N) (e : E) :
    extTape (Function.update f i e) e₀ = Function.update (extTape f e₀) i e := by
  grind [= extTape]

/-- **Eager sampling on a uniform tape.** If no step decreases the index `ix`, every step
raises it by at most one, and every step either ignores its drawn value or raises the index,
then from a state `s` with `ix s + k ≤ N` the run of an adversary with at most `k` queries
against the oracle in normal form over the uniform distribution is the run against the tape
oracle at a uniform tape of length `N` drawn in advance, extended by `e₀`. -/
theorem run_nf_eq_unifTape [Fintype E] [Nonempty E] (δ : S → D → E → R × S) (ix : S → ℕ)
    (N k : ℕ) (e₀ : E) (hmono : ∀ s d e, ix s ≤ ix (δ s d e).2)
    (hle : ∀ s d e, ix (δ s d e).2 ≤ ix s + 1)
    (hstep : ∀ s d, (∀ e e', δ s d e = δ s d e') ∨ ∀ e, ix s < ix (δ s d e).2)
    (A : OracleAdv D R β) (hA : A.IsQueryBound k) (s : S) (hN : ix s + k ≤ N) :
    OracleAdv.run (nfOracle (PMF.uniformFintype E) δ) A s =
      (PMF.uniformFintype (Fin N → E)).bind fun f =>
        OracleAdv.run (tapeOracle δ ix (extTape f e₀)) A s := by
  induction A generalizing s k with
  | ret a => simp only [OracleAdv.run_ret, PMF.bind_const]
  | rand p f ih =>
    simp only [OracleAdv.run_rand, fun b => ih b k (hA b) s hN]
    exact PMF.bind_comm _ _ _
  | query d f ih =>
    cases k with
    | zero => exact hA.elim
    | succ k =>
    have ih' : ∀ e, OracleAdv.run (nfOracle (PMF.uniformFintype E) δ) (f (δ s d e).1)
        (δ s d e).2 = (PMF.uniformFintype (Fin N → E)).bind fun g =>
          OracleAdv.run (tapeOracle δ ix (extTape g e₀)) (f (δ s d e).1) (δ s d e).2 :=
      fun e => ih _ k (hA _) _ (by have := hle s d e; omega)
    simp only [OracleAdv.run_query, nfOracle, tapeOracle, PMF.bind_map, PMF.pure_bind,
      Function.comp_def, ih']
    rcases hstep s d with hc | hup
    · rw [← PMF.bind_const (PMF.uniformFintype E) ((PMF.uniformFintype (Fin N → E)).bind _)]
      refine congrArg _ (funext fun x => congrArg _ (funext fun g => ?_))
      rw [hc x (extTape g e₀ (ix s))]
    · have hs : ix s < N := by omega
      conv_rhs => rw [CatCrypt.Crypto.OracleAdv.uniform_bind_eq_bind_update (⟨ix s, hs⟩ : Fin N)]
      refine congrArg _ (funext fun e => congrArg _ (funext fun g => ?_))
      simp only [extTape_update, Function.update_self]
      exact (run_tapeOracle_update δ ix hmono _ (ix s) e _ _ (hup e)).symm

/-- **A coin component drawn in advance.** Let the flag `fl` stay set once set, let a step from
a flagged state ignore the component `c` of its coin, and let every step either ignore `c` or
set the flag. Then the run against the oracle in normal form over the coin `(e, c)`, with `e`
drawn from `μ` and `c` uniform, is the run against the oracle in normal form over `μ` at a
uniform `c` drawn in advance. -/
theorem run_nf_prod_eq_bind [Fintype C] [Nonempty C] (μ : PMF E) (δ : S → D → E × C → R × S)
    (fl : S → Prop) (hfl : ∀ s d x, fl s → fl (δ s d x).2)
    (hign : ∀ s d e c c', fl s → δ s d (e, c) = δ s d (e, c'))
    (hstep : ∀ s d, (∀ e c c', δ s d (e, c) = δ s d (e, c')) ∨ ∀ x, fl (δ s d x).2)
    (A : OracleAdv D R β) (s : S) :
    OracleAdv.run (nfOracle (μ.bind fun e => (PMF.uniformFintype C).map fun c => (e, c)) δ) A s =
      (PMF.uniformFintype C).bind fun c =>
        OracleAdv.run (nfOracle μ fun s d e => δ s d (e, c)) A s := by
  have hfix : ∀ (B : OracleAdv D R β) (c : C) (s : S), fl s →
      OracleAdv.run (nfOracle (μ.bind fun e => (PMF.uniformFintype C).map fun c => (e, c)) δ)
        B s = OracleAdv.run (nfOracle μ fun s d e => δ s d (e, c)) B s := by
    intro B c s hs
    refine CatCrypt.Crypto.OracleAdv.run_eq_run_of_inv _ _ fl (fun s d hs x hx => ?_)
      (fun s d hs => ?_) B s hs
    · obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
      exact hfl _ _ _ hs
    · simp only [nfOracle, PMF.map_bind, PMF.map_comp, Function.comp_def]
      have hδ : ∀ e, (fun c' => δ s d (e, c')) = fun _ => δ s d (e, c) :=
        fun e => funext fun c' => hign s d e c' c hs
      simp only [hδ]
      exact (congrArg μ.bind (funext fun e => PMF.map_const _ _)).trans (PMF.bind_pure_comp _ _)
  induction A generalizing s with
  | ret a => simp only [OracleAdv.run_ret, PMF.bind_const]
  | rand p f ih =>
    simp only [OracleAdv.run_rand, ih]
    exact PMF.bind_comm _ _ _
  | query d f ih =>
    simp only [OracleAdv.run_query, nfOracle, PMF.bind_map, PMF.bind_bind, Function.comp_def]
    rw [PMF.bind_comm (PMF.uniformFintype C)]
    refine congrArg μ.bind (funext fun e => ?_)
    rcases hstep s d with hc | hf
    · simp only [ih]
      refine (congrArg _ (funext fun c => ?_)).trans (PMF.bind_const _ _)
      exact congrArg _ (funext fun c' => by rw [hc e c c'])
    · exact congrArg _ (funext fun c => hfix _ c _ (hf _))

end OracleAdv

end CatCrypt.Crypto.Messaging

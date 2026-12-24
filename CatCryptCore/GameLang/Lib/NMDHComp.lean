/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.NMCDH
public import CatCryptCore.Crypto.TVHops
public import CatCryptCore.Core.CodeSequence
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# `n x m` CDH and GDH with compromise of exponents

The `n x m` Diffie-Hellman game of CryptoVerif's macros `CDH_RSR` and `GDH_RSR` with the
compromise oracles `Oa`, `Ob`, as a keyed game with the marks of the compromised indices as
state, and its reduction to the single-pair CDH and GapDH games by random self-reduction with
biased injection of the challenge.

```
real:   a_i <-R μH (i < n);  b_j <-R μH (j < m)
        ga(i) := A_i;  gb(j) := B_j;  ca(i) := mark i; a_i;  cb(j) := mark j; b_j
        test(i, j, z)      := (z = cdh A_i B_j)
        ddh(u, v, w)       := (w = cdh u v)
        ddhma(z, i', i, j) := (dh a_i' z = cdh A_i B_j)
        ddhmb(z, j', i, j) := (dh b_j' z = cdh A_i B_j)
ideal:  the same, except that test, ddhma, ddhmb at unmarked i and j answer false,
        apart from ddhma at i' = i and ddhmb at j' = j, which keep the real answer
```

The proof follows Appendix B of the paper. The advantage is at most the probability of a
critical query in the ideal game (`nmc_adv_le_flag`); the honest key pairs are replaced by those
of the assumption at the cost of `(n + m) Δ` (`nmcFlag_le_add_tv`); independent coins of bias
`p` choose the indices that carry the challenge, and they fit the first critical query with
probability at least `p (1 - p)^k` per side (`nmcFlag_mul_le_good`); with fitting coins the
simulator answers as the ideal game until it stops (`nmcGood_eq_partWin`); the simulator logs the
unblinded tested values, and its guess among them succeeds with probability at least the flag
over `q .test` (`nmcPartWin_le_cdh`), or, with the decision oracle, at least the flag
(`nmcPartWin_le_gdh`); the bias `1 / (k + 1)` gives the factor `1 + 3 k` of Lemma 2
(`nmcBias_le`).

## Main definitions

* `NmcQ`, `nmcAns`, `nmcOracle`, `nmcGame` — the queries, answers, oracle and keyed game of the
  `n x m` Diffie-Hellman game with compromise.
* `nmcFlag`, `nmcGood` — the probability of a critical query, and of a critical query at a pair
  that carries the challenge before the simulation stops.
* `nmcEnt`, `nmcSimAns`, `nmcSimOracle`, `nmcOut` — the tables, answers, oracle and output of the
  simulator.
* `nmcBias` — the bias `1 / (k + 1)` of Lemma 2.
* `nmcEntK`, `nmcOutK` — the entries and the output of the simulator at given key tables, with
  the coin of bias `1 / (k + 1)` drawn as a uniform index below `k + 1`.
* `nmcCdhRed`, `nmcGdhRed` — the reductions to the CDH and GapDH games, which draw their key
  tables from the key generation of the group (`nmcCdhRed_eq`, `nmcGdhRed_eq`: the lifts of
  `nmcOut` when the key generation is `liftPMF μ`).

## Main results

* `OracleAdv.run_flag_eq_until_bad` — two oracles that agree until a bad event give the same
  probability of a flag that is raised before the bad event.
* `tvDist_piFin_le` — independent draws are at total variation distance at most the sum of the
  distances of the coordinates.
* `nmcBias_le` — Lemma 2: `1 ≤ (1 + 3 k) x (1 - x)^k` at `x = 1 / (k + 1)`.
* `nmcCdh_keyed_adv_le` — Theorem 3: the CDH bound with compromise.
* `nmcGdh_keyed_adv_le` — the GDH bound with compromise of Sec. IV-D.

## References

* Blanchet, Boutry, Doczkal, Grégoire, Strub, *CV2EC: Getting the Best of Both Worlds*,
  CSF 2024, Sec. IV-C (Theorem 3), Sec. IV-D and Appendix B (Lemma 2).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.OracleAdv

variable {D R α S₁ S₂ T Sl : Type}

/-- **Identical until bad, for a flag raised before bad.** Two oracles that agree, read through
`f₁`, `f₂`, at the outcomes that are not bad of the calls within the budget, give the same
probability of a flag `good` that is kept once raised and is raised at a bad outcome only if it
was raised before. (CV2EC, Appendix B: "the simulation does not stop and is perfectly
indistinguishable from G'".) -/
theorem run_flag_eq_until_bad [DecidableEq Sl] (slot : D → Sl) (q : Sl → ℕ)
    (O₁ : S₁ → D → PMF (R × S₁)) (O₂ : S₂ → D → PMF (R × S₂))
    (f₁ : S₁ → T) (f₂ : S₂ → T) (bad good : T → Bool)
    (hmono₁ : ∀ s d, bad (f₁ s) = true → ∀ z ∈ (O₁ s d).support, bad (f₁ z.2) = true)
    (hmono₂ : ∀ s d, bad (f₂ s) = true → ∀ z ∈ (O₂ s d).support, bad (f₂ z.2) = true)
    (hkeep₁ : ∀ s d, good (f₁ s) = true → ∀ z ∈ (O₁ s d).support, good (f₁ z.2) = true)
    (hkeep₂ : ∀ s d, good (f₂ s) = true → ∀ z ∈ (O₂ s d).support, good (f₂ z.2) = true)
    (hnew₁ : ∀ s d, ∀ z ∈ (O₁ s d).support, good (f₁ z.2) = true → bad (f₁ z.2) = true →
      good (f₁ s) = true)
    (hnew₂ : ∀ s d, ∀ z ∈ (O₂ s d).support, good (f₂ z.2) = true → bad (f₂ z.2) = true →
      good (f₂ s) = true)
    (hstep : ∀ s₁ s₂ d, q (slot d) ≠ 0 → f₁ s₁ = f₂ s₂ → bad (f₁ s₁) = false → ∀ (r : R) (u : T),
      bad u = false →
        (O₁ s₁ d).map (Prod.map id f₁) (r, u) = (O₂ s₂ d).map (Prod.map id f₂) (r, u))
    (A : OracleAdv D R α) (hA : A.IsSlotBound slot q) (s₁ : S₁) (s₂ : S₂)
    (h : f₁ s₁ = f₂ s₂) :
    ((run O₁ A s₁).map fun z => good (f₁ z.2)) true =
      ((run O₂ A s₂).map fun z => good (f₂ z.2)) true := by
  classical
  -- a raised flag stays raised: probability `1`
  have hone : ∀ {S : Type} (O : S → D → PMF (R × S)) (f : S → T),
      (∀ s d, good (f s) = true → ∀ z ∈ (O s d).support, good (f z.2) = true) →
      ∀ (B : OracleAdv D R α) s, good (f s) = true →
        ((run O B s).map fun z => good (f z.2)) true = 1 := by
    intro S O f hk B s hs
    have hinv := run_support_inv O (fun s => good (f s) = true)
      (fun s d x h hx => hk s d h x hx) B s hs
    rw [PMF.apply_eq_one_iff, PMF.support_map]
    ext b
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hinv z hz
    · rintro rfl
      obtain ⟨z, hz⟩ := (run O B s).support_nonempty
      exact ⟨z, hz, hinv z hz⟩
  -- bad without the flag: the flag is never raised, probability `0`
  have hzero : ∀ {S : Type} (O : S → D → PMF (R × S)) (f : S → T),
      (∀ s d, bad (f s) = true → ∀ z ∈ (O s d).support, bad (f z.2) = true) →
      (∀ s d, ∀ z ∈ (O s d).support, good (f z.2) = true → bad (f z.2) = true →
        good (f s) = true) →
      ∀ (B : OracleAdv D R α) s, bad (f s) = true → good (f s) = false →
        ((run O B s).map fun z => good (f z.2)) true = 0 := by
    intro S O f hm hn B s hb hg
    have hinv := run_support_inv O (fun s => bad (f s) = true ∧ good (f s) = false)
      (fun s d x h hx => by
        refine ⟨hm s d h.1 x hx, ?_⟩
        cases hx' : good (f x.2)
        · rfl
        · have := hn s d x hx hx' (hm s d h.1 x hx)
          rw [h.2] at this
          exact absurd this (by simp)) B s ⟨hb, hg⟩
    rw [PMF.apply_eq_zero_iff, PMF.support_map]
    rintro ⟨z, hz, hzt⟩
    have := (hinv z hz).2
    simp only at hzt
    simp [hzt] at this
  induction A generalizing q s₁ s₂ with
  | ret a => simp [run_ret, PMF.pure_map, h]
  | rand p k ih =>
    simp only [run_rand, PMF.map_bind, PMF.bind_apply]
    exact tsum_congr fun b => by rw [ih b q hstep (fun t => hA t b) s₁ s₂ h]
  | query d k ih =>
    have hstep' : ∀ s₁ s₂ d', Function.update q (slot d) (q (slot d) - 1) (slot d') ≠ 0 →
        f₁ s₁ = f₂ s₂ → bad (f₁ s₁) = false → ∀ (r : R) (u : T), bad u = false →
          (O₁ s₁ d').map (Prod.map id f₁) (r, u) = (O₂ s₂ d').map (Prod.map id f₂) (r, u) :=
      fun s₁ s₂ d' hd' => hstep s₁ s₂ d' (fun h0 => hd' (by grind [Function.update_apply]))
    have hpos : q (slot d) ≠ 0 := by
      have h1 := (hA (slot d)).1
      simp only [↓reduceIte] at h1
      omega
    have hk : ∀ a, (k a).IsSlotBound slot (Function.update q (slot d) (q (slot d) - 1)) := by
      intro a t
      have h2 := (hA t).2 a
      by_cases ht : slot d = t
      · subst ht
        simpa using h2
      · simpa [ht, Function.update_of_ne (Ne.symm ht)] using h2
    cases hg : good (f₁ s₁)
    · have hg' : good (f₂ s₂) = false := h ▸ hg
      cases hb : bad (f₁ s₁)
      · have hmap := hstep s₁ s₂ d hpos h hb
        simp only [run_query, PMF.map_bind, PMF.bind_apply]
        set F₁ : R × S₁ → ENNReal := fun z =>
          ((run O₁ (k z.1) z.2).map fun z => good (f₁ z.2)) true
        set F₂ : R × S₂ → ENNReal := fun z =>
          ((run O₂ (k z.1) z.2).map fun z => good (f₂ z.2)) true
        let H : R × T → ENNReal := fun w =>
          if bad w.2 = true then 0 else
            if h : ∃ z ∈ (O₂ s₂ d).support, Prod.map id f₂ z = w then F₂ h.choose else 0
        have hH0 : ∀ w : R × T, bad w.2 = true → H w = 0 := fun w hw => ite_eq_left hw
        have hex₂ : ∀ z ∈ (O₁ s₁ d).support, bad (f₁ z.2) = false →
            ∃ z' ∈ (O₂ s₂ d).support, Prod.map id f₂ z' = Prod.map id f₁ z := by
          intro z hz hzb
          have h1 : Prod.map id f₁ z ∈ ((O₁ s₁ d).map (Prod.map id f₁)).support := by
            rw [PMF.support_map]
            exact ⟨z, hz, rfl⟩
          have : Prod.map id f₁ z ∈ ((O₂ s₂ d).map (Prod.map id f₂)).support := by
            rw [PMF.mem_support_iff] at h1 ⊢
            rw [show Prod.map id f₁ z = (z.1, f₁ z.2) from rfl, ← hmap z.1 (f₁ z.2) hzb]
            exact h1
          rw [PMF.support_map] at this
          exact this
        have hex₁ : ∀ z ∈ (O₂ s₂ d).support, bad (f₂ z.2) = false →
            ∃ z' ∈ (O₁ s₁ d).support, Prod.map id f₁ z' = Prod.map id f₂ z := by
          intro z hz hzb
          have h1 : Prod.map id f₂ z ∈ ((O₂ s₂ d).map (Prod.map id f₂)).support := by
            rw [PMF.support_map]
            exact ⟨z, hz, rfl⟩
          have : Prod.map id f₂ z ∈ ((O₁ s₁ d).map (Prod.map id f₁)).support := by
            rw [PMF.mem_support_iff] at h1 ⊢
            rw [show Prod.map id f₂ z = (z.1, f₂ z.2) from rfl, hmap z.1 (f₂ z.2) hzb]
            exact h1
          rw [PMF.support_map] at this
          exact this
        have hF : ∀ z₁ z₂, Prod.map id f₁ z₁ = Prod.map id f₂ z₂ → F₁ z₁ = F₂ z₂ := by
          intro z₁ z₂ he
          simp only [Prod.map, id, Prod.mk.injEq] at he
          obtain ⟨h1, h2⟩ := he
          simp only [F₁, F₂, h1]
          exact ih z₂.1 _ hstep' (hk z₂.1) z₁.2 z₂.2 h2
        have hd₁ : ∀ z ∈ (O₁ s₁ d).support, bad (f₁ z.2) = true → F₁ z = 0 := by
          intro z hz hzb
          have hzg : good (f₁ z.2) = false := by
            cases hzg : good (f₁ z.2)
            · rfl
            · have := hnew₁ s₁ d z hz hzg hzb
              rw [hg] at this
              exact absurd this (by simp)
          exact hzero O₁ f₁ hmono₁ hnew₁ _ _ hzb hzg
        have hd₂ : ∀ z ∈ (O₂ s₂ d).support, bad (f₂ z.2) = true → F₂ z = 0 := by
          intro z hz hzb
          have hzg : good (f₂ z.2) = false := by
            cases hzg : good (f₂ z.2)
            · rfl
            · have := hnew₂ s₂ d z hz hzg hzb
              rw [hg'] at this
              exact absurd this (by simp)
          exact hzero O₂ f₂ hmono₂ hnew₂ _ _ hzb hzg
        have h₁ : ∀ z ∈ (O₁ s₁ d).support, F₁ z = H (Prod.map id f₁ z) := by
          intro z hz
          cases hzb : bad (f₁ z.2)
          · obtain ⟨z', hz', he⟩ := hex₂ z hz hzb
            have hh : ∃ z'' ∈ (O₂ s₂ d).support, Prod.map id f₂ z'' = Prod.map id f₁ z :=
              ⟨z', hz', he⟩
            have hHv : H (Prod.map id f₁ z) = F₂ hh.choose := by
              simp only [H]
              rw [ite_eq_right (by simp [hzb]), dite_eq_left hh]
            rw [hHv]
            exact hF _ _ hh.choose_spec.2.symm
          · rw [hd₁ z hz hzb, hH0 _ hzb]
        have h₂ : ∀ z ∈ (O₂ s₂ d).support, F₂ z = H (Prod.map id f₂ z) := by
          intro z hz
          cases hzb : bad (f₂ z.2)
          · have hh : ∃ z'' ∈ (O₂ s₂ d).support, Prod.map id f₂ z'' = Prod.map id f₂ z :=
              ⟨z, hz, rfl⟩
            have hHv : H (Prod.map id f₂ z) = F₂ hh.choose := by
              simp only [H]
              rw [ite_eq_right (by simp [hzb]), dite_eq_left hh]
            rw [hHv]
            obtain ⟨z₁, -, he⟩ := hex₁ z hz hzb
            rw [← hF z₁ z he, hF z₁ _ (he.trans hh.choose_spec.2.symm)]
          · rw [hd₂ z hz hzb, hH0 _ hzb]
        calc ∑' z, (O₁ s₁ d) z * F₁ z = ∑' z, (O₁ s₁ d) z * H (Prod.map id f₁ z) := by
              refine tsum_congr fun z => ?_
              by_cases hz : z ∈ (O₁ s₁ d).support
              · rw [h₁ z hz]
              · rw [(PMF.apply_eq_zero_iff _ _).2 hz, zero_mul, zero_mul]
          _ = ∑' w, ((O₁ s₁ d).map (Prod.map id f₁)) w * H w := (tsum_map_mul _ _ _).symm
          _ = ∑' w, ((O₂ s₂ d).map (Prod.map id f₂)) w * H w := by
              refine tsum_congr fun w => ?_
              cases hw : bad w.2
              · rw [hmap w.1 w.2 hw]
              · rw [hH0 w hw, mul_zero, mul_zero]
          _ = ∑' z, (O₂ s₂ d) z * H (Prod.map id f₂ z) := tsum_map_mul _ _ _
          _ = ∑' z, (O₂ s₂ d) z * F₂ z := by
              refine tsum_congr fun z => ?_
              by_cases hz : z ∈ (O₂ s₂ d).support
              · rw [h₂ z hz]
              · rw [(PMF.apply_eq_zero_iff _ _).2 hz, zero_mul, zero_mul]
      · rw [hzero O₁ f₁ hmono₁ hnew₁ _ s₁ hb hg,
          hzero O₂ f₂ hmono₂ hnew₂ _ s₂ (h ▸ hb) hg']
    · rw [hone O₁ f₁ hkeep₁ _ s₁ hg, hone O₂ f₂ hkeep₂ _ s₂ (h ▸ hg)]

end CatCrypt.Crypto.OracleAdv

namespace CatCrypt.GameLang.Lib.NMDH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.Assumptions
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open scoped ENNReal

variable {W : Type} [SampleableType W] {n m : ℕ}

/-! ## The game -/

/-- The oracles of the `n x m` Diffie-Hellman game with compromise. -/
inductive NmcOp
  /-- The public value `A_i`. -/
  | ga
  /-- The public value `B_j`. -/
  | gb
  /-- The compromise of the exponent `a_i` (CryptoVerif's `Oa`). -/
  | ca
  /-- The compromise of the exponent `b_j` (CryptoVerif's `Ob`). -/
  | cb
  /-- The test of the CDH value of `A_i` and `B_j` (`ODDHa`, `ODDHb`). -/
  | test
  /-- The decision oracle on public triples. -/
  | ddh
  /-- The test `exp(z, a_i') = exp(g, a_i b_j)` (`ODDHa5`, `ODDHb7`; `ddhma` of Sec. IV-D). -/
  | ddhma
  /-- The test `exp(z, b_j') = exp(g, a_i b_j)` (`ODDHa4`, `ODDHb6`; `ddhmb` of Sec. IV-D). -/
  | ddhmb
  deriving DecidableEq

/-- The queries of the game. -/
inductive NmcQ (W : Type) (n m : ℕ) where
  /-- The public value `A_i`. -/
  | ga (i : Fin n)
  /-- The public value `B_j`. -/
  | gb (j : Fin m)
  /-- The exponent `a_i`. -/
  | ca (i : Fin n)
  /-- The exponent `b_j`. -/
  | cb (j : Fin m)
  /-- Whether `z = cdh A_i B_j`. -/
  | test (i : Fin n) (j : Fin m) (z : W)
  /-- Whether `w = cdh u v`. -/
  | ddh (u v w : W)
  /-- Whether `dh a_i' z = cdh A_i B_j`. -/
  | ddhma (z : W) (i' i : Fin n) (j : Fin m)
  /-- Whether `dh b_j' z = cdh A_i B_j`. -/
  | ddhmb (z : W) (j' : Fin m) (i : Fin n) (j : Fin m)

/-- The oracle of a query. -/
def NmcQ.op : NmcQ W n m → NmcOp
  | .ga _ => .ga
  | .gb _ => .gb
  | .ca _ => .ca
  | .cb _ => .cb
  | .test _ _ _ => .test
  | .ddh _ _ _ => .ddh
  | .ddhma _ _ _ _ => .ddhma
  | .ddhmb _ _ _ _ => .ddhmb

/-- The tables of the key pairs `(a_i, A_i)` and `(b_j, B_j)`. -/
abbrev NmcKey (W : Type) (n m : ℕ) := (Fin n → W × W) × (Fin m → W × W)

/-- The marks of the compromised indices. -/
abbrev NmcSt (n m : ℕ) := (Fin n → Bool) × (Fin m → Bool)

/-- The adversaries of the game. -/
abbrev NmcAdv (W : Type) (n m : ℕ) := OracleAdv (NmcQ W n m) (W ⊕ Bool) Bool

/-- No index is compromised. -/
def nmcInit : NmcSt n m := (fun _ => false, fun _ => false)

/-- The pair of indices of a test, `ddhma` or `ddhmb` query. -/
def nmcIdx : NmcQ W n m → Option (Fin n × Fin m)
  | .test i j _ => some (i, j)
  | .ddhma _ _ i j => some (i, j)
  | .ddhmb _ _ i j => some (i, j)
  | _ => none

/-- A `ddhma` query at `i' = i` or a `ddhmb` query at `j' = j`: the ideal side keeps its answer
(`return (j = ia && ...)` in `GDH_RSR`). -/
def nmcSelf : NmcQ W n m → Bool
  | .ddhma _ i' i _ => decide (i' = i)
  | .ddhmb _ j' _ j => decide (j' = j)
  | _ => false

/-- An index of the pair of the query is compromised. -/
def nmcOpen (st : NmcSt n m) (q : NmcQ W n m) : Bool :=
  match nmcIdx q with
  | some (i, j) => st.1 i || st.2 j
  | none => false

variable (G : GapDHDef W)

/-- The real answer of a test, `ddhma` or `ddhmb` query. -/
def nmcHolds (k : NmcKey W n m) : NmcQ W n m → Bool
  | .test i j z => ddhOracle G (k.1 i).2 (k.2 j).2 z
  | .ddhma z i' i j => ddhOracle G (k.1 i).2 (k.2 j).2 (G.dh (k.1 i').1 z)
  | .ddhmb z j' i j => ddhOracle G (k.1 i).2 (k.2 j).2 (G.dh (k.2 j').1 z)
  | _ => false

/-- **The critical queries** (event `bad` of game `G` of Appendix B): a test that holds at a pair
of uncompromised indices, whose answer the ideal side replaces by `false`. -/
def nmcCrit (k : NmcKey W n m) (st : NmcSt n m) (q : NmcQ W n m) : Bool :=
  !nmcOpen st q && !nmcSelf q && nmcHolds G k q

/-- **The answers** of the real (`ideal = false`) and ideal (`ideal = true`) sides at the key
tables `k` and the marks `st` (games LHS and RHS of Appendix B; the right-hand side of
`CDH_RSR` and `GDH_RSR`). -/
def nmcAns (ideal : Bool) (k : NmcKey W n m) (st : NmcSt n m) : NmcQ W n m → W ⊕ Bool
  | .ga i => .inl (k.1 i).2
  | .gb j => .inl (k.2 j).2
  | .ca i => .inl (k.1 i).1
  | .cb j => .inl (k.2 j).1
  | .ddh u v w => .inr (ddhOracle G u v w)
  | q => .inr (nmcHolds G k q && (!ideal || nmcOpen st q || nmcSelf q))

/-- The marks after a query. -/
def nmcMark (st : NmcSt n m) : NmcQ W n m → NmcSt n m
  | .ca i => (Function.update st.1 i true, st.2)
  | .cb j => (st.1, Function.update st.2 j true)
  | _ => st

/-- The oracle of a side. -/
noncomputable def nmcOracle (ideal : Bool) (k : NmcKey W n m) (st : NmcSt n m)
    (q : NmcQ W n m) : PMF ((W ⊕ Bool) × NmcSt n m) :=
  PMF.pure (nmcAns G ideal k st q, nmcMark st q)

/-- The key tables: `n` and `m` independent key pairs of `μ`. -/
noncomputable def nmcKeys (μ : PMF (W × W)) (n m : ℕ) : PMF (NmcKey W n m) :=
  (PMF.piFin fun _ : Fin n => μ).bind fun ka =>
    (PMF.piFin fun _ : Fin m => μ).map fun kb => (ka, kb)

/-- **The `n x m` Diffie-Hellman game with compromise** (Sec. IV-C, games `L` and `R`). -/
noncomputable def nmcGame (μ : PMF (W × W)) (n m : ℕ) (ideal : Bool) :
    KeyedGame (NmcQ W n m) (W ⊕ Bool) where
  Key := NmcKey W n m
  State := NmcSt n m
  keyDist := nmcKeys μ n m
  oracle := nmcOracle G ideal
  init := nmcInit

/-- The two sides answer alike at a query that is not critical. -/
theorem nmcAns_eq_of_not_crit (k : NmcKey W n m) (st : NmcSt n m) (q : NmcQ W n m)
    (h : nmcCrit G k st q = false) : nmcAns G false k st q = nmcAns G true k st q := by
  cases q <;> simp_all [nmcAns, nmcCrit]
  all_goals grind

/-- A critical query has a pair of indices, both uncompromised. -/
theorem nmcCrit_idx (k : NmcKey W n m) (st : NmcSt n m) (q : NmcQ W n m)
    (h : nmcCrit G k st q = true) :
    ∃ i j, nmcIdx q = some (i, j) ∧ st.1 i = false ∧ st.2 j = false := by
  cases q <;> simp_all [nmcCrit, nmcOpen, nmcIdx, nmcHolds]

/-! ## Identical until a critical query -/

/-- The oracle of a side with the flag of a critical query. -/
noncomputable def nmcFlagOracle (ideal : Bool) (k : NmcKey W n m) (s : NmcSt n m × Bool)
    (q : NmcQ W n m) : PMF ((W ⊕ Bool) × (NmcSt n m × Bool)) :=
  PMF.pure (nmcAns G ideal k s.1 q, (nmcMark s.1 q, s.2 || nmcCrit G k s.1 q))

/-- The probability of a critical query in the ideal game over key pairs of `μ` (`ε` of
Appendix B at `μ = D_H`, `ε'` at the uniform distribution). -/
noncomputable def nmcFlag (μ : PMF (W × W)) (B : NmcAdv W n m) : ℝ≥0∞ :=
  ((nmcKeys μ n m).bind fun k =>
    (OracleAdv.run (nmcFlagOracle G true k) B (nmcInit, false)).map fun z => z.2.2) true

/-- The advantage is at most the probability of a critical query in the ideal game (CV2EC,
Appendix B, game `G`: "the probability of distinguishing LHS from RHS is at most the probability
ε of event bad in G"). -/
theorem nmc_adv_le_flag (μ : PMF (W × W)) (B : NmcAdv W n m) :
    KeyedGame.advantage (nmcGame G μ n m false) (nmcGame G μ n m true) B ≤ nmcFlag G μ B := by
  have hacc : ∀ ideal, (nmcGame G μ n m ideal).accept B =
      ((nmcKeys μ n m).bind fun k =>
        (OracleAdv.run (nmcFlagOracle G ideal k) B (nmcInit, false)).map Prod.fst) true := by
    intro ideal
    simp only [KeyedGame.accept, nmcGame]
    congr 2
    funext k
    have h := OracleAdv.run_map_state (nmcFlagOracle G ideal k) (nmcOracle G ideal k) Prod.fst
      (fun s d => by simp [nmcFlagOracle, nmcOracle, PMF.pure_map]) B (nmcInit, false)
    rw [← h, PMF.map_comp]
    rfl
  rw [KeyedGame.advantage, hacc, hacc, absDiff_comm]
  let P₁ : PMF (Bool × (NmcSt n m × Bool)) := (nmcKeys μ n m).bind fun k =>
    OracleAdv.run (nmcFlagOracle G true k) B (nmcInit, false)
  let P₂ : PMF (Bool × (NmcSt n m × Bool)) := (nmcKeys μ n m).bind fun k =>
    OracleAdv.run (nmcFlagOracle G false k) B (nmcInit, false)
  have hP : ∀ (a : Bool) (t : NmcSt n m × Bool), t.2 = false → P₁ (a, t) = P₂ (a, t) := by
    intro a t ht
    simp only [P₁, P₂, PMF.bind_apply]
    refine tsum_congr fun k => ?_
    congr 1
    have h := OracleAdv.run_map_eq_off_bad (nmcFlagOracle G true k) (nmcFlagOracle G false k)
      id id Prod.snd
      (fun s d hs z hz => by
        simp only [nmcFlagOracle, PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp_all)
      (fun s d hs z hz => by
        simp only [nmcFlagOracle, PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        simp_all)
      (fun s₁ s₂ d hs hb r u hu => by
        simp only [id] at hs hb hu
        subst hs
        simp only [nmcFlagOracle, Prod.map_id, PMF.map_id, hb, Bool.false_or]
        cases hc : nmcCrit G k s₁.1 d
        · rw [nmcAns_eq_of_not_crit G k s₁.1 d hc]
        · have hne : ∀ (x : W ⊕ Bool) (y : NmcSt n m),
              ((r, u) : (W ⊕ Bool) × (NmcSt n m × Bool)) ≠ (x, (y, true)) := by
            intro x y he
            simp only [Prod.mk.injEq] at he
            rw [he.2] at hu
            exact absurd hu (by simp)
          rw [PMF.pure_apply, PMF.pure_apply, ite_eq_right (hne _ _), ite_eq_right (hne _ _)])
      B (nmcInit, false) (nmcInit, false) rfl a t ht
    simpa [Prod.map_id, PMF.map_id] using h
  have hb := OracleAdv.absDiff_fst_le_bad Prod.snd P₁ P₂ hP
  simp only [P₁, P₂, PMF.map_bind] at hb
  exact hb

/-! ## From the honest distribution to the distribution of the assumption -/

/-- `k` independent draws of `μ` and of `ν` are at total variation distance at most `k` times
that of `μ` and `ν`. -/
theorem tvDist_piFin_le {α : Type} (k : ℕ) (μ ν : PMF α) :
    tvDist ((PMF.piFin fun _ : Fin k => μ).map some) ((PMF.piFin fun _ : Fin k => ν).map some) ≤
      (k : ℝ≥0∞) * tvDist (μ.map some) (ν.map some) := by
  induction k with
  | zero => simp [PMF.piFin, tvDist_self]
  | succ k ih =>
    have hs : ∀ d : PMF α, (PMF.piFin fun _ : Fin (k + 1) => d).map some =
        SDistr.bind (d.map some) fun a =>
          SDistr.bind ((PMF.piFin fun _ : Fin k => d).map some) fun v =>
            SDistr.pure (Fin.cons a v : Fin (k + 1) → α) := by
      intro d
      simp only [PMF.piFin, SDistr.bind, SDistr.pure, PMF.bind_map, PMF.map_bind, PMF.pure_map]
      rfl
    rw [hs, hs]
    refine (tvDist_bind_bind_le _ _ _ _ _ fun a =>
      (tvDist_bind_le _ _ _).trans ih).trans (le_of_eq ?_)
    push_cast
    ring

omit [SampleableType W] in
/-- The key tables of `μ` and of `ν` are at total variation distance at most `n + m` times that
of `μ` and `ν` (CV2EC, Appendix B, game `G'`: "the probability of distinguishing G' from G is at
most (na + nb) Δ_N"). -/
theorem tvDist_nmcKeys_le (μ ν : PMF (W × W)) :
    tvDist ((nmcKeys μ n m).map some) ((nmcKeys ν n m).map some) ≤
      ((n + m : ℕ) : ℝ≥0∞) * tvDist (μ.map some) (ν.map some) := by
  have hs : ∀ d : PMF (W × W), (nmcKeys d n m).map some =
      SDistr.bind ((PMF.piFin fun _ : Fin n => d).map some) fun ka =>
        ((PMF.piFin fun _ : Fin m => d).map fun kb => (ka, kb)).map some := by
    intro d
    simp only [nmcKeys, SDistr.bind, PMF.bind_map, PMF.map_bind]
    rfl
  rw [hs, hs]
  refine (tvDist_bind_bind_le _ _ _ _ _ fun ka =>
    (tvDist_map_map_some_le _ _ _).trans (tvDist_piFin_le m μ ν)).trans ?_
  refine (add_le_add_left (tvDist_piFin_le n μ ν) _).trans (le_of_eq ?_)
  push_cast
  ring

/-- The flag over honest key pairs is at most the flag over the key pairs of the
assumption plus `(n + m) Δ`. -/
theorem nmcFlag_le_add_tv (μH μU : PMF (W × W)) (B : NmcAdv W n m) :
    nmcFlag G μH B ≤
      nmcFlag G μU B + ((n + m : ℕ) : ℝ≥0∞) * tvDist (μH.map some) (μU.map some) := by
  unfold nmcFlag
  exact (bind_apply_le_add_tvDist _ _ _ _).trans (add_le_add le_rfl (tvDist_nmcKeys_le μH μU))

/-! ## The bias coins and the snapshot at the first critical query -/

/-- The coins of the injection: `k` independent coins of bias `p`. -/
noncomputable def nmcCoins (p : unitInterval) (k : ℕ) : PMF (Fin k → Bool) :=
  PMF.piFin fun _ => PMF.coin (p : ℝ) p.2.1 p.2.2

/-- The number of marked indices. -/
def nmcCard {k : ℕ} (C : Fin k → Bool) : ℕ := (Finset.univ.filter fun i => C i = true).card

/-- The snapshot at a critical query: its pair of indices and the indices whose exponents the
simulator must know. -/
abbrev NmcSnap (n m : ℕ) := (Fin n × Fin m) × NmcSt n m

/-- The indices whose exponents the simulator must know at a query: the compromised ones and the
index `i'` of a `ddhma` query (`j'` of a `ddhmb` query) (CV2EC, Sec. IV-D: "this situation
has the same effect as having one more compromised exponent"). -/
def nmcNeed (st : NmcSt n m) : NmcQ W n m → NmcSt n m
  | .ddhma _ i' _ _ => (Function.update st.1 i' true, st.2)
  | .ddhmb _ j' _ _ => (st.1, Function.update st.2 j' true)
  | _ => st

/-- The ideal oracle with the snapshot at the first critical query. -/
noncomputable def nmcSnapOracle (k : NmcKey W n m) (s : NmcSt n m × Option (NmcSnap n m))
    (q : NmcQ W n m) : PMF ((W ⊕ Bool) × (NmcSt n m × Option (NmcSnap n m))) :=
  PMF.pure (nmcAns G true k s.1 q, (nmcMark s.1 q,
    s.2.or (if nmcCrit G k s.1 q then (nmcIdx q).map fun ij => (ij, nmcNeed s.1 q) else none)))

/-- The coins fit a snapshot: the challenge is injected at its pair and at no index whose
exponent must be known. -/
def nmcGoodOf (γ : Fin n → Bool) (δ : Fin m → Bool) : Option (NmcSnap n m) → Bool
  | none => false
  | some s => γ s.1.1 && δ s.1.2 && decide (∀ i, s.2.1 i = true → γ i = false) &&
      decide (∀ j, s.2.2 j = true → δ j = false)

/-- The simulation stops: a compromised index carries the challenge. -/
def nmcAbort (γ : Fin n → Bool) (δ : Fin m → Bool) (st : NmcSt n m) : Bool :=
  decide (∃ i, st.1 i = true ∧ γ i = true) || decide (∃ j, st.2 j = true ∧ δ j = true)

/-- The challenge is injected at both indices of the pair of the query. -/
def nmcBoth (γ : Fin n → Bool) (δ : Fin m → Bool) (q : NmcQ W n m) : Bool :=
  match nmcIdx q with
  | some (i, j) => γ i && δ j
  | none => false

/-- The exponent read by a `ddhma` or `ddhmb` query is not replaced by the challenge. -/
def nmcKnown (γ : Fin n → Bool) (δ : Fin m → Bool) : NmcQ W n m → Bool
  | .ddhma _ i' _ _ => !γ i'
  | .ddhmb _ j' _ _ => !δ j'
  | _ => true

/-- The ideal oracle with the flag of a critical query, before the simulation stops, at a pair
that carries the challenge. -/
noncomputable def nmcGoodOracle (γ : Fin n → Bool) (δ : Fin m → Bool) (k : NmcKey W n m)
    (s : NmcSt n m × Bool) (q : NmcQ W n m) : PMF ((W ⊕ Bool) × (NmcSt n m × Bool)) :=
  PMF.pure (nmcAns G true k s.1 q, (nmcMark s.1 q,
    s.2 || (!nmcAbort γ δ s.1 && nmcCrit G k s.1 q && nmcBoth γ δ q && nmcKnown γ δ q)))

/-- The probability of the flag of `nmcGoodOracle` over key pairs of `μ` and coins of biases
`pa`, `pb`. -/
noncomputable def nmcGood (μ : PMF (W × W)) (pa pb : unitInterval) (B : NmcAdv W n m) : ℝ≥0∞ :=
  ((nmcKeys μ n m).bind fun k => (nmcCoins pa n).bind fun γ => (nmcCoins pb m).bind fun δ =>
    (OracleAdv.run (nmcGoodOracle G γ δ k) B (nmcInit, false)).map fun z => z.2.2) true

/-- The snapshot oracle read through `Option.isSome` is the flag oracle. -/
theorem nmcSnap_map_flag (k : NmcKey W n m) (B : NmcAdv W n m) :
    (OracleAdv.run (nmcSnapOracle G k) B (nmcInit, none)).map
        (Prod.map id (Prod.map id Option.isSome)) =
      OracleAdv.run (nmcFlagOracle G true k) B (nmcInit, false) := by
  refine OracleAdv.run_map_state _ _ _ (fun s d => ?_) B (nmcInit, none)
  rcases s with ⟨st, sn⟩
  simp only [nmcSnapOracle, nmcFlagOracle, PMF.pure_map, Prod.map, id]
  cases hc : nmcCrit G k st d
  · cases sn <;> simp
  · obtain ⟨i, j, hij, -, -⟩ := nmcCrit_idx G k st d hc
    cases sn <;> simp [hij]

/-- Coins that fit the snapshot of the first critical query raise the flag of `nmcGoodOracle`
(CV2EC, Appendix B: "such a critical DDH query happens with probability at least
ε' (1 - pa)^qa (1 - pb)^qb"). -/
theorem nmcSnap_le_good (k : NmcKey W n m) (γ : Fin n → Bool) (δ : Fin m → Bool)
    (B : NmcAdv W n m) :
    ((OracleAdv.run (nmcSnapOracle G k) B (nmcInit, none)).map fun z =>
        nmcGoodOf γ δ z.2.2) true ≤
      ((OracleAdv.run (nmcGoodOracle G γ δ k) B (nmcInit, false)).map fun z => z.2.2) true := by
  -- the product of the snapshot oracle and the oracle with the flag
  let J : NmcSt n m × Option (NmcSnap n m) × Bool → NmcQ W n m →
      PMF ((W ⊕ Bool) × (NmcSt n m × Option (NmcSnap n m) × Bool)) := fun s q =>
    PMF.pure (nmcAns G true k s.1 q, (nmcMark s.1 q,
      s.2.1.or (if nmcCrit G k s.1 q then (nmcIdx q).map fun ij => (ij, nmcNeed s.1 q) else none),
      s.2.2 || (!nmcAbort γ δ s.1 && nmcCrit G k s.1 q && nmcBoth γ δ q && nmcKnown γ δ q)))
  have h₁ : (OracleAdv.run J B (nmcInit, none, false)).map
      (Prod.map id fun s => (s.1, s.2.1)) = OracleAdv.run (nmcSnapOracle G k) B (nmcInit, none) :=
    OracleAdv.run_map_state J _ _ (fun s d => by simp [J, nmcSnapOracle, PMF.pure_map]) B _
  have h₂ : (OracleAdv.run J B (nmcInit, none, false)).map
      (Prod.map id fun s => (s.1, s.2.2)) =
        OracleAdv.run (nmcGoodOracle G γ δ k) B (nmcInit, false) :=
    OracleAdv.run_map_state J _ _ (fun s d => by simp [J, nmcGoodOracle, PMF.pure_map]) B _
  -- a critical query at a pair whose coins fit its snapshot raises the flag
  have hkey : ∀ (st : NmcSt n m) (d : NmcQ W n m) (ij : Fin n × Fin m), nmcIdx d = some ij →
      nmcCrit G k st d = true → nmcGoodOf γ δ (some (ij, nmcNeed st d)) = true →
      (!nmcAbort γ δ st && nmcBoth γ δ d && nmcKnown γ δ d) = true := by
    intro st d ij hij hc hg
    cases d <;> simp only [nmcIdx, reduceCtorEq, Option.some.injEq] at hij <;> subst hij <;>
      simp only [nmcGoodOf, nmcNeed, nmcAbort, nmcBoth, nmcKnown, nmcIdx, Bool.and_eq_true,
        Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
        not_exists, not_and] at hg ⊢ <;> grind [Function.update_apply]
  have hinv := OracleAdv.run_support_inv J
    (fun s => ∀ sn, s.2.1 = some sn → nmcGoodOf γ δ (some sn) = true → s.2.2 = true)
    (fun s d x hs hx sn hsn hg => by
      simp only [J, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      rcases s with ⟨st, sn0, fl⟩
      cases sn0 with
      | some s0 =>
        simp only [Option.some_or, Option.some.injEq] at hsn
        subst hsn
        have hfl : fl = true := hs s0 rfl hg
        simp [hfl]
      | none =>
        simp only [Option.none_or] at hsn
        split_ifs at hsn with hc
        obtain ⟨ij, hij, rfl⟩ := Option.map_eq_some_iff.1 hsn
        have := hkey st d ij hij hc hg
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
        simp [hc, this.1.1, this.1.2, this.2])
    B (nmcInit, none, false) (fun sn hsn => by simp at hsn)
  rw [← h₁, ← h₂, PMF.map_comp, PMF.map_comp]
  simp only [PMF.map_apply]
  refine tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ (OracleAdv.run J B (nmcInit, none, false)).support
  · by_cases hg : nmcGoodOf γ δ z.2.2.1 = true
    · have hf : z.2.2.2 = true := by
        cases hs : z.2.2.1 with
        | none => simp [hs, nmcGoodOf] at hg
        | some sn => exact hinv z hz sn hs (hs ▸ hg)
      simp [hg, hf]
    · simp [hg]
  · simp [(PMF.apply_eq_zero_iff _ _).2 hz]

/-- A snapshot of a run within the budget `q` has its pair outside the need set, and at most
`q .ca + min 1 (q .ddhma)` and `q .cb + min 1 (q .ddhmb)` needed indices (CV2EC, Theorem 3: "A
can compromise qa of the ai and qb of the bj"; Sec. IV-D: `qa + min(1, qddhma)`). -/
theorem nmcSnap_wf (k : NmcKey W n m) (q : NmcOp → ℕ) (B : NmcAdv W n m)
    (hB : B.IsSlotBound NmcQ.op q) :
    ∀ z ∈ (OracleAdv.run (nmcSnapOracle G k) B (nmcInit, none)).support,
      ∀ s : NmcSnap n m, z.2.2 = some s →
        s.2.1 s.1.1 = false ∧ s.2.2 s.1.2 = false ∧
          nmcCard s.2.1 ≤ q .ca + min 1 (q .ddhma) ∧
          nmcCard s.2.2 ≤ q .cb + min 1 (q .ddhmb) := by
  have hcard : ∀ {k : ℕ} (C : Fin k → Bool) (i : Fin k),
      nmcCard (Function.update C i true) ≤ nmcCard C + 1 := by
    intro k C i
    unfold nmcCard
    calc (Finset.univ.filter fun x => Function.update C i true x = true).card
        ≤ (insert i (Finset.univ.filter fun x => C x = true)).card := by
          refine Finset.card_le_card fun x hx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Function.update_apply] at hx ⊢
          split_ifs at hx with h
          · exact Or.inl h
          · exact Or.inr hx
      _ ≤ _ := Finset.card_insert_le _ _
  have hinv := OracleAdv.run_support_inv_budget NmcQ.op (nmcSnapOracle G k)
    (fun r s => (∀ o, r o ≤ q o) ∧ nmcCard s.1.1 + r .ca ≤ q .ca ∧
      nmcCard s.1.2 + r .cb ≤ q .cb ∧ ∀ sn : NmcSnap n m, s.2 = some sn →
        sn.2.1 sn.1.1 = false ∧ sn.2.2 sn.1.2 = false ∧
          nmcCard sn.2.1 ≤ q .ca + min 1 (q .ddhma) ∧ nmcCard sn.2.2 ≤ q .cb + min 1 (q .ddhmb))
    (fun r s d hs hpos z hz => by
      obtain ⟨hle, hca, hcb, hsn⟩ := hs
      simp only [nmcSnapOracle, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨fun o => ?_, ?_, ?_, ?_⟩
      · rw [Function.update_apply]
        split_ifs with h
        · subst h
          exact (Nat.sub_le _ _).trans (hle _)
        · exact hle o
      · cases d with
        | ca i =>
          have := hcard s.1.1 i
          simp only [NmcQ.op] at hpos
          simp only [nmcMark, NmcQ.op, Function.update_self]
          omega
        | _ =>
          simp only [nmcMark, NmcQ.op, ne_eq, reduceCtorEq, not_false_eq_true,
            Function.update_of_ne]
          omega
      · cases d with
        | cb j =>
          have := hcard s.1.2 j
          simp only [NmcQ.op] at hpos
          simp only [nmcMark, NmcQ.op, Function.update_self]
          omega
        | _ =>
          simp only [nmcMark, NmcQ.op, ne_eq, reduceCtorEq, not_false_eq_true,
            Function.update_of_ne]
          omega
      · intro sn hs'
        rcases s with ⟨st, sn0⟩
        cases sn0 with
        | some s0 =>
          simp only [Option.some_or, Option.some.injEq] at hs'
          subst hs'
          exact hsn s0 rfl
        | none =>
          simp only [Option.none_or] at hs'
          split_ifs at hs' with hc
          obtain ⟨ij, hij, rfl⟩ := Option.map_eq_some_iff.1 hs'
          have hq₁ := hle .ddhma
          have hq₂ := hle .ddhmb
          simp only at hca hcb
          cases d with
          | test i j z =>
            simp only [nmcIdx, Option.some.injEq] at hij
            subst hij
            simp only [nmcCrit, nmcOpen, nmcIdx, Bool.and_eq_true, Bool.not_eq_true',
              Bool.or_eq_false_iff] at hc
            simp only [nmcNeed]
            refine ⟨hc.1.1.1, hc.1.1.2, by omega, by omega⟩
          | ddhma z i' i j =>
            simp only [nmcIdx, Option.some.injEq] at hij
            subst hij
            simp only [nmcCrit, nmcOpen, nmcIdx, nmcSelf, Bool.and_eq_true, Bool.not_eq_true',
              Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc
            simp only [NmcQ.op] at hpos
            have := hcard st.1 i'
            simp only [nmcNeed, Function.update_of_ne (Ne.symm hc.1.2)]
            refine ⟨hc.1.1.1, hc.1.1.2, by omega, by omega⟩
          | ddhmb z j' i j =>
            simp only [nmcIdx, Option.some.injEq] at hij
            subst hij
            simp only [nmcCrit, nmcOpen, nmcIdx, nmcSelf, Bool.and_eq_true, Bool.not_eq_true',
              Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc
            simp only [NmcQ.op] at hpos
            have := hcard st.2 j'
            simp only [nmcNeed, Function.update_of_ne (Ne.symm hc.1.2)]
            refine ⟨hc.1.1.1, hc.1.1.2, by omega, by omega⟩
          | _ => simp [nmcIdx] at hij)
    B q (nmcInit, none) hB
    ⟨fun _ => le_rfl, by simp [nmcCard, nmcInit], by simp [nmcCard, nmcInit], by simp⟩
  intro z hz s hs
  obtain ⟨r', -, -, -, h⟩ := hinv z hz
  exact h s hs

/-- **A cylinder of independent coins.** The probability that the coin at `i` is `true` and the
coins at the marked indices `C`, which exclude `i`, are `false` is `p (1 - p)^|C|`. -/
theorem nmcCoins_cyl {k : ℕ} (p : unitInterval) (C : Fin k → Bool) (i : Fin k)
    (hi : C i = false) :
    ((nmcCoins p k).map fun γ => γ i && decide (∀ i', C i' = true → γ i' = false)) true =
      ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) ^ nmcCard C) := by
  set c := PMF.coin (p : ℝ) p.2.1 p.2.2 with hc
  have hct : c true = ENNReal.ofReal p := by simp [c]
  have hcf : c false = ENNReal.ofReal (1 - p) := by simp [c]
  have hsum : c true + c false = 1 := by
    rw [add_comm, ← tsum_bool]
    exact c.tsum_coe
  -- the mass of a vector of coins in the cylinder, coordinate by coordinate
  let f : Fin k → Bool → ENNReal := fun x b =>
    if x = i then (if b then c b else 0) else if C x then (if b then 0 else c b) else c b
  have hg : ∀ γ : Fin k → Bool,
      (if true = (γ i && decide (∀ i', C i' = true → γ i' = false)) then nmcCoins p k γ
        else 0) = ∏ x, f x (γ x) := by
    intro γ
    rw [nmcCoins, PMF.piFin_apply]
    by_cases h : (γ i && decide (∀ i', C i' = true → γ i' = false)) = true
    · rw [ite_eq_left h.symm]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      refine Finset.prod_congr rfl fun x _ => ?_
      by_cases hx : x = i
      · subst hx
        simp [f, h.1, c]
      · cases hCx : C x
        · simp [f, hx, hCx, c]
        · simp [f, hx, hCx, h.2 x hCx, c]
    · rw [ite_eq_right (Ne.symm h)]
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_forall] at h
      cases hγ : γ i
      · exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hγ])).symm
      · obtain ⟨x, hCx, hγx⟩ := h hγ
        have hxi : x ≠ i := fun he => by rw [he, hi] at hCx; exact absurd hCx (by simp)
        simp only [Bool.not_eq_false] at hγx
        exact (Finset.prod_eq_zero (Finset.mem_univ x) (by simp [f, hxi, hCx, hγx])).symm
  have hf : ∀ x, ∑ b, f x b =
      (if x = i then ENNReal.ofReal p else 1) *
        (if C x = true then ENNReal.ofReal (1 - p) else 1) := by
    intro x
    by_cases hx : x = i
    · subst hx
      simp [f, hct, hi]
    · cases hCx : C x
      · simp [f, hx, hCx, hsum]
      · simp [f, hx, hCx, hcf]
  rw [PMF.map_apply, tsum_fintype]
  calc _ = ∑ γ : Fin k → Bool, ∏ x, f x (γ x) :=
        Finset.sum_congr rfl fun γ _ => by convert hg γ
    _ = _ := by
      rw [← Fintype.prod_sum]
      simp_rw [hf]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite, Finset.prod_const_one,
        mul_one, Finset.prod_const, ENNReal.ofReal_mul p.2.1,
        ENNReal.ofReal_pow (sub_nonneg.2 p.2.2)]
      simp [nmcCard]

/-- The coins fit a snapshot with at most `Ka` and `Kb` needed indices with probability at least
`pa (1 - pa)^Ka pb (1 - pb)^Kb`. -/
theorem nmcGoodOf_coin_ge (pa pb : unitInterval) (Ka Kb : ℕ) (s : NmcSnap n m)
    (h1 : s.2.1 s.1.1 = false) (h2 : s.2.2 s.1.2 = false) (hKa : nmcCard s.2.1 ≤ Ka)
    (hKb : nmcCard s.2.2 ≤ Kb) :
    ENNReal.ofReal ((pa : ℝ) * (1 - (pa : ℝ)) ^ Ka) *
        ENNReal.ofReal ((pb : ℝ) * (1 - (pb : ℝ)) ^ Kb) ≤
      ((nmcCoins pa n).bind fun γ => (nmcCoins pb m).map fun δ =>
        nmcGoodOf γ δ (some s)) true := by
  obtain ⟨⟨i, j⟩, C₁, C₂⟩ := s
  simp only at h1 h2 hKa hKb
  let g₁ : (Fin n → Bool) → Bool := fun γ => γ i && decide (∀ i', C₁ i' = true → γ i' = false)
  let g₂ : (Fin m → Bool) → Bool := fun δ => δ j && decide (∀ j', C₂ j' = true → δ j' = false)
  have hsplit : ((nmcCoins pa n).bind fun γ => (nmcCoins pb m).map fun δ =>
      nmcGoodOf γ δ (some ((i, j), C₁, C₂))) =
        ((nmcCoins pa n).map g₁).bind fun a => ((nmcCoins pb m).map g₂).map fun b => a && b := by
    rw [PMF.bind_map]
    congr 1
    funext γ
    rw [Function.comp_apply, PMF.map_comp]
    congr 1
    funext δ
    simp only [nmcGoodOf, Function.comp_apply, g₁, g₂]
    cases γ i <;> cases δ j <;> simp [Bool.and_comm]
  have hle : ∀ (p : unitInterval) (K c : ℕ), c ≤ K →
      ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) ^ K) ≤
        ENNReal.ofReal ((p : ℝ) * (1 - (p : ℝ)) ^ c) := fun p K c hc =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (sub_nonneg.2 p.2.2) (by linarith [p.2.1]) hc) p.2.1)
  rw [hsplit, PMF.bind_apply, tsum_bool]
  simp only [Bool.false_and, Bool.true_and]
  rw [show (fun b : Bool => b) = id from rfl, PMF.map_id, nmcCoins_cyl pa C₁ i h1,
    nmcCoins_cyl pb C₂ j h2]
  exact le_add_left (mul_le_mul' (hle pa Ka _ hKa) (hle pb Kb _ hKb))

/-- The flag of the ideal game, scaled by `pa (1 - pa)^Ka pb (1 - pb)^Kb` at the bounds `Ka`,
`Kb` of the needed indices, is at most the flag of `nmcGoodOracle` over the coins (CV2EC,
Appendix B, `Succ(B) ≥ (1 - pa)^qa (1 - pb)^qb ε' pa pb / qddh` without the guess). -/
theorem nmcFlag_mul_le_good (μ : PMF (W × W)) (pa pb : unitInterval) (q : NmcOp → ℕ)
    (B : NmcAdv W n m) (hB : B.IsSlotBound NmcQ.op q) :
    ENNReal.ofReal ((pa : ℝ) * (1 - (pa : ℝ)) ^ (q .ca + min 1 (q .ddhma))) *
        ENNReal.ofReal ((pb : ℝ) * (1 - (pb : ℝ)) ^ (q .cb + min 1 (q .ddhmb))) *
        nmcFlag G μ B ≤ nmcGood G μ pa pb B := by
  set c := ENNReal.ofReal ((pa : ℝ) * (1 - (pa : ℝ)) ^ (q .ca + min 1 (q .ddhma))) *
    ENNReal.ofReal ((pb : ℝ) * (1 - (pb : ℝ)) ^ (q .cb + min 1 (q .ddhmb))) with hc
  rw [← one_mul (nmcGood G μ pa pb B)]
  unfold nmcFlag nmcGood
  refine bind_true_mul_le _ _ _ _ _ fun k _ => ?_
  set P := OracleAdv.run (nmcSnapOracle G k) B (nmcInit, none) with hP
  have h0 : (OracleAdv.run (nmcFlagOracle G true k) B (nmcInit, false)).map (fun z => z.2.2) =
      P.bind fun z => PMF.pure z.2.2.isSome := by
    rw [← nmcSnap_map_flag G k B, PMF.map_comp, ← PMF.bind_pure_comp]
    rfl
  -- the coins fit every snapshot with probability at least `c`
  have hA : c * (P.bind fun z => PMF.pure z.2.2.isSome) true ≤
      1 * (P.bind fun z => (nmcCoins pa n).bind fun γ => (nmcCoins pb m).map fun δ =>
        nmcGoodOf γ δ z.2.2) true :=
    bind_true_mul_le _ _ _ _ _ fun z hz => by
      rcases hs : z.2.2 with _ | s
      · simp
      · obtain ⟨h1, h2, h3, h4⟩ := nmcSnap_wf G k q B hB z hz s hs
        rw [one_mul, Option.isSome_some, PMF.pure_apply, ite_eq_left rfl, mul_one]
        exact nmcGoodOf_coin_ge pa pb _ _ s h1 h2 h3 h4
  -- the coins are drawn before the run
  have hcomm : (P.bind fun z => (nmcCoins pa n).bind fun γ => (nmcCoins pb m).map fun δ =>
      nmcGoodOf γ δ z.2.2) = (nmcCoins pa n).bind fun γ => (nmcCoins pb m).bind fun δ =>
        P.map fun z => nmcGoodOf γ δ z.2.2 := by
    rw [PMF.bind_comm]
    congr 1
    funext γ
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    exact PMF.bind_comm _ _ _
  rw [h0, one_mul]
  refine hA.trans ?_
  rw [one_mul, hcomm, ← one_mul (PMF.bind (nmcCoins pa n) _ true),
    ← one_mul (PMF.bind (nmcCoins pa n) (fun γ => (nmcCoins pb m).bind fun δ =>
      (OracleAdv.run (nmcGoodOracle G γ δ k) B (nmcInit, false)).map fun z => z.2.2) true)]
  refine bind_true_mul_le _ _ _ _ _ fun γ _ => bind_true_mul_le _ _ _ _ _ fun δ _ => ?_
  rw [one_mul, one_mul]
  exact nmcSnap_le_good G k γ δ B

/-! ## The simulator -/

/-- The tables of the simulator without the offsets: the exponent, if known, and the public
value. -/
abbrev NmcPart (W : Type) (n m : ℕ) := (Fin n → Option W × W) × (Fin m → Option W × W)

/-- The key pairs with the exponents hidden where the coin is `true`. -/
def nmcMask {k : ℕ} (γ : Fin k → Bool) (ka : Fin k → W × W) : Fin k → Option W × W :=
  fun i => (if γ i then none else some (ka i).1, (ka i).2)

/-- The indices with hidden exponents. -/
def nmcHid {k : ℕ} (e : Fin k → Option W × W) : Fin k → Bool := fun i => (e i).1.isNone

/-- The CDH value of `A_i` and `B_j` from a known exponent of one of them. -/
def nmcShared (t : NmcPart W n m) (i : Fin n) (j : Fin m) : Option W :=
  match (t.1 i).1, (t.2 j).1 with
  | some a, _ => some (G.dh a (t.2 j).2)
  | none, some b => some (G.dh b (t.1 i).2)
  | none, none => none

/-- **The answers of the simulator** with the decision oracle `O` (Appendix B, simulator `B`;
the answer of a `ddhma` query at `i' = i` is `z = B_j`, of a `ddhmb` query at `j' = j` is
`z = A_i`). -/
def nmcSimAns (O : W → W → W → Bool) (t : NmcPart W n m) (st : NmcSt n m) :
    NmcQ W n m → W ⊕ Bool
  | .ga i => .inl (t.1 i).2
  | .gb j => .inl (t.2 j).2
  | .ca i => .inl ((t.1 i).1.getD (t.1 i).2)
  | .cb j => .inl ((t.2 j).1.getD (t.2 j).2)
  | .ddh u v w => .inr (O u v w)
  | .test i j z =>
      .inr ((st.1 i || st.2 j) && (nmcShared G t i j).elim false fun s => decide (z = s))
  | .ddhma z i' i j =>
      .inr (if st.1 i || st.2 j then (nmcShared G t i j).elim false fun s => O (t.1 i').2 z s
        else decide (i' = i) && decide (z = (t.2 j).2))
  | .ddhmb z j' i j =>
      .inr (if st.1 i || st.2 j then (nmcShared G t i j).elim false fun s => O (t.2 j').2 z s
        else decide (j' = j) && decide (z = (t.1 i).2))

/-- The pair and the tested value of a query from which the simulator can extract. -/
def nmcCand (t : NmcPart W n m) : NmcQ W n m → Option (Fin n × Fin m × W)
  | .test i j z => some (i, j, z)
  | .ddhma z i' i j => if i' = i then none else (t.1 i').1.map fun a => (i, j, G.dh a z)
  | .ddhmb z j' i j => if j' = j then none else (t.2 j').1.map fun b => (i, j, G.dh b z)
  | _ => none

/-- A query whose tested value is the CDH value at a pair of hidden, uncompromised indices. -/
def nmcPartHit (t : NmcPart W n m) (st : NmcSt n m) (q : NmcQ W n m) : Bool :=
  match nmcCand G t q with
  | some (i, j, z) => (t.1 i).1.isNone && (t.2 j).1.isNone && !st.1 i && !st.2 j &&
      ddhOracle G (t.1 i).2 (t.2 j).2 z
  | none => false

/-- The oracle of the simulator at tables without offsets, with the flag of `nmcPartHit` before
the simulation stops. -/
noncomputable def nmcPartOracle (O : W → W → W → Bool) (t : NmcPart W n m)
    (s : NmcSt n m × Bool) (q : NmcQ W n m) : PMF ((W ⊕ Bool) × (NmcSt n m × Bool)) :=
  PMF.pure (nmcSimAns G O t s.1 q, (nmcMark s.1 q,
    s.2 || (!nmcAbort (nmcHid t.1) (nmcHid t.2) s.1 && nmcPartHit G t s.1 q)))

/-- **The agreement of `dh` with `cdh`** on the key pairs of `μ`, in both orders (Definition 1,
properties 1 to 3, for the exponents of `μ`). -/
structure NmcAgree (μ : PMF (W × W)) : Prop where
  /-- `dh a B = cdh A B`. -/
  dh_cdh : ∀ a ∈ μ.support, ∀ b ∈ μ.support, G.dh a.1 b.2 = G.cdh a.2 b.2
  /-- `dh b A = cdh A B`. -/
  dh_cdh' : ∀ a ∈ μ.support, ∀ b ∈ μ.support, G.dh b.1 a.2 = G.cdh a.2 b.2

/-- **The agreement used by `ddhma` and `ddhmb` queries**: `dh a z = cdh A z` at every `z`, and
`cdh A` is injective (exponentiation by an exponent of `EU` is injective). -/
structure NmcAgreeM (μ : PMF (W × W)) : Prop where
  /-- `dh a z = cdh A z` at every group element. -/
  dh_any : ∀ a ∈ μ.support, ∀ z, G.dh a.1 z = G.cdh a.2 z
  /-- `cdh A` is injective. -/
  cdh_inj : ∀ a ∈ μ.support, Function.Injective (G.cdh a.2)

variable {G}

/-- The flag of the simulator at masked key pairs is the flag of `nmcGoodOracle`. -/
theorem nmcPartHit_mask (k : NmcKey W n m) (γ : Fin n → Bool) (δ : Fin m → Bool)
    (st : NmcSt n m) (q : NmcQ W n m) :
    nmcPartHit G (nmcMask γ k.1, nmcMask δ k.2) st q =
      (nmcCrit G k st q && nmcBoth γ δ q && nmcKnown γ δ q) := by
  cases q <;>
    grind [nmcPartHit, nmcCand, nmcCrit, nmcBoth, nmcKnown, nmcOpen, nmcSelf, nmcHolds, nmcIdx,
      nmcMask]

/-- Before the simulation stops, the simulator at masked key pairs answers as the ideal side
(CV2EC, Appendix B, the answers of the simulator to `Oa`, `Ob`, `DDH`). -/
theorem nmcSimAns_mask {μ : PMF (W × W)} (hag : NmcAgree G μ) (q : NmcOp → ℕ)
    (hM : NmcAgreeM G μ ∨ (q .ddhma = 0 ∧ q .ddhmb = 0)) (k : NmcKey W n m)
    (hk₁ : ∀ i, k.1 i ∈ μ.support) (hk₂ : ∀ j, k.2 j ∈ μ.support) (γ : Fin n → Bool)
    (δ : Fin m → Bool) (st : NmcSt n m) (d : NmcQ W n m) (hd : q d.op ≠ 0)
    (h : nmcAbort γ δ (nmcMark st d) = false) :
    nmcSimAns G (ddhOracle G) (nmcMask γ k.1, nmcMask δ k.2) st d = nmcAns G true k st d := by
  have hab₁ : ∀ i, (nmcMark st d).1 i = true → γ i = false := by
    intro i hi
    simp only [nmcAbort, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists,
      not_and] at h
    grind
  have hab₂ : ∀ j, (nmcMark st d).2 j = true → δ j = false := by
    intro j hj
    simp only [nmcAbort, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists,
      not_and] at h
    grind
  -- the CDH value of a pair with a compromised index, from a known exponent
  have hsh : ∀ i j, (st.1 i = true → γ i = false) → (st.2 j = true → δ j = false) →
      (st.1 i || st.2 j) = true →
      nmcShared G (nmcMask γ k.1, nmcMask δ k.2) i j = some (G.cdh (k.1 i).2 (k.2 j).2) := by
    intro i j hi hj hij
    cases hγ : γ i
    · simp [nmcShared, nmcMask, hγ, hag.dh_cdh _ (hk₁ i) _ (hk₂ j)]
    · have h2 : st.2 j = true := by grind
      simp [nmcShared, nmcMask, hγ, hj h2, hag.dh_cdh' _ (hk₁ i) _ (hk₂ j)]
  have hM' : d.op = .ddhma ∨ d.op = .ddhmb → NmcAgreeM G μ := fun hop =>
    hM.resolve_right fun h0 => hd (by rcases hop with hop | hop <;> simp [hop, h0])
  cases d with
  | ga i => rfl
  | gb j => rfl
  | ca i =>
    have := hab₁ i (by simp [nmcMark])
    simp [nmcSimAns, nmcAns, nmcMask, this]
  | cb j =>
    have := hab₂ j (by simp [nmcMark])
    simp [nmcSimAns, nmcAns, nmcMask, this]
  | ddh u v w => rfl
  | test i j z =>
    by_cases hij : (st.1 i || st.2 j) = true
    · rw [nmcSimAns, hsh i j (hab₁ i) (hab₂ j) hij]
      simp [nmcAns, nmcHolds, nmcOpen, nmcIdx, hij, ddhOracle]
    · simp only [Bool.not_eq_true] at hij
      simp [nmcSimAns, nmcAns, nmcHolds, nmcOpen, nmcIdx, nmcSelf, hij]
  | ddhma z i' i j =>
    have hA := hM' (Or.inl rfl)
    by_cases hij : (st.1 i || st.2 j) = true
    · rw [nmcSimAns, ite_eq_left hij, hsh i j (hab₁ i) (hab₂ j) hij]
      simp [nmcAns, nmcHolds, nmcOpen, nmcIdx, nmcMask, hij, ddhOracle,
        hA.dh_any _ (hk₁ i') z]
      grind
    · simp only [Bool.not_eq_true] at hij
      rw [nmcSimAns, ite_eq_right (by simp [hij])]
      by_cases hii : i' = i
      · subst hii
        have hinj := hA.cdh_inj _ (hk₁ i')
        simp [nmcAns, nmcHolds, nmcOpen, nmcIdx, nmcSelf, nmcMask, hij, ddhOracle,
          hA.dh_any _ (hk₁ i') z, hinj.eq_iff]
        grind
      · simp [nmcAns, nmcHolds, nmcOpen, nmcIdx, nmcSelf, hij, hii]
  | ddhmb z j' i j =>
    have hA := hM' (Or.inr rfl)
    by_cases hij : (st.1 i || st.2 j) = true
    · rw [nmcSimAns, ite_eq_left hij, hsh i j (hab₁ i) (hab₂ j) hij]
      simp [nmcAns, nmcHolds, nmcOpen, nmcIdx, nmcMask, hij, ddhOracle,
        hA.dh_any _ (hk₂ j') z]
      grind
    · simp only [Bool.not_eq_true] at hij
      rw [nmcSimAns, ite_eq_right (by simp [hij])]
      by_cases hjj : j' = j
      · subst hjj
        have hinj := hA.cdh_inj _ (hk₂ j')
        simp [nmcAns, nmcHolds, nmcOpen, nmcIdx, nmcSelf, nmcMask, hij, ddhOracle,
          hA.dh_any _ (hk₂ j') z, ← hag.dh_cdh' _ (hk₁ i) _ (hk₂ j'),
          hA.dh_any _ (hk₂ j') (k.1 i).2, hinj.eq_iff]
        grind
      · simp [nmcAns, nmcHolds, nmcOpen, nmcIdx, nmcSelf, hij, hjj]

/-- **Identical until the simulation stops.** At key pairs of `μ` and fixed coins, the flag of
`nmcGoodOracle` has the probability of the flag of the simulator at the masked key pairs. -/
theorem nmcGood_eq_part {μ : PMF (W × W)} (hag : NmcAgree G μ) (q : NmcOp → ℕ)
    (hM : NmcAgreeM G μ ∨ (q .ddhma = 0 ∧ q .ddhmb = 0)) (k : NmcKey W n m)
    (hk₁ : ∀ i, k.1 i ∈ μ.support) (hk₂ : ∀ j, k.2 j ∈ μ.support) (γ : Fin n → Bool)
    (δ : Fin m → Bool) (B : NmcAdv W n m) (hB : B.IsSlotBound NmcQ.op q) :
    ((OracleAdv.run (nmcGoodOracle G γ δ k) B (nmcInit, false)).map fun z => z.2.2) true =
      ((OracleAdv.run (nmcPartOracle G (ddhOracle G) (nmcMask γ k.1, nmcMask δ k.2)) B
        (nmcInit, false)).map fun z => z.2.2) true := by
  have hhid₁ : nmcHid (nmcMask γ k.1) = γ :=
    funext fun i => by cases h : γ i <;> simp [nmcHid, nmcMask, h]
  have hhid₂ : nmcHid (nmcMask δ k.2) = δ :=
    funext fun j => by cases h : δ j <;> simp [nmcHid, nmcMask, h]
  -- the marks only grow, so the simulation, once stopped, stays stopped
  have hmark : ∀ (st : NmcSt n m) (d : NmcQ W n m), nmcAbort γ δ st = true →
      nmcAbort γ δ (nmcMark st d) = true := by
    intro st d h
    simp only [nmcAbort, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    have h1 : ∀ i, st.1 i = true → (nmcMark st d).1 i = true := by
      intro i hi
      cases d <;> simp [nmcMark, Function.update_apply, hi]
    have h2 : ∀ j, st.2 j = true → (nmcMark st d).2 j = true := by
      intro j hj
      cases d <;> simp [nmcMark, Function.update_apply, hj]
    rcases h with ⟨i, hi, hγ⟩ | ⟨j, hj, hδ⟩
    · exact Or.inl ⟨i, h1 i hi, hγ⟩
    · exact Or.inr ⟨j, h2 j hj, hδ⟩
  -- a critical query leaves the marks unchanged
  have hcrit : ∀ (st : NmcSt n m) (d : NmcQ W n m), nmcCrit G k st d = true →
      nmcMark st d = st := by
    intro st d h
    cases d <;> simp_all [nmcCrit, nmcOpen, nmcIdx, nmcMark, nmcSelf, nmcHolds]
  refine OracleAdv.run_flag_eq_until_bad NmcQ.op q (nmcGoodOracle G γ δ k)
    (nmcPartOracle G (ddhOracle G) (nmcMask γ k.1, nmcMask δ k.2)) id id
    (fun s => nmcAbort γ δ s.1) Prod.snd ?_ ?_ ?_ ?_ ?_ ?_ ?_ B hB _ _ rfl
  · intro s d h z hz
    simp only [nmcGoodOracle, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hmark _ _ h
  · intro s d h z hz
    simp only [nmcPartOracle, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hmark _ _ h
  · intro s d h z hz
    simp only [nmcGoodOracle, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp_all
  · intro s d h z hz
    simp only [nmcPartOracle, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp_all
  · intro s d z hz hg hb
    simp only [nmcGoodOracle, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp only [id, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hg hb ⊢
    rcases hg with hg | ⟨⟨⟨hab, hc⟩, -⟩, -⟩
    · exact hg
    · rw [hcrit _ _ hc, hab] at hb
      exact absurd hb (by simp)
  · intro s d z hz hg hb
    simp only [nmcPartOracle, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp only [id, nmcPartHit_mask, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      hhid₁, hhid₂] at hg hb ⊢
    rcases hg with hg | ⟨hab, ⟨⟨hc, -⟩, -⟩⟩
    · exact hg
    · rw [hcrit _ _ hc, hab] at hb
      exact absurd hb (by simp)
  · intro s₁ s₂ d hd hs hb r u hu
    simp only [id] at hs hb hu
    subst hs
    simp only [Prod.map_id, PMF.map_id, nmcGoodOracle, nmcPartOracle, hhid₁, hhid₂]
    cases hm : nmcAbort γ δ (nmcMark s₁.1 d)
    · rw [nmcSimAns_mask hag q hM k hk₁ hk₂ γ δ s₁.1 d hd hm, nmcPartHit_mask, hb]
      simp only [Bool.and_assoc]
    · have hne : ∀ (a : W ⊕ Bool) (f : Bool), ((r, u) : (W ⊕ Bool) × (NmcSt n m × Bool)) ≠
          (a, (nmcMark s₁.1 d, f)) := by
        intro a f he
        rw [Prod.mk.injEq, Prod.mk.injEq] at he
        rw [he.2.1, hm] at hu
        exact absurd hu (by simp)
      rw [PMF.pure_apply, PMF.pure_apply, ite_eq_right (hne _ _), ite_eq_right (hne _ _)]

/-! ### The tables of the simulator -/

/-- An entry of a table of the simulator: an offset and the rerandomised challenge, or a key
pair. -/
abbrev NmcEnt (R W : Type) := (R × W) ⊕ (W × W)

/-- The entry without its offset. -/
def nmcEraseEnt {R : Type} : NmcEnt R W → Option W × W :=
  Sum.elim (fun c => (none, c.2)) (fun a => (some a.1, a.2))

/-- The tables without their offsets. -/
def nmcErase {R : Type} (ta : Fin n → NmcEnt R W) (tb : Fin m → NmcEnt R W) : NmcPart W n m :=
  (fun i => nmcEraseEnt (ta i), fun j => nmcEraseEnt (tb j))

variable {μ : PMF (W × W)} (Rr : GapDHRerand G μ)

/-- **The entry of the simulator at the challenge `X`** with bias `p`: with probability `p` the
rerandomised challenge, otherwise a key pair (Appendix B, the bits `γ_i`, `δ_j`). -/
noncomputable def nmcEnt (p : unitInterval) (X : W) : PMF (NmcEnt Rr.R W) :=
  (PMF.coin (p : ℝ) p.2.1 p.2.2).bind fun c =>
    if c then (Rr.rer X).map Sum.inl else μ.map Sum.inr

/-- An entry of the simulator without its offset has the law of a key pair whose exponent is
hidden at the coin (CV2EC, Appendix B, `GU = GR(x)` by property 4 of nominal groups). -/
theorem nmcEnt_erase (p : unitInterval) (X : W) (hX : X ∈ (μ.map Prod.snd).support) :
    (nmcEnt Rr p X).map nmcEraseEnt =
      (PMF.coin (p : ℝ) p.2.1 p.2.2).bind fun c =>
        μ.map fun a => (if c then none else some a.1, a.2) := by
  rw [nmcEnt, PMF.map_bind]
  congr 1
  funext c
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp]
    rfl
  · have h := congrArg (PMF.map fun w : W => ((none : Option W), w)) (Rr.rer_pub X hX)
    simp only [PMF.map_comp] at h
    simp only [↓reduceIte, PMF.map_comp]
    exact h

/-- Masked tables of key pairs have the law of tables of the simulator without their offsets. -/
theorem nmcMask_law (p : unitInterval) (X : W) (hX : X ∈ (μ.map Prod.snd).support) (k : ℕ) :
    ((nmcCoins p k).bind fun γ => (PMF.piFin fun _ : Fin k => μ).map fun ka => nmcMask γ ka) =
      (PMF.piFin fun _ : Fin k => nmcEnt Rr p X).map fun ta i => nmcEraseEnt (ta i) := by
  have hg : ∀ γ : Fin k → Bool,
      (PMF.piFin fun _ : Fin k => μ).map (fun ka => nmcMask γ ka) =
        PMF.piFin fun i =>
          μ.map fun a => ((if γ i then none else some a.1, a.2) : Option W × W) := by
    intro γ
    have e : (fun i => μ.map fun a => ((if γ i then none else some a.1, a.2) : Option W × W)) =
        fun i => μ.bind fun a => PMF.pure ((if γ i then none else some a.1, a.2) : Option W × W) :=
      rfl
    rw [e, piFin_bind]
    simp only [piFin_pure]
    rfl
  rw [← piFin_map_eq, nmcEnt_erase Rr p X hX]
  rw [piFin_bind (fun _ : Fin k => PMF.coin (p : ℝ) p.2.1 p.2.2)
    (fun _ c => μ.map fun a => ((if c then none else some a.1, a.2) : Option W × W))]
  simp only [nmcCoins, hg]

/-- The probability of the flag of the simulator over a challenge and tables of the simulator. -/
noncomputable def nmcPartWin (pa pb : unitInterval) (B : NmcAdv W n m) : ℝ≥0∞ :=
  (μ.bind fun a => μ.bind fun b =>
    (PMF.piFin fun _ : Fin n => nmcEnt Rr pa a.2).bind fun ta =>
      (PMF.piFin fun _ : Fin m => nmcEnt Rr pb b.2).bind fun tb =>
        (OracleAdv.run (nmcPartOracle G (ddhOracle G) (nmcErase ta tb)) B
          (nmcInit, false)).map fun z => z.2.2) true

/-- The flag of `nmcGoodOracle` over key pairs and coins is the flag of the simulator over a
challenge and its tables. -/
theorem nmcGood_eq_partWin (hag : NmcAgree G μ) (q : NmcOp → ℕ)
    (hM : NmcAgreeM G μ ∨ (q .ddhma = 0 ∧ q .ddhmb = 0)) (pa pb : unitInterval)
    (B : NmcAdv W n m) (hB : B.IsSlotBound NmcQ.op q) :
    nmcGood G μ pa pb B = nmcPartWin Rr pa pb B := by
  let F : NmcPart W n m → PMF Bool := fun t =>
    (OracleAdv.run (nmcPartOracle G (ddhOracle G) t) B (nmcInit, false)).map fun z => z.2.2
  let M : PMF Bool :=
    ((nmcCoins pa n).bind fun γ => (PMF.piFin fun _ : Fin n => μ).map fun ka => nmcMask γ ka).bind
      fun ta => ((nmcCoins pb m).bind fun δ =>
        (PMF.piFin fun _ : Fin m => μ).map fun kb => nmcMask δ kb).bind fun tb => F (ta, tb)
  -- two distributions on `Bool` agree when they agree at `true`
  have hbool : ∀ p r : PMF Bool, p true = r true → p = r := by
    intro p r h
    ext b
    cases b
    · have hp := p.tsum_coe
      have hr := r.tsum_coe
      rw [tsum_bool] at hp hr
      rw [h] at hp
      exact (ENNReal.add_left_inj (PMF.apply_ne_top r true)).1 (hp.trans hr.symm)
    · exact h
  -- the flag of `nmcGoodOracle` is that of the simulator at the masked key pairs
  have h1 : nmcGood G μ pa pb B = ((nmcKeys μ n m).bind fun k =>
      (nmcCoins pa n).bind fun γ => (nmcCoins pb m).bind fun δ =>
        F (nmcMask γ k.1, nmcMask δ k.2)) true := by
    unfold nmcGood
    refine congrArg (fun p : PMF Bool => p true) (PMF.bind_congr_support _ _ _ fun k hk => ?_)
    have hk' : (∀ i, k.1 i ∈ μ.support) ∧ ∀ j, k.2 j ∈ μ.support := by
      simp only [nmcKeys, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hk
      obtain ⟨ka, hka, kb, hkb, rfl⟩ := hk
      exact ⟨mem_support_piFin hka, mem_support_piFin hkb⟩
    refine PMF.bind_congr_support _ _ _ fun γ _ => PMF.bind_congr_support _ _ _ fun δ _ => ?_
    exact hbool _ _ (nmcGood_eq_part hag q hM k hk'.1 hk'.2 γ δ B hB)
  -- the coins are drawn before the key pairs
  have h2 : ((nmcKeys μ n m).bind fun k =>
      (nmcCoins pa n).bind fun γ => (nmcCoins pb m).bind fun δ =>
        F (nmcMask γ k.1, nmcMask δ k.2)) = M := by
    calc _ = (PMF.piFin fun _ : Fin n => μ).bind fun ka => (nmcCoins pa n).bind fun γ =>
          (PMF.piFin fun _ : Fin m => μ).bind fun kb => (nmcCoins pb m).bind fun δ =>
            F (nmcMask γ ka, nmcMask δ kb) := by
          simp only [nmcKeys, PMF.bind_bind, PMF.bind_map, Function.comp_def]
          refine congrArg _ (funext fun ka => ?_)
          exact PMF.bind_comm _ _ _
      _ = (nmcCoins pa n).bind fun γ => (PMF.piFin fun _ : Fin n => μ).bind fun ka =>
          (nmcCoins pb m).bind fun δ => (PMF.piFin fun _ : Fin m => μ).bind fun kb =>
            F (nmcMask γ ka, nmcMask δ kb) := by
          rw [PMF.bind_comm]
          refine congrArg _ (funext fun γ => congrArg _ (funext fun ka => ?_))
          exact PMF.bind_comm _ _ _
      _ = M := by simp only [M, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  -- at a challenge in the support, the erased tables of the simulator are masked key pairs
  have h3 : ∀ a ∈ μ.support, ∀ b ∈ μ.support,
      ((PMF.piFin fun _ : Fin n => nmcEnt Rr pa a.2).bind fun ta =>
        (PMF.piFin fun _ : Fin m => nmcEnt Rr pb b.2).bind fun tb => F (nmcErase ta tb)) = M := by
    intro a ha b hb
    have hX : a.2 ∈ (μ.map Prod.snd).support := by
      rw [PMF.support_map]
      exact ⟨a, ha, rfl⟩
    have hY : b.2 ∈ (μ.map Prod.snd).support := by
      rw [PMF.support_map]
      exact ⟨b, hb, rfl⟩
    simp only [M, nmcMask_law Rr pa a.2 hX n, nmcMask_law Rr pb b.2 hY m, PMF.bind_map,
      Function.comp_def]
    rfl
  have h4 : (μ.bind fun a => μ.bind fun b =>
      (PMF.piFin fun _ : Fin n => nmcEnt Rr pa a.2).bind fun ta =>
        (PMF.piFin fun _ : Fin m => nmcEnt Rr pb b.2).bind fun tb => F (nmcErase ta tb)) = M := by
    rw [PMF.bind_congr_support μ _ (fun _ => μ.bind fun _ => M) fun a ha =>
      PMF.bind_congr_support μ _ (fun _ => M) fun b hb => h3 a ha b hb]
    simp only [PMF.bind_const]
  rw [h1, h2, ← h4]
  rfl

/-! ## The reductions -/

/-- The unblinded tested value of a query at a pair of entries that carry the challenge, when
the check `chk` accepts it. -/
def nmcLog (chk : W → W → W → Bool) (X Yc : W) (ta : Fin n → NmcEnt Rr.R W)
    (tb : Fin m → NmcEnt Rr.R W) (q : NmcQ W n m) : List W :=
  match nmcCand G (nmcErase ta tb) q with
  | some (i, j, z) =>
    match ta i, tb j with
    | .inl c, .inl d => if chk c.2 d.2 z then [Rr.unblind c.1 d.1 X Yc z] else []
    | _, _ => []
  | none => []

/-- **The oracle of the simulator** on the challenge `X`, `Yc` at the tables `ta`, `tb`: the
answers `nmcSimAns` with the decision oracle `O`, and, until the simulation stops, the log of the
unblinded tested values that `chk` accepts. -/
noncomputable def nmcSimOracle (chk O : W → W → W → Bool) (X Yc : W)
    (ta : Fin n → NmcEnt Rr.R W) (tb : Fin m → NmcEnt Rr.R W) (s : NmcSt n m × List W)
    (q : NmcQ W n m) : PMF ((W ⊕ Bool) × (NmcSt n m × List W)) :=
  PMF.pure (nmcSimAns G O (nmcErase ta tb) s.1 q, (nmcMark s.1 q,
    if nmcAbort (nmcHid (nmcErase ta tb).1) (nmcHid (nmcErase ta tb).2) s.1 then s.2
    else s.2 ++ nmcLog Rr chk X Yc ta tb q))

/-- **The output of the simulator** with `qt` guesses and biases `pa`, `pb`: draw the tables, run
`B`, output the logged value at a uniform index below `max qt 1`. -/
noncomputable def nmcOut (chk O : W → W → W → Bool) (qt : ℕ) (pa pb : unitInterval) (X Yc : W)
    (B : NmcAdv W n m) : PMF W :=
  (PMF.piFin fun _ : Fin n => nmcEnt Rr pa X).bind fun ta =>
    (PMF.piFin fun _ : Fin m => nmcEnt Rr pb Yc).bind fun tb =>
      (OracleAdv.run (nmcSimOracle Rr chk O X Yc ta tb) B (nmcInit, [])).bind fun z =>
        (PMF.uniformFintype (Fin (qt - 1 + 1))).map fun k => z.2.2.getD k.val X

/-- The success of the simulator over a fresh challenge. -/
noncomputable def nmcWin (chk O : W → W → W → Bool) (qt : ℕ) (pa pb : unitInterval)
    (B : NmcAdv W n m) : ℝ≥0∞ :=
  (μ.bind fun a => μ.bind fun b =>
    (nmcOut Rr chk O qt pa pb a.2 b.2 B).map fun z => decide (z = G.cdh a.2 b.2)) true

/-- The bias of Lemma 2 at `k` compromised exponents: `1 / (k + 1)`. -/
noncomputable def nmcBias (k : ℕ) : unitInterval :=
  ⟨1 / ((k : ℝ) + 1), by positivity, by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]⟩

/-- **The entry of the simulator at a key pair** `a`: the coin of bias `1 / (k + 1)` drawn as a
uniform index below `k + 1`, the rerandomised challenge `X` at index `0`, the key pair `a`
otherwise. -/
noncomputable def nmcEntK (k : ℕ) (X : W) (a : W × W) : PMF (NmcEnt Rr.R W) :=
  (PMF.uniformFintype (Fin (k + 1))).bind fun i =>
    if i.val = 0 then (Rr.rer X).map Sum.inl else PMF.pure (Sum.inr a)

/-- **The output of the simulator at the key tables** `ka`, `kb`, as a computation: the entries
`nmcEntK` with the biases `1 / (ca + 1)` and `1 / (cb + 1)`, then the run of `B` and the guess of
`nmcOut`. -/
noncomputable def nmcOutK (chk O : W → W → W → Bool) (qt ca cb : ℕ) (ka : Fin n → W × W)
    (kb : Fin m → W × W) (X Yc : W) (B : NmcAdv W n m) : SPComp W :=
  liftPMF ((PMF.piFin fun i => nmcEntK Rr ca X (ka i)).bind fun ta =>
    (PMF.piFin fun j => nmcEntK Rr cb Yc (kb j)).bind fun tb =>
      (OracleAdv.run (nmcSimOracle Rr chk O X Yc ta tb) B (nmcInit, [])).bind fun z =>
        (PMF.uniformFintype (Fin (qt - 1 + 1))).map fun k => z.2.2.getD k.val X)

/-- **The reduction of Theorem 3** to the CDH game: `n` and `m` key pairs of the key generation
of `G`, no decision oracle, every tested value at a pair that carries the challenge logged, a
guess among `q .test` tests, the biases of Lemma 2 at `q .ca` and `q .cb`. -/
noncomputable def nmcCdhRed (q : NmcOp → ℕ) (B : NmcAdv W n m) : CDH_Adversary W :=
  fun X Yc => do
    let ka ← SPComp.seqVec n fun _ => G.keygen
    let kb ← SPComp.seqVec m fun _ => G.keygen
    nmcOutK Rr (fun _ _ _ => true) (fun _ _ _ => false) (q .test) (q .ca) (q .cb) ka kb X Yc B

/-- **The reduction of Sec. IV-D** to the GapDH game: `n` and `m` key pairs of the key
generation of `G`, the decision oracle answers and checks the tested values, the first logged
value is the output, the biases of Lemma 2 at `q .ca + min 1 (q .ddhma)` and
`q .cb + min 1 (q .ddhmb)`. -/
noncomputable def nmcGdhRed (q : NmcOp → ℕ) (B : NmcAdv W n m) : GapDH_Adversary W :=
  fun O X Yc => do
    let ka ← SPComp.seqVec n fun _ => G.keygen
    let kb ← SPComp.seqVec m fun _ => G.keygen
    nmcOutK Rr O O 1 (q .ca + min 1 (q .ddhma)) (q .cb + min 1 (q .ddhmb)) ka kb X Yc B

/-- `k` key pairs of the key generation of `G` are `k` independent key pairs of `μ`. -/
theorem seqVec_keygen (hkg : G.keygen = liftPMF μ) :
    ∀ k : ℕ, SPComp.seqVec k (fun _ => G.keygen) = liftPMF (PMF.piFin fun _ : Fin k => μ)
  | 0 => by
    rw [SPComp.seqVec_zero, liftPMF_pure]
    rfl
  | k + 1 => by
    rw [SPComp.seqVec_succ, seqVec_keygen hkg k, hkg]
    simp only [SPComp.monad_bind_eq, liftPMF_pure, liftPMF_bind_liftPMF]
    rfl

/-- A uniform index below `k + 1` is `0` with the probability `1 / (k + 1)` of `nmcBias k`. -/
theorem uniform_map_eq_zero_eq_coin (k : ℕ) :
    (PMF.uniformFintype (Fin (k + 1))).map (fun i => decide (i.val = 0)) =
      PMF.coin (nmcBias k : ℝ) (nmcBias k).2.1 (nmcBias k).2.2 := by
  have h1 : ENNReal.ofReal ((k : ℝ) + 1) = (k : ℝ≥0∞) + 1 := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  ext b
  cases b
  · simp only [Fin.val_eq_zero_iff, PMF.map_apply, false_eq_decide_iff,
      PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_add, Nat.cast_one, ite_not,
      tsum_fintype, Fin.sum_univ_succ, ↓reduceIte, Fin.succ_ne_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, zero_add, nmcBias, one_div, PMF.coin_apply,
      Bool.false_eq_true]
    rw [show (1 : ℝ) - ((k : ℝ) + 1)⁻¹ = k / (k + 1) by field_simp; ring,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, h1, div_eq_mul_inv]
  · simp only [Fin.val_eq_zero_iff, PMF.map_apply, true_eq_decide_iff,
      PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_add, Nat.cast_one, tsum_fintype,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nmcBias, one_div, PMF.coin_apply]
    rw [ENNReal.ofReal_inv_of_pos (by positivity), h1]

/-- An entry of the simulator over a key pair of `μ` is an entry `nmcEnt` of bias
`nmcBias k`. -/
theorem nmcEnt_eq_bind_nmcEntK (k : ℕ) (X : W) :
    nmcEnt Rr (nmcBias k) X = μ.bind fun a => nmcEntK Rr k X a := by
  have hK : ∀ a, nmcEntK Rr k X a = (PMF.coin (nmcBias k : ℝ) (nmcBias k).2.1 (nmcBias k).2.2).bind
      fun c => if c then (Rr.rer X).map Sum.inl else PMF.pure (Sum.inr a) := by
    intro a
    rw [← uniform_map_eq_zero_eq_coin, PMF.bind_map, nmcEntK]
    refine congrArg _ (funext fun i => ?_)
    simp only [Function.comp_apply, decide_eq_true_eq]
  simp only [hK]
  rw [PMF.bind_comm, nmcEnt]
  refine congrArg _ (funext fun c => ?_)
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (PMF.bind_pure_comp _ _).symm
  · simp only [↓reduceIte, PMF.bind_const]

/-- With key generation `liftPMF μ`, a reduction that draws its key tables from the key
generation of `G` and runs `nmcOutK` is the lift of `nmcOut` at the biases `nmcBias ca`,
`nmcBias cb`. -/
theorem seqVec_bind_nmcOutK (hkg : G.keygen = liftPMF μ) (chk O : W → W → W → Bool)
    (qt ca cb : ℕ) (X Yc : W) (B : NmcAdv W n m) :
    ((SPComp.seqVec n fun _ => G.keygen) >>= fun ka =>
      (SPComp.seqVec m fun _ => G.keygen) >>= fun kb =>
        nmcOutK Rr chk O qt ca cb ka kb X Yc B) =
      liftPMF (nmcOut Rr chk O qt (nmcBias ca) (nmcBias cb) X Yc B) := by
  have hpi : ∀ (k c : ℕ) (Z : W), (PMF.piFin fun _ : Fin k => nmcEnt Rr (nmcBias c) Z) =
      (PMF.piFin fun _ : Fin k => μ).bind fun ka => PMF.piFin fun i => nmcEntK Rr c Z (ka i) := by
    intro k c Z
    simp only [nmcEnt_eq_bind_nmcEntK Rr c Z]
    exact piFin_bind _ _
  simp only [SPComp.monad_bind_eq, seqVec_keygen hkg, nmcOutK, liftPMF_bind_liftPMF]
  refine congrArg liftPMF ?_
  rw [nmcOut, hpi, hpi, PMF.bind_bind]
  refine congrArg _ (funext fun ka => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun ta => ?_)
  rw [PMF.bind_bind]

/-- With key generation `liftPMF μ`, the CDH reduction is the lift of `nmcOut`. -/
theorem nmcCdhRed_eq (hkg : G.keygen = liftPMF μ) (q : NmcOp → ℕ) (B : NmcAdv W n m) :
    nmcCdhRed Rr q B = fun X Yc => liftPMF (nmcOut Rr (fun _ _ _ => true) (fun _ _ _ => false)
      (q .test) (nmcBias (q .ca)) (nmcBias (q .cb)) X Yc B) :=
  funext fun X => funext fun Yc => seqVec_bind_nmcOutK Rr hkg _ _ _ _ _ X Yc B

/-- With key generation `liftPMF μ`, the GapDH reduction is the lift of `nmcOut`. -/
theorem nmcGdhRed_eq (hkg : G.keygen = liftPMF μ) (q : NmcOp → ℕ) (B : NmcAdv W n m) :
    nmcGdhRed Rr q B = fun O X Yc => liftPMF (nmcOut Rr O O 1
      (nmcBias (q .ca + min 1 (q .ddhma))) (nmcBias (q .cb + min 1 (q .ddhmb))) X Yc B) :=
  funext fun _ => funext fun X => funext fun Yc => seqVec_bind_nmcOutK Rr hkg _ _ _ _ _ X Yc B

/-- The CDH advantage of a reduction that is the lift of a distribution, as a probability over
the key pairs. -/
theorem cdh_advantage_liftPMF (hkg : G.keygen = liftPMF μ) (out : W → W → PMF W) :
    CDH_Advantage G.toDDHDef (fun X Yc => liftPMF (out X Yc)) =
      (μ.bind fun a => μ.bind fun b =>
        (out a.2 b.2).map fun z => decide (z = G.dh a.1 b.2)) true := by
  unfold CDH_Advantage
  rw [← prTrue_liftPMF _ Heap.empty]
  congr 1
  funext h
  unfold CDH_Game
  simp only [SPComp.monad_bind_eq, GapDHDef.toDDHDef, hkg]
  rw [liftPMF_bind_apply]
  conv_rhs => unfold liftPMF
  rw [PMF.map_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [liftPMF_bind_apply, PMF.map_bind]
  refine congrArg _ (funext fun b => ?_)
  rw [liftPMF_bind_apply, PMF.map_comp]
  exact PMF.bind_pure_comp _ _

/-- The GapDH advantage of a reduction that is the lift of a distribution, as a probability over
the key pairs. -/
theorem gapDH_advantage_liftPMF (hkg : G.keygen = liftPMF μ)
    (out : (W → W → W → Bool) → W → W → PMF W) :
    GapDH_Advantage G (fun O X Yc => liftPMF (out O X Yc)) =
      (μ.bind fun a => μ.bind fun b =>
        (out (ddhOracle G) a.2 b.2).map fun z => decide (z = G.cdh a.2 b.2)) true := by
  unfold GapDH_Advantage
  rw [← prTrue_liftPMF _ Heap.empty]
  congr 1
  funext h
  unfold GapDH_Game
  simp only [SPComp.monad_bind_eq, hkg]
  rw [liftPMF_bind_apply]
  conv_rhs => unfold liftPMF
  rw [PMF.map_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [liftPMF_bind_apply, PMF.map_bind]
  refine congrArg _ (funext fun b => ?_)
  rw [liftPMF_bind_apply, PMF.map_comp]
  exact PMF.bind_pure_comp _ _

/-- Within a budget without `ddh`, `ddhma` and `ddhmb` calls the simulator does not use its
decision oracle. -/
theorem nmcSimOracle_noDdh (chk O O' : W → W → W → Bool) (X Yc : W)
    (ta : Fin n → NmcEnt Rr.R W) (tb : Fin m → NmcEnt Rr.R W) (q : NmcOp → ℕ)
    (hq : q .ddh = 0 ∧ q .ddhma = 0 ∧ q .ddhmb = 0) (B : NmcAdv W n m)
    (hB : B.IsSlotBound NmcQ.op q) :
    OracleAdv.run (nmcSimOracle Rr chk O X Yc ta tb) B (nmcInit, []) =
      OracleAdv.run (nmcSimOracle Rr chk O' X Yc ta tb) B (nmcInit, []) := by
  have h := OracleAdv.run_map_state_budget NmcQ.op (nmcSimOracle Rr chk O X Yc ta tb)
    (nmcSimOracle Rr chk O' X Yc ta tb) id
    (fun r _ => r .ddh = 0 ∧ r .ddhma = 0 ∧ r .ddhmb = 0)
    (fun r s d hr hd => by
      cases d <;> simp_all [NmcQ.op, nmcSimOracle, nmcSimAns, Prod.map_id, PMF.map_id])
    (fun r s d hr hd z _ => by
      cases d <;> simp_all [NmcQ.op])
    B q (nmcInit, []) hB hq
  simpa [Prod.map_id, PMF.map_id] using h

/-- The oracle of the simulator with both the flag of `nmcPartOracle` and the log of
`nmcSimOracle`, at the decision oracle of `G`. -/
noncomputable def nmcJointOracle (chk : W → W → W → Bool) (X Yc : W)
    (ta : Fin n → NmcEnt Rr.R W) (tb : Fin m → NmcEnt Rr.R W) (s : NmcSt n m × Bool × List W)
    (q : NmcQ W n m) : PMF ((W ⊕ Bool) × (NmcSt n m × Bool × List W)) :=
  PMF.pure (nmcSimAns G (ddhOracle G) (nmcErase ta tb) s.1 q, (nmcMark s.1 q,
    s.2.1 || (!nmcAbort (nmcHid (nmcErase ta tb).1) (nmcHid (nmcErase ta tb).2) s.1 &&
      nmcPartHit G (nmcErase ta tb) s.1 q),
    if nmcAbort (nmcHid (nmcErase ta tb).1) (nmcHid (nmcErase ta tb).2) s.1 then s.2.2
    else s.2.2 ++ nmcLog Rr chk X Yc ta tb q))

/-- The joint oracle without its log is the oracle of the simulator with the flag. -/
theorem nmcJoint_map_flag (chk : W → W → W → Bool) (X Yc : W) (ta : Fin n → NmcEnt Rr.R W)
    (tb : Fin m → NmcEnt Rr.R W) (B : NmcAdv W n m) :
    (OracleAdv.run (nmcJointOracle Rr chk X Yc ta tb) B (nmcInit, false, [])).map
        (Prod.map id fun s => (s.1, s.2.1)) =
      OracleAdv.run (nmcPartOracle G (ddhOracle G) (nmcErase ta tb)) B (nmcInit, false) :=
  OracleAdv.run_map_state _ _ _
    (fun s d => by simp [nmcJointOracle, nmcPartOracle, PMF.pure_map]) B _

/-- The joint oracle without its flag is the oracle of the simulator with the log. -/
theorem nmcJoint_map_log (chk : W → W → W → Bool) (X Yc : W) (ta : Fin n → NmcEnt Rr.R W)
    (tb : Fin m → NmcEnt Rr.R W) (B : NmcAdv W n m) :
    (OracleAdv.run (nmcJointOracle Rr chk X Yc ta tb) B (nmcInit, false, [])).map
        (Prod.map id fun s => (s.1, s.2.2)) =
      OracleAdv.run (nmcSimOracle Rr chk (ddhOracle G) X Yc ta tb) B (nmcInit, []) :=
  OracleAdv.run_map_state _ _ _
    (fun s d => by simp [nmcJointOracle, nmcSimOracle, PMF.pure_map]) B _

/-- An entry of the simulator that carries the challenge holds an offset of the rerandomiser. -/
theorem nmcEnt_inl_mem {p : unitInterval} {X : W} {c : Rr.R × W}
    (h : Sum.inl c ∈ (nmcEnt Rr p X).support) : c ∈ (Rr.rer X).support := by
  simp only [nmcEnt, PMF.mem_support_bind_iff] at h
  obtain ⟨b, -, hb⟩ := h
  cases b <;> simp_all [PMF.support_map]

/-- At a query that hits the CDH value of a pair of hidden indices, the log receives the CDH
value of the challenge, for a check that accepts every CDH value. -/
theorem nmcLog_of_hit (chk : W → W → W → Bool)
    (hchk : ∀ u v w, ddhOracle G u v w = true → chk u v w = true) {pa pb : unitInterval}
    {X Yc : W} {ta : Fin n → NmcEnt Rr.R W} {tb : Fin m → NmcEnt Rr.R W}
    (hta : ∀ i, ta i ∈ (nmcEnt Rr pa X).support) (htb : ∀ j, tb j ∈ (nmcEnt Rr pb Yc).support)
    (st : NmcSt n m) (d : NmcQ W n m) (h : nmcPartHit G (nmcErase ta tb) st d = true) :
    nmcLog Rr chk X Yc ta tb d = [G.cdh X Yc] := by
  unfold nmcPartHit at h
  unfold nmcLog
  rcases hc : nmcCand G (nmcErase ta tb) d with _ | ⟨i, j, z⟩
  · simp [hc] at h
  · simp only [hc] at h ⊢
    rcases hti : ta i with c | a
    · rcases htj : tb j with e | b
      · have hz : ddhOracle G c.2 e.2 z = true := by
          simp_all [nmcErase, nmcEraseEnt]
        have hz' : z = G.cdh c.2 e.2 := by simpa [ddhOracle] using hz
        subst hz'
        simp only [hchk _ _ _ hz, ↓reduceIte]
        rw [Rr.unblind_cdh X Yc c (nmcEnt_inl_mem Rr (hti ▸ hta i)) e
          (nmcEnt_inl_mem Rr (htj ▸ htb j))]
      · simp [nmcErase, nmcEraseEnt, hti, htj] at h
    · simp [nmcErase, nmcEraseEnt, hti] at h

/-- With the decision oracle as check, every logged value is the CDH value of the challenge. -/
theorem nmcLog_mem_cdh {pa pb : unitInterval} {X Yc : W} {ta : Fin n → NmcEnt Rr.R W}
    {tb : Fin m → NmcEnt Rr.R W} (hta : ∀ i, ta i ∈ (nmcEnt Rr pa X).support)
    (htb : ∀ j, tb j ∈ (nmcEnt Rr pb Yc).support) (d : NmcQ W n m) :
    ∀ w ∈ nmcLog Rr (ddhOracle G) X Yc ta tb d, w = G.cdh X Yc := by
  intro w hw
  unfold nmcLog at hw
  rcases hc : nmcCand G (nmcErase ta tb) d with _ | ⟨i, j, z⟩
  · simp [hc] at hw
  · simp only [hc] at hw
    rcases hti : ta i with c | a <;> rcases htj : tb j with e | b <;> simp only [hti, htj] at hw
    · split_ifs at hw with hz
      · simp only [List.mem_singleton] at hw
        have hz' : z = G.cdh c.2 e.2 := by simpa [ddhOracle] using hz
        rw [hw, hz', Rr.unblind_cdh X Yc c (nmcEnt_inl_mem Rr (hti ▸ hta i)) e
          (nmcEnt_inl_mem Rr (htj ▸ htb j))]
      · simp at hw
    all_goals simp at hw

/-- A query logs at most one value. -/
theorem nmcLog_length_le (chk : W → W → W → Bool) (X Yc : W) (ta : Fin n → NmcEnt Rr.R W)
    (tb : Fin m → NmcEnt Rr.R W) (d : NmcQ W n m) :
    (nmcLog Rr chk X Yc ta tb d).length ≤ 1 := by
  unfold nmcLog
  split <;> (try split) <;> (try split) <;> simp

/-- A query other than a test, `ddhma` or `ddhmb` query logs nothing. -/
theorem nmcLog_eq_nil (chk : W → W → W → Bool) (X Yc : W) (ta : Fin n → NmcEnt Rr.R W)
    (tb : Fin m → NmcEnt Rr.R W) (d : NmcQ W n m) (h₁ : d.op ≠ .test) (h₂ : d.op ≠ .ddhma)
    (h₃ : d.op ≠ .ddhmb) : nmcLog Rr chk X Yc ta tb d = [] := by
  cases d <;> simp_all [NmcQ.op, nmcLog, nmcCand]

/-- **The guess of the CDH reduction.** At tables in the supports, the flag of the simulator is at
most `q .test` times the success of a uniform guess in the log (CV2EC, Appendix B: "let us
randomly choose k between 1 and qddh, and bet that the k-th DDH query is the first critical
one"). -/
theorem nmcPart_le_sim_cdh (pa pb : unitInterval) (X Yc : W) (ta : Fin n → NmcEnt Rr.R W)
    (tb : Fin m → NmcEnt Rr.R W) (hta : ∀ i, ta i ∈ (nmcEnt Rr pa X).support)
    (htb : ∀ j, tb j ∈ (nmcEnt Rr pb Yc).support) (q : NmcOp → ℕ)
    (hq : q .ddh = 0 ∧ q .ddhma = 0 ∧ q .ddhmb = 0) (B : NmcAdv W n m)
    (hB : B.IsSlotBound NmcQ.op q) :
    ((OracleAdv.run (nmcPartOracle G (ddhOracle G) (nmcErase ta tb)) B
        (nmcInit, false)).map fun z => z.2.2) true ≤
      (q .test : ℝ≥0∞) *
        ((OracleAdv.run (nmcSimOracle Rr (fun _ _ _ => true) (fun _ _ _ => false) X Yc ta tb) B
          (nmcInit, [])).bind fun z =>
            (PMF.uniformFintype (Fin (q .test - 1 + 1))).map fun k =>
              decide (z.2.2.getD k.val X = G.cdh X Yc)) true := by
  rw [nmcSimOracle_noDdh Rr (fun _ _ _ => true) (fun _ _ _ => false) (ddhOracle G) X Yc ta tb q
    hq B hB, ← nmcJoint_map_flag Rr (fun _ _ _ => true) X Yc ta tb B,
    ← nmcJoint_map_log Rr (fun _ _ _ => true) X Yc ta tb B, PMF.map_comp, PMF.bind_map]
  set P := OracleAdv.run (nmcJointOracle Rr (fun _ _ _ => true) X Yc ta tb) B
    (nmcInit, false, []) with hP
  -- at most `q .test` logged values, and the flag only after the CDH value is logged
  have hinv := OracleAdv.run_support_inv_budget NmcQ.op
    (nmcJointOracle Rr (fun _ _ _ => true) X Yc ta tb)
    (fun r s => r .ddhma = 0 ∧ r .ddhmb = 0 ∧ s.2.2.length + r .test ≤ q .test ∧
      (s.2.1 = true → G.cdh X Yc ∈ s.2.2))
    (fun r s d hs hd z hz => by
      obtain ⟨hma, hmb, hlen, hmem⟩ := hs
      simp only [nmcJointOracle, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      have hlog1 := nmcLog_length_le Rr (fun _ _ _ => true) X Yc ta tb d
      have hma' : d.op ≠ .ddhma := fun h => by rw [h, hma] at hd; exact absurd hd (lt_irrefl 0)
      have hmb' : d.op ≠ .ddhmb := fun h => by rw [h, hmb] at hd; exact absurd hd (lt_irrefl 0)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (Ne.symm hma')]
        exact hma
      · rw [Function.update_of_ne (Ne.symm hmb')]
        exact hmb
      · dsimp only
        by_cases ht : d.op = .test
        · rw [ht, Function.update_self]
          rw [ht] at hd
          split_ifs <;> (try simp only [List.length_append]) <;> omega
        · rw [Function.update_of_ne (Ne.symm ht),
            nmcLog_eq_nil Rr (fun _ _ _ => true) X Yc ta tb d ht hma' hmb']
          split_ifs <;> simpa using hlen
      · intro hf
        dsimp only at hf ⊢
        cases hab : nmcAbort (nmcHid (nmcErase ta tb).1) (nmcHid (nmcErase ta tb).2) s.1
        · simp only [hab, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
            Bool.or_eq_true] at hf ⊢
          rcases hf with hf | hf
          · exact List.mem_append_left _ (hmem hf)
          · rw [nmcLog_of_hit Rr _ (fun _ _ _ _ => rfl) hta htb s.1 d hf]
            simp
        · simp only [hab, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.or_false] at hf ⊢
          exact hmem hf)
    B q (nmcInit, false, []) hB ⟨hq.2.1, hq.2.2, by simp, by simp⟩
  have hpure : P.map ((fun z => z.2.2) ∘ Prod.map id fun s => (s.1, s.2.1)) =
      P.bind fun z => PMF.pure z.2.2.1 := by
    rw [← PMF.bind_pure_comp]
    rfl
  rw [hpure, ← one_mul (PMF.bind P _ true)]
  refine bind_true_mul_le P _ _ 1 (q .test) fun z hz => ?_
  obtain ⟨r', -, -, hlen, hmem⟩ := hinv z hz
  cases hf : z.2.2.1
  · simp
  · obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.1 (hmem hf)
    have hq1 : (q .test : ℝ≥0∞) = ((q .test - 1 + 1 : ℕ) : ℝ≥0∞) := by
      congr 1
      omega
    rw [one_mul, PMF.pure_apply_self, hq1]
    exact one_le_mul_uniform_map (q .test - 1)
      (fun k => decide ((z.2.2.2 : List W).getD k X = G.cdh X Yc)) k (by omega)
      (by simp [List.getElem?_eq_getElem hk, hkz])

/-- **The output of the GapDH reduction.** At tables in the supports, the flag of the simulator is
at most the probability that the first logged value is the CDH value of the challenge (CV2EC,
Sec. IV-D: "thanks to the DDH oracle, the simulator can determine which query raised the bad
event instead of guessing it"). -/
theorem nmcPart_le_sim_gdh (pa pb : unitInterval) (X Yc : W) (ta : Fin n → NmcEnt Rr.R W)
    (tb : Fin m → NmcEnt Rr.R W) (hta : ∀ i, ta i ∈ (nmcEnt Rr pa X).support)
    (htb : ∀ j, tb j ∈ (nmcEnt Rr pb Yc).support) (B : NmcAdv W n m) :
    ((OracleAdv.run (nmcPartOracle G (ddhOracle G) (nmcErase ta tb)) B
        (nmcInit, false)).map fun z => z.2.2) true ≤
      ((OracleAdv.run (nmcSimOracle Rr (ddhOracle G) (ddhOracle G) X Yc ta tb) B
        (nmcInit, [])).bind fun z =>
          (PMF.uniformFintype (Fin (1 - 1 + 1))).map fun k =>
            decide (z.2.2.getD k.val X = G.cdh X Yc)) true := by
  rw [← nmcJoint_map_flag Rr (ddhOracle G) X Yc ta tb B,
    ← nmcJoint_map_log Rr (ddhOracle G) X Yc ta tb B, PMF.map_comp, PMF.bind_map]
  set P := OracleAdv.run (nmcJointOracle Rr (ddhOracle G) X Yc ta tb) B (nmcInit, false, [])
    with hP
  -- every logged value is the CDH value of the challenge, and the flag only after a log
  have hinv := OracleAdv.run_support_inv (nmcJointOracle Rr (ddhOracle G) X Yc ta tb)
    (fun s => (∀ w ∈ s.2.2, w = G.cdh X Yc) ∧ (s.2.1 = true → s.2.2 ≠ []))
    (fun s d x hs hx => by
      simp only [nmcJointOracle, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      obtain ⟨hall, hne⟩ := hs
      cases hab : nmcAbort (nmcHid (nmcErase ta tb).1) (nmcHid (nmcErase ta tb).2) s.1
      · refine ⟨fun w hw => ?_, fun hf => ?_⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hw
          rcases hw with hw | hw
          · exact hall w hw
          · exact nmcLog_mem_cdh Rr hta htb d w hw
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
            Bool.or_eq_true] at hf ⊢
          rcases hf with hf | hf
          · simp [hne hf]
          · simp [nmcLog_of_hit Rr _ (fun _ _ _ h => h) hta htb s.1 d hf]
      · simpa [hab] using And.intro hall hne)
    B (nmcInit, false, []) ⟨by simp, by simp⟩
  have hpure : P.map ((fun z => z.2.2) ∘ Prod.map id fun s => (s.1, s.2.1)) =
      P.bind fun z => PMF.pure z.2.2.1 := by
    rw [← PMF.bind_pure_comp]
    rfl
  rw [hpure]
  have key := bind_true_mul_le P (fun z => PMF.pure z.2.2.1)
    ((fun z => (PMF.uniformFintype (Fin (1 - 1 + 1))).map fun k =>
      decide (z.2.2.getD k.val X = G.cdh X Yc)) ∘ Prod.map id fun s => (s.1, s.2.2)) 1 1
    (fun z hz => by
      obtain ⟨hall, hne⟩ := hinv z hz
      rw [one_mul, one_mul]
      cases hf : z.2.2.1
      · simp
      · obtain ⟨w, l, hwl⟩ := List.exists_cons_of_ne_nil (hne hf)
        have hw := hall w (by rw [hwl]; exact List.mem_cons_self ..)
        rw [PMF.pure_apply_self]
        have h1 := one_le_mul_uniform_map 0 (fun k =>
          decide ((z.2.2.2 : List W).getD k X = G.cdh X Yc)) 0 (by omega) (by simp [hwl, hw])
        simpa using h1)
  simpa using key

/-- The flag of the simulator is at most `q .test` times the success of the CDH reduction. -/
theorem nmcPartWin_le_cdh (pa pb : unitInterval) (q : NmcOp → ℕ)
    (hq : q .ddh = 0 ∧ q .ddhma = 0 ∧ q .ddhmb = 0) (B : NmcAdv W n m)
    (hB : B.IsSlotBound NmcQ.op q) :
    nmcPartWin Rr pa pb B ≤
      (q .test : ℝ≥0∞) *
        nmcWin Rr (fun _ _ _ => true) (fun _ _ _ => false) (q .test) pa pb B := by
  rw [← one_mul (nmcPartWin Rr pa pb B)]
  simp only [nmcPartWin, nmcWin, nmcOut, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine bind_true_mul_le _ _ _ _ _ fun a _ => bind_true_mul_le _ _ _ _ _ fun b _ =>
    bind_true_mul_le _ _ _ _ _ fun ta hta => bind_true_mul_le _ _ _ _ _ fun tb htb => ?_
  rw [one_mul]
  exact nmcPart_le_sim_cdh Rr pa pb a.2 b.2 ta tb (mem_support_piFin hta)
    (mem_support_piFin htb) q hq B hB

/-- The flag of the simulator is at most the success of the GapDH reduction. -/
theorem nmcPartWin_le_gdh (pa pb : unitInterval) (B : NmcAdv W n m) :
    nmcPartWin Rr pa pb B ≤ nmcWin Rr (ddhOracle G) (ddhOracle G) 1 pa pb B := by
  rw [← one_mul (nmcPartWin Rr pa pb B), ← one_mul (nmcWin Rr _ _ 1 pa pb B)]
  simp only [nmcPartWin, nmcWin, nmcOut, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine bind_true_mul_le _ _ _ _ _ fun a _ => bind_true_mul_le _ _ _ _ _ fun b _ =>
    bind_true_mul_le _ _ _ _ _ fun ta hta => bind_true_mul_le _ _ _ _ _ fun tb htb => ?_
  rw [one_mul, one_mul]
  exact nmcPart_le_sim_gdh Rr pa pb a.2 b.2 ta tb (mem_support_piFin hta)
    (mem_support_piFin htb) B

/-! ## The bias -/

/-- **CV2EC, Appendix B, Lemma 2** at the witness `x = 1 / (k + 1)`:
`1 / (x (1 - x)^k) ≤ 1 + 3 k`. At `k ≥ 1` the statement is `(k + 1) (1 + 1 / k)^k ≤ 1 + 3 k`,
checked by cases at `k ≤ 6` and from `(1 + 1 / k)^k ≤ e` at `k ≥ 7`. -/
theorem nmcBias_le (k : ℕ) :
    1 ≤ (1 + 3 * (k : ℝ)) * ((nmcBias k : ℝ) * (1 - (nmcBias k : ℝ)) ^ k) := by
  have hx : (nmcBias k : ℝ) = 1 / ((k : ℝ) + 1) := rfl
  have h1x : 1 - 1 / ((k : ℝ) + 1) = k / (k + 1) := by
    field_simp
    ring
  rw [hx, h1x]
  rcases Nat.lt_or_ge k 7 with hk | hk
  · interval_cases k <;> norm_num
  · have hkpos : (0 : ℝ) < k := by positivity
    -- `(k / (k + 1))^k ≥ exp (-1)`, from `1 + 1 / k ≤ exp (1 / k)`
    have hexp : Real.exp (-1) ≤ ((k : ℝ) / (k + 1)) ^ k := by
      have h : ((k : ℝ) + 1) / k ≤ Real.exp (1 / k) := by
        calc ((k : ℝ) + 1) / k = 1 / k + 1 := by
              field_simp
              ring
          _ ≤ _ := Real.add_one_le_exp _
      have h2 : (((k : ℝ) + 1) / k) ^ k ≤ Real.exp 1 := by
        calc (((k : ℝ) + 1) / k) ^ k ≤ (Real.exp (1 / k)) ^ k :=
              pow_le_pow_left₀ (by positivity) h k
          _ = Real.exp 1 := by
              rw [← Real.exp_natCast_mul]
              congr 1
              field_simp
      have h3 : ((k : ℝ) / (k + 1)) ^ k = 1 / (((k : ℝ) + 1) / k) ^ k := by
        rw [one_div, ← inv_pow, inv_div]
      rw [h3, Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) h2
    have he := Real.exp_one_lt_d9
    have hk7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
    have hepos := Real.exp_pos 1
    calc (1 : ℝ) ≤ (1 + 3 * k) * (1 / (k + 1) * Real.exp (-1)) := by
          rw [Real.exp_neg,
            show (1 + 3 * (k : ℝ)) * (1 / (k + 1) * (Real.exp 1)⁻¹) =
              (1 + 3 * k) / ((k + 1) * Real.exp 1) by field_simp,
            le_div_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left he.le (by positivity : (0 : ℝ) ≤ k + 1)]
      _ ≤ _ := by gcongr

/-- Lemma 2 in the extended nonnegative reals. -/
theorem nmcBias_le_ennreal (k : ℕ) :
    (1 : ℝ≥0∞) ≤ ((1 + 3 * k : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal ((nmcBias k : ℝ) * (1 - (nmcBias k : ℝ)) ^ k) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal]
  push_cast
  exact nmcBias_le k

/-- The arithmetic of the two biases. -/
theorem nmc_bias_arith (A B a b F V : ℝ≥0∞) (hA : 1 ≤ A * a) (hB : 1 ≤ B * b)
    (hF : a * b * F ≤ V) : F ≤ A * B * V :=
  calc F = 1 * 1 * F := by simp
    _ ≤ (A * a) * (B * b) * F := by gcongr
    _ = A * B * (a * b * F) := by ring
    _ ≤ A * B * V := by gcongr

/-! ## The bounds -/

variable (μH : PMF (W × W))

/-- **CV2EC, Sec. IV-C, Theorem 3.** For an adversary `B` against the `n x m` CDH game with
compromise over honest key pairs of `μH`, with at most `q .ca` compromises of the `a_i`, `q .cb`
of the `b_j` and `q .test` tests, and no call of the oracles of the gap game, the advantage is at
most `q .test (1 + 3 q .ca) (1 + 3 q .cb)` times the CDH advantage of the reduction `nmcCdhRed`,
plus `(n + m)` times the distance of `μH` to the key pairs `μ` of the assumption. -/
theorem nmcCdh_keyed_adv_le (hkg : G.keygen = liftPMF μ) (hag : NmcAgree G μ) (q : NmcOp → ℕ)
    (hq : q .ddh = 0 ∧ q .ddhma = 0 ∧ q .ddhmb = 0) (B : NmcAdv W n m)
    (hB : B.IsSlotBound NmcQ.op q) :
    KeyedGame.advantage (nmcGame G μH n m false) (nmcGame G μH n m true) B ≤
      ((1 + 3 * q .ca : ℕ) : ℝ≥0∞) * ((1 + 3 * q .cb : ℕ) : ℝ≥0∞) *
          ((q .test : ℝ≥0∞) * CDH_Advantage G.toDDHDef (nmcCdhRed Rr q B)) +
        ((n + m : ℕ) : ℝ≥0∞) * tvDist (μH.map some) (μ.map some) := by
  have hadv : CDH_Advantage G.toDDHDef (nmcCdhRed Rr q B) =
      nmcWin Rr (fun _ _ _ => true) (fun _ _ _ => false) (q .test) (nmcBias (q .ca))
        (nmcBias (q .cb)) B := by
    rw [nmcCdhRed_eq Rr hkg, cdh_advantage_liftPMF hkg, nmcWin]
    congr 1
    refine PMF.bind_congr_support _ _ _ fun a ha => PMF.bind_congr_support _ _ _ fun b hb => ?_
    rw [hag.dh_cdh a ha b hb]
  have hgood := nmcFlag_mul_le_good G μ (nmcBias (q .ca)) (nmcBias (q .cb)) q B hB
  rw [hq.2.1, hq.2.2, Nat.min_zero, Nat.add_zero, Nat.add_zero,
    nmcGood_eq_partWin Rr hag q (Or.inr hq.2) _ _ B hB] at hgood
  have hflag : nmcFlag G μ B ≤ ((1 + 3 * q .ca : ℕ) : ℝ≥0∞) * ((1 + 3 * q .cb : ℕ) : ℝ≥0∞) *
      ((q .test : ℝ≥0∞) * CDH_Advantage G.toDDHDef (nmcCdhRed Rr q B)) := by
    rw [hadv]
    exact nmc_bias_arith _ _ _ _ _ _ (nmcBias_le_ennreal (q .ca)) (nmcBias_le_ennreal (q .cb))
      (hgood.trans (nmcPartWin_le_cdh Rr _ _ q hq B hB))
  exact (nmc_adv_le_flag G μH B).trans
    ((nmcFlag_le_add_tv G μH μ B).trans (add_le_add hflag le_rfl))

/-- **CV2EC, Sec. IV-D, the GDH bound.** For an adversary `B` against the `n x m` gap game with
compromise within the budget `q`, with `NmcAgreeM` or no `ddhma` and `ddhmb` calls, the advantage
is at most
`(1 + 3 (q .ca + min 1 (q .ddhma))) (1 + 3 (q .cb + min 1 (q .ddhmb)))` times the GapDH advantage
of the reduction `nmcGdhRed`, plus `(n + m)` times the distance of `μH` to the key pairs `μ` of
the assumption. -/
theorem nmcGdh_keyed_adv_le (hkg : G.keygen = liftPMF μ) (hag : NmcAgree G μ)
    (q : NmcOp → ℕ) (hM : NmcAgreeM G μ ∨ (q .ddhma = 0 ∧ q .ddhmb = 0)) (B : NmcAdv W n m)
    (hB : B.IsSlotBound NmcQ.op q) :
    KeyedGame.advantage (nmcGame G μH n m false) (nmcGame G μH n m true) B ≤
      ((1 + 3 * (q .ca + min 1 (q .ddhma)) : ℕ) : ℝ≥0∞) *
          ((1 + 3 * (q .cb + min 1 (q .ddhmb)) : ℕ) : ℝ≥0∞) *
          GapDH_Advantage G (nmcGdhRed Rr q B) +
        ((n + m : ℕ) : ℝ≥0∞) * tvDist (μH.map some) (μ.map some) := by
  have hadv : GapDH_Advantage G (nmcGdhRed Rr q B) =
      nmcWin Rr (ddhOracle G) (ddhOracle G) 1 (nmcBias (q .ca + min 1 (q .ddhma)))
        (nmcBias (q .cb + min 1 (q .ddhmb))) B := by
    rw [nmcGdhRed_eq Rr hkg]
    exact gapDH_advantage_liftPMF hkg fun O X Yc => nmcOut Rr O O 1 _ _ X Yc B
  have hgood := nmcFlag_mul_le_good G μ (nmcBias (q .ca + min 1 (q .ddhma)))
    (nmcBias (q .cb + min 1 (q .ddhmb))) q B hB
  rw [nmcGood_eq_partWin Rr hag q hM _ _ B hB] at hgood
  have hflag : nmcFlag G μ B ≤ ((1 + 3 * (q .ca + min 1 (q .ddhma)) : ℕ) : ℝ≥0∞) *
      ((1 + 3 * (q .cb + min 1 (q .ddhmb)) : ℕ) : ℝ≥0∞) *
      GapDH_Advantage G (nmcGdhRed Rr q B) := by
    rw [hadv]
    exact nmc_bias_arith _ _ _ _ _ _ (nmcBias_le_ennreal _) (nmcBias_le_ennreal _)
      (hgood.trans (nmcPartWin_le_gdh Rr _ _ B))
  exact (nmc_adv_le_flag G μH B).trans
    ((nmcFlag_le_add_tv G μH μ B).trans (add_le_add hflag le_rfl))

/-! ## An instance of the hypotheses -/

/-- Theorem 3 at the additive rerandomiser of a finite commutative ring with the product as
Diffie-Hellman function and honest key pairs equal to those of the assumption. -/
example {F : Type} [SampleableType F] [CommRing F] [Fintype F] [Nonempty F] (G : GapDHDef F)
    (hc : ∀ x y, G.cdh x y = x * y) (hd : ∀ x y, G.dh x y = x * y)
    (hkg : G.keygen = liftPMF ((PMF.uniformFintype F).map fun a => (a, a))) (q : NmcOp → ℕ)
    (hq : q .ddh = 0 ∧ q .ddhma = 0 ∧ q .ddhmb = 0) (B : NmcAdv F n m)
    (hB : B.IsSlotBound NmcQ.op q) :
    KeyedGame.advantage (nmcGame G ((PMF.uniformFintype F).map fun a => (a, a)) n m false)
        (nmcGame G ((PMF.uniformFintype F).map fun a => (a, a)) n m true) B ≤
      ((1 + 3 * q .ca : ℕ) : ℝ≥0∞) * ((1 + 3 * q .cb : ℕ) : ℝ≥0∞) *
          ((q .test : ℝ≥0∞) * CDH_Advantage G.toDDHDef (nmcCdhRed (addRerand G hc) q B)) := by
  have hsupp : ∀ a ∈ ((PMF.uniformFintype F).map fun a => (a, a)).support, a.1 = a.2 := by
    intro a ha
    simp only [PMF.support_map, Set.mem_image] at ha
    obtain ⟨x, -, rfl⟩ := ha
    rfl
  have hag : NmcAgree G ((PMF.uniformFintype F).map fun a => (a, a)) :=
    ⟨fun a ha b _ => by rw [hd, hc, hsupp a ha],
      fun a _ b hb => by rw [hd, hc, hsupp b hb, mul_comm]⟩
  have h := nmcCdh_keyed_adv_le (addRerand G hc) ((PMF.uniformFintype F).map fun a => (a, a))
    hkg hag q hq B hB
  rwa [tvDist_self, mul_zero, add_zero] at h

/-- The GDH bound at the additive rerandomiser, at budgets without `ddhma` and `ddhmb` calls
(`cdh_inj` of `NmcAgreeM` fails there at the exponent `0`). -/
example {F : Type} [SampleableType F] [CommRing F] [Fintype F] [Nonempty F] (G : GapDHDef F)
    (hc : ∀ x y, G.cdh x y = x * y) (hd : ∀ x y, G.dh x y = x * y)
    (hkg : G.keygen = liftPMF ((PMF.uniformFintype F).map fun a => (a, a))) (q : NmcOp → ℕ)
    (hq : q .ddhma = 0 ∧ q .ddhmb = 0) (B : NmcAdv F n m) (hB : B.IsSlotBound NmcQ.op q) :
    KeyedGame.advantage (nmcGame G ((PMF.uniformFintype F).map fun a => (a, a)) n m false)
        (nmcGame G ((PMF.uniformFintype F).map fun a => (a, a)) n m true) B ≤
      ((1 + 3 * (q .ca + min 1 (q .ddhma)) : ℕ) : ℝ≥0∞) *
          ((1 + 3 * (q .cb + min 1 (q .ddhmb)) : ℕ) : ℝ≥0∞) *
          GapDH_Advantage G (nmcGdhRed (addRerand G hc) q B) := by
  have hsupp : ∀ a ∈ ((PMF.uniformFintype F).map fun a => (a, a)).support, a.1 = a.2 := by
    intro a ha
    simp only [PMF.support_map, Set.mem_image] at ha
    obtain ⟨x, -, rfl⟩ := ha
    rfl
  have hag : NmcAgree G ((PMF.uniformFintype F).map fun a => (a, a)) :=
    ⟨fun a ha b _ => by rw [hd, hc, hsupp a ha],
      fun a _ b hb => by rw [hd, hc, hsupp b hb, mul_comm]⟩
  have h := nmcGdh_keyed_adv_le (addRerand G hc) ((PMF.uniformFintype F).map fun a => (a, a))
    hkg hag q (Or.inr hq) B hB
  rwa [tvDist_self, mul_zero, add_zero] at h

end CatCrypt.GameLang.Lib.NMDH

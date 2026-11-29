/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Constructions.ECBCPRFFlag
public import CatCryptCore.Crypto.PRPPRFSwitching

/-!
# The SUF-CMVA game of a MAC

A MAC is attacked with tagging and verification queries. A verification query at a logged pair is
answered `false`, and the adversary wins when a verification query at an unlogged pair is valid.

* `macOracle`, `macGame`, `MAC_SUF_CMVA_Advantage` — the oracle, the game and the advantage of
  strong unforgeability with verification queries.
* `run_flag_prob_one_of_true` — a run of an oracle with a sticky flag from a flagged state ends
  flagged with probability one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AEAD.AESCBC_HMAC

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.Constructions.ECBCPRF
open scoped ENNReal

section Flag

variable {D R σ α : Type}

/-- A run from a flagged state of an oracle with a sticky flag ends flagged with
probability one. -/
theorem run_flag_prob_one_of_true (O : σ × Bool → D → PMF (R × (σ × Bool)))
    (hO : ∀ t d r t', O (t, true) d (r, (t', false)) = 0) (A : OracleAdv D R α) (t : σ) :
    (OracleAdv.run O A (t, true)).toOuterMeasure {x | x.2.2 = true} = 1 := by
  have h0 : (OracleAdv.run O A (t, true)).toOuterMeasure {x | x.2.2 = true}ᶜ = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff]
    rw [Set.disjoint_left]
    rintro ⟨a, t', b⟩ hx hc
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Bool.not_eq_true] at hc
    subst hc
    exact hx (OracleAdv.run_flag_apply_false_of_true O hO A t a t')
  have := toOuterMeasure_add_compl (OracleAdv.run O A (t, true)) {x | x.2.2 = true}
  rwa [h0, add_zero] at this

end Flag

section MAC

variable {X Tag : Type} [DecidableEq X] [DecidableEq Tag]

/-- A pair `p` is a fresh valid pair for the tag function `f` and the log `log`
when it is not in `log` and `f p.1 = p.2`. -/
def macFresh (f : X → Tag) (log : List (X × Tag)) (p : X × Tag) : Bool :=
  !decide (p ∈ log) && decide (f p.1 = p.2)

/-- The oracle of the strong unforgeability game with verification queries for the
tag function `f`, with the log of tagged pairs and a flag as state. A tagging query
`x` returns `f x` and logs `(x, f x)`. A verification query `p` returns whether `p`
is a fresh valid pair, and sets the flag when it is. -/
noncomputable def macOracle (f : X → Tag) (s : List (X × Tag) × Bool) :
    X ⊕ (X × Tag) → PMF ((Tag ⊕ Bool) × (List (X × Tag) × Bool))
  | .inl x => PMF.pure (.inl (f x), ((x, f x) :: s.1, s.2))
  | .inr p => PMF.pure (.inr (macFresh f s.1 p), (s.1, s.2 || macFresh f s.1 p))

variable {K : Type} [Fintype K] [Nonempty K] {α : Type}

/-- Strong unforgeability game with verification queries (SUF-CMVA) for the keyed
tag function `T`: sample a key `k`, run `A` against `macOracle (T k)`, and return
whether some verification query was a fresh valid pair. -/
noncomputable def macGame (T : K → X → Tag) (A : OracleAdv (X ⊕ (X × Tag)) (Tag ⊕ Bool) α) :
    SPComp Bool :=
  liftPMF ((PMF.uniformFintype K).bind fun k =>
    (OracleAdv.run (macOracle (T k)) A ([], false)).map fun x => x.2.2)

/-- SUF-CMVA advantage of `A` against the keyed tag function `T`. -/
noncomputable def MAC_SUF_CMVA_Advantage (T : K → X → Tag)
    (A : OracleAdv (X ⊕ (X × Tag)) (Tag ⊕ Bool) α) : ℝ≥0∞ :=
  prTrue (macGame T A) Heap.empty

omit [Fintype K] [Nonempty K] in
/-- A flagged state of `macOracle` stays flagged. -/
theorem macOracle_apply_true_false (f : X → Tag) (t : List (X × Tag)) (d : X ⊕ (X × Tag))
    (r : Tag ⊕ Bool) (t' : List (X × Tag)) : macOracle f (t, true) d (r, (t', false)) = 0 := by
  cases d <;> simp [macOracle, PMF.pure_apply]

end MAC

end CatCrypt.Crypto.AEAD.AESCBC_HMAC

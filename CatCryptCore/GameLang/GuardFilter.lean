/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Link

/-!
# The guard filter

A protocol with a state of its own that forwards a query to its oracle only when a guard holds at
the state, and answers a fixed value without a query otherwise (`OProt.guardFilter`). A forwarded
query `x` is asked as `dec x`, its answer is returned through `enc`, and the state moves to
`u t x`; a filtered query keeps the state.

Seen through the filter, a keyed game answers the guarded queries as the game and the other
queries by the fixed value (`OProt.simOracle_guardFilter_pos`, `OProt.simOracle_guardFilter_neg`).

## Main results

* `OProt.guardFilter` — the guard filter.
* `OProt.simOracle_guardFilter_pos`, `OProt.simOracle_guardFilter_neg` — one query of the
  simulated oracle, with the guard true and false.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent.OProt

open CatCrypt.Crypto

variable {Φ Q A Q' A' S : Type}

/-- **The guard filter**: with state `Φ` from `φ₀`, a query `x` with `g t x` is forwarded as
`dec x` and its answer returned through `enc`, the state moving to `u t x`; any other query is
answered `dflt` without a query, the state kept. -/
def guardFilter (φ₀ : Φ) (g : Φ → Q → Bool) (u : Φ → Q → Φ) (dflt : A) (dec : Q → Q')
    (enc : A' → A) : OProt Φ Q A Q' A' where
  init := φ₀
  step t x := if g t x then .query (dec x) fun a => .ret (u t x, enc a) else .ret (t, dflt)

variable (φ₀ : Φ) (g : Φ → Q → Bool) (u : Φ → Q → Φ) (dflt : A) (dec : Q → Q') (enc : A' → A)

/-- A query whose guard holds is answered by the oracle at the decoded query, with the answer
encoded and the state of the filter updated. -/
theorem simOracle_guardFilter_pos (O : S → Q' → PMF (A' × S)) (t : Φ) (s : S) (x : Q)
    (hg : g t x = true) :
    OracleAdv.simOracle (guardFilter φ₀ g u dflt dec enc).impl O (t, s) x =
      (O s (dec x)).map fun z => (enc z.1, (u t x, z.2)) := by
  simp only [OracleAdv.simOracle, impl, guardFilter, hg, ↓reduceIte, OracleAdv.bind,
    OracleAdv.run_query, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map]
  rfl

/-- A query whose guard fails is answered `dflt` without a query, every state kept. -/
theorem simOracle_guardFilter_neg (O : S → Q' → PMF (A' × S)) (t : Φ) (s : S) (x : Q)
    (hg : g t x = false) :
    OracleAdv.simOracle (guardFilter φ₀ g u dflt dec enc).impl O (t, s) x =
      PMF.pure (dflt, (t, s)) := by
  simp only [OracleAdv.simOracle, impl, guardFilter, hg, Bool.false_eq_true, ↓reduceIte,
    OracleAdv.bind, OracleAdv.run_ret, PMF.pure_map]

end CatCrypt.Crypto.UCTransparent.OProt

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TraceEquiv
public import CatCryptCore.Crypto.UCCascade

/-!
# Trace equivalence and the cascade

The cascade `X.seq Y` of reactive systems preserves trace equivalence (`Sys.TraceEq`) when the
second component and the replacement of the first are lossless. The proof passes through
`Sys.traceEq_iff_realizes_zero` and the composition of realizations along the cascade
(`realizes_seq_const`).

## Main results

* `Sys.TraceEq.seq`: the cascade of lossless systems preserves trace equivalence.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {τ υ ζ E O : Type}

/-- **The cascade preserves trace equivalence.** For lossless `Y` and `X'`, trace equivalence of
`X` with `X'` and of `Y` with `Y'` gives trace equivalence of the cascades. -/
theorem Sys.TraceEq.seq {τ' υ' P : Type} {X : Sys τ E O} {X' : Sys τ' E O} {Y : Sys υ O P}
    {Y' : Sys υ' O P} (hY : ∀ u o, SPComp.NoFail (Y.step u o))
    (hX' : ∀ t e, SPComp.NoFail (X'.step t e)) (hX : Sys.TraceEq X X')
    (hY' : Sys.TraceEq Y Y') : Sys.TraceEq (X.seq Y) (X'.seq Y') := by
  rw [Sys.traceEq_iff_realizes_zero] at hX hY' ⊢
  intro ζ Z
  exact (realizes_seq_const hY hX' hX hY' ζ Z).trans (by simp)

end CatCrypt.Crypto.UCTransparent

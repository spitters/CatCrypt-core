/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Tactic.Steps
public meta import CatCryptCore.Squirrel.Tactic.Engine
public import CatCryptCore.Squirrel.State.Phase
public import CatCryptCore.Squirrel.State.EufSig
public import CatCryptCore.Squirrel.State.IntCtxtAD

/-!
# Step tactics of the phase, signature and AEAD rules over protocols with cells

The step tactics of the rules of `State/Phase.lean`, `State/EufSig.lean` and
`State/IntCtxtAD.lean`, in the form of `CatCrypt.Crypto.SquirrelLogic.Tactic.Steps`: each runs the
engine `sq_rule` over its rule theorems, takes the data of the step as positional arguments or
`(x := e)` and hypotheses after `using`, and leaves the side conditions the engine does not close
as goals.

## Main results

* `sq_phase_cut` — phase truncation: a formula of phase 0 holds in the protocol when it holds in
  the cut at the instances of phase 1 (`FlowDescP.holds_of_cut`, `SqHoldsHS.of_cut`).
* `sq_euf_sig_cells` — the signature rule over protocols with cells (`euf_sig_ruleS`).
* `sq_intctxt_ad` — INT-CTXT of a deterministic AEAD with associated data (`intctxt_ad_ruleS`).
-/

public section

namespace CatCrypt.Crypto.SquirrelLogic.SqTac

/-- `sq_phase_cut`: reduces a formula of phase 0 on a protocol with phases to the same formula on
its cut at the instances of phase 1 (`FlowDescP.holds_of_cut`, `SqHoldsHS.of_cut`). -/
macro "sq_phase_cut" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.FlowDescP.holds_of_cut,
    CatCrypt.Crypto.SquirrelLogic.SqHoldsHS.of_cut] $[$a]* $[$u]?)

/-- `sq_euf_sig_cells d`: Squirrel's `euf` for signatures on a local goal of a protocol with
cells, with a function or a hash verification (`euf_sig_ruleS`). -/
macro "sq_euf_sig_cells" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.euf_sig_ruleS] $[$a]* $[$u]?)

/-- `sq_intctxt_ad d`: Squirrel's `intctxt` for a deterministic AEAD with associated data on a
local goal (`intctxt_ad_ruleS`). -/
macro "sq_intctxt_ad" a:(ppSpace colGt sqArg)* u:(sqUsing)? : tactic =>
  `(tactic| sq_rule [CatCrypt.Crypto.SquirrelLogic.intctxt_ad_ruleS] $[$a]* $[$u]?)

end CatCrypt.Crypto.SquirrelLogic.SqTac

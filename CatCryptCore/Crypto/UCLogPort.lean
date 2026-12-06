/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCSysPure

/-!
# A log port beside the adversary port

A system with an honest and an adversary port and a log of notices in its state gets a third
port, on the adversary side, on which the adversary reads the whole log. An honest event returns
to the environment without activating the adversary, so a functionality that tells the adversary
of each honest event (Canetti and Krawczyk, Eurocrypt 2002, `F_KE`) buffers its notices; the
log port delivers them in one batch at the next activation of the adversary.

## Main results

* `Sys.logSys`, `Sys.withLog`: the log port, and a system with a log port.
* `Sys.withLog_step_log`: the log port returns the log and keeps the state.
* `Sys.withLog_isPure`: the steps are heap-independent when those of the two ports are.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete

/-! ## A system with a log port -/

section Log

variable {τ EH OH EA OA N : Type}

/-- The log port of a system with state `τ`: the event `()` is answered with the log `log t` of
the state, which does not change. -/
noncomputable def Sys.logSys (init : τ) (log : τ → List N) : Sys τ Unit (List N) where
  init := init
  step t _ := SPComp.pure (t, log t)

/-- Unfolding lemma of `Sys.logSys`: a step returns the log and keeps the state. -/
theorem Sys.logSys_step (init : τ) (log : τ → List N) (t : τ) (u : Unit) :
    (Sys.logSys init log).step t u = SPComp.pure (t, log t) := rfl

/-- **A system with an honest and an adversary port, and a log port beside the adversary port**:
the adversary reads the log `log t` of the state on the event `()`. -/
noncomputable def Sys.withLog (FH : Sys τ EH OH) (FA : Sys τ EA OA) (log : τ → List N) :
    Sys τ (EH ⊕ (EA ⊕ Unit)) (OH ⊕ (OA ⊕ List N)) :=
  Sys.ofPorts FH (Sys.ofPorts FA (Sys.logSys FH.init log))

/-- Unfolding lemma of `Sys.withLog`: the log port returns the log and keeps the state. -/
theorem Sys.withLog_step_log (FH : Sys τ EH OH) (FA : Sys τ EA OA) (log : τ → List N) (t : τ) :
    (Sys.withLog FH FA log).step t (.inr (.inr ())) = SPComp.pure (t, .inr (.inr (log t))) := by
  simp [Sys.withLog, Sys.logSys, Sys.ofPorts, SPComp.map, SPComp.pure_bind]

/-- The steps of a system with a log port are heap-independent when the steps of its two ports
are. -/
theorem Sys.withLog_isPure {FH : Sys τ EH OH} {FA : Sys τ EA OA} (log : τ → List N)
    (hH : ∀ t e, SPComp.IsPure (FH.step t e)) (hA : ∀ t e, SPComp.IsPure (FA.step t e))
    (t : τ) (e : EH ⊕ (EA ⊕ Unit)) : SPComp.IsPure ((Sys.withLog FH FA log).step t e) :=
  Sys.ofPorts_isPure hH (Sys.ofPorts_isPure hA fun _ _ => SPComp.pure_isPure _) t e

end Log

end CatCrypt.Crypto.UCTransparent

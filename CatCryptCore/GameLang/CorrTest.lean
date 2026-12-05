/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Corr
public import CatCryptCore.GameLang.Pass.SuccessTest

/-!
# Tests of correspondence queries

The violations of the non-injective and the injective correspondence
`event(fin(x)) ==> event(begin(x))` on small logs, and a correspondence of the FDH toy game without
its forgery test, which executes no event: every event is an end event without justification,
and the query holds with probability `1`, from the event bound of the game.

## Main results

* `tIface`, `TEv`, `tNonInj`, `tInj` — an interface with begin and end events, and the two
  queries.
* Examples: the violations of logs under the two queries.
* `t_toyCorr` — the query on the toy game at bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CorrTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.SuccessTest

/-- The events of the tests: `begin(x)` and `fin(x)`. -/
inductive TEv where
  /-- The begin event. -/
  | begin (x : ℕ)
  /-- The end event. -/
  | fin (x : ℕ)
  deriving DecidableEq

/-- An interface with one oracle and the events `TEv`. -/
def tIface : CvIface where
  Orc := Unit
  Idx := fun _ => Unit
  fin := fun _ => inferInstance
  decOrc := inferInstance
  decIdx := fun _ => inferInstance
  Arg := fun _ => Unit
  Res := fun _ => Unit
  Ev := TEv
  decEv := inferInstance

/-- Whether an event is `fin(x)`. -/
def isFin : TEv → Bool
  | .fin _ => true
  | .begin _ => false

/-- `begin(y)` justifies `fin(x)` when `x = y`. -/
def justBegin : TEv → TEv → Bool
  | .fin x, .begin y => x == y
  | _, _ => false

/-- The key of an end event. -/
def finKey : TEv → Option ℕ
  | .fin x => some x
  | .begin _ => none

/-- The key of a begin event. -/
def beginKey : TEv → Option ℕ
  | .begin x => some x
  | .fin _ => none

/-- `event(fin(x)) ==> event(begin(x))`. -/
def tNonInj : CvCorr tIface := CvCorr.nonInj (I := tIface) isFin justBegin

/-- `inj-event(fin(x)) ==> inj-event(begin(x))`. -/
def tInj : CvCorr tIface := CvCorr.inj (I := tIface) finKey beginKey

/-- An end event after its begin event does not violate the non-injective query. -/
example : tNonInj.viol [TEv.begin 1, TEv.fin 1] = false := by decide

/-- An end event before its begin event violates it. -/
example : tNonInj.viol [TEv.fin 1, TEv.begin 1] = true := by decide

/-- An end event after a begin event of another argument violates it. -/
example : tNonInj.viol [TEv.begin 2, TEv.fin 1] = true := by decide

/-- Two end events after one begin event do not violate the non-injective query. -/
example : tNonInj.viol [TEv.begin 1, TEv.fin 1, TEv.fin 1] = false := by decide

/-- Two end events after one begin event violate the injective query. -/
example : tInj.viol [TEv.begin 1, TEv.fin 1, TEv.fin 1] = true := by decide

/-- Two end events after two begin events do not violate it. -/
example : tInj.viol [TEv.begin 1, TEv.begin 1, TEv.fin 1, TEv.fin 1] = false := by decide

/-- Begin events of another argument do not count. -/
example : tInj.viol [TEv.begin 1, TEv.begin 2, TEv.fin 1, TEv.fin 1] = true := by decide

/-- The query of the toy game: every event is an end event without justification. -/
def toyCorr : CvCorr fdhIface := CvCorr.nonInj (I := fdhIface) (fun _ => true) fun _ _ => false

/-- **Test of `CvCorrBound.of_event`.** The toy game executes no event, so the query holds with
probability `1`: its violation is the event of the game, which has probability `0`. -/
theorem t_toyCorr (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) :
    CvCorrBound (toyGame.game ρ enc) toyCorr fun _ _ => 0 :=
  CvCorrBound.of_event (ev := ()) (fun _ _ q _ hv => by
      cases h : q.2.2 with
      | nil => simp [h] at hv
      | cons e _ => exact List.mem_cons_self)
    (Pkg.eventBound_of_not_hasEvent ρ enc toyGame (e₀ := FdhEvName.forge) (by decide)
      fun e _ _ => by cases e; rfl)

end CatCrypt.GameLang.CorrTest

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Match
public import CatCryptCore.GameLang.CryptoTest

/-!
# Tests of the matcher and of `matchCtx`

The equivalence of the `crypto` test (`CryptoTest`): on the left side `O(x) := return f(k, x)`.

## Main results

* `t17_term` — the matcher binds the argument variable of a pattern `f(k, x₁)`.
* `t17_match` — `matchCtx` recovers the context of the game with the left side substituted.
* `t17_crypto` — `crypto` accepts the recovered context and returns the game with the right side.
* `t17_exchanged` — on the game with the arguments of `f` exchanged, `matchCtx` returns `none`.
* `logSide`, `logEquiv`, `logCtx` — a side with a test, a draw, an assignment and a log cell,
  equivalent to itself, and a context with one call.
* `t_log_match`, `t_log_crypto` — `matchCtx` recovers the context of the game with that side
  plugged, and `crypto` accepts it.
* `t_log_neq` — on a game whose branches continue with different bodies, `matchCtx` returns
  `none`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.MatchTest

open CatCrypt.GameLang.CryptoTest

/-- The matcher binds the argument variable `1` of the pattern `f(k₀, x₁)` to the second
argument of the term `f(k₀, x₅)`, and compares the key `0` with the first. -/
theorem t17_term :
    FOTerm.matchTerm (T := Exp tSig) (fun v => v == 1)
      (.app TFn.f [.var 0 [], .var 1 []]) (.app TFn.f [.var 0 [], .var 5 []]) =
      some [(1, .var 5 [])] := by decide

/-- The game with the arguments of `f` exchanged: `f(x₅, k₀)`. -/
def tGameX : Game tSig tIface where
  init := [(0, TTy.key)]
  cells := []
  oracles := .decl () [(5, TTy.blk)]
    (.assign 6 (.app TFn.f [.var 5 [], .var 0 []]) (.ret [.var 6 []] 0))
  sites := []

/-- **Test of `matchCtx`.** The context of the game with the left side substituted is
recovered. -/
theorem t17_match : matchCtx tEquiv [()] tGame = some tCtx := by decide

/-- **Test of `matchCtx` with `crypto`.** `crypto` accepts the recovered context and returns the
game with the right side. -/
theorem t17_crypto :
    (matchCtx tEquiv [()] tGame).bind (fun C => crypto tEquiv C tGame) = some tGame' := by decide

/-- **Test of `matchCtx` on a game that is not the left side in a context.** With the arguments
of `f` exchanged, `matchCtx` returns `none`. -/
theorem t17_exchanged : matchCtx tEquiv [()] tGameX = none := by decide

/-! ## A side with a test, a draw, an assignment and a log cell -/

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

/-- A side of the shape of `int_ctxt`: the key `0`, the log cell `0`, and the operation
`O(x₁) := if log then return(x₁) else (2 <-$ blk; 3 := f(k₀, 2); log := 3; return(f(3, x₁)))`,
replicated with the parameter `0`. -/
def logSide (q : Unit → ℕ) : Game tSig (slotIface tSig Unit q) where
  init := [(0, TTy.key)]
  cells := [(0, TTy.bool, .app TFn.f [])]
  oracles := .par (.repl 0 0 (.decl () [(1, TTy.blk)]
    (.ite (.cell 0) (.ret [.var 1 [.idx 0]] 0)
      (.sample 2 TTy.blk (.assign 3 (.app TFn.f [.var 0 [], .var 2 [.idx 0]])
        (.setCell 0 (.var 3 [.idx 0])
          (.ret [.app TFn.f [.var 3 [.idx 0], .var 1 [.idx 0]]] 0))))))) .nil
  sites := []

/-- The side `logSide` equivalent to itself with bound `0`. -/
noncomputable def logEquiv : CvEquiv tSig where
  Op := Unit
  argTy _ := [TTy.blk]
  resTy _ := [TTy.blk]
  nq _ := 0
  nq_inj _ _ _ := rfl
  dflt := []
  lhs q := logSide q
  rhs q := logSide q
  lhs_eq _ := rfl
  rhs_eq _ := rfl
  lhs_side _ := rfl
  rhs_side _ := rfl
  lhs_decl _ := rfl
  rhs_decl _ := rfl
  bound _ _ := 0
  bound_mono _ := monotone_const
  adv_le _ _ _ _ _ := by simp [KeyedGame.advantage]

/-- The context `6 <- call O(x₅); return(6)`. -/
noncomputable def logCtx : CryptoCtx tSig logEquiv tIface where
  init := []
  cells := []
  oracles := .decl () [(5, TTy.blk)] (.call [6] () [.var 5 []] (.ret [.var 6 []] 0))
  sites := []

/-- **Test of `matchCtx` at a side with a test and a cell.** The context of the game with the
side plugged is recovered. -/
theorem t_log_match : matchCtx logEquiv [()] (logCtx.plugPkg (logSide 0)) = some logCtx := by
  decide

/-- **Test of `matchCtx` with `crypto` at a side with a test and a cell.** `crypto` accepts the
recovered context. -/
theorem t_log_crypto :
    (matchCtx logEquiv [()] (logCtx.plugPkg (logSide 0))).bind
      (fun C => crypto logEquiv C (logCtx.plugPkg (logSide 0))) =
      some (logCtx.plugPkg (logSide 0)) := by
  decide

/-- The game of `logSide` at the call `6 <- call O(x₅)` with the continuation of the first branch
`return(6)` and that of the second branch `return(5)`. -/
def logGameNeq : Game tSig tIface where
  init := [(0, TTy.key)]
  cells := [(0, TTy.bool, .app TFn.f [])]
  oracles := .decl () [(5, TTy.blk)]
    (.ite (.cell 0) (.assign 6 (.var 5 []) (.ret [.var 6 []] 0))
      (.sample (plugTag [6] 2) TTy.blk
        (.assign (plugTag [6] 3) (.app TFn.f [.var 0 [], .var (plugTag [6] 2) []])
          (.setCell 0 (.var (plugTag [6] 3) [])
            (.assign 6 (.app TFn.f [.var (plugTag [6] 3) [], .var 5 []])
              (.ret [.var 5 []] 0))))))
  sites := []

/-- **Test of `matchCtx` at unequal continuations.** The branches of the test continue with
different bodies, so no call is proposed and `matchCtx` returns `none`. -/
theorem t_log_neq : matchCtx logEquiv [()] logGameNeq = none := by decide

end CatCrypt.GameLang.MatchTest

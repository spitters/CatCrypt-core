/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Split
public import CatCryptCore.GameLang.Lib.PRF
/-!
# Tests of the PRFs with tuple outputs and of the split

CryptoVerif's `prf2`, `prf3` and `prf_fin_key_iv` are the PRF game of the library at an answer
type of tuples: the tests state the advantage of the PRF game at a pair and at a triple of answers
(the triple of a finished key, a key and an IV for `prf_fin_key_iv`), and that the split of a
fresh tuple realizes its replications at distance `0`.

## Main results

* `t_prf2_adv`, `t_prf3_adv` — the PRF game at a pair and at a triple of answers.
* `t_splitLib_realizes`, `t_splitLib_bound` — the split realizes its replications at bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SplitTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.PRPPRF
open CatCrypt.GameLang.Lib
open scoped ENNReal

variable {S : CvSig}

/-- **`prf2`**: the PRF game of the library at a pair of answers (`Derive_Secret` of TLS 1.3 to
the two handshake traffic secrets); its advantage between the replications is the PRF advantage
of the reduction. -/
theorem t_prf2_adv {Off D R₁ R₂ K : Type} [DecidableEq Off] [DecidableEq D] [Fintype R₁]
    [Nonempty R₁] [Fintype R₂] [Nonempty R₂] [Fintype K] [Nonempty K]
    {F : K → Off × D → R₁ × R₂} (Y : PrfSyms S Off D (R₁ × R₂) K F) (nq : ParamId)
    (q : Unit → ℕ) (ρ : ParamVal) (hρ : q () ≤ ρ nq) (dflt : List (Val S))
    (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage (((prfReal Y).reuse q 0 fun _ => nq).repl ρ dflt)
      (((prfIdeal Y).reuse q 0 fun _ => nq).repl ρ dflt) B = PRF_q_Advantage F (prfRed Y B) :=
  prf_adv Y nq q ρ hρ dflt B hB

/-- **`prf3` and `prf_fin_key_iv`**: the PRF game of the library at a triple of answers (three
keys, or a finished key, a key and an IV). -/
theorem t_prf3_adv {Off D R₁ R₂ R₃ K : Type} [DecidableEq Off] [DecidableEq D] [Fintype R₁]
    [Nonempty R₁] [Fintype R₂] [Nonempty R₂] [Fintype R₃] [Nonempty R₃] [Fintype K] [Nonempty K]
    {F : K → Off × D → R₁ × R₂ × R₃} (Y : PrfSyms S Off D (R₁ × R₂ × R₃) K F) (nq : ParamId)
    (q : Unit → ℕ) (ρ : ParamVal) (hρ : q () ≤ ρ nq) (dflt : List (Val S))
    (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage (((prfReal Y).reuse q 0 fun _ => nq).repl ρ dflt)
      (((prfIdeal Y).reuse q 0 fun _ => nq).repl ρ dflt) B = PRF_q_Advantage F (prfRed Y B) :=
  prf_adv Y nq q ρ hρ dflt B hB

/-- **The split realizes its replications at distance `0`**, at every grade equal to the
replication parameter. -/
theorem t_splitLib_realizes (Y : SplitSyms S) (nq : ParamId) (dflt : List (Val S))
    (q : Unit → ℕ) (ρ : ParamVal) (hρ : ∀ o, ρ nq = q o) :
    (gameTheory _ _).Realizes (((splitLib Y nq dflt).lhs q).repl ρ dflt)
      (((splitLib Y nq dflt).rhs q).repl ρ dflt) fun _ => 0 :=
  (splitLib Y nq dflt).realizes q ρ hρ

/-- The bound of the split is `0` at every grade. -/
theorem t_splitLib_bound (Y : SplitSyms S) (nq : ParamId) (dflt : List (Val S)) (q : Unit → ℕ)
    (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) :
    (splitLib Y nq dflt).bound q B = 0 :=
  rfl

end CatCrypt.GameLang.SplitTest

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Equiv
public import CatCryptCore.ForMathlib.PMFUniformBind
/-!
# The one-time-pad game of the library

The one-time pad over a finite group `X` as an equivalence of side packages through replication.
A signature of the pad (`XorSyms`) has a type of group elements, uniform under its decoding, the
encoding of group elements, and the symbols of the sum and of the embedding of a group element.
The two one-shot games are the one-shot games of stateless sides (`Side.game`) with one oracle
`pad(x)`:

```
xorReal:   k <-R xTy;  pad(x) := add(x, k)
xorIdeal:  k <-R xTy;  pad(x) := emb(k)
```

A pad is used once: against every adversary with at most one call, the two replications accept
with the same probability, by the translation invariance of the uniform distribution
(`bind_uniform_add`), and the advantage is `0` (`xor_adv`). With two calls the sums of the
answers differ, so the bound of the equivalence `xorLib` is `0` at the grades of at most one call
and `1` above; it is information-theoretic.

## Main results

* `XorSyms`, `xorRealSide`, `xorIdealSide`, `xorReal`, `xorIdeal` — the signature, the sides and
  the one-shot games.
* `xorRealOrc`, `xorIdealOrc`, `accept_xorReal`, `accept_xorIdeal` — the stateless oracles of the
  pad and the replications as those oracles under a uniform pad.
* `bind_run_xorOrc` — under a uniform pad, the two oracles answer an adversary with at most one
  call alike.
* `xor_adv` — the advantage between the replications is `0` against every adversary with at most
  one call.
* `xorLib` — the one-time-pad equivalence of the library.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.SquirrelLogic
open scoped ENNReal

variable {S : CvSig} {X : Type} [Fintype X] [Nonempty X] [AddGroup X]

/-- **The signature of the one-time pad** over the group `X`: a type of group elements whose
default distribution is uniform under its decoding, the encoding of group elements, and the
symbols `add(x, k)` and `emb(k)`. -/
structure XorSyms (S : CvSig) (X : Type) [Fintype X] [Nonempty X] [AddGroup X] where
  /-- The type of group elements. -/
  xTy : S.Ty
  /-- The group element of a value. -/
  xOf : Val S → X
  /-- Group elements are drawn uniformly. -/
  dist_x : (S.dist xTy).map (fun v => xOf ⟨xTy, v⟩) = PMF.uniformFintype X
  /-- The encoding of group elements. -/
  xVal : X → Val S
  /-- The symbol of the sum. -/
  addFn : S.Fn
  /-- The symbol of the embedding of a group element. -/
  embFn : S.Fn
  /-- `add(x, k)` encodes the sum of the decoded elements. -/
  interp_add : ∀ x k, S.interp addFn [x, k] = xVal (xOf x + xOf k)
  /-- `emb(k)` encodes the decoded element. -/
  interp_emb : ∀ k, S.interp embFn [k] = xVal (xOf k)

variable (Y : XorSyms S X)

/-- The argument type of `pad`: a group element. -/
abbrev xorArgTy (_ : Unit) : List S.Ty := [Y.xTy]

/-- **The real side**: the pad `1` and the oracle `pad(0)` returning `add(x, k)`. -/
def xorRealSide : Side S Unit where
  keys := [(1, Y.xTy)]
  args _ := [0]
  res _ := [.app Y.addFn [.var 0 [], .var 1 []]]

/-- **The ideal side**: the pad `1` and the oracle `pad(0)` returning `emb(k)`. -/
def xorIdealSide : Side S Unit where
  keys := [(1, Y.xTy)]
  args _ := [0]
  res _ := [.app Y.embFn [.var 1 []]]

/-- The one-shot real game. -/
def xorReal : Game S (slotIface S Unit fun _ => 1) := (xorRealSide Y).game [()] (xorArgTy Y)

/-- The one-shot ideal game. -/
def xorIdeal : Game S (slotIface S Unit fun _ => 1) := (xorIdealSide Y).game [()] (xorArgTy Y)

/-- The stateless oracle of the real pad `κ`: the encoding of the sum of the decoded argument and
`κ`. -/
noncomputable def xorRealOrc (κ : X) : Unit → Unit × List (Val S) → PMF (List (Val S) × Unit) :=
  fun _ e => PMF.pure ([Y.xVal (Y.xOf (e.2.getD 0 S.dfltVal) + κ)], ())

/-- The stateless oracle of the ideal pad `κ`: the encoding of `κ`. -/
noncomputable def xorIdealOrc (κ : X) : Unit → Unit × List (Val S) → PMF (List (Val S) × Unit) :=
  fun _ _ => PMF.pure ([Y.xVal κ], ())

/-- The real side satisfies the side conditions of its package. -/
theorem xorRealSide_toPkgOk : (xorRealSide Y).toPkgOk [()] = true := by
  simp [Side.toPkgOk, xorRealSide, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- The ideal side satisfies the side conditions of its package. -/
theorem xorIdealSide_toPkgOk : (xorIdealSide Y).toPkgOk [()] = true := by
  simp [Side.toPkgOk, xorIdealSide, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- The answer of the real side: the encoding of the sum of the decoded argument and pad. -/
theorem xorRealSide_answer (v : S.Car Y.xTy) (vs : List (Val S)) :
    (xorRealSide Y).answer [⟨Y.xTy, v⟩] () vs =
      [Y.xVal (Y.xOf (vs.getD 0 S.dfltVal) + Y.xOf ⟨Y.xTy, v⟩)] := by
  rcases vs with _ | ⟨a, vs⟩ <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, xorRealSide, Mem.write, Mem.env, Exp.evalList,
      Exp.eval, Mem.empty, Y.interp_add]

/-- The answer of the ideal side: the encoding of the decoded pad. -/
theorem xorIdealSide_answer (v : S.Car Y.xTy) (vs : List (Val S)) :
    (xorIdealSide Y).answer [⟨Y.xTy, v⟩] () vs = [Y.xVal (Y.xOf ⟨Y.xTy, v⟩)] := by
  rcases vs with _ | ⟨a, vs⟩ <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, xorIdealSide, Mem.write, Mem.env, Exp.evalList,
      Exp.eval, Mem.empty, Y.interp_emb]

/-- An adversary without calls runs alike against any two stateless oracles. -/
theorem run_eq_of_isQueryBoundBy_zero {D A : Type} (O O' : Unit → D → PMF (A × Unit))
    (B : OracleAdv D A Bool) (hB : B.IsQueryBoundBy (fun _ => 1) 0) :
    OracleAdv.run O B () = OracleAdv.run O' B () := by
  induction B with
  | ret a => rfl
  | rand p k ih => simp only [OracleAdv.run_rand, fun b => ih b (hB b)]
  | query d k _ => exact absurd hB.1 (by simp)

/-- **The pad is used once.** Under a uniform pad, the real and the ideal oracles answer every
adversary with at most one call alike. -/
theorem bind_run_xorOrc (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) :
    ∀ n ≤ 1, B.IsQueryBoundBy (fun _ => 1) n →
      (PMF.uniformFintype X).bind (fun κ => (OracleAdv.run (xorRealOrc Y κ) B ()).map Prod.fst) =
        (PMF.uniformFintype X).bind
          (fun κ => (OracleAdv.run (xorIdealOrc Y κ) B ()).map Prod.fst) := by
  induction B with
  | ret a => intro n _ _; rfl
  | rand p k ih =>
    intro n hn hB
    simp only [OracleAdv.run_rand, PMF.map_bind]
    rw [PMF.bind_comm, PMF.bind_comm (PMF.uniformFintype X)]
    exact congrArg _ (funext fun b => ih b n hn (hB b))
  | query d k _ =>
    intro n hn hB
    have h0 : ∀ a, (k a).IsQueryBoundBy (fun _ => 1) 0 := fun a => by
      have := hB.2 a
      rwa [show n - 1 = 0 by omega] at this
    simp only [OracleAdv.run_query, xorRealOrc, xorIdealOrc, PMF.pure_bind]
    have hk : ∀ (κ : X) (a : List (Val S)), OracleAdv.run (xorRealOrc Y κ) (k a) () =
        OracleAdv.run (xorIdealOrc Y κ) (k a) () := fun κ a =>
      run_eq_of_isQueryBoundBy_zero _ _ _ (h0 a)
    simp only [hk]
    have hk' : ∀ (κ κ' : X) (a : List (Val S)), OracleAdv.run (xorIdealOrc Y κ) (k a) () =
        OracleAdv.run (xorIdealOrc Y κ') (k a) () := fun κ κ' a =>
      run_eq_of_isQueryBoundBy_zero _ _ _ (h0 a)
    rw [show (fun κ => PMF.map Prod.fst (OracleAdv.run (xorIdealOrc Y κ)
        (k [Y.xVal (Y.xOf (d.2.getD 0 S.dfltVal) + κ)]) ())) =
        fun κ => (fun a => PMF.map Prod.fst (OracleAdv.run (xorIdealOrc Y 0) (k [Y.xVal a]) ()))
          (Y.xOf (d.2.getD 0 S.dfltVal) + κ) from funext fun κ => by rw [hk' κ 0],
      show (fun κ => PMF.map Prod.fst (OracleAdv.run (xorIdealOrc Y κ) (k [Y.xVal κ]) ())) =
        fun κ => (fun a => PMF.map Prod.fst (OracleAdv.run (xorIdealOrc Y 0) (k [Y.xVal a]) ()))
          κ from funext fun κ => by rw [hk' κ 0]]
    exact bind_uniform_add (X := X) (Y.xOf (d.2.getD 0 S.dfltVal)) fun a =>
      PMF.map Prod.fst (OracleAdv.run (xorIdealOrc Y 0) (k [Y.xVal a]) ())

variable (nq : ParamId)

/-- **The replication of the real game is the real pad under a uniform pad.** -/
theorem accept_xorReal (q : Unit → ℕ) (ρ : ParamVal) (hρ : q () ≤ ρ nq) (dflt : List (Val S))
    (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    (((xorReal Y).reuse q 0 fun _ => nq).repl ρ dflt).accept B =
      ((PMF.uniformFintype X).bind fun κ =>
        (OracleAdv.run (xorRealOrc Y κ) B ()).map Prod.fst) true := by
  rw [xorReal, Side.reuse_game, Side.accept_toPkg _ [()] _ _ q ρ (fun _ => hρ)
    (fun _ => List.mem_singleton.2 rfl) (xorRealSide_toPkgOk Y) dflt B hB]
  simp only [KeyedGame.accept, Side.keyed]
  rw [show (xorRealSide Y).keys = [(1, Y.xTy)] from rfl]
  simp only [keyListDist, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  rw [← Y.dist_x, PMF.bind_map]
  congr 2
  funext v
  simp only [Function.comp_apply]
  congr 2
  funext _ e
  rw [xorRealSide_answer]
  rfl

/-- **The replication of the ideal game is the ideal pad under a uniform pad.** -/
theorem accept_xorIdeal (q : Unit → ℕ) (ρ : ParamVal) (hρ : q () ≤ ρ nq) (dflt : List (Val S))
    (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    (((xorIdeal Y).reuse q 0 fun _ => nq).repl ρ dflt).accept B =
      ((PMF.uniformFintype X).bind fun κ =>
        (OracleAdv.run (xorIdealOrc Y κ) B ()).map Prod.fst) true := by
  rw [xorIdeal, Side.reuse_game, Side.accept_toPkg _ [()] _ _ q ρ (fun _ => hρ)
    (fun _ => List.mem_singleton.2 rfl) (xorIdealSide_toPkgOk Y) dflt B hB]
  simp only [KeyedGame.accept, Side.keyed]
  rw [show (xorIdealSide Y).keys = [(1, Y.xTy)] from rfl]
  simp only [keyListDist, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  rw [← Y.dist_x, PMF.bind_map]
  congr 2
  funext v
  simp only [Function.comp_apply]
  congr 2
  funext _ e
  rw [xorIdealSide_answer]
  rfl

/-- **The advantage of the one-time-pad game of the library is `0`** against every adversary with
at most one call, at a grade of at most one call admitted by the replication parameter. -/
theorem xor_adv (q : Unit → ℕ) (hq : q () ≤ 1) (ρ : ParamVal) (hρ : q () ≤ ρ nq)
    (dflt : List (Val S)) (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage (((xorReal Y).reuse q 0 fun _ => nq).repl ρ dflt)
      (((xorIdeal Y).reuse q 0 fun _ => nq).repl ρ dflt) B = 0 := by
  have hB1 : B.IsQueryBoundBy (fun _ => 1) (q ()) := by simpa using hB ()
  rw [KeyedGame.advantage, accept_xorReal Y nq q ρ hρ dflt B hB,
    accept_xorIdeal Y nq q ρ hρ dflt B hB, bind_run_xorOrc Y B (q ()) hq hB1, absDiff_self]

/-- The advantage between two keyed games is at most `1`. -/
theorem _root_.CatCrypt.Crypto.UCTransparent.KeyedGame.advantage_le_one {Q A : Type} (G₀ G₁ : KeyedGame Q A)
    (B : OracleAdv Q A Bool) : KeyedGame.advantage G₀ G₁ B ≤ 1 :=
  max_le (tsub_le_self.trans (PMF.coe_le_one _ _)) (tsub_le_self.trans (PMF.coe_le_one _ _))

/-- **The one-time-pad equivalence of the library**: the replications of `xorReal` and `xorIdeal`
with the replication parameter `nq`, and the bound `0` at the grades of at most one call and `1`
above. -/
noncomputable def xorLib (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (xorArgTy Y) (fun _ => [Y.xTy]) (xorReal Y) (xorIdeal Y) 0 (fun _ => nq)
    (fun _ _ _ => rfl) dflt (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun q _ => if q () ≤ 1 then 0 else 1)
    (fun _ q q' hqq' => by
      show (if q () ≤ 1 then (0 : ℝ≥0∞) else 1) ≤ if q' () ≤ 1 then 0 else 1
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact zero_le_one
      · exact absurd ((hqq' ()).trans h2) h1
      · exact le_rfl)
    fun q ρ hρ B hB => by
      by_cases hq : q () ≤ 1
      · simp only [hq, ↓reduceIte]
        exact (xor_adv Y nq q hq ρ (hρ ()).ge dflt B hB).le
      · simp only [hq, ↓reduceIte]
        exact KeyedGame.advantage_le_one _ _ B

end CatCrypt.GameLang.Lib

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Coll

/-!
# Collisions of functions of replicated draws

CryptoVerif eliminates collisions of a function `f` of random values drawn under a replication:
`f(x[i]) = f(x[j])` for `i ≠ j`, and `f(x[i]) = y` for a value `y` fixed before the draw of
`x[i]`, each at the cost of `P_f`, the maximum over `y` of the probability that `f` of a fresh
draw is `y` (`P_pk_coll`, `P_ctxt_coll` of the HPKE trace). After the draws of a replicated group
are moved into one key table (`cryptoLoc`), the draws are the entries of a table `r` drawn at the
first activation, and the collisions are equivalences of stateless sides over the key `r`. The
certificate `CollRepCert` gives the table: its type `T`, the type `t` of its `n` entries, the slot
`slot a` of an index value `a` read by the symbol `at`, the function symbol `f` interpreted by `g`,
and the distribution of the table, whose entries are draws of `t` and pairwise independent.

Two equivalences generalize `collEquiv` (one draw, tests against independent values):

* `CollRepCert.collRepEquiv`: the operations `test(a, y) := eq(f(at(r, a)), y)` and
  `pair(a, b) := eq(f(at(r, a)), f(at(r, b)))`, against `false()` and `eq(slot(a), slot(b))`. The
  key is read only by these tests, so every compared value is fixed before the draws as far as
  the adversary sees them; a `q`-query adversary has advantage at most `q · P_f`
  (`advantage_statelessGame_le`, the adaptive argument of `advantage_collReal_le` for a
  key-dependent stateless oracle).
* `CollRepCert.collPairEquiv`: the operations `val(a) := at(r, a)` and the pairs, so the draws are
  read by the context; the pairs then compare two entries the adversary may have seen, and the
  sides differ only when two entries of distinct slots collide, an event of the key alone of
  probability at most `C(n, 2) · P_f` (`advantage_statelessGame_le_bad`,
  `CollRepCert.pairBad_le`).

The passes `simplifyCollRep` and `simplifyCollPair` are `crypto` steps, so they match tests in
assignments `z <- eq(…)` (after `insertAssign`), which the context turns into calls. A test in the
condition of a `find` (HPKE's `pkgen(seed[u1]) = pkgen(seed[i])` in the expansion of `get`) is a
term the context cannot call; it needs a rewriting of terms up to the pair collision event of the
table, whose probability `pairBad_le` bounds.

## Main results

* `statelessGame`, `advantage_statelessGame_le`, `advantage_statelessGame_le_bad` — the keyed game
  of a key-dependent stateless oracle; the advantage of a `q`-query adversary against the game of
  a key-independent oracle that differs from it at each query with probability at most `P` is at
  most `q · P`; between two of them that agree outside an event of the key, at most its
  probability.
* `CollRepCert` — the table of draws, the symbols and their meaning.
* `CollRepCert.collRepEquiv`, `CollRepCert.advantage_collRep_le` — the tests and pairs without the
  draws, with bound `q · P_f`.
* `CollRepCert.collPairEquiv`, `CollRepCert.PairBad`, `CollRepCert.pairBad_le`,
  `CollRepCert.advantage_collPair_le` — the draws and the pairs, the pair collision event of a
  table and its probability, with bound `C(n, 2) · P_f`.
* `Body.assignCalls`, `assignCtx` — the context of a game for a stateless equivalence whose key is
  the first draw of the first activation: matched assignments turned into calls.
* `CollRepCert.simplifyCollRep`, `CollRepCert.simplifyCollRep_sound`,
  `CollRepCert.simplifyCollPair`, `CollRepCert.simplifyCollPair_sound` — the two passes, as
  `crypto` steps, and their soundness with bounds `m · P_f` (for `m` tests of the context) and
  `C(n, 2) · P_f`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-! ## Stateless keyed games -/

section Stateless

variable {α D A : Type}

/-- **The keyed game of a stateless oracle** answering the query `d` by `ans x d` at the key `x`
drawn from `μ`. -/
noncomputable def statelessGame (μ : PMF α) (ans : α → D → A) : KeyedGame D A where
  Key := α
  State := Unit
  keyDist := μ
  oracle x _ d := PMF.pure (ans x d, ())
  init := ()

/-- The probability that `B` outputs `true` against the stateless oracle `O`. -/
noncomputable def accStateless (O : D → A) (B : OracleAdv D A Bool) : ℝ≥0∞ :=
  (OracleAdv.run (fun (_ : Unit) d => PMF.pure (O d, ())) B ()).map Prod.fst true

/-- The acceptance of the game of a stateless oracle is the average over the key of the acceptance
against the oracle at the key. -/
theorem accept_statelessGame (μ : PMF α) (ans : α → D → A) (B : OracleAdv D A Bool) :
    (statelessGame μ ans).accept B = ∑' x, μ x * accStateless (ans x) B := by
  simp only [KeyedGame.accept, statelessGame, PMF.bind_apply, accStateless]

/-- A query is answered by the oracle. -/
theorem accStateless_query (O : D → A) (d : D) (k : A → OracleAdv D A Bool) :
    accStateless O (.query d k) = accStateless O (k (O d)) := by
  simp [accStateless, OracleAdv.run_query, PMF.pure_bind]

/-- A draw of the adversary averages over its values. -/
theorem accStateless_rand (O : D → A) {γ : Type} (p : PMF γ) (k : γ → OracleAdv D A Bool) :
    accStateless O (.rand p k) = ∑' b, p b * accStateless O (k b) := by
  simp [accStateless, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply]

/-- An acceptance probability is at most `1`. -/
theorem accStateless_le_one (O : D → A) (B : OracleAdv D A Bool) : accStateless O B ≤ 1 :=
  PMF.coe_le_one _ _

/-- The indicator of the event that the oracle at the key `x` and the key-independent oracle `O`
answer the query `d` differently. -/
noncomputable def diffInd [DecidableEq A] (ans : α → D → A) (O : D → A) (d : D) (x : α) : ℝ≥0∞ :=
  if ans x d = O d then 0 else 1

/-- Both comparisons between a `q`-query adversary against the oracle at a random key and against
the key-independent oracle, by induction on the adversary. -/
theorem accStateless_le_of_diff [DecidableEq A] (μ : PMF α) (ans : α → D → A) (O : D → A)
    (P : ℝ≥0∞) (hP : ∀ d, ∑' x, μ x * diffInd ans O d x ≤ P) (B : OracleAdv D A Bool) :
    ∀ q, B.IsQueryBound q →
      ((∑' x, μ x * accStateless (ans x) B) ≤ accStateless O B + q * P) ∧
        (accStateless O B ≤ (∑' x, μ x * accStateless (ans x) B) + q * P) := by
  induction B with
  | ret b =>
    intro q _
    have h1 : ∀ x, accStateless (ans x) (.ret b : OracleAdv D A Bool) =
        accStateless O (.ret b : OracleAdv D A Bool) := fun x => by simp [accStateless]
    simp only [h1, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    exact ⟨le_self_add, le_self_add⟩
  | rand p k ih =>
    intro q hq
    have hswap : (∑' x, μ x * accStateless (ans x) (.rand p k)) =
        ∑' b, p b * ∑' x, μ x * accStateless (ans x) (k b) := by
      simp only [accStateless_rand, ← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun b => tsum_congr fun x => by ring
    have hscale : ∀ c : ℝ≥0∞, (∑' b, p b * c) = c := fun c => by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    constructor
    · rw [hswap, accStateless_rand, ← hscale (_ * _)]
      refine (ENNReal.tsum_le_tsum fun b => ?_ :
        _ ≤ ∑' b, p b * (accStateless O (k b) + q * P)).trans ?_
      · gcongr; exact (ih b q (hq b)).1
      simp only [mul_add, ENNReal.tsum_add, hscale]
      exact le_refl _
    · rw [hswap, accStateless_rand, ← hscale (_ * _)]
      refine (ENNReal.tsum_le_tsum fun b => ?_ :
        _ ≤ ∑' b, p b * ((∑' x, μ x * accStateless (ans x) (k b)) + q * P)).trans ?_
      · gcongr; exact (ih b q (hq b)).2
      simp only [mul_add, ENNReal.tsum_add, hscale]
      exact le_refl _
  | query d k ih =>
    intro q hq
    rcases q with _ | q
    · exact hq.elim
    obtain ⟨ih₁, ih₂⟩ := ih (O d) q (hq (O d))
    have hstep₁ : ∀ x, accStateless (ans x) (.query d k) ≤
        accStateless (ans x) (k (O d)) + diffInd ans O d x := fun x => by
      rw [accStateless_query, diffInd]
      by_cases h : ans x d = O d
      · simp [h]
      · simpa [h] using (accStateless_le_one (ans x) _).trans le_add_self
    have hstep₂ : ∀ x, accStateless (ans x) (k (O d)) ≤
        accStateless (ans x) (.query d k) + diffInd ans O d x := fun x => by
      rw [accStateless_query, diffInd]
      by_cases h : ans x d = O d
      · simp [h]
      · simpa [h] using (accStateless_le_one (ans x) _).trans le_add_self
    have hsum₁ : (∑' x, μ x * accStateless (ans x) (.query d k)) ≤
        (∑' x, μ x * accStateless (ans x) (k (O d))) + ∑' x, μ x * diffInd ans O d x := by
      rw [← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum fun x => by
        rw [← mul_add]
        gcongr
        exact hstep₁ x
    have hsum₂ : (∑' x, μ x * accStateless (ans x) (k (O d))) ≤
        (∑' x, μ x * accStateless (ans x) (.query d k)) + ∑' x, μ x * diffInd ans O d x := by
      rw [← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum fun x => by
        rw [← mul_add]
        gcongr
        exact hstep₂ x
    have hcast : ((q + 1 : ℕ) : ℝ≥0∞) * P = q * P + P := by
      push_cast; ring
    rw [accStateless_query, hcast]
    constructor
    · calc _ ≤ (∑' x, μ x * accStateless (ans x) (k (O d))) + P := hsum₁.trans (by gcongr; exact hP d)
        _ ≤ (accStateless O (k (O d)) + q * P) + P := by gcongr
        _ = _ := by ring
    · calc accStateless O (k (O d)) ≤ (∑' x, μ x * accStateless (ans x) (k (O d))) + q * P := ih₂
        _ ≤ ((∑' x, μ x * accStateless (ans x) (.query d k)) + P) + q * P := by
            gcongr; exact hsum₂.trans (by gcongr; exact hP d)
        _ = _ := by ring

/-- **The adaptive collision bound.** Against the game of a stateless oracle at a random key, and
the game of a key-independent oracle `O` (at any key distribution `ν`), a `q`-query adversary has
advantage at most `q · P` when, at each query, the two oracles answer differently with probability
at most `P` over the key. -/
theorem advantage_statelessGame_le [DecidableEq A] {β : Type} (μ : PMF α) (ν : PMF β)
    (ans : α → D → A) (O : D → A) (P : ℝ≥0∞) (hP : ∀ d, ∑' x, μ x * diffInd ans O d x ≤ P)
    (B : OracleAdv D A Bool) (q : ℕ) (hq : B.IsQueryBound q) :
    KeyedGame.advantage (statelessGame μ ans) (statelessGame ν fun _ => O) B ≤ q * P := by
  obtain ⟨h₁, h₂⟩ := accStateless_le_of_diff μ ans O P hP B q hq
  have hR : (statelessGame ν fun _ => O).accept B = accStateless O B := by
    rw [accept_statelessGame, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [KeyedGame.advantage, accept_statelessGame, hR]
  exact max_le (tsub_le_iff_left.2 h₁) (tsub_le_iff_left.2 h₂)

/-- **The bound by an event of the key.** Two stateless oracles at the same random key that agree
at every key outside the event `bad` give every adversary advantage at most the probability of
`bad`. -/
theorem advantage_statelessGame_le_bad (μ : PMF α) (ansL ansR : α → D → A) (bad : α → Prop)
    [DecidablePred bad] (hagree : ∀ x, ¬bad x → ansL x = ansR x) (B : OracleAdv D A Bool) :
    KeyedGame.advantage (statelessGame μ ansL) (statelessGame μ ansR) B ≤
      ∑' x, μ x * if bad x then 1 else 0 := by
  have hpt : ∀ (a b : α → ℝ≥0∞), (∀ x, a x ≤ 1) → (∀ x, ¬bad x → a x = b x) →
      (∑' x, μ x * a x) ≤ (∑' x, μ x * b x) + ∑' x, μ x * if bad x then 1 else 0 := by
    intro a b ha hab
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [← mul_add]
    gcongr
    by_cases h : bad x
    · simpa [h] using (ha x).trans le_add_self
    · simp [h, hab x h]
  have h₁ := hpt (fun x => accStateless (ansL x) B) (fun x => accStateless (ansR x) B)
    (fun x => accStateless_le_one _ _) fun x h => by rw [hagree x h]
  have h₂ := hpt (fun x => accStateless (ansR x) B) (fun x => accStateless (ansL x) B)
    (fun x => accStateless_le_one _ _) fun x h => by rw [hagree x h]
  rw [KeyedGame.advantage, accept_statelessGame, accept_statelessGame]
  exact max_le (tsub_le_iff_left.2 h₁) (tsub_le_iff_left.2 h₂)

end Stateless

/-! ## The table of replicated draws -/

variable {S : CvSig}

/-- **A certificate of collisions of a function of replicated draws.** The key `r` of the table
type `T`, whose `n` entries of type `t` are read by the symbol `atF` at the slot `slot a` of an
index value `a`; the function symbol `fF` interpreted by `g` on the entries; the symbols of
equality, `false` and the slot of an index value; each entry of a drawn table is a draw of `t`,
and the entries of distinct slots are independent.

As for `CollCert`, the field `eq_interp` states the law of `eqF` at every pair of values, so the
certificate has no instance at a signature that coerces ill-typed arguments
(`PrimSig.toCvSigTot`), and none at the four CryptoVerif imports. -/
structure CollRepCert (S : CvSig) where
  /-- The drawn table. -/
  r : Var
  /-- The table type. -/
  T : S.Ty
  /-- The type of the entries. -/
  t : S.Ty
  /-- The number of entries. -/
  n : ℕ
  /-- The slot of an index value. -/
  slot : Val S → Fin n
  /-- The entry of a table at a slot. -/
  entry : S.Car T → Fin n → S.Car t
  /-- The symbol reading a table at an index value. -/
  atF : S.Fn
  /-- The symbol `atF` reads the entry at the slot of its index value. -/
  at_interp : ∀ (x : S.Car T) (a : Val S), S.interp atF [⟨T, x⟩, a] = ⟨t, entry x (slot a)⟩
  /-- The function symbol of the collisions. -/
  fF : S.Fn
  /-- The interpretation of `fF` on the entries. -/
  g : S.Car t → Val S
  /-- The symbol `fF` is `g` on the entries. -/
  f_interp : ∀ x : S.Car t, S.interp fF [⟨t, x⟩] = g x
  /-- The equality symbol. -/
  eqF : S.Fn
  /-- The equality symbol decides equality of values. -/
  eq_interp : ∀ a b : Val S, S.interp eqF [a, b] = S.boolVal (decide (a = b))
  /-- The constant `false`. -/
  falseF : S.Fn
  /-- The constant `false` is `false`. -/
  false_interp : S.interp falseF [] = S.boolVal false
  /-- The symbol of the slot of an index value. -/
  slotF : S.Fn
  /-- The symbol `slotF` gives the slot as an index value. -/
  slot_interp : ∀ a : Val S, S.interp slotF [a] = S.idxVal (slot a)
  /-- Each entry of a drawn table is a draw of `t`. -/
  entry_dist : ∀ i, (S.dist T).map (fun x => entry x i) = S.dist t
  /-- The entries of distinct slots of a drawn table are independent. -/
  indep : ∀ i j, i ≠ j → (S.dist T).map (fun x => (entry x i, entry x j)) =
    (S.dist t).bind fun a => (S.dist t).map fun b => (a, b)

namespace CollRepCert

variable (c : CollRepCert S)

/-- The collision probability `P_f` of the certificate: the maximum over `y` of the probability
that `g` of a draw of `t` is `y`. -/
noncomputable def collP : ℝ≥0∞ := collProb (S.dist c.t) c.g

/-- The probability that `g` of the entry at a slot of a drawn table is a given value is at most
`P_f`. -/
theorem entry_coll_le (i : Fin c.n) (y : Val S) :
    (S.dist c.T).toOuterMeasure {x | c.g (c.entry x i) = y} ≤ c.collP := by
  have h : {x | c.g (c.entry x i) = y} = (fun x => c.entry x i) ⁻¹' (c.g ⁻¹' {y}) := by
    ext x; simp
  rw [h, ← PMF.toOuterMeasure_map_apply, c.entry_dist, ← PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply_singleton]
  exact map_apply_le_collProb _ _ _

/-- The probability that `g` of the entries at two distinct slots of a drawn table are equal is at
most `P_f`. -/
theorem pair_coll_le {i j : Fin c.n} (hij : i ≠ j) :
    (S.dist c.T).toOuterMeasure {x | c.g (c.entry x i) = c.g (c.entry x j)} ≤ c.collP := by
  have h : {x | c.g (c.entry x i) = c.g (c.entry x j)} =
      (fun x => (c.entry x i, c.entry x j)) ⁻¹' {p | c.g p.1 = c.g p.2} := by
    ext x; simp
  rw [h, ← PMF.toOuterMeasure_map_apply, c.indep i j hij, PMF.toOuterMeasure_bind_apply]
  have hb : ∀ a, ((S.dist c.t).map fun b => (a, b)).toOuterMeasure {p | c.g p.1 = c.g p.2} ≤
      c.collP := fun a => by
    rw [PMF.toOuterMeasure_map_apply]
    have h' : (fun b => (a, b)) ⁻¹' {p : S.Car c.t × S.Car c.t | c.g p.1 = c.g p.2} =
        c.g ⁻¹' {c.g a} := by
      ext b; simp [eq_comm]
    rw [h', ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]
    exact map_apply_le_collProb _ _ _
  calc (∑' a, (S.dist c.t) a * ((S.dist c.t).map fun b => (a, b)).toOuterMeasure
        {p | c.g p.1 = c.g p.2}) ≤ ∑' a, (S.dist c.t) a * c.collP :=
        ENNReal.tsum_le_tsum fun a => by gcongr; exact hb a
    _ = c.collP := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end CollRepCert

/-- An average over a draw of a function at most the indicator of an event is at most the
probability of the event. -/
theorem tsum_le_toOuterMeasure {α : Type} (μ : PMF α) (F : α → ℝ≥0∞) (s : Set α)
    (hF : ∀ x, F x ≤ s.indicator 1 x) : ∑' x, μ x * F x ≤ μ.toOuterMeasure s := by
  rw [PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    calc μ x * F x ≤ μ x * 1 := by gcongr; simpa [Set.indicator_of_mem hx] using hF x
      _ = μ x := mul_one _
  · have h0 : F x = 0 :=
      le_antisymm (by simpa [Set.indicator_of_notMem hx] using hF x) bot_le
    simp [h0]

/-! ## Tests and pairs without the draws -/

/-- The operations of the collisions without the draws: an entry against a value, and two
entries. -/
inductive CollRepOp
  /-- `test(a, y)`: `f` of the entry at `a` against the value `y`. -/
  | test
  /-- `pair(a, b)`: `f` of the entries at `a` and at `b`. -/
  | pair
  deriving DecidableEq

namespace CollRepCert

variable (c : CollRepCert S)

/-- The index argument of `test`. -/
def ya : Var := c.r + 1

/-- The value argument of `test`. -/
def yv : Var := c.r + 2

/-- The first index argument of `pair`. -/
def yb₁ : Var := c.r + 3

/-- The second index argument of `pair`. -/
def yb₂ : Var := c.r + 4

/-- `f(at(r, a))`, for the argument variable `a`. -/
def fAt (a : Var) : Exp S := .app c.fF [.app c.atF [.var c.r [], .var a []]]

/-- The argument variables of the operations. -/
def repArgs : CollRepOp → List Var
  | .test => [c.ya, c.yv]
  | .pair => [c.yb₁, c.yb₂]

/-- The left side: the table `r`, `test(a, y) := eq(f(at(r, a)), y)` and
`pair(a, b) := eq(f(at(r, a)), f(at(r, b)))`. -/
def repL : Side S CollRepOp where
  keys := [(c.r, c.T)]
  args := c.repArgs
  res
    | .test => [.app c.eqF [c.fAt c.ya, .var c.yv []]]
    | .pair => [.app c.eqF [c.fAt c.yb₁, c.fAt c.yb₂]]

/-- The right side: no key, `test(a, y) := false()` and `pair(a, b) := eq(slot(a), slot(b))`. -/
def repR : Side S CollRepOp where
  keys := []
  args := c.repArgs
  res
    | .test => [.app c.falseF []]
    | .pair => [.app c.eqF [.app c.slotF [.var c.yb₁ []], .app c.slotF [.var c.yb₂ []]]]

/-- The answers of the left side at the table `x`. -/
noncomputable def ansL (x : S.Car c.T) : CollRepOp × List (Val S) → List (Val S)
  | (.test, vs) =>
    [S.boolVal (decide (c.g (c.entry x (c.slot (vs.getD 0 S.dfltVal))) = vs.getD 1 S.dfltVal))]
  | (.pair, vs) =>
    [S.boolVal (decide (c.g (c.entry x (c.slot (vs.getD 0 S.dfltVal))) =
      c.g (c.entry x (c.slot (vs.getD 1 S.dfltVal)))))]

/-- The answers of the right side. -/
noncomputable def ansR : CollRepOp × List (Val S) → List (Val S)
  | (.test, _) => [S.boolVal false]
  | (.pair, vs) =>
    [S.boolVal (decide (S.idxVal (c.slot (vs.getD 0 S.dfltVal)) =
      S.idxVal (c.slot (vs.getD 1 S.dfltVal))))]

/-- The left side at the table `x` answers by `ansL`. -/
theorem repL_answer (x : S.Car c.T) (o : CollRepOp) (vs : List (Val S)) :
    c.repL.answer [⟨c.T, x⟩] o vs = c.ansL x (o, vs) := by
  have h1 : c.r ≠ c.ya := by simp [ya]
  have h2 : c.r ≠ c.yv := by simp [yv]
  have h3 : c.r ≠ c.yb₁ := by simp [yb₁]
  have h4 : c.r ≠ c.yb₂ := by simp [yb₂]
  have h12 : c.ya ≠ c.yv := by simp [ya, yv]
  have h34 : c.yb₁ ≠ c.yb₂ := by simp [yb₁, yb₂]
  cases o <;> rcases vs with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, repL, repArgs, ansL, fAt, Exp.evalList,
      Exp.eval, Mem.env, Mem.write, Mem.empty, c.at_interp, c.f_interp, c.eq_interp,
      Function.update, h1, h2, h3, h4, h12, h34, h1.symm, h2.symm, h3.symm, h4.symm, h12.symm,
      h34.symm]

/-- The right side answers by `ansR`. -/
theorem repR_answer (k : List (Val S)) (o : CollRepOp) (vs : List (Val S)) :
    c.repR.answer k o vs = c.ansR (o, vs) := by
  have h34 : c.yb₁ ≠ c.yb₂ := by simp [yb₁, yb₂]
  cases o <;> rcases vs with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, repR, repArgs, ansR, Exp.evalList,
      Exp.eval, Mem.env, Mem.write, Mem.empty, c.false_interp, c.slot_interp, c.eq_interp,
      Function.update, h34, h34.symm]

/-- The left side accepts as the stateless game of `ansL` over a drawn table. -/
theorem accept_repL (B : OracleAdv (CollRepOp × List (Val S)) (List (Val S)) Bool) :
    c.repL.keyed.accept B = (statelessGame (S.dist c.T) c.ansL).accept B := by
  simp only [KeyedGame.accept, repL, keyListDist, PMF.pure_map, PMF.bind_bind, PMF.pure_bind,
    statelessGame]
  congr 2
  funext x
  congr 2
  funext u d
  rw [← c.repL_answer x d.1 d.2]
  rfl

/-- The right side accepts as the stateless game of `ansR`. -/
theorem accept_repR (B : OracleAdv (CollRepOp × List (Val S)) (List (Val S)) Bool) :
    c.repR.keyed.accept B = (statelessGame (PMF.pure ()) fun _ => c.ansR).accept B := by
  have hO : c.repR.keyed.oracle [] = fun _ q => PMF.pure (c.ansR q, ()) := by
    funext u q
    exact congrArg (fun l => PMF.pure (l, ())) (c.repR_answer [] q.1 q.2)
  change ((keyListDist ([] : List (Var × S.Ty))).bind fun k =>
      (OracleAdv.run (c.repR.keyed.oracle k) B ()).map Prod.fst) true =
    ((PMF.pure ()).bind fun _ =>
      (OracleAdv.run (fun _ q => PMF.pure (c.ansR q, ())) B ()).map Prod.fst) true
  rw [keyListDist, PMF.pure_bind, PMF.pure_bind, hO]

/-- At each query, the two sides answer differently with probability at most `P_f`. -/
theorem diffInd_rep_le (d : CollRepOp × List (Val S)) :
    ∑' x, (S.dist c.T) x * diffInd c.ansL c.ansR d x ≤ c.collP := by
  obtain ⟨o, vs⟩ := d
  cases o with
  | test =>
    refine (tsum_le_toOuterMeasure _ _ {x | c.g (c.entry x (c.slot (vs.getD 0 S.dfltVal))) =
      vs.getD 1 S.dfltVal} fun x => ?_).trans (c.entry_coll_le _ _)
    simp only [diffInd, ansL, ansR]
    by_cases h : c.g (c.entry x (c.slot (vs.getD 0 S.dfltVal))) = vs.getD 1 S.dfltVal
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ↓reduceIte, Pi.one_apply]
      split_ifs <;> simp
    · simp only [h, decide_false, ↓reduceIte, zero_le]
  | pair =>
    by_cases hs : c.slot (vs.getD 0 S.dfltVal) = c.slot (vs.getD 1 S.dfltVal)
    · have h0 : ∀ x, diffInd c.ansL c.ansR (.pair, vs) x = 0 := fun x => by
        simp only [diffInd, ansL, ansR, hs, decide_true, ↓reduceIte]
      simp [h0]
    · refine (tsum_le_toOuterMeasure _ _ {x | c.g (c.entry x (c.slot (vs.getD 0 S.dfltVal))) =
        c.g (c.entry x (c.slot (vs.getD 1 S.dfltVal)))} fun x => ?_).trans (c.pair_coll_le hs)
      have hi : ¬S.idxVal (c.slot (vs.getD 0 S.dfltVal)) = S.idxVal (c.slot (vs.getD 1 S.dfltVal)) :=
        fun h => hs (Fin.ext (by simpa using congrArg S.valIdx h))
      simp only [diffInd, ansL, ansR]
      by_cases h : c.g (c.entry x (c.slot (vs.getD 0 S.dfltVal))) =
          c.g (c.entry x (c.slot (vs.getD 1 S.dfltVal)))
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ↓reduceIte, Pi.one_apply]
        split_ifs <;> simp
      · simp only [h, hi, decide_false, ↓reduceIte, zero_le]

/-- **The bound of the collisions without the draws.** Between the keyed games of the two sides,
a `q`-query adversary has advantage at most `q · P_f`. -/
theorem advantage_collRep_le (B : OracleAdv (CollRepOp × List (Val S)) (List (Val S)) Bool)
    (q : ℕ) (hq : B.IsQueryBound q) :
    KeyedGame.advantage c.repL.keyed c.repR.keyed B ≤ q * c.collP := by
  have h := advantage_statelessGame_le (S.dist c.T) (PMF.pure ()) c.ansL c.ansR c.collP
    c.diffInd_rep_le B q hq
  rwa [KeyedGame.advantage, c.accept_repL, c.accept_repR]

/-- The side conditions of the package of the left side. -/
theorem repL_toPkgOk : c.repL.toPkgOk [.test, .pair] = true := by
  simp [Side.toPkgOk, repL, repArgs, ya, yv, yb₁, yb₂, fAt, Side.keyVars, Exp.simpleInList,
    Exp.simpleIn]

/-- The side conditions of the package of the right side. -/
theorem repR_toPkgOk : c.repR.toPkgOk [.test, .pair] = true := by
  simp [Side.toPkgOk, repR, repArgs, ya, yv, yb₁, yb₂, Side.keyVars, Exp.simpleInList,
    Exp.simpleIn]

/-- The replication parameters of the operations. -/
def repNq : CollRepOp → ParamId
  | .test => 0
  | .pair => 1

/-- The replication parameters of the operations are distinct. -/
theorem repNq_injective : Function.Injective repNq := by
  intro o o' h
  cases o <;> cases o' <;> first | rfl | cases h

/-- The argument types of the operations: an index and a value of the type of `f`, two
indices. -/
def repArgTy : CollRepOp → List S.Ty
  | .test => [S.idxTy, S.cod c.fF]
  | .pair => [S.idxTy, S.idxTy]

/-- **The collisions of `f` of replicated draws, without the draws.** The packages of the sides:
the left side draws the table `r` and answers `test(a, y)` and `pair(a, b)` by the comparisons
of `f` of its entries; the right side answers `false()` and the comparison of the slots. Its
bound at an adversary is the least number of its queries times `P_f`. -/
noncomputable def collRepEquiv : CvEquiv S :=
  CvEquiv.ofSides c.repArgTy (fun _ => [S.boolTy]) c.repL c.repR [.test, .pair]
    (fun o => by cases o <;> simp) repNq repNq_injective [] c.repL_toPkgOk c.repR_toPkgOk
    (fun B => ⨅ (q : ℕ) (_ : B.IsQueryBound q), (q : ℝ≥0∞) * c.collP)
    fun B => le_iInf₂ fun q hq => c.advantage_collRep_le B q hq

end CollRepCert

/-! ## Pairs of draws read by the context -/

/-- The operations of the collisions of the draws read by the context: an entry, and two
entries. -/
inductive CollPairOp
  /-- `val(a)`: the entry at `a`. -/
  | val
  /-- `pair(a, b)`: `f` of the entries at `a` and at `b`. -/
  | pair
  deriving DecidableEq

namespace CollRepCert

variable (c : CollRepCert S)

/-- `at(r, a)`, for the argument variable `a`. -/
def atR (a : Var) : Exp S := .app c.atF [.var c.r [], .var a []]

/-- The argument variables of the operations. -/
def pairArgs : CollPairOp → List Var
  | .val => [c.ya]
  | .pair => [c.yb₁, c.yb₂]

/-- The left side: the table `r`, `val(a) := at(r, a)` and
`pair(a, b) := eq(f(at(r, a)), f(at(r, b)))`. -/
def pairL : Side S CollPairOp where
  keys := [(c.r, c.T)]
  args := c.pairArgs
  res
    | .val => [c.atR c.ya]
    | .pair => [.app c.eqF [c.fAt c.yb₁, c.fAt c.yb₂]]

/-- The right side: the table `r`, `val(a) := at(r, a)` and `pair(a, b) := eq(slot(a), slot(b))`. -/
def pairR : Side S CollPairOp where
  keys := [(c.r, c.T)]
  args := c.pairArgs
  res
    | .val => [c.atR c.ya]
    | .pair => [.app c.eqF [.app c.slotF [.var c.yb₁ []], .app c.slotF [.var c.yb₂ []]]]

/-- The answers of the left side at the table `x`. -/
noncomputable def pansL (x : S.Car c.T) : CollPairOp × List (Val S) → List (Val S)
  | (.val, vs) => [⟨c.t, c.entry x (c.slot (vs.getD 0 S.dfltVal))⟩]
  | (.pair, vs) =>
    [S.boolVal (decide (c.g (c.entry x (c.slot (vs.getD 0 S.dfltVal))) =
      c.g (c.entry x (c.slot (vs.getD 1 S.dfltVal)))))]

/-- The answers of the right side at the table `x`. -/
noncomputable def pansR (x : S.Car c.T) : CollPairOp × List (Val S) → List (Val S)
  | (.val, vs) => [⟨c.t, c.entry x (c.slot (vs.getD 0 S.dfltVal))⟩]
  | (.pair, vs) =>
    [S.boolVal (decide (S.idxVal (c.slot (vs.getD 0 S.dfltVal)) =
      S.idxVal (c.slot (vs.getD 1 S.dfltVal))))]

/-- The left side at the table `x` answers by `pansL`. -/
theorem pairL_answer (x : S.Car c.T) (o : CollPairOp) (vs : List (Val S)) :
    c.pairL.answer [⟨c.T, x⟩] o vs = c.pansL x (o, vs) := by
  have h1 : c.r ≠ c.ya := by simp [ya]
  have h3 : c.r ≠ c.yb₁ := by simp [yb₁]
  have h4 : c.r ≠ c.yb₂ := by simp [yb₂]
  have h34 : c.yb₁ ≠ c.yb₂ := by simp [yb₁, yb₂]
  cases o <;> rcases vs with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, pairL, pairArgs, pansL, fAt, atR, Exp.evalList,
      Exp.eval, Mem.env, Mem.write, Mem.empty, c.at_interp, c.f_interp, c.eq_interp,
      Function.update, h1, h3, h4, h34, h1.symm, h3.symm, h4.symm, h34.symm]

/-- The right side at the table `x` answers by `pansR`. -/
theorem pairR_answer (x : S.Car c.T) (o : CollPairOp) (vs : List (Val S)) :
    c.pairR.answer [⟨c.T, x⟩] o vs = c.pansR x (o, vs) := by
  have h1 : c.r ≠ c.ya := by simp [ya]
  have h3 : c.r ≠ c.yb₁ := by simp [yb₁]
  have h4 : c.r ≠ c.yb₂ := by simp [yb₂]
  have h34 : c.yb₁ ≠ c.yb₂ := by simp [yb₁, yb₂]
  cases o <;> rcases vs with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, pairR, pairArgs, pansR, atR, Exp.evalList,
      Exp.eval, Mem.env, Mem.write, Mem.empty, c.at_interp, c.slot_interp, c.eq_interp,
      Function.update, h1, h34, h1.symm, h3.symm, h4.symm, h34.symm]

/-- The left side accepts as the stateless game of `pansL` over a drawn table. -/
theorem accept_pairL (B : OracleAdv (CollPairOp × List (Val S)) (List (Val S)) Bool) :
    c.pairL.keyed.accept B = (statelessGame (S.dist c.T) c.pansL).accept B := by
  simp only [KeyedGame.accept, pairL, keyListDist, PMF.pure_map, PMF.bind_bind, PMF.pure_bind,
    statelessGame]
  congr 2
  funext x
  congr 2
  funext u d
  rw [← c.pairL_answer x d.1 d.2]
  rfl

/-- The right side accepts as the stateless game of `pansR` over a drawn table. -/
theorem accept_pairR (B : OracleAdv (CollPairOp × List (Val S)) (List (Val S)) Bool) :
    c.pairR.keyed.accept B = (statelessGame (S.dist c.T) c.pansR).accept B := by
  simp only [KeyedGame.accept, pairR, keyListDist, PMF.pure_map, PMF.bind_bind, PMF.pure_bind,
    statelessGame]
  congr 2
  funext x
  congr 2
  funext u d
  rw [← c.pairR_answer x d.1 d.2]
  rfl

/-- **The pair collision event of a table**: two entries at distinct slots with equal images under
`g`. -/
def PairBad (x : S.Car c.T) : Prop :=
  ∃ i j : Fin c.n, i ≠ j ∧ c.g (c.entry x i) = c.g (c.entry x j)

/-- Outside the pair collision event the two sides answer alike. -/
theorem pansL_eq_pansR {x : S.Car c.T} (hx : ¬c.PairBad x) : c.pansL x = c.pansR x := by
  funext d
  obtain ⟨o, vs⟩ := d
  cases o with
  | val => rfl
  | pair =>
    simp only [pansL, pansR]
    by_cases hs : c.slot (vs.getD 0 S.dfltVal) = c.slot (vs.getD 1 S.dfltVal)
    · simp only [hs, decide_true]
    · have hg : ¬c.g (c.entry x (c.slot (vs.getD 0 S.dfltVal))) =
          c.g (c.entry x (c.slot (vs.getD 1 S.dfltVal))) := fun h => hx ⟨_, _, hs, h⟩
      have hi : ¬S.idxVal (c.slot (vs.getD 0 S.dfltVal)) =
          S.idxVal (c.slot (vs.getD 1 S.dfltVal)) :=
        fun h => hs (Fin.ext (by simpa using congrArg S.valIdx h))
      simp only [hg, hi, decide_false]

/-- **The probability of the pair collision event** is at most the number of pairs of slots
times `P_f`. -/
theorem pairBad_le :
    (S.dist c.T).toOuterMeasure {x | c.PairBad x} ≤ (c.n.choose 2 : ℝ≥0∞) * c.collP := by
  have hsub : {x | c.PairBad x} ⊆ ⋃ j : Fin c.n, ⋃ i ∈ Finset.Iio j,
      {x | c.g (c.entry x i) = c.g (c.entry x j)} := by
    rintro x ⟨i, j, hij, h⟩
    simp only [Set.mem_iUnion, Finset.mem_Iio]
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact ⟨j, i, h', h⟩
    · exact ⟨i, j, h', h.symm⟩
  calc (S.dist c.T).toOuterMeasure {x | c.PairBad x}
      ≤ (S.dist c.T).toOuterMeasure (⋃ j : Fin c.n, ⋃ i ∈ Finset.Iio j,
          {x | c.g (c.entry x i) = c.g (c.entry x j)}) := MeasureTheory.measure_mono hsub
    _ ≤ ∑ j : Fin c.n, (S.dist c.T).toOuterMeasure (⋃ i ∈ Finset.Iio j,
          {x | c.g (c.entry x i) = c.g (c.entry x j)}) :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ j : Fin c.n, ∑ i ∈ Finset.Iio j,
          (S.dist c.T).toOuterMeasure {x | c.g (c.entry x i) = c.g (c.entry x j)} :=
        Finset.sum_le_sum fun j _ => MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ j : Fin c.n, ∑ _i ∈ Finset.Iio j, c.collP :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i hi =>
          c.pair_coll_le (ne_of_lt (Finset.mem_Iio.1 hi))
    _ = (c.n.choose 2 : ℝ≥0∞) * c.collP := by
        simp only [Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
        rw [← Finset.sum_mul]
        congr 1
        have h : ∑ j : Fin c.n, ((j : ℕ) : ℝ≥0∞) = ((∑ j : Fin c.n, (j : ℕ) : ℕ) : ℝ≥0∞) := by
          push_cast
          rfl
        rw [h, Fin.sum_univ_eq_sum_range (fun i => i) c.n, Finset.sum_range_id,
          Nat.choose_two_right]

/-- **The bound of the pairs of draws read by the context.** Between the keyed games of the two
sides, every adversary has advantage at most `C(n, 2) · P_f`. -/
theorem advantage_collPair_le (B : OracleAdv (CollPairOp × List (Val S)) (List (Val S)) Bool) :
    KeyedGame.advantage c.pairL.keyed c.pairR.keyed B ≤ (c.n.choose 2 : ℝ≥0∞) * c.collP := by
  classical
  have h := advantage_statelessGame_le_bad (S.dist c.T) c.pansL c.pansR c.PairBad
    (fun x hx => c.pansL_eq_pansR hx) B
  rw [KeyedGame.advantage, c.accept_pairL, c.accept_pairR]
  refine h.trans (le_of_eq_of_le ?_ c.pairBad_le)
  rw [PMF.toOuterMeasure_apply]
  exact tsum_congr fun x => by by_cases hx : c.PairBad x <;> simp [hx]

/-- The side conditions of the package of the left side. -/
theorem pairL_toPkgOk : c.pairL.toPkgOk [.val, .pair] = true := by
  simp [Side.toPkgOk, pairL, pairArgs, ya, yb₁, yb₂, fAt, atR, Side.keyVars, Exp.simpleInList,
    Exp.simpleIn]

/-- The side conditions of the package of the right side. -/
theorem pairR_toPkgOk : c.pairR.toPkgOk [.val, .pair] = true := by
  simp [Side.toPkgOk, pairR, pairArgs, ya, yb₁, yb₂, atR, Side.keyVars, Exp.simpleInList,
    Exp.simpleIn]

/-- The replication parameters of the operations. -/
def pairNq : CollPairOp → ParamId
  | .val => 0
  | .pair => 1

/-- The replication parameters of the operations are distinct. -/
theorem pairNq_injective : Function.Injective pairNq := by
  intro o o' h
  cases o <;> cases o' <;> first | rfl | cases h

/-- The result types of the operations: an entry, a Boolean. -/
def pairResTy : CollPairOp → List S.Ty
  | .val => [c.t]
  | .pair => [S.boolTy]

/-- **The collisions of `f` of replicated draws read by the context.** The packages of the sides:
both draw the table `r` and answer `val(a)` by its entry at `a`; the left side answers
`pair(a, b)` by the comparison of `f` of the entries at `a` and `b`, the right side by the
comparison of their slots. Its bound is `C(n, 2) · P_f` at every adversary. -/
noncomputable def collPairEquiv : CvEquiv S :=
  CvEquiv.ofSides (fun o => match o with | .val => [S.idxTy] | .pair => [S.idxTy, S.idxTy])
    c.pairResTy c.pairL c.pairR [.val, .pair] (fun o => by cases o <;> simp) pairNq
    pairNq_injective [] c.pairL_toPkgOk c.pairR_toPkgOk
    (fun _ => (c.n.choose 2 : ℝ≥0∞) * c.collP) fun B => c.advantage_collPair_le B

end CollRepCert

/-! ## Contexts and passes -/

section Ctx

variable {Imp' : ImpSig S} {I : CvIface}

mutual

/-- A body with each assignment `z <- M` whose term the matcher `mt` sends to an operation and its
argument terms turned into the call `z <- call o(M̃)`. -/
def Body.assignCalls (mt : Exp S → Option (Imp'.Op × List (Exp S))) :
    Body S (ImpSig.empty S) → Body S Imp'
  | .ret ms n => .ret ms n
  | .yield => .yield
  | .abort e => .abort e
  | .sample x t k => .sample x t (Body.assignCalls mt k)
  | .assign x m k =>
    match mt m with
    | some oa => .call [x] oa.1 oa.2 (Body.assignCalls mt k)
    | none => .assign x m (Body.assignCalls mt k)
  | .letPat p m k₁ k₂ => .letPat p m (Body.assignCalls mt k₁) (Body.assignCalls mt k₂)
  | .setCell cl m k => .setCell cl m (Body.assignCalls mt k)
  | .ite b k₁ k₂ => .ite b (Body.assignCalls mt k₁) (Body.assignCalls mt k₂)
  | .find bs k => .find (Branches.assignCalls mt bs) (Body.assignCalls mt k)
  | .event e ms k => .event e ms (Body.assignCalls mt k)
  | .insert t ms k => .insert t ms (Body.assignCalls mt k)
  | .get t ps b k₁ k₂ => .get t ps b (Body.assignCalls mt k₁) (Body.assignCalls mt k₂)
  | .call _ q _ _ => nomatch q
  | .hybrid i n b₁ b₀ => .hybrid i n (Body.assignCalls mt b₁) (Body.assignCalls mt b₀)

/-- `Body.assignCalls` on the branches of a `find`. -/
def Branches.assignCalls (mt : Exp S → Option (Imp'.Op × List (Exp S))) :
    Branches S (ImpSig.empty S) → Branches S Imp'
  | .nil => .nil
  | .cons us defd b k rest =>
    .cons us defd b (Body.assignCalls mt k) (Branches.assignCalls mt rest)

end

/-- `Body.assignCalls` on the bodies of an oracle set. -/
def OSet.assignCalls (mt : Exp S → Option (Imp'.Op × List (Exp S))) :
    OSet S (ImpSig.empty S) I → OSet S Imp' I
  | .nil => .nil
  | .par Q₁ Q₂ => .par (OSet.assignCalls mt Q₁) (OSet.assignCalls mt Q₂)
  | .repl i n Q => .repl i n (OSet.assignCalls mt Q)
  | .decl o xs b g => .decl o xs (Body.assignCalls mt b) g

/-- **The context of a game for a stateless equivalence whose key is the first draw of the first
activation**: that draw removed, and each assignment whose term the matcher sends to an operation
turned into its call. The `crypto` step at the context checks that the key occurs nowhere else and
that plugging the left side gives the game back. -/
def assignCtx (E : CvEquiv S) (mt : Exp S → Option (E.Op × List (Exp S))) (G : Game S I) :
    CryptoCtx S E I where
  init := G.init.tail
  cells := G.cells
  oracles := OSet.assignCalls (Imp' := E.imp) mt G.oracles
  sites := G.sites.map fun e => (e.1, OSet.assignCalls (Imp' := E.imp) mt e.2)

end Ctx

namespace CollRepCert

variable (c : CollRepCert S) {I : CvIface}

/-- The index term `A` of `f(at(r[], A))`. -/
def fAtArg? : Exp S → Option (Exp S)
  | .app f [.app a [.var x [], A]] => if f = c.fF ∧ a = c.atF ∧ x = c.r then some A else none
  | _ => none

/-- The index term `A` of `at(r[], A)`. -/
def atArg? : Exp S → Option (Exp S)
  | .app a [.var x [], A] => if a = c.atF ∧ x = c.r then some A else none
  | _ => none

/-- The index terms `A`, `B` of `eq(f(at(r[], A)), f(at(r[], B)))`. -/
def pairArg? : Exp S → Option (Exp S × Exp S)
  | .app e [M, N] =>
    if e = c.eqF then
      match c.fAtArg? M, c.fAtArg? N with
      | some A, some B => some (A, B)
      | _, _ => none
    else none
  | _ => none

/-- The index term `A` and the compared term `N` of `eq(f(at(r[], A)), N)`. -/
def testArg? : Exp S → Option (Exp S × Exp S)
  | .app e [M, N] => if e = c.eqF then (c.fAtArg? M).map fun A => (A, N) else none
  | _ => none

/-- The matcher of the collisions without the draws: a pair, else a test. -/
def repMatch (m : Exp S) : Option (CollRepOp × List (Exp S)) :=
  match c.pairArg? m with
  | some ab => some (.pair, [ab.1, ab.2])
  | none => (c.testArg? m).map fun an => (.test, [an.1, an.2])

/-- The matcher of the collisions of the draws read by the context: a pair, else a read of the
table. -/
def pairMatch (m : Exp S) : Option (CollPairOp × List (Exp S)) :=
  match c.pairArg? m with
  | some ab => some (.pair, [ab.1, ab.2])
  | none => (c.atArg? m).map fun a => (.val, [a])

/-- **CryptoVerif's elimination of collisions of `f` of replicated draws, with the draws read only
by the tests.** The table `r` is the first draw of the first activation; each test
`z <- eq(f(at(r[], A)), N)` becomes `z <- false()` and each test
`z <- eq(f(at(r[], A)), f(at(r[], B)))` becomes `z <- eq(slot(A), slot(B))`, and the draw of `r`
is removed. -/
noncomputable def simplifyCollRep (G : Game S I) : Option (Game S I) :=
  crypto c.collRepEquiv (assignCtx c.collRepEquiv c.repMatch G) G

/-- **CryptoVerif's elimination of collisions of `f` of replicated draws read by the context.**
Each test `z <- eq(f(at(r[], A)), f(at(r[], B)))` becomes `z <- eq(slot(A), slot(B))`; the reads
`z <- at(r[], A)` of the table stay. -/
noncomputable def simplifyCollPair (G : Game S I) : Option (Game S I) :=
  crypto c.collPairEquiv (assignCtx c.collPairEquiv c.pairMatch G) G

/-- **Soundness of `simplifyCollRep`.** If the reduction of every environment against the protocol
of the context asks at most `m ζ Z` tests, the game realizes its collision elimination with bound
`m ζ Z · P_f`. -/
theorem simplifyCollRep_sound (ρ : ParamVal) (enc : ExportEnc S I) [Finite I.Orc]
    {G G' : Game S I} (h : c.simplifyCollRep G = some G')
    (m : (ζ : Type) → Env (Strat ζ (CvCall I) (CvOut I)) ζ → ℕ)
    (hm : ∀ ζ Z, (((assignCtx c.collRepEquiv c.repMatch G).den ρ enc).prot.reduction Z).IsQueryBound
      (m ζ Z)) :
    Indist (G.game ρ enc).sys (G'.game ρ enc).sys fun ζ Z => (m ζ Z : ℝ≥0∞) * c.collP :=
  have : Fintype I.Orc := Fintype.ofFinite I.Orc
  fun ζ => (crypto_sound ρ enc h ζ).mono fun Z =>
    iInf₂_le (f := fun (q : ℕ) (_ : _) => (q : ℝ≥0∞) * c.collP) (m ζ Z) (hm ζ Z)

/-- **Soundness of `simplifyCollPair`.** The game realizes its collision elimination with bound
`C(n, 2) · P_f`. -/
theorem simplifyCollPair_sound (ρ : ParamVal) (enc : ExportEnc S I) [Finite I.Orc]
    {G G' : Game S I} (h : c.simplifyCollPair G = some G') :
    Indist (G.game ρ enc).sys (G'.game ρ enc).sys
      fun _ _ => (c.n.choose 2 : ℝ≥0∞) * c.collP :=
  have : Fintype I.Orc := Fintype.ofFinite I.Orc
  crypto_sound ρ enc h

end CollRepCert

end CatCrypt.GameLang

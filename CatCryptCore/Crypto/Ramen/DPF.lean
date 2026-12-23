/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Assumptions.OWF
public import CatCryptCore.Crypto.HybridArgument
public import CatCryptCore.Tactics.BindSwap
public import CatCryptCore.Tactics.VC
public import CatCryptCore.Tactics.AutoMetrics

/-!
# Distributed point function from a length-doubling PRG

The tree construction of Boyle-Gilboa-Ishai (CCS 2016, "Function Secret Sharing:
Improvements and Extensions", Fig. 1) over a PRG `G : S → S × Bool × S × Bool` and a
conversion PRG `Convert : S → Out`.

The domain is the set of bit strings of a fixed length `n` (lists of `Bool`, read from
the root: `false` is the left child). Seeds live in an additive group `S`; the XOR of
the paper is the group operation of `S` (for `S = (ZMod 2)^λ` the two coincide), and the
seed correction of a level is `s₀^Lose - s₁^Lose` or its negative, according to which
party carries control bit `1`. Control bits are `Bool` under `xor`.

## Main definitions

* `gen P α β s₀ s₁` — the two keys for the point function `α ↦ β`, from root seeds.
* `eval P b k x` — party `b`'s output share at `x`.
* `realKey P b α β` — party `b`'s key, root seeds uniform.
* `simKey n` — the simulated key: uniform root seed, uniform correction words.
* `levelRed`, `leafRed` — the PRG distinguishers of the hybrid argument.

## Main results

* `eval_add_eval` — correctness: `eval 0 k₀ x + eval 1 k₁ x` is `β` at `α` and `0`
  elsewhere, for every pair of root seeds.
* `realKey_advantage_le` — key privacy: for every distinguisher `D`, the advantage
  between party `b`'s key and `simKey` is at most the sum over the tree levels of
  `PRG_Advantage P.prg (levelRedAt P b α β D i)` plus
  `PRG_Advantage P.conv (leafRed P b α β D)`; statistical term `0`.
* `realKey_indist` — two-input form: party `b`'s keys for `(α₀, β₀)` and `(α₁, β₁)`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Ramen.DPF

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open scoped ENNReal

/-! ## Construction -/

/-- PRG expansion of a seed: left seed, left control bit, right seed, right control bit. -/
abbrev Expansion (S : Type) := S × Bool × S × Bool

/-- Correction word of one tree level: seed correction, left and right control-bit
    corrections. -/
abbrev CW (S : Type) := S × Bool × Bool

/-- Key of one party: root seed, the correction words of the levels, output correction. -/
abbrev Key (S Out : Type) := S × List (CW S) × Out

/-- DPF parameters: the length-doubling PRG of the tree and the conversion PRG of the
    leaves. -/
structure Params (S Out : Type) where
  /-- Tree PRG: a seed to two child seeds and two control bits. -/
  prg : PRGDef S (Expansion S)
  /-- Leaf conversion of a seed to an output-group element. -/
  conv : PRGDef S Out

variable {S Out : Type} [AddCommGroup S] [AddCommGroup Out]

/-- Ordering of party `b`'s value and the other party's value as (party 0, party 1). -/
def arrange {γ : Type} (b : Bool) (mine other : γ) : γ × γ :=
  if b then (other, mine) else (mine, other)

/-- One tree step: from the expansion `e` of the current seed, the control bit `t`, the
    correction word `cw` and the path bit `x`, the child seed and control bit. -/
def step (cw : CW S) (e : Expansion S) (t x : Bool) : S × Bool :=
  if x then (e.2.2.1 + (if t then cw.1 else 0), xor e.2.2.2 (t && cw.2.2))
  else (e.1 + (if t then cw.1 else 0), xor e.2.1 (t && cw.2.1))

/-- One evaluation step on a state (seed, control bit). -/
def evalStep (P : Params S Out) (cw : CW S) (st : S × Bool) (x : Bool) : S × Bool :=
  step cw (P.prg.stretch st.1) st.2 x

/-- Correction word of a level with path bit `a`, from the expansions `e₀ e₁` of the two
    parties, where `t₁` is party 1's control bit. -/
def cwOf (a t₁ : Bool) (e₀ e₁ : Expansion S) : CW S :=
  (if a then (if t₁ then e₀.1 - e₁.1 else e₁.1 - e₀.1)
    else (if t₁ then e₀.2.2.1 - e₁.2.2.1 else e₁.2.2.1 - e₀.2.2.1),
   xor (xor e₀.2.1 e₁.2.1) (!a),
   xor (xor e₀.2.2.2 e₁.2.2.2) a)

/-- The level correction words along the path `α`, with the final states of both
    parties. -/
def genLevels (P : Params S Out) :
    List Bool → S × Bool → S × Bool → List (CW S) × (S × Bool) × (S × Bool)
  | [], p₀, p₁ => ([], p₀, p₁)
  | a :: α, p₀, p₁ =>
    let cw := cwOf a p₁.2 (P.prg.stretch p₀.1) (P.prg.stretch p₁.1)
    let r := genLevels P α (evalStep P cw p₀ a) (evalStep P cw p₁ a)
    (cw :: r.1, r.2)

/-- Output correction word from the final states `p₀ p₁` and the payload `β`. -/
def lastCW (P : Params S Out) (β : Out) (p₀ p₁ : S × Bool) : Out :=
  if p₁.2 then -(β - P.conv.stretch p₀.1 + P.conv.stretch p₁.1)
  else β - P.conv.stretch p₀.1 + P.conv.stretch p₁.1

/-- Key generation for the point function `α ↦ β` from the root seeds `s₀ s₁`
    (control bits `0` and `1`). -/
def gen (P : Params S Out) (α : List Bool) (β : Out) (s₀ s₁ : S) : Key S Out × Key S Out :=
  let r := genLevels P α (s₀, false) (s₁, true)
  let w := lastCW P β r.2.1 r.2.2
  ((s₀, r.1, w), (s₁, r.1, w))

/-- Evaluation of the levels along `x` from a state. -/
def evalLevels (P : Params S Out) : List (CW S) → List Bool → S × Bool → S × Bool
  | cw :: cws, x :: xs, st => evalLevels P cws xs (evalStep P cw st x)
  | _, _, st => st

/-- Party `b`'s output share at `x`. -/
def eval (P : Params S Out) (b : Bool) (k : Key S Out) (x : List Bool) : Out :=
  let st := evalLevels P k.2.1 x (k.1, b)
  let y := P.conv.stretch st.1 + (if st.2 then k.2.2 else 0)
  if b then -y else y

/-! ## Correctness -/

/-- Off the path, both parties reach the same child. -/
theorem step_lose_eq (cw : CW S) (a t₀ : Bool) (e₀ e₁ : Expansion S)
    (hcw : cw = cwOf a (!t₀) e₀ e₁) :
    step cw e₀ t₀ (!a) = step cw e₁ (!t₀) (!a) := by
  subst hcw
  obtain ⟨l₀, u₀, r₀, v₀⟩ := e₀
  obtain ⟨l₁, u₁, r₁, v₁⟩ := e₁
  cases a <;> cases t₀ <;> simp [step, cwOf] <;> cases u₀ <;> cases u₁ <;> cases v₀ <;>
    cases v₁ <;> simp

/-- On the path, the children's control bits differ. -/
theorem step_keep_ctrl (cw : CW S) (a t₀ : Bool) (e₀ e₁ : Expansion S)
    (hcw : cw = cwOf a (!t₀) e₀ e₁) :
    (step cw e₁ (!t₀) a).2 = !(step cw e₀ t₀ a).2 := by
  subst hcw
  obtain ⟨l₀, u₀, r₀, v₀⟩ := e₀
  obtain ⟨l₁, u₁, r₁, v₁⟩ := e₁
  cases a <;> cases t₀ <;> cases u₀ <;> cases u₁ <;> cases v₀ <;> cases v₁ <;>
    simp [step, cwOf]

omit [AddCommGroup Out] in
/-- Along its own path, evaluation reproduces the states of key generation. -/
theorem evalLevels_genLevels (P : Params S Out) (α : List Bool) (p₀ p₁ : S × Bool) :
    evalLevels P (genLevels P α p₀ p₁).1 α p₀ = (genLevels P α p₀ p₁).2.1 ∧
    evalLevels P (genLevels P α p₀ p₁).1 α p₁ = (genLevels P α p₀ p₁).2.2 := by
  induction α generalizing p₀ p₁ with
  | nil => exact ⟨rfl, rfl⟩
  | cons a α ih => exact ih _ _

omit [AddCommGroup Out] in
/-- Key generation keeps the control bits of the two parties distinct. -/
theorem genLevels_ctrl (P : Params S Out) (α : List Bool) (p₀ p₁ : S × Bool)
    (h : p₁.2 = !p₀.2) :
    (genLevels P α p₀ p₁).2.2.2 = !(genLevels P α p₀ p₁).2.1.2 := by
  induction α generalizing p₀ p₁ with
  | nil => exact h
  | cons a α ih =>
    apply ih
    obtain ⟨s₀, t₀⟩ := p₀
    obtain ⟨s₁, t₁⟩ := p₁
    simp only at h
    subst h
    exact step_keep_ctrl _ a t₀ _ _ rfl

omit [AddCommGroup Out] in
/-- Off the path, evaluation of the two keys ends in the same state. -/
theorem evalLevels_genLevels_off (P : Params S Out) (α x : List Bool) (p₀ p₁ : S × Bool)
    (h : p₁.2 = !p₀.2) (hx : x.length = α.length) (hne : x ≠ α) :
    evalLevels P (genLevels P α p₀ p₁).1 x p₀ = evalLevels P (genLevels P α p₀ p₁).1 x p₁ := by
  induction α generalizing x p₀ p₁ with
  | nil => simp_all
  | cons a α ih =>
    obtain ⟨s₀, t₀⟩ := p₀
    obtain ⟨s₁, t₁⟩ := p₁
    simp only at h
    subst h
    cases x with
    | nil => simp at hx
    | cons y xs =>
      simp only [genLevels, evalLevels]
      by_cases hy : y = a
      · subst hy
        exact ih xs _ _ (step_keep_ctrl _ y t₀ _ _ rfl) (by simpa using hx)
          (by simpa using hne)
      · have hy' : y = !a := by cases y <;> cases a <;> simp_all
        subst hy'
        have := step_lose_eq (cwOf a (!t₀) (P.prg.stretch s₀) (P.prg.stretch s₁)) a t₀
          (P.prg.stretch s₀) (P.prg.stretch s₁) rfl
        simp only [evalStep, this]

/-- **DPF correctness.** For all root seeds, the two output shares sum to `β` at `α` and
    to `0` at every other point of the domain. -/
theorem eval_add_eval (P : Params S Out) (α x : List Bool) (hx : x.length = α.length)
    (β : Out) (s₀ s₁ : S) :
    eval P false (gen P α β s₀ s₁).1 x + eval P true (gen P α β s₀ s₁).2 x =
      if x = α then β else 0 := by
  have hc := genLevels_ctrl P α (s₀, false) (s₁, true) rfl
  by_cases hxa : x = α
  · subst hxa
    obtain ⟨h₀, h₁⟩ := evalLevels_genLevels P x (s₀, false) (s₁, true)
    simp only [eval, gen, h₀, h₁, lastCW, ite_true]
    generalize (genLevels P x (s₀, false) (s₁, true)).2.1 = q₀ at hc ⊢
    generalize (genLevels P x (s₀, false) (s₁, true)).2.2 = q₁ at hc ⊢
    obtain ⟨u₀, c₀⟩ := q₀
    obtain ⟨u₁, c₁⟩ := q₁
    simp only at hc
    subst hc
    cases c₀ <;> simp
    abel
  · have hoff := evalLevels_genLevels_off P α x (s₀, false) (s₁, true) rfl hx hxa
    simp only [eval, gen, hoff, hxa, ite_false, Bool.false_eq_true, ite_true]
    exact add_neg_cancel _

/-! ## Key privacy -/

section Privacy

variable [Fintype S] [Nonempty S] [Fintype Out] [Nonempty Out]

/-- Party `b`'s key for the point function `α ↦ β`, root seeds uniform. -/
noncomputable def realKey (P : Params S Out) (b : Bool) (α : List Bool) (β : Out) :
    SPComp (Key S Out) :=
  SPComp.bind (SPComp.sample S) fun s₀ =>
  SPComp.bind (SPComp.sample S) fun s₁ =>
  SPComp.pure (if b then (gen P α β s₀ s₁).2 else (gen P α β s₀ s₁).1)

/-- `n` independent uniform correction words. -/
noncomputable def sampleCWs : ℕ → SPComp (List (CW S))
  | 0 => SPComp.pure []
  | n + 1 => SPComp.bind (SPComp.sample (CW S)) fun c =>
      SPComp.bind (sampleCWs n) fun cs => SPComp.pure (c :: cs)

/-- The simulated key of depth `n`: uniform root seed, `n` uniform correction words and a
    uniform output correction word. -/
noncomputable def simKey (n : ℕ) : SPComp (Key S Out) :=
  SPComp.bind (SPComp.sample S) fun s =>
  SPComp.bind (sampleCWs n) fun cws =>
  SPComp.bind (SPComp.sample Out) fun w => SPComp.pure (s, cws, w)

/-- The levels `u` with uniform correction words, together with party `b`'s state after
    them. -/
noncomputable def simPrefix (P : Params S Out) :
    List Bool → S × Bool → SPComp (List (CW S) × (S × Bool))
  | [], st => SPComp.pure ([], st)
  | a :: u, st => SPComp.bind (SPComp.sample (CW S)) fun c =>
      SPComp.bind (simPrefix P u (evalStep P c st a)) fun r => SPComp.pure (c :: r.1, r.2)

/-- Hybrid at the split `u ++ v` of the path: the levels `u` carry uniform correction
    words; at the start of `v` the other party's seed is uniform and the levels `v` and the
    output correction word follow key generation. -/
noncomputable def hyb (P : Params S Out) (b : Bool) (u v : List Bool) (β : Out) :
    SPComp (Key S Out) :=
  SPComp.bind (SPComp.sample S) fun sb =>
  SPComp.bind (simPrefix P u (sb, b)) fun pre =>
  SPComp.bind (SPComp.sample S) fun s' =>
  let p := arrange b pre.2 (s', !pre.2.2)
  let r := genLevels P v p.1 p.2
  SPComp.pure (sb, pre.1 ++ r.1, lastCW P β r.2.1 r.2.2)

/-- Correction word of a level from party `b`'s expansion `eb` and control bit `t` and the
    other party's expansion `y`. -/
def levelCW (b a t : Bool) (eb y : Expansion S) : CW S :=
  cwOf a (arrange b t (!t)).2 (arrange b eb y).1 (arrange b eb y).2

/-- The other party's expansion `y` to the correction word and the other party's child
    seed. -/
def otherMap (b a t : Bool) (eb y : Expansion S) : CW S × S :=
  (levelCW b a t eb y, (step (levelCW b a t eb y) y (!t) a).1)

/-- The PRG distinguisher of the level after `u` with path bit `a`: the challenge `y` is
    the other party's expansion at that level. -/
noncomputable def levelRed (P : Params S Out) (b : Bool) (u : List Bool) (a : Bool)
    (v : List Bool) (β : Out) (D : Key S Out → SPComp Bool) (y : Expansion S) :
    SPComp Bool :=
  SPComp.bind (SPComp.sample S) fun sb =>
  SPComp.bind (simPrefix P u (sb, b)) fun pre =>
  let eb := P.prg.stretch pre.2.1
  let cw := levelCW b a pre.2.2 eb y
  let p := arrange b (step cw eb pre.2.2 a) (step cw y (!pre.2.2) a)
  let r := genLevels P v p.1 p.2
  D (sb, pre.1 ++ cw :: r.1, lastCW P β r.2.1 r.2.2)

/-- The conversion-PRG distinguisher at the leaves: the challenge `z` is the conversion of
    the other party's final seed. -/
noncomputable def leafRed (P : Params S Out) (b : Bool) (α : List Bool) (β : Out)
    (D : Key S Out → SPComp Bool) (z : Out) : SPComp Bool :=
  SPComp.bind (SPComp.sample S) fun sb =>
  SPComp.bind (simPrefix P α (sb, b)) fun pre =>
  let cs := arrange b (P.conv.stretch pre.2.1) z
  let t₁ := (arrange b pre.2.2 (!pre.2.2)).2
  D (sb, pre.1, if t₁ then -(β - cs.1 + cs.2) else β - cs.1 + cs.2)

/-- The PRG distinguisher of level `i` of the path `α`. -/
noncomputable def levelRedAt (P : Params S Out) (b : Bool) (α : List Bool) (β : Out)
    (D : Key S Out → SPComp Bool) (i : ℕ) : Expansion S → SPComp Bool :=
  levelRed P b (α.take i) (α.getD i false) (α.drop (i + 1)) β D

/-- Key-privacy bound of distinguisher `D` against party `b`'s key for `α ↦ β`: the PRG
    advantages of the level distinguishers and of the leaf distinguisher. -/
noncomputable def keyPrivacyBound (P : Params S Out) (b : Bool) (α : List Bool) (β : Out)
    (D : Key S Out → SPComp Bool) : ℝ≥0∞ :=
  (∑ i ∈ Finset.range α.length, PRG_Advantage P.prg (levelRedAt P b α β D i)) +
    PRG_Advantage P.conv (leafRed P b α β D)

omit [Fintype Out] [Nonempty Out] in
/-- Party `b`'s key does not touch the heap. -/
theorem realKey_isPure (P : Params S Out) (b : Bool) (α : List Bool) (β : Out) :
    SPComp.IsPure (realKey P b α β) := by
  ssprove_ispure [realKey]

omit [AddCommGroup S] [AddCommGroup Out] [Fintype Out] [Nonempty Out] in
/-- Uniform correction words do not touch the heap. -/
theorem sampleCWs_isPure (n : ℕ) : SPComp.IsPure (sampleCWs (S := S) n) := by
  induction n with
  | zero => exact SPComp.pure_isPure _
  | succ n ih => ssprove_ispure [sampleCWs]

omit [AddCommGroup S] [AddCommGroup Out] in
/-- The simulated key does not touch the heap. -/
theorem simKey_isPure (n : ℕ) : SPComp.IsPure (simKey (S := S) (Out := Out) n) := by
  have := sampleCWs_isPure (S := S) n; ssprove_ispure [simKey]

/-! ### Distributional lemmas -/

omit [AddCommGroup S] [AddCommGroup Out] [Fintype S] [Nonempty S] [Fintype Out]
  [Nonempty Out] in
/-- A uniform sample pushed through a bijection onto a product is two independent uniform
    samples. -/
theorem sample_bind_equiv_prod {E A B γ : Type} [Fintype E] [Nonempty E] [Fintype A]
    [Fintype B] [Nonempty A] [Nonempty B] (e : E ≃ A × B) (K : A → B → SPComp γ) :
    SPComp.bind (SPComp.sample E) (fun y => K (e y).1 (e y).2) =
      SPComp.bind (SPComp.sample A) fun a => SPComp.bind (SPComp.sample B) fun b' => K a b' := by
  rw [SPComp.sample_bind_equiv e (fun p => K p.1 p.2), SPComp.sample_prod_eq]
  simp only [SPComp.bind_assoc, SPComp.pure_bind]

omit [AddCommGroup Out] [Fintype Out] [Nonempty Out] in
/-- The correction words of `simPrefix` are uniform and independent of the state. -/
theorem simPrefix_bind_fst (P : Params S Out) {γ : Type} (u : List Bool) (st : S × Bool)
    (k : List (CW S) → SPComp γ) :
    SPComp.bind (simPrefix P u st) (fun r => k r.1) =
      SPComp.bind (sampleCWs u.length) k := by
  induction u generalizing st k with
  | nil => simp [simPrefix, sampleCWs]
  | cons a u ih =>
    simp only [simPrefix, sampleCWs, List.length_cons, SPComp.bind_assoc, SPComp.pure_bind]
    congr 1
    funext c
    exact ih _ (fun cs => k (c :: cs))

omit [AddCommGroup Out] [Fintype Out] [Nonempty Out] in
/-- `simPrefix` along `u ++ [a]` is `simPrefix` along `u` followed by one uniform level. -/
theorem simPrefix_append (P : Params S Out) (u : List Bool) (a : Bool) (st : S × Bool) :
    simPrefix P (u ++ [a]) st =
      SPComp.bind (simPrefix P u st) fun r =>
      SPComp.bind (SPComp.sample (CW S)) fun c =>
      SPComp.pure (r.1 ++ [c], evalStep P c r.2 a) := by
  induction u generalizing st with
  | nil => simp [simPrefix]
  | cons a' u ih =>
    simp only [List.cons_append, simPrefix, ih, SPComp.bind_assoc, SPComp.pure_bind]

omit [Fintype S] [Nonempty S] [Fintype Out] [Nonempty Out] [AddCommGroup Out] in
/-- The other party's expansion is determined by the correction word and its child seed. -/
theorem otherMap_injective (b a t : Bool) (eb : Expansion S) :
    Function.Injective (otherMap b a t eb) := by
  rintro ⟨l, u, r, v⟩ ⟨l', u', r', v'⟩ h
  cases b <;> cases a <;> cases t <;>
    simp [otherMap, levelCW, cwOf, arrange, step] at h ⊢ <;> grind

/-- `otherMap` as a bijection. -/
noncomputable def otherEquiv (b a t : Bool) (eb : Expansion S) : Expansion S ≃ CW S × S :=
  Equiv.ofBijective (otherMap b a t eb)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨otherMap_injective b a t eb, by simp [Fintype.card_prod]; ring⟩)

omit [Fintype S] [Nonempty S] [Fintype Out] [Nonempty Out] [AddCommGroup Out] in
/-- The other party's child control bit is the complement of party `b`'s. -/
theorem step_other_ctrl (b a t : Bool) (eb y : Expansion S) :
    (step (levelCW b a t eb y) y (!t) a).2 = !(step (levelCW b a t eb y) eb t a).2 := by
  cases b
  · exact step_keep_ctrl _ a t eb y rfl
  · have h := step_keep_ctrl (levelCW true a t eb y) a (!t) y eb
      (by simp [levelCW, arrange])
    rw [Bool.not_not] at h
    rw [h, Bool.not_not]

/-! ### Hops -/

omit [Fintype Out] [Nonempty Out] in
/-- Party `b`'s key is the hybrid with no uniform level. -/
theorem realKey_eq_hyb (P : Params S Out) (b : Bool) (α : List Bool) (β : Out) :
    realKey P b α β = hyb P b [] α β := by
  cases b
  · simp [realKey, hyb, simPrefix, gen, arrange]
  · simp only [realKey, hyb, simPrefix, gen, arrange, SPComp.pure_bind, ite_true, List.nil_append,
      Bool.not_true]
    bind_swap_nf

omit [Fintype Out] [Nonempty Out] in
/-- On the real PRG game, the level distinguisher runs `D` on the hybrid before the
    level. -/
theorem hop_real (P : Params S Out) (b : Bool) (u : List Bool) (a : Bool) (v : List Bool)
    (β : Out) (D : Key S Out → SPComp Bool) :
    SPComp.bind (prg_real P.prg) (levelRed P b u a v β D) =
      SPComp.bind (hyb P b u (a :: v) β) D := by
  simp only [prg_real, hyb, levelRed, SPComp.monad_bind_eq, SPComp.bind_assoc,
    SPComp.pure_bind]
  rw [SPComp.isPure_bind_comm_left (SPComp.sample S) (SPComp.sample S) _
    (SPComp.sample_isPure S)]
  congr 1
  funext sb
  rw [SPComp.isPure_bind_comm_left (SPComp.sample S) (simPrefix P u (sb, b)) _
    (SPComp.sample_isPure S)]
  congr 1
  funext pre
  congr 1
  funext s'
  cases b <;> rfl

omit [Fintype Out] [Nonempty Out] in
/-- On the ideal PRG game, the level distinguisher runs `D` on the hybrid after the
    level: a uniform expansion of the other party makes the correction word and the other
    party's child seed uniform and independent. -/
theorem hop_ideal (P : Params S Out) (b : Bool) (u : List Bool) (a : Bool) (v : List Bool)
    (β : Out) (D : Key S Out → SPComp Bool) :
    SPComp.bind (prg_ideal (Output := Expansion S)) (levelRed P b u a v β D) =
      SPComp.bind (hyb P b (u ++ [a]) v β) D := by
  show SPComp.bind (SPComp.sample (Expansion S)) (fun y => levelRed P b u a v β D y) = _
  simp only [hyb, levelRed, simPrefix_append, SPComp.bind_assoc, SPComp.pure_bind]
  rw [SPComp.isPure_bind_comm_left (SPComp.sample (Expansion S)) (SPComp.sample S) _
    (SPComp.sample_isPure _)]
  congr 1
  funext sb
  rw [SPComp.isPure_bind_comm_left (SPComp.sample (Expansion S)) (simPrefix P u (sb, b)) _
    (SPComp.sample_isPure _)]
  congr 1
  funext pre
  refine Eq.trans ?_ (sample_bind_equiv_prod (otherEquiv b a pre.2.2 (P.prg.stretch pre.2.1)) _)
  congr 1
  funext y
  simp only [otherEquiv, Equiv.ofBijective_apply, otherMap, evalStep]
  rw [show (step (levelCW b a pre.2.2 (P.prg.stretch pre.2.1) y) y (!pre.2.2) a) =
      ((step (levelCW b a pre.2.2 (P.prg.stretch pre.2.1) y) y (!pre.2.2) a).1,
        !(step (levelCW b a pre.2.2 (P.prg.stretch pre.2.1) y) (P.prg.stretch pre.2.1)
          pre.2.2 a).2) from
      Prod.ext rfl (step_other_ctrl b a pre.2.2 _ y)]
  simp

omit [Fintype Out] [Nonempty Out] in
/-- On the real conversion-PRG game, the leaf distinguisher runs `D` on the last hybrid. -/
theorem leaf_real (P : Params S Out) (b : Bool) (α : List Bool) (β : Out)
    (D : Key S Out → SPComp Bool) :
    SPComp.bind (prg_real P.conv) (leafRed P b α β D) =
      SPComp.bind (hyb P b α [] β) D := by
  simp only [prg_real, hyb, leafRed, SPComp.monad_bind_eq, SPComp.bind_assoc,
    SPComp.pure_bind]
  rw [SPComp.isPure_bind_comm_left (SPComp.sample S) (SPComp.sample S) _
    (SPComp.sample_isPure S)]
  congr 1
  funext sb
  rw [SPComp.isPure_bind_comm_left (SPComp.sample S) (simPrefix P α (sb, b)) _
    (SPComp.sample_isPure S)]
  congr 1
  funext pre
  congr 1
  funext s'
  cases b <;> simp [genLevels, lastCW, arrange]

omit [Fintype S] [Nonempty S] [AddCommGroup S] [Fintype Out] [Nonempty Out] in
/-- The output correction word is an injective function of the other party's
    conversion. -/
theorem leafMap_injective (b t : Bool) (c β : Out) :
    Function.Injective fun z : Out =>
      if (arrange b t (!t)).2 then -(β - (arrange b c z).1 + (arrange b c z).2)
      else β - (arrange b c z).1 + (arrange b c z).2 := by
  intro z z' h
  cases b <;> cases t <;> simpa [arrange] using h

/-- On the ideal conversion-PRG game, the leaf distinguisher runs `D` on the simulated
    key. -/
theorem leaf_ideal (P : Params S Out) (b : Bool) (α : List Bool) (β : Out)
    (D : Key S Out → SPComp Bool) :
    SPComp.bind (prg_ideal (Output := Out)) (leafRed P b α β D) =
      SPComp.bind (simKey α.length) D := by
  show SPComp.bind (SPComp.sample Out) (fun z => leafRed P b α β D z) = _
  simp only [leafRed, simKey, SPComp.bind_assoc, SPComp.pure_bind]
  rw [SPComp.isPure_bind_comm_left (SPComp.sample Out) (SPComp.sample S) _
    (SPComp.sample_isPure _)]
  congr 1
  funext sb
  rw [SPComp.isPure_bind_comm_left (SPComp.sample Out) (simPrefix P α (sb, b)) _
    (SPComp.sample_isPure _)]
  rw [← simPrefix_bind_fst P α (sb, b)]
  congr 1
  funext pre
  exact SPComp.sample_bind_equiv
    (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp
      (leafMap_injective b pre.2.2 (P.conv.stretch pre.2.1) β)))
    (fun w => D (sb, pre.1, w))

/-! ### Key privacy -/

/-- **DPF key privacy.** For every distinguisher `D`, the advantage between party `b`'s
    key for `α ↦ β` and the simulated key `simKey α.length` is at most the sum over the
    tree levels of the PRG advantages of `levelRedAt P b α β D i`, plus the conversion-PRG
    advantage of `leafRed P b α β D`; statistical term `0`. -/
theorem realKey_advantage_le (P : Params S Out) (b : Bool) (α : List Bool) (β : Out)
    (D : Key S Out → SPComp Bool) :
    AdvantageA (realKey P b α β) (simKey α.length) D ≤ keyPrivacyBound P b α β D := by
  have hstep : ∀ i, i < α.length →
      AdvantageA (hyb P b (α.take i) (α.drop i) β) (hyb P b (α.take (i + 1)) (α.drop (i + 1)) β)
        D ≤ PRG_Advantage P.prg (levelRedAt P b α β D i) := by
    intro i hi
    have hg : α.getD i false = α[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    have hd : α.drop i = α.getD i false :: α.drop (i + 1) := by
      rw [hg]; exact List.drop_eq_getElem_cons hi
    have hk : α.take (i + 1) = α.take i ++ [α.getD i false] := by
      rw [hg, List.take_add_one, List.getElem?_eq_getElem hi]; rfl
    have h₁ := hop_real P b (α.take i) (α.getD i false) (α.drop (i + 1)) β D
    have h₂ := hop_ideal P b (α.take i) (α.getD i false) (α.drop (i + 1)) β D
    rw [← hd] at h₁
    rw [← hk] at h₂
    apply le_of_eq
    simp only [PRG_Advantage, AdvantageA, levelRedAt]
    rw [h₁, h₂]
  have hchain := HybridArgument.advantage_hybrid_dep_bound (realKey P b α β) (hyb P b α [] β)
    (fun i => hyb P b (α.take i) (α.drop i) β) D α.length
    (fun i => PRG_Advantage P.prg (levelRedAt P b α β D i))
    (by simp [realKey_eq_hyb]) (by simp) hstep
  have hleaf : AdvantageA (hyb P b α [] β) (simKey α.length) D =
      PRG_Advantage P.conv (leafRed P b α β D) := by
    simp only [PRG_Advantage, AdvantageA]
    rw [leaf_real, leaf_ideal]
  unfold keyPrivacyBound
  hop_chain

/-- **DPF key privacy, two inputs.** For every distinguisher `D`, the advantage between
    party `b`'s keys for `α₀ ↦ β₀` and `α₁ ↦ β₁` (paths of equal length) is at most the sum
    of the two key-privacy bounds. -/
theorem realKey_indist (P : Params S Out) (b : Bool) (α₀ α₁ : List Bool)
    (h : α₀.length = α₁.length) (β₀ β₁ : Out) (D : Key S Out → SPComp Bool) :
    AdvantageA (realKey P b α₀ β₀) (realKey P b α₁ β₁) D ≤
      keyPrivacyBound P b α₀ β₀ D + keyPrivacyBound P b α₁ β₁ D := by
  hop_chain [realKey_advantage_le P b α₀ β₀ D, h ▸ realKey_advantage_le P b α₁ β₁ D]

end Privacy

end CatCrypt.Crypto.Ramen.DPF

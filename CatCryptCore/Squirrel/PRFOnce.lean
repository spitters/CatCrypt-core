/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.PRFNames

/-!
# Hashes under keys used once are fresh names

A protocol in which each name `k[i]` of the key symbol `k` is the key of at most one hash call
of one action instance (`SqProto.KeyOnce`), and occurs nowhere else (`SqProto.OncePos`), asks the
random function of `SqProto.hashToRF` at most one query `(i, m)` per index `i`, whatever the
message `m`. Its random-function world is the protocol `P.toFreshOnce d`, in which each hash
`h(t, k[i])` is the fresh name `r[ρ i]` put into the message by the function symbol `femb`, with
bound `0` (`indist_hashToRF_once`). Composed with the `prf` rule (`prf_rule`), the protocol and
`P.toFreshOnce d` are equivalent with bound the PRF advantage of the reduction `prfRed`
(`prf_once`). This is the step `prf; fresh` of Squirrel's logic at a key used once (Baelde,
Dallon, Delaune, Jacomme and Koutsos, "Robust Logical Foundations for Mechanizing Post-Quantum
Cryptography in Squirrel", CCS 2026), for hashes of arbitrary messages; `prf_names` covers the
hashes of name messages under keys used several times.

The random function is replaced by the oracle `onceOracle f`, whose answer at the first query
of each index `i` is `f i` for a uniform function `f` drawn in advance; it accepts every
adversary with the probability of the random function (`accept_rfKeyedGame_eq_once`, by the
kernel `onceKernel`). Against it the program of an activation returns the step of
`P.toFreshOnce d` at the valuation `d.freshVal ν f`, under the invariant that every recorded
index belongs to an executed action instance (`SqProto.OnceInv`).

## Main results

* `onceOracle`, `onceGame`, `accept_rfKeyedGame_eq_once` — the oracle with the first answers
  drawn in advance, and its equality with the lazily sampled random function.
* `OnceSpot` — the key symbol `k`, the fresh symbol `r`, the hash `h₀`, the embedding `femb` and
  the injection `ρ` of the key indices into the indices of `r`.
* `STm.keyCount`, `SqProto.keyUses`, `SqProto.KeyOnce` — the number of hash calls under `k[i]`,
  and the condition that each key index is used by at most one call of one action instance.
* `STm.OncePos`, `SqProto.OncePos`, `STm.toFreshOnce`, `SqProto.toFreshOnce`.
* `OnceSpot.freshDist_eq` — the valuation with the fresh names read from a uniform function is
  uniform.
* `indist_hashToRF_once` — the random-function world is `P.toFreshOnce d`, with bound `0`.
* `prf_once` — `P` and `P.toFreshOnce d` with bound the PRF advantage of `prfRed`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.PRPPRF
open scoped ENNReal

/-! ## The random function with the first answers drawn in advance -/

section Oracle

variable {K M R : Type} [DecidableEq K]

/-- The index `i` occurs among the queries recorded in the table `T`. -/
def usedIdx (T : List ((K × M) × R)) (i : K) : Bool :=
  T.any fun p => decide (p.1.1 = i)

/-- An index is used when a recorded query has it. -/
theorem usedIdx_iff {T : List ((K × M) × R)} {i : K} :
    usedIdx T i = true ↔ ∃ p ∈ T, p.1.1 = i := by
  simp [usedIdx]

/-- The indices used by a table with one more entry. -/
theorem usedIdx_cons (p : (K × M) × R) (T : List ((K × M) × R)) (i : K) :
    usedIdx (p :: T) i = (decide (p.1.1 = i) || usedIdx T i) := by
  simp [usedIdx]

/-- A query at an unused index is not recorded. -/
theorem lookup_eq_none_of_usedIdx [DecidableEq M] {T : List ((K × M) × R)} {q : K × M}
    (h : usedIdx T q.1 = false) : T.lookup q = none := by
  induction T with
  | nil => rfl
  | cons p T ih => grind [usedIdx_cons, List.lookup]

/-- The calls of a term within the capacity `cap T` of the table `T` are calls of its left part
within that capacity. -/
theorem cap_left {a b : K → ℕ} {T : List ((K × M) × R)}
    (h : ∀ i, a i + b i ≤ if usedIdx T i then 0 else 1) :
    ∀ i, a i ≤ if usedIdx T i then 0 else 1 := fun i =>
  le_trans (Nat.le_add_right _ _) (h i)

/-- The calls of the right part of a term are within the capacity of the table after the left
part, when the left part only records entries at its own indices. -/
theorem cap_right {a b : K → ℕ} {T T₁ : List ((K × M) × R)}
    (h : ∀ i, a i + b i ≤ if usedIdx T i then 0 else 1)
    (h₁ : ∀ p ∈ T₁, p ∈ T ∨ 0 < a p.1.1) :
    ∀ i, b i ≤ if usedIdx T₁ i then 0 else 1 := by
  intro i
  have hi := h i
  cases hu : usedIdx T₁ i
  · simp only [Bool.false_eq_true, ite_false]
    split at hi <;> omega
  · obtain ⟨p, hp, rfl⟩ := usedIdx_iff.1 hu
    rcases h₁ p hp with hpT | hpa
    · have hT : usedIdx T p.1.1 = true := usedIdx_iff.2 ⟨p, hpT, rfl⟩
      simp only [hT, ite_true] at hi
      simp only [ite_true]
      omega
    · simp only [ite_true]
      split at hi <;> omega

omit [DecidableEq K] in
/-- The entries recorded by two parts run one after the other. -/
theorem post_bin {a b : K → ℕ} {T T₁ T₂ : List ((K × M) × R)}
    (h₁ : ∀ p ∈ T₁, p ∈ T ∨ 0 < a p.1.1) (h₂ : ∀ p ∈ T₂, p ∈ T₁ ∨ 0 < b p.1.1) :
    ∀ p ∈ T₂, p ∈ T ∨ 0 < a p.1.1 + b p.1.1 := by
  intro p hp
  rcases h₂ p hp with h | h
  · rcases h₁ p h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (by omega)
  · exact Or.inr (by omega)

variable [Fintype R] [Nonempty R]

open Classical in
/-- **The random function with the first answers drawn in advance.** The lazily sampled random
function on `K × M` whose answer at the first query of each index `i` is `f i`: a query at an
index already queried is answered by `rfOracle`. -/
noncomputable def onceOracle (f : K → R) (T : List ((K × M) × R)) (q : K × M) :
    PMF (R × List ((K × M) × R)) :=
  if usedIdx T q.1 then rfOracle T q else PMF.pure (f q.1, (q, f q.1) :: T)

/-- The function `g` with an arbitrary fixed value at the indices used in `T`. -/
noncomputable def onceNorm (T : List ((K × M) × R)) (g : K → R) (i : K) : R :=
  if usedIdx T i then Classical.arbitrary R else g i

open Classical in
/-- The oracle `onceOracle` with the function in its state, reset at an index once it is
used. -/
noncomputable def onceOracleS (s : (K → R) × List ((K × M) × R)) (q : K × M) :
    PMF (R × ((K → R) × List ((K × M) × R))) :=
  if usedIdx s.2 q.1 then (rfOracle s.2 q).map fun x => (x.1, (s.1, x.2))
  else PMF.pure (s.1 q.1, (Function.update s.1 q.1 (Classical.arbitrary R), (q, s.1 q.1) :: s.2))

/-- The kernel from the table of the random function to the state of `onceOracleS`: a uniform
function, reset at the used indices. -/
noncomputable def onceKernel [Fintype K] (T : List ((K × M) × R)) :
    PMF ((K → R) × List ((K × M) × R)) :=
  (PMF.uniformFintype (K → R)).map fun g => (onceNorm T g, T)

omit [Fintype R] in
/-- A new entry at a used index leaves the reset function unchanged. -/
theorem onceNorm_cons_of_used (p : (K × M) × R) (T : List ((K × M) × R)) (g : K → R)
    (h : usedIdx T p.1.1 = true) : onceNorm (p :: T) g = onceNorm T g := by
  funext i
  by_cases hi : p.1.1 = i
  · subst hi
    simp [onceNorm, usedIdx_cons, h]
  · simp [onceNorm, usedIdx_cons, hi]

omit [Fintype R] in
/-- A new entry resets the function at its index. -/
theorem onceNorm_cons_of_unused (p : (K × M) × R) (T : List ((K × M) × R)) (g : K → R) :
    onceNorm (p :: T) g = Function.update (onceNorm T g) p.1.1 (Classical.arbitrary R) := by
  funext i
  by_cases hi : i = p.1.1
  · subst hi
    simp [onceNorm, usedIdx_cons]
  · simp [onceNorm, usedIdx_cons, hi, Ne.symm hi]

omit [Fintype R] in
/-- The reset function at a table with an entry at `i` does not depend on the value at `i`. -/
theorem onceNorm_cons_update (p : (K × M) × R) (T : List ((K × M) × R)) (g : K → R) (a : R) :
    onceNorm (p :: T) (Function.update g p.1.1 a) = onceNorm (p :: T) g := by
  funext i
  by_cases hi : i = p.1.1
  · subst hi
    simp [onceNorm, usedIdx_cons]
  · simp [onceNorm, Function.update_of_ne hi]

omit [Fintype R] in
/-- At an unused index the reset function is the function. -/
theorem onceNorm_of_unused {T : List ((K × M) × R)} (g : K → R) {i : K}
    (h : usedIdx T i = false) : onceNorm T g i = g i := by
  simp [onceNorm, h]

open Classical in
/-- **The kernel step.** One query to `onceOracleS` from a state drawn from the kernel is one
query to the lazily sampled random function followed by a draw from the kernel. -/
theorem onceKernel_step [Fintype K] (T : List ((K × M) × R)) (q : K × M) :
    ((onceKernel T).bind fun s => onceOracleS s q) =
      (rfOracle T q).bind fun x => (onceKernel x.2).map fun s => (x.1, s) := by
  obtain ⟨i, m⟩ := q
  cases hu : usedIdx T i
  · have hl := lookup_eq_none_of_usedIdx (q := (i, m)) hu
    have hstate : ∀ g : K → R, onceOracleS (onceNorm T g, T) (i, m) =
        PMF.pure (g i, (onceNorm (((i, m), g i) :: T) g, ((i, m), g i) :: T)) := by
      intro g
      simp only [onceOracleS, hu, Bool.false_eq_true, ite_false, onceNorm_of_unused g hu,
        onceNorm_cons_of_unused ((i, m), g i) T g]
    have hc : ∀ (a : R) (g : K → R), onceNorm (((i, m), a) :: T) (Function.update g i a) =
        onceNorm (((i, m), a) :: T) g := fun a g => onceNorm_cons_update ((i, m), a) T g a
    have key := PMF.uniform_bind_map_update (R := fun _ : K => R) i
      fun a g => (a, (onceNorm (((i, m), a) :: T) g, ((i, m), a) :: T))
    simp only [hc] at key
    simp only [onceKernel, PMF.bind_map, Function.comp_def, hstate, rfOracle, hl, PMF.map_comp]
    rw [key, ← PMF.bind_pure_comp]
    rfl
  · have hn : ∀ (a : R) (g : K → R), onceNorm (((i, m), a) :: T) g = onceNorm T g :=
      fun a g => onceNorm_cons_of_used ((i, m), a) T g hu
    simp only [onceKernel, PMF.bind_map, Function.comp_def, onceOracleS, hu, ite_true]
    cases hl : T.lookup (i, m) with
    | some r =>
      simp only [rfOracle, hl, PMF.pure_map, PMF.pure_bind, PMF.map_comp]
      rw [← PMF.bind_pure_comp]
      rfl
    | none =>
      simp only [rfOracle, hl, PMF.map_comp, PMF.bind_map, Function.comp_def, hn]
      simp only [← PMF.bind_pure_comp, Function.comp_def]
      exact PMF.bind_comm _ _ _

open Classical in
/-- The game of `onceOracle`: a uniform function as the key, from the empty table. -/
noncomputable abbrev onceGame [Fintype K] : KeyedGame (K × M) R where
  Key := K → R
  State := List ((K × M) × R)
  keyDist := PMF.uniformFintype _
  oracle := onceOracle
  init := []

open Classical in
/-- **First answers drawn in advance.** The random-function game and the game of `onceOracle`
accept every adversary with the same probability. -/
theorem accept_rfKeyedGame_eq_once [Fintype K] (B : OracleAdv (K × M) R Bool) :
    (rfKeyedGame (K × M) R).accept B = (onceGame (K := K) (M := M) (R := R)).accept B := by
  have hk := OracleAdv.run_map_fst_eq_of_kernel rfOracle onceOracleS onceKernel
    (fun _ => True) (fun T q _ => onceKernel_step T q) (fun _ _ _ _ _ => trivial) B [] trivial
  have hS : ∀ f : K → R, (OracleAdv.run onceOracleS B (f, [])).map Prod.fst =
      (OracleAdv.run (onceOracle f) B []).map Prod.fst := by
    intro f
    have hf : (onceNorm ([] : List ((K × M) × R)) f, ([] : List ((K × M) × R))) = (f, []) := by
      rw [show onceNorm ([] : List ((K × M) × R)) f = f from
        funext fun i => by simp [onceNorm, usedIdx]]
    rw [← hf, ← OracleAdv.run_map_state (onceOracle f) onceOracleS
      (fun T => (onceNorm T f, T)) (fun T q => ?_) B [], PMF.map_comp]
    · rfl
    · obtain ⟨i, m⟩ := q
      cases hu : usedIdx T i
      · have hc := onceNorm_cons_of_unused ((i, m), f i) T f
        simp only [onceOracle, onceOracleS, hu, Bool.false_eq_true, ite_false, PMF.pure_map,
          Prod.map, id, onceNorm_of_unused f hu]
        rw [hc]
      · have hn : ∀ a : R, onceNorm (((i, m), a) :: T) f = onceNorm T f :=
          fun a => onceNorm_cons_of_used ((i, m), a) T f hu
        simp only [onceOracle, onceOracleS, hu, ite_true]
        cases hl : T.lookup (i, m) <;>
          simp [rfOracle, hl, PMF.pure_map, PMF.map_comp, Function.comp_def, hn]
  have h0 : onceKernel ([] : List ((K × M) × R)) =
      (PMF.uniformFintype (K → R)).map fun f => (f, []) := by
    rfl
  simp only [KeyedGame.accept, rfKeyedGame, PMF.pure_bind, ← hk, h0, PMF.bind_map,
    Function.comp_def, hS]

end Oracle

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-! ## Keys used once -/

/-- The data of the rule: the key symbol `k`, the fresh symbol `r`, the hash `h₀`, the function
symbol `femb` that puts a fresh name into a message, and the index `ρ i` of the fresh name of the
key index `i`. -/
structure OnceSpot (N : NameSig) (F : FunSig N) where
  /-- The key symbol. -/
  k : N.Sym
  /-- The fresh symbol. -/
  r : N.Sym
  /-- The hash. -/
  h₀ : F.Hs
  /-- The embedding of a fresh name into the messages. -/
  femb : F.Fn
  /-- The index of the fresh name of a key index. -/
  ρ : N.Idx k → N.Idx r

namespace STm

variable {V : Type}

/-- The number of hash calls of the term under the key `k[i]`. -/
def keyCount (k : N.Sym) (i : N.Idx k) : STm N F V → ℕ
  | fn _ t => t.keyCount k i
  | hash _ t u => t.keyCount k i + match u.keyIdx k with
    | some j => if j = i then 1 else 0
    | none => u.keyCount k i
  | pair t u => t.keyCount k i + u.keyCount k i
  | fst t => t.keyCount k i
  | snd t => t.keyCount k i
  | ite c t e => c.keyCount k i + (t.keyCount k i + e.keyCount k i)
  | eq t u => t.keyCount k i + u.keyCount k i
  | _ => 0

/-- Every hash `h(t, k[i])` replaced by `femb(r[ρ i])`. -/
def toFreshOnce (d : OnceSpot N F) : STm N F V → STm N F V
  | name s i => name s i
  | cst c => cst c
  | bool b => bool b
  | fn f t => fn f (t.toFreshOnce d)
  | hash h t u => match u.keyIdx d.k with
    | some i => fn d.femb (name d.r (d.ρ i))
    | none => hash h (t.toFreshOnce d) (u.toFreshOnce d)
  | pair t u => pair (t.toFreshOnce d) (u.toFreshOnce d)
  | fst t => fst (t.toFreshOnce d)
  | snd t => snd (t.toFreshOnce d)
  | ite c t e => ite (c.toFreshOnce d) (t.toFreshOnce d) (e.toFreshOnce d)
  | eq t u => eq (t.toFreshOnce d) (u.toFreshOnce d)
  | input => input
  | var x => var x

variable [DecidableEq F.Hs]

/-- The symbol `k` occurs only as the key of hashes `h₀(t, k[i])`, and the symbol `r` does not
occur. -/
def OncePos (d : OnceSpot N F) : STm N F V → Bool
  | name s _ => !decide (s = d.k) && !decide (s = d.r)
  | cst _ => true
  | bool _ => true
  | fn _ t => t.OncePos d
  | hash h t u => t.OncePos d && match u.keyIdx d.k with
    | some _ => decide (h = d.h₀)
    | none => u.OncePos d
  | pair t u => t.OncePos d && u.OncePos d
  | fst t => t.OncePos d
  | snd t => t.OncePos d
  | ite c t e => c.OncePos d && t.OncePos d && e.OncePos d
  | eq t u => t.OncePos d && u.OncePos d
  | input => true
  | var _ => true

/-- A term with its key names used once has them in key position. -/
theorem keyPos_of_oncePos (d : OnceSpot N F) (t : STm N F V) (ht : t.OncePos d = true) :
    t.KeyPos d.k d.h₀ = true := by
  induction t with
  | hash h t u iht ihu =>
    simp only [OncePos, Bool.and_eq_true] at ht
    rcases hu : u.keyIdx d.k with _ | i
    · rw [hu] at ht
      simp [KeyPos, hu, iht ht.1, ihu ht.2]
    · rw [hu] at ht
      simp_all [KeyPos]
  | _ => simp_all [OncePos, KeyPos]

end STm

namespace SqProto

/-- The protocol with every hash `h(t, k[i])` replaced by `femb(r[ρ i])`. -/
def toFreshOnce (P : SqProto N F A) (d : OnceSpot N F) : SqProto N F A where
  cond a i := (P.cond a i).toFreshOnce d
  out a i := (P.out a i).toFreshOnce d
  dep := P.dep

/-- The symbol `d.k` occurs in `P` only as the key of hashes `h₀(t, k[i])`, and the symbol `d.r`
does not occur. -/
def OncePos [DecidableEq F.Hs] (P : SqProto N F A) (d : OnceSpot N F) : Prop :=
  ∀ a i, (P.cond a i).OncePos d = true ∧ (P.out a i).OncePos d = true

/-- The number of hash calls under the key `k[i]` of the action instance `(a, j)`. -/
def keyUses (P : SqProto N F A) (k : N.Sym) (i : N.Idx k) (a : A.Act) (j : A.Ix a) : ℕ :=
  (P.cond a j).keyCount k i + (P.out a j).keyCount k i

/-- **Keys used once.** Each key index `i` is the key of at most one hash call, of one action
instance. -/
def KeyOnce (P : SqProto N F A) (k : N.Sym) : Prop :=
  (∀ i a j, P.keyUses k i a j ≤ 1) ∧
    ∀ i a j a' j', 0 < P.keyUses k i a j → 0 < P.keyUses k i a' j' →
      (⟨a, j⟩ : (a : A.Act) × A.Ix a) = ⟨a', j'⟩

/-- Every index recorded in the table `T` belongs to an action instance executed in the
history `h` whose hash calls use that key. -/
def OnceInv {R : Type} (P : SqProto N F A) (k : N.Sym) (h : SqHist F A)
    (T : List (HQuery F k × R)) : Prop :=
  ∀ p ∈ T, ∃ a j, 0 < P.keyUses k p.1.1 a j ∧
    (⟨a, j⟩ : (a : A.Act) × A.Ix a) ∈ h.map Entry.key

end SqProto

/-! ## The valuation with the fresh names read from a function -/

namespace OnceSpot

variable (d : OnceSpot N F)

open Classical in
/-- The values of the fresh names: at the index `ρ i` the value `f i`, elsewhere `u`. -/
noncomputable def sel (u : N.Idx d.r → N.Val d.r) (f : N.Idx d.k → N.Val d.r)
    (x : N.Idx d.r) : N.Val d.r :=
  if h : ∃ i, d.ρ i = x then f h.choose else u x

/-- The valuation `ν` with the fresh name `r[ρ i]` set to `f i`. -/
noncomputable def freshVal (ν : NameVal N) (f : N.Idx d.k → N.Val d.r) : NameVal N :=
  Function.update ν d.r (d.sel (ν d.r) f)

/-- The fresh value at the index of a key index. -/
theorem sel_ρ (hρ : Function.Injective d.ρ) (u : N.Idx d.r → N.Val d.r)
    (f : N.Idx d.k → N.Val d.r) (i : N.Idx d.k) : d.sel u f (d.ρ i) = f i := by
  have hx : ∃ j, d.ρ j = d.ρ i := ⟨i, rfl⟩
  simp only [sel, hx, dite_true]
  rw [hρ hx.choose_spec]

/-- The fresh values outside the image of `ρ`. -/
theorem sel_of_not {u : N.Idx d.r → N.Val d.r} {f : N.Idx d.k → N.Val d.r} {x : N.Idx d.r}
    (hx : ¬ ∃ i, d.ρ i = x) : d.sel u f x = u x := by
  simp [sel, hx]

/-- Reading back the values at the image of `ρ` restores the family. -/
theorem sel_sel (hρ : Function.Injective d.ρ) (u : N.Idx d.r → N.Val d.r)
    (f : N.Idx d.k → N.Val d.r) : d.sel (d.sel u f) (fun i => u (d.ρ i)) = u := by
  funext x
  by_cases hx : ∃ i, d.ρ i = x
  · obtain ⟨i, rfl⟩ := hx
    rw [d.sel_ρ hρ]
  · rw [d.sel_of_not hx, d.sel_of_not hx]

/-- The bijection between a function on the key indices with a family of fresh values, and the
family with the fresh values at the image of `ρ` replaced. -/
noncomputable def selEquiv (hρ : Function.Injective d.ρ) :
    (N.Idx d.k → N.Val d.r) × (N.Idx d.r → N.Val d.r) ≃
      (N.Idx d.r → N.Val d.r) × (N.Idx d.k → N.Val d.r) where
  toFun p := (d.sel p.2 p.1, fun i => p.2 (d.ρ i))
  invFun q := (fun i => q.1 (d.ρ i), d.sel q.1 q.2)
  left_inv p := by
    refine Prod.ext (funext fun i => d.sel_ρ hρ _ _ i) (d.sel_sel hρ _ _)
  right_inv q := by
    refine Prod.ext (d.sel_sel hρ _ _) (funext fun i => d.sel_ρ hρ _ _ i)

/-- The values of the fresh names read from a uniform function at the image of `ρ` and from a
uniform family elsewhere are uniform. -/
theorem bind_map_sel (hρ : Function.Injective d.ρ) :
    ((PMF.uniformFintype (N.Idx d.k → N.Val d.r)).bind fun f =>
        (PMF.uniformFintype (N.Idx d.r → N.Val d.r)).map fun u => d.sel u f) =
      PMF.uniformFintype (N.Idx d.r → N.Val d.r) := by
  have h1 : ((PMF.uniformFintype (N.Idx d.k → N.Val d.r)).bind fun f =>
        (PMF.uniformFintype (N.Idx d.r → N.Val d.r)).map fun u => d.sel u f) =
      (PMF.uniformFintype ((N.Idx d.k → N.Val d.r) × (N.Idx d.r → N.Val d.r))).map
        fun p => d.sel p.2 p.1 := by
    rw [PMF.uniform_prod_eq_bind, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
  have h2 : (fun p : (N.Idx d.k → N.Val d.r) × (N.Idx d.r → N.Val d.r) => d.sel p.2 p.1) =
      Prod.fst ∘ d.selEquiv hρ := rfl
  rw [h1, h2, ← PMF.map_comp, PMF.uniformFintype_map_equiv, PMF.map_uniform_fst]

/-- The distribution of the valuation with the fresh names read from a uniform function. -/
noncomputable def freshDist : PMF (NameVal N) :=
  (PMF.uniformFintype (N.Idx d.k → N.Val d.r)).bind fun f =>
    (PMF.uniformFintype (NameVal N)).map fun ν => d.freshVal ν f

/-- **The fresh valuation is uniform.** -/
theorem freshDist_eq (hρ : Function.Injective d.ρ) :
    d.freshDist = PMF.uniformFintype (NameVal N) := by
  have hfv : ∀ (ν : NameVal N) (u : N.Idx d.r → N.Val d.r) (f : N.Idx d.k → N.Val d.r),
      d.freshVal (Function.update ν d.r u) f = Function.update ν d.r (d.sel u f) := by
    intro ν u f
    simp [freshVal]
  have hL : ∀ f : N.Idx d.k → N.Val d.r,
      (PMF.uniformFintype (NameVal N)).map (fun ν => d.freshVal ν f) =
        (PMF.uniformFintype (N.Idx d.r → N.Val d.r)).bind fun u =>
          (PMF.uniformFintype (NameVal N)).map fun ν => Function.update ν d.r (d.sel u f) := by
    intro f
    rw [NameSpot.uniform_map_eq_bind_update d.r]
    simp only [hfv]
  have hR : PMF.uniformFintype (NameVal N) =
      (PMF.uniformFintype (N.Idx d.r → N.Val d.r)).bind fun u =>
        (PMF.uniformFintype (NameVal N)).map fun ν => Function.update ν d.r u := by
    conv_lhs => rw [← PMF.map_id (PMF.uniformFintype (NameVal N)),
      NameSpot.uniform_map_eq_bind_update d.r id]
    rfl
  rw [freshDist]
  simp only [hL]
  conv_rhs => rw [hR, ← d.bind_map_sel hρ, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]

end OnceSpot

/-! ## Evaluation against the oracle with the first answers drawn in advance -/

namespace STm

variable [DecidableEq F.Hs]

/-- Two parts run one after the other against an oracle. -/
theorem run_bind_bind_ret {Q R S α β γ : Type} (O : S → Q → PMF (R × S)) (X : OracleAdv Q R α)
    (Y : OracleAdv Q R β) (g : α → β → γ) {T T₁ T₂ : S} {a : α} {b : β}
    (hX : OracleAdv.run O X T = PMF.pure (a, T₁)) (hY : OracleAdv.run O Y T₁ = PMF.pure (b, T₂)) :
    OracleAdv.run O (X.bind fun m => Y.bind fun m' => .ret (g m m')) T = PMF.pure (g a b, T₂) := by
  simp [OracleAdv.run_bind, hX, hY]

/-- **Evaluation against the oracle with the first answers drawn in advance.** For a term in
which `k` occurs only as a key, whose hash calls under each `k[i]` are within the capacity of
the table `T` (none at a used index, at most one otherwise), the run of the program of its PRF
simulator term against `onceOracle f` returns the value of the term with the hashes replaced by
fresh names at the valuation `d.freshVal ν f`, and records entries only at its own indices. -/
theorem run_sim_prfSim_once (d : OnceSpot N F) (enc : N.Val d.r → SqMsg F)
    (hemb : ∀ v, F.fn d.femb (.name d.r v) = enc v) (hρ : Function.Injective d.ρ)
    (f : N.Idx d.k → N.Val d.r) (ν : NameVal N) (hist : SqHist F A) (inp : SqMsg F)
    (env : List (SqMsg F)) (t : STm N F Empty) (ht : t.OncePos d = true)
    (T : List (HQuery F d.k × N.Val d.r))
    (hT : ∀ i, t.keyCount d.k i ≤ if usedIdx T i then 0 else 1) :
    ∃ T', OracleAdv.run (onceOracle f) ((t.prfSim (A := A) d.k enc).sim ν hist inp env) T =
        PMF.pure ((t.toFreshOnce d).eval (d.freshVal ν f) inp Empty.elim, T') ∧
      ∀ p ∈ T', p ∈ T ∨ 0 < t.keyCount d.k p.1.1 := by
  induction t generalizing T with
  | name s i =>
    simp only [OncePos, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ht
    refine ⟨T, ?_, fun p hp => Or.inl hp⟩
    simp [prfSim, DTm.sim, toFreshOnce, eval, OnceSpot.freshVal, Function.update_of_ne ht.2]
  | cst c => exact ⟨T, by simp [prfSim, DTm.sim, toFreshOnce, eval], fun p hp => Or.inl hp⟩
  | bool b => exact ⟨T, by simp [prfSim, DTm.sim, toFreshOnce, eval], fun p hp => Or.inl hp⟩
  | input => exact ⟨T, by simp [prfSim, DTm.sim, toFreshOnce, eval], fun p hp => Or.inl hp⟩
  | var x => exact x.elim
  | fn g t ih =>
    obtain ⟨T₁, h₁, p₁⟩ := ih ht T hT
    refine ⟨T₁, ?_, p₁⟩
    simp [prfSim, DTm.sim, toFreshOnce, eval, OracleAdv.run_bind, h₁]
  | fst t ih =>
    obtain ⟨T₁, h₁, p₁⟩ := ih ht T hT
    refine ⟨T₁, ?_, p₁⟩
    simp [prfSim, DTm.sim, toFreshOnce, eval, OracleAdv.run_bind, h₁]
  | snd t ih =>
    obtain ⟨T₁, h₁, p₁⟩ := ih ht T hT
    refine ⟨T₁, ?_, p₁⟩
    simp [prfSim, DTm.sim, toFreshOnce, eval, OracleAdv.run_bind, h₁]
  | pair t u iht ihu =>
    simp only [OncePos, Bool.and_eq_true] at ht
    have hT' : ∀ i, t.keyCount d.k i + u.keyCount d.k i ≤ if usedIdx T i then 0 else 1 := hT
    obtain ⟨T₁, h₁, p₁⟩ := iht ht.1 T (cap_left hT')
    obtain ⟨T₂, h₂, p₂⟩ := ihu ht.2 T₁ (cap_right hT' p₁)
    exact ⟨T₂, run_bind_bind_ret _ _ _ _ h₁ h₂, post_bin (a := fun i => t.keyCount d.k i)
      (b := fun i => u.keyCount d.k i) p₁ p₂⟩
  | eq t u iht ihu =>
    simp only [OncePos, Bool.and_eq_true] at ht
    have hT' : ∀ i, t.keyCount d.k i + u.keyCount d.k i ≤ if usedIdx T i then 0 else 1 := hT
    obtain ⟨T₁, h₁, p₁⟩ := iht ht.1 T (cap_left hT')
    obtain ⟨T₂, h₂, p₂⟩ := ihu ht.2 T₁ (cap_right hT' p₁)
    exact ⟨T₂, run_bind_bind_ret _ _ _ _ h₁ h₂, post_bin (a := fun i => t.keyCount d.k i)
      (b := fun i => u.keyCount d.k i) p₁ p₂⟩
  | ite c t e ihc iht ihe =>
    simp only [OncePos, Bool.and_eq_true] at ht
    have hT' : ∀ i, c.keyCount d.k i + (t.keyCount d.k i + e.keyCount d.k i) ≤
        if usedIdx T i then 0 else 1 := hT
    obtain ⟨T₁, h₁, p₁⟩ := ihc ht.1.1 T (cap_left hT')
    have hT₁ := cap_right hT' p₁
    by_cases hb : ((c.toFreshOnce d).eval (d.freshVal ν f) inp Empty.elim).isTrue
    · obtain ⟨T₂, h₂, p₂⟩ := iht ht.1.2 T₁ (cap_left hT₁)
      refine ⟨T₂, ?_, ?_⟩
      · simp [prfSim, DTm.sim, toFreshOnce, eval, OracleAdv.run_bind, h₁, hb, h₂]
      · intro p hp
        rcases post_bin (a := fun i => c.keyCount d.k i) (b := fun i => t.keyCount d.k i)
          p₁ p₂ p hp with h | h
        · exact Or.inl h
        · exact Or.inr (by simp only [keyCount]; omega)
    · obtain ⟨T₂, h₂, p₂⟩ := ihe ht.2 T₁ (fun i => le_trans (Nat.le_add_left _ _) (hT₁ i))
      refine ⟨T₂, ?_, ?_⟩
      · simp [prfSim, DTm.sim, toFreshOnce, eval, OracleAdv.run_bind, h₁, hb, h₂]
      · intro p hp
        rcases post_bin (a := fun i => c.keyCount d.k i) (b := fun i => e.keyCount d.k i)
          p₁ p₂ p hp with h | h
        · exact Or.inl h
        · exact Or.inr (by simp only [keyCount]; omega)
  | hash h t u iht ihu =>
    simp only [OncePos, Bool.and_eq_true] at ht
    rcases hu : u.keyIdx d.k with _ | i
    · rw [hu] at ht
      have hT' : ∀ j, t.keyCount d.k j + u.keyCount d.k j ≤ if usedIdx T j then 0 else 1 := by
        intro j
        have := hT j
        simpa [keyCount, hu] using this
      obtain ⟨T₁, h₁, p₁⟩ := iht ht.1 T (cap_left hT')
      obtain ⟨T₂, h₂, p₂⟩ := ihu ht.2 T₁ (cap_right hT' p₁)
      refine ⟨T₂, ?_, ?_⟩
      · simp only [prfSim, hu, toFreshOnce, eval]
        exact run_bind_bind_ret _ _ _ _ h₁ h₂
      · intro p hp
        simpa [keyCount, hu] using post_bin (a := fun i => t.keyCount d.k i)
          (b := fun i => u.keyCount d.k i) p₁ p₂ p hp
    · obtain rfl := eq_name_of_keyIdx hu
      have hcnt : ∀ j, keyCount d.k j (hash h t (name d.k i)) =
          t.keyCount d.k j + if i = j then 1 else 0 := by
        intro j
        simp [keyCount, hu]
      have hTi := hT i
      rw [hcnt] at hTi
      have hti : t.keyCount d.k i = 0 ∧ usedIdx T i = false := by
        cases hx : usedIdx T i <;>
          simp only [hx, ite_true, Bool.false_eq_true, ite_false] at hTi <;>
          constructor <;> first | omega | rfl
      obtain ⟨T₁, h₁, p₁⟩ := iht ht.1 T fun j => le_trans (by rw [hcnt]; omega) (hT j)
      have hun : usedIdx T₁ i = false := by
        cases hx : usedIdx T₁ i
        · rfl
        · obtain ⟨p, hp, hpi⟩ := usedIdx_iff.1 hx
          rcases p₁ p hp with h' | h'
          · have := usedIdx_iff.2 ⟨p, h', hpi⟩
            simp [hti.2] at this
          · rw [hpi] at h'
            omega
      refine ⟨((i, (t.toFreshOnce d).eval (d.freshVal ν f) inp Empty.elim), f i) :: T₁, ?_, ?_⟩
      · simp only [prfSim, hu, DTm.sim_call_prfIface, OracleAdv.run_bind, h₁, PMF.pure_bind,
          OracleAdv.run_query, onceOracle, hun]
        simp [toFreshOnce, eval, hu, hemb, OnceSpot.freshVal, d.sel_ρ hρ]
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact Or.inr (by rw [hcnt]; simp)
        · rcases p₁ p hp with h' | h'
          · exact Or.inl h'
          · exact Or.inr (by rw [hcnt]; omega)

end STm

/-! ## The activations -/

namespace SqProto

variable [DecidableEq F.Hs]

/-- **An activation against the oracle with the first answers drawn in advance.** Under the
invariant `OnceInv`, the run of the program of an activation of the PRF simulator against
`onceOracle f` is the step of `P.toFreshOnce d` at the valuation `d.freshVal ν f`, and keeps the
invariant at the new history. -/
theorem run_prog_prfSim_once (P : SqProto N F A) (d : OnceSpot N F) (hP : P.OncePos d)
    (hO : P.KeyOnce d.k) (enc : N.Val d.r → SqMsg F)
    (hemb : ∀ v, F.fn d.femb (.name d.r v) = enc v) (hρ : Function.Injective d.ρ)
    (f : N.Idx d.k → N.Val d.r) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (T : List (HQuery F d.k × N.Val d.r)) (hI : P.OnceInv d.k h T) :
    ∃ T', OracleAdv.run (onceOracle f) ((P.prfSim d.k enc).prog ν h e) T =
        PMF.pure ((P.toFreshOnce d).stepK (d.freshVal ν f) h e, T') ∧
      P.OnceInv d.k ((P.toFreshOnce d).stepK (d.freshVal ν f) h e).1 T' := by
  have hen' : (P.prfSim d.k enc).Enabled h e.act e.ix ↔ P.Enabled h e.act e.ix :=
    SimProto.enabled_iff rfl h _ _
  have hen : (P.toFreshOnce d).Enabled h e.act e.ix ↔ P.Enabled h e.act e.ix := Iff.rfl
  unfold SimProto.prog stepK
  by_cases he : P.Enabled h e.act e.ix
  · have hfree : ∀ i, (P.cond e.act e.ix).keyCount d.k i + (P.out e.act e.ix).keyCount d.k i ≤
        if usedIdx T i then 0 else 1 := by
      intro i
      cases hu : usedIdx T i
      · simpa [keyUses] using hO.1 i e.act e.ix
      · obtain ⟨p, hp, rfl⟩ := usedIdx_iff.1 hu
        obtain ⟨a, j, hpos, hmem⟩ := hI p hp
        simp only [ite_true, Nat.le_zero, Nat.add_eq_zero_iff]
        by_contra hlt
        have heq := hO.2 _ a j e.act e.ix hpos (by unfold keyUses; omega)
        exact he.1 (heq ▸ hmem)
    have hmem : ∀ T₀ : List (HQuery F d.k × N.Val d.r), P.OnceInv d.k h T₀ →
        ∀ (x : SqHist F A → SqHist F A) (hx : ∀ h', (x h').map Entry.key =
          ⟨e.act, e.ix⟩ :: h'.map Entry.key) (T₁ : List (HQuery F d.k × N.Val d.r)),
        (∀ p ∈ T₁, p ∈ T₀ ∨ 0 < P.keyUses d.k p.1.1 e.act e.ix) → P.OnceInv d.k (x h) T₁ := by
      intro T₀ hI₀ x hx T₁ hT₁ p hp
      rw [hx]
      rcases hT₁ p hp with h' | h'
      · obtain ⟨a, j, h1, h2⟩ := hI₀ p h'
        exact ⟨a, j, h1, List.mem_cons_of_mem _ h2⟩
      · exact ⟨e.act, e.ix, h', List.mem_cons_self⟩
    obtain ⟨T₁, h₁, p₁⟩ := STm.run_sim_prfSim_once d enc hemb hρ f ν h e.inp [] _
      (hP e.act e.ix).1 T (cap_left hfree)
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hen'.2 he)),
      ite_eq_left_of_eq_true _ _ (eq_true (hen.2 he))]
    simp only [SqProto.prfSim, OracleAdv.run_bind, h₁, PMF.pure_bind]
    by_cases hx : (histExec h && (P.toFreshOnce d).condVal (d.freshVal ν f) e.act e.ix e.inp)
    · have hx' : (histExec h && Msg.isTrue (STm.eval (d.freshVal ν f) e.inp Empty.elim
          (STm.toFreshOnce d (P.cond e.act e.ix)))) = true := hx
      obtain ⟨T₂, h₂, p₂⟩ := STm.run_sim_prfSim_once d enc hemb hρ f ν h e.inp [] _
        (hP e.act e.ix).2 T₁ (cap_right hfree p₁)
      refine ⟨T₂, ?_, ?_⟩
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hx'), OracleAdv.run_bind, h₂, PMF.pure_bind,
          OracleAdv.run_ret]
        simp only [hx, ite_true]
        rfl
      · refine hmem T hI _ (fun _ => rfl) T₂ fun p hp => ?_
        rcases post_bin (a := fun i => (P.cond e.act e.ix).keyCount d.k i)
          (b := fun i => (P.out e.act e.ix).keyCount d.k i) p₁ p₂ p hp with h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
    · have hx' : (histExec h && Msg.isTrue (STm.eval (d.freshVal ν f) e.inp Empty.elim
          (STm.toFreshOnce d (P.cond e.act e.ix)))) = false := Bool.eq_false_iff.2 hx
      refine ⟨T₁, ?_, ?_⟩
      · rw [ite_eq_right_of_eq_false _ _ (by simp [hx']), OracleAdv.run_ret]
        simp only [Bool.not_eq_true] at hx
        simp only [hx, Bool.false_eq_true, ite_false]
      · refine hmem T hI _ (fun _ => rfl) T₁ fun p hp => ?_
        rcases p₁ p hp with h' | h'
        · exact Or.inl h'
        · exact Or.inr (by unfold keyUses; omega)
  · refine ⟨T, ?_, ?_⟩
    · simp [he, hen, hen', OracleAdv.run_ret]
    · simpa [he, hen] using hI

/-- The protocol with fresh names at the valuation `d.freshVal ν f`, keyed by `ν`. -/
noncomputable def onceKeyed (P : SqProto N F A) (d : OnceSpot N F)
    (f : N.Idx d.k → N.Val d.r) :
    KeyedSys (NameVal N) (SqHist F A) (SqEv F A) (SqOut F) where
  init := []
  step ν h e := SPComp.pure ((P.toFreshOnce d).stepK (d.freshVal ν f) h e)
  step₀ h _ := SPComp.pure (h, (false, .empty))
  uses _ _ := true

/-- **The oracle system as a mixture.** The view of the oracle protocol over the game of
`onceOracle` is the mixture over `d.freshDist` of the views of `P.toFreshOnce d`. -/
theorem view_onceGame (P : SqProto N F A) (d : OnceSpot N F) (hP : P.OncePos d)
    (hO : P.KeyOnce d.k) (enc : N.Val d.r → SqMsg F)
    (hemb : ∀ v, F.fn d.femb (.name d.r v) = enc v) (hρ : Function.Injective d.ρ)
    {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)) :
    view ((P.toOProt d.k enc).sys onceGame) Z =
      SPComp.bind (sampleFrom (ofPMF d.freshDist)) fun ν =>
        view ((P.toFreshOnce d).keyed.withKey ν) Z := by
  have hO' : ∀ f : N.Idx d.k → N.Val d.r,
      view (((P.toOProt d.k enc).keyed onceGame).withKey f) Z =
        SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
          view ((P.toFreshOnce d).keyed.withKey (d.freshVal ν f)) Z := by
    intro f
    choose T' hT' hTinv using fun ν h e T (hI : P.OnceInv d.k h T) =>
      P.run_prog_prfSim_once d hP hO enc hemb hρ f ν h e T hI
    refine (view_eq_of_stepMap_on (((P.toOProt d.k enc).keyed onceGame).withKey f)
      ((P.onceKeyed d f).lazy (PMF.uniformFintype (NameVal N)))
      (fun t => P.OnceInv d.k t.1.2 t.2) (fun t => t.1) ?_ rfl ?_ ?_ Z).trans ?_
    · intro p hp
      simp [KeyedSys.withKey, OProt.keyed] at hp
    · rintro ⟨⟨_ | ν, h⟩, T⟩ e hI
      · refine ⟨NameVal N, sampleFrom (ofPMF (nameDist N)), fun ν =>
          (((some ν, ((P.toFreshOnce d).stepK (d.freshVal ν f) h e).1), T' ν h e T hI),
            ((P.toFreshOnce d).stepK (d.freshVal ν f) h e).2), ?_,
          fun ν => hTinv ν h e T hI⟩
        simp only [KeyedSys.withKey, OProt.keyed, OProt.plugStep, toOProt, SimProto.oprot,
          simOProt, OracleAdv.run_rand, OracleAdv.run_bind, fun ν => hT' ν h e T hI,
          PMF.pure_bind, OracleAdv.run_ret]
        rw [sampleFrom_ofPMF_bind]
        simp [sampleFrom_ofPMF_pure, SPComp.bind_assoc, SPComp.pure_bind]
      · refine ⟨Unit, SPComp.pure (), fun _ =>
          (((some ν, ((P.toFreshOnce d).stepK (d.freshVal ν f) h e).1), T' ν h e T hI),
            ((P.toFreshOnce d).stepK (d.freshVal ν f) h e).2), ?_,
          fun _ => hTinv ν h e T hI⟩
        simp only [KeyedSys.withKey, OProt.keyed, OProt.plugStep, toOProt, SimProto.oprot,
          simOProt, OracleAdv.run_bind, hT' ν h e T hI, PMF.pure_bind, OracleAdv.run_ret]
        simp [sampleFrom_ofPMF_pure, SPComp.pure_bind]
    · rintro ⟨⟨_ | ν, h⟩, T⟩ e hI
      · simp only [KeyedSys.lazy, KeyedSys.lazyStep, onceKeyed, ite_true, KeyedSys.withKey,
          OProt.keyed, OProt.plugStep, toOProt, SimProto.oprot, simOProt, nameDist,
          OracleAdv.run_rand, OracleAdv.run_bind, fun ν => hT' ν h e T hI, PMF.pure_bind,
          OracleAdv.run_ret]
        rw [sampleFrom_ofPMF_bind]
        simp [sampleFrom_ofPMF_pure, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
      · simp only [KeyedSys.lazy, KeyedSys.lazyStep, onceKeyed, KeyedSys.withKey,
          OProt.keyed, OProt.plugStep, toOProt, SimProto.oprot, simOProt, OracleAdv.run_bind,
          hT' ν h e T hI, PMF.pure_bind, OracleAdv.run_ret]
        simp [sampleFrom_ofPMF_pure, SPComp.map, SPComp.pure_bind]
    · rw [KeyedSys.view_lazy _ _ (fun _ _ _ h => by simp [onceKeyed] at h),
        ofPMF_uniformFintype, sampleFrom_uniform]
      rfl
  rw [OProt.sys, KeyedSys.view_lazy _ _ (fun _ _ _ h => by simp [OProt.keyed] at h)]
  simp only [hO']
  rw [OnceSpot.freshDist, sampleFrom_ofPMF_bind, SPComp.bind_assoc]
  congr 1
  funext f
  rw [sampleFrom_ofPMF_map_bind, ofPMF_uniformFintype, sampleFrom_uniform]

end SqProto

/-! ## The rule -/

/-- **The random-function world of keys used once.** If each name `k[i]` is the key of at most
one hash call of one action instance and occurs nowhere else, the random-function world
`P.hashToRF d.k enc` and the protocol `P.toFreshOnce d`, in which each hash `h(t, k[i])` is the
fresh name `r[ρ i]`, are equivalent with bound `0`, whatever the hashed messages. -/
theorem indist_hashToRF_once [DecidableEq F.Hs] (P : SqProto N F A) (d : OnceSpot N F)
    (hP : P.OncePos d) (hO : P.KeyOnce d.k) (enc : N.Val d.r → SqMsg F)
    (hemb : ∀ v, F.fn d.femb (.name d.r v) = enc v) (hρ : Function.Injective d.ρ) :
    Indist (P.hashToRF d.k enc) (P.toFreshOnce d).sys fun _ _ => 0 := by
  intro ζ Z
  have hz : prTrue (SPComp.bind (view (P.hashToRF d.k enc) Z.input) Z.dist) Z.heap =
      prTrue (SPComp.bind (view ((P.toOProt d.k enc).sys onceGame) Z.input) Z.dist)
        Z.heap := by
    rw [SqProto.hashToRF, OProt.prTrue_view_sys, OProt.prTrue_view_sys,
      accept_rfKeyedGame_eq_once]
  rw [Env.gap, hz, P.view_onceGame d hP hO enc hemb hρ, (P.toFreshOnce d).view_sys,
    d.freshDist_eq hρ, ofPMF_uniformFintype, sampleFrom_uniform, absDiff_self]

open Classical in
/-- **Hashes under keys used once are fresh names.** If each name `k[i]` is the key of at most
one hash call of one action instance, of the hash `h₀` with `h₀(m, k[κ i]) = enc (G κ (i, m))`,
and occurs nowhere else, then `P` and the protocol `P.toFreshOnce d`, in which each such hash is
the fresh name `r[ρ i]`, are equivalent with bound, at the environment `Z`, the PRF advantage of
`G` against `prfRed P d.k enc Z`. -/
theorem prf_once [DecidableEq F.Hs] (P : SqProto N F A) (d : OnceSpot N F) (hP : P.OncePos d)
    (hO : P.KeyOnce d.k) (enc : N.Val d.r → SqMsg F)
    (hemb : ∀ v, F.fn d.femb (.name d.r v) = enc v) (hρ : Function.Injective d.ρ)
    (G : (N.Idx d.k → N.Val d.k) → HQuery F d.k → N.Val d.r)
    (hG : ∀ κ i m, F.hash d.h₀ m (.name d.k (κ i)) = enc (G κ (i, m))) :
    Indist P.sys (P.toFreshOnce d).sys fun _ Z => PRF_q_Advantage G (prfRed P d.k enc Z) := by
  have hK : P.KeyPos d.k d.h₀ := fun a i =>
    ⟨STm.keyPos_of_oncePos d _ (hP a i).1, STm.keyPos_of_oncePos d _ (hP a i).2⟩
  have h := (prf_rule P d.k d.h₀ hK enc G hG).trans
    (indist_hashToRF_once P d hP hO enc hemb hρ)
  intro ζ
  exact DistC.mono (h ζ) fun Z => by simp

end CatCrypt.Crypto.SquirrelLogic

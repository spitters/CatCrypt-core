/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.Output
public import CatCryptCore.Crypto.KeySchedule.UC

/-!
# Freshness of the keys read at an output name without children

In the ideal key-schedule game `gksIdeal I` the key package of an output name has pattern `F`:
an honest key is sampled at registration and compared with the logged keys, and a collision
ends the game. A key read by `GET` is therefore the key that the collision tests use. This file
compares the ideal game with the game `gksFresh I n`, in which the key package of the output
name `n` samples two keys at an honest registration: one for the log and the collision tests,
and an independent one for the table that `GET` reads.

The comparison holds for adversaries in two phases (`Phased`): no `GET` at `n` in the first
phase, and only `GET` queries in the second. An adversary that reads an honest key and then
registers a dishonest key with the same value ends the ideal game by the collision test
(`regK_F_of_logged`) and does not end `gksFresh I n`, so the restriction is needed.

The comparison has no counterpart among the numbered statements of Brzuska, Delignat-Lavaud,
Egger, Fournet, Kohbrok, Kohlweiss, IACR ePrint 2021/467 ("BDEFKK"): it serves the use of the
output keys of the ideal game by a protocol that reads them, which BDEFKK §5 argues informally,
without a theorem.

## Main definitions

* `Phased` — programs in two phases of queries.
* `splitStep`, `splitPkg` — the key package with separate keys for the log and the table.
* `gksOf`, `gksFresh` — the key-schedule game over a family of components, and the game with
  the split key package at `n`.
* `freshRed` — the reduction of an adversary of the game to the key package of `n`.
* `freshBound` — the statistical bound `2 · (q + 1)² · collProb u id`.

## Main results

* `advantage_gksOf` — replacing the component of `n` is the advantage of `freshRed`.
* `freshRed_phased` — the reduction of an adversary in two phases is in two phases.
* `keyPkg_split_le` — the key package at pattern `F` and the split key package.
* `get_fresh` — the ideal game and `gksFresh I n` differ by at most `freshBound`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Crypto.OracleAdv (AllQ)

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.CryptoVerifLogic (collProb map_apply_le_collProb)
open CatCrypt.Crypto.TLS.KeySchedule (Pat patAct map_le_map_of absDiff_le_bad)
open scoped ENNReal

variable {N L SH SQ SA W A Hs Sec : Type}

/-! ## Programs in two phases -/

section Phased

variable {Q R Q' R' β σ : Type}

/-- **A program in two phases**: queries of `P₁`, then from some query of `P₂` on only queries
of `P₂`. -/
def Phased (P₁ P₂ : Q → Prop) : OracleAdv Q R β → Prop
  | .ret _ => True
  | .rand _ f => ∀ x, Phased P₁ P₂ (f x)
  | .query q f => (P₁ q ∧ ∀ a, Phased P₁ P₂ (f a)) ∨ (P₂ q ∧ ∀ a, AllQ P₂ (f a))

/-- The queries of a program meet a weaker predicate. -/
theorem allQ_imp {P P' : Q → Prop} (h : ∀ q, P q → P' q) {X : OracleAdv Q R β}
    (hX : AllQ P X) : AllQ P' X := by
  induction X with
  | ret a => trivial
  | rand p k ih => exact fun c => ih c (hX c)
  | query d k ih => exact ⟨h d hX.1, fun r => ih r (hX.2 r)⟩

/-- A program of the second phase is a program in two phases. -/
theorem Phased.of_allQ {P₁ P₂ : Q → Prop} {X : OracleAdv Q R β} (hX : AllQ P₂ X) :
    Phased P₁ P₂ X := by
  induction X with
  | ret a => trivial
  | rand p k ih => exact fun c => ih c (hX c)
  | query d k ih => exact Or.inr ⟨hX.1, hX.2⟩

/-- The phases of a program meet weaker predicates. -/
theorem Phased.mono {P₁ P₂ P₁' P₂' : Q → Prop} (h₁ : ∀ q, P₁ q → P₁' q)
    (h₂ : ∀ q, P₂ q → P₂' q) {X : OracleAdv Q R β} (hX : Phased P₁ P₂ X) :
    Phased P₁' P₂' X := by
  induction X with
  | ret a => trivial
  | rand p k ih => exact fun c => ih c (hX c)
  | query d k ih =>
    rcases hX with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨h₁ d a, fun x => ih x (b x)⟩
    · exact Or.inr ⟨h₂ d a, fun x => allQ_imp h₂ (b x)⟩

/-- A program in two phases followed by programs of the second phase. -/
theorem Phased.bind {P₁ P₂ : Q → Prop} {β' : Type} {X : OracleAdv Q R β}
    {f : β → OracleAdv Q R β'} (hX : Phased P₁ P₂ X) (hf : ∀ b, AllQ P₂ (f b)) :
    Phased P₁ P₂ (X.bind f) := by
  induction X with
  | ret a => exact Phased.of_allQ (hf a)
  | rand p k ih => exact fun c => ih c (hX c)
  | query d k ih =>
    rcases hX with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a, fun x => ih x (b x)⟩
    · exact Or.inr ⟨a, fun x => AllQ.bind (b x) hf⟩

/-- A program of the first phase followed by programs in two phases. -/
theorem Phased.of_allQ_bind {P₁ P₂ : Q → Prop} {β' : Type} {X : OracleAdv Q R β}
    {f : β → OracleAdv Q R β'} (hX : AllQ P₁ X) (hf : ∀ b, Phased P₁ P₂ (f b)) :
    Phased P₁ P₂ (X.bind f) := by
  induction X with
  | ret a => exact hf a
  | rand p k ih => exact fun c => ih c (hX c)
  | query d k ih => exact Or.inl ⟨hX.1, fun x => ih x (hX.2 x)⟩

/-- **The simulation of a program in two phases** is in two phases, when the programs of the
simulator keep each phase. -/
theorem Phased.simulate {P₁ P₂ : Q → Prop} {P₁' P₂' : Q' → Prop}
    {impl : σ → Q → OracleAdv Q' R' (R × σ)}
    (h₁ : ∀ s d, P₁ d → AllQ P₁' (impl s d)) (h₂ : ∀ s d, P₂ d → AllQ P₂' (impl s d))
    {X : OracleAdv Q R β} (hX : Phased P₁ P₂ X) (s : σ) :
    Phased P₁' P₂' (OracleAdv.simulate impl X s) := by
  induction X generalizing s with
  | ret a => trivial
  | rand p k ih => exact fun c => ih c (hX c) s
  | query d k ih =>
    rcases hX with ⟨a, b⟩ | ⟨a, b⟩
    · exact Phased.of_allQ_bind (h₁ s d a) fun x => ih x.1 (b x.1) x.2
    · exact Phased.of_allQ (AllQ.bind (h₂ s d a) fun x => AllQ.simulate h₂ (b x.1) x.2)

/-- The simulation of the names other than `i` keeps the phases of the queries at `i`. -/
theorem isumSim_phased {ι : Type} [DecidableEq ι] {α : Type} (i : ι)
    (K : (j : {j // j ≠ i}) → KeyedGame Q R) (P₁ P₂ : Q → Prop)
    (B : OracleAdv (Σ _ : ι, Q) (Σ _ : ι, R) α)
    (hB : Phased (fun d => d.1 = i → P₁ d.2) (fun d => d.1 = i → P₂ d.2) B)
    (r : isumState K) : Phased P₁ P₂ (isumSim i K B r) := by
  induction B generalizing r with
  | ret a => trivial
  | rand p f ih => exact fun x => ih x (hB x) r
  | query d f ih =>
    obtain ⟨j, q⟩ := d
    by_cases h : j = i
    · subst h
      simp only [isumSim, dite_true]
      rcases hB with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a rfl, fun x => ih _ (b _) r⟩
      · exact Or.inr ⟨a rfl, fun x => isumSim_allQ _ _ _ _ (b _) r⟩
    · simp only [isumSim, h, dite_false]
      rcases hB with ⟨a, b⟩ | ⟨a, b⟩
      · exact fun x => ih _ (b _) _
      · exact fun x => Phased.of_allQ (isumSim_allQ _ _ _ _ (b _) _)

/-- **Identical until bad, for two oracles from one state**: the acceptances differ by at most
the probability of a bad final state under the first oracle. -/
theorem accept_absDiff_le_bad {S D : Type} (O₁ O₂ : S → D → PMF (R × S)) (bad : S → Bool)
    (hmono : ∀ s d, bad s = true → ∀ z ∈ (O₁ s d).support, bad z.2 = true)
    (hle : ∀ s d z, bad s = false → bad z.2 = false → O₁ s d z ≤ O₂ s d z)
    (Z : OracleAdv D R Bool) (s : S) :
    absDiff (((OracleAdv.run O₁ Z s).map Prod.fst) true)
        (((OracleAdv.run O₂ Z s).map Prod.fst) true) ≤
      ((OracleAdv.run O₁ Z s).map fun x => bad x.2) true :=
  absDiff_le_bad _ _ bad fun y hy =>
    TLS.KeySchedule.OracleAdv.run_le_off_bad O₁ O₂ bad hmono hle Z s y hy

variable {S T γ : Type}

/-- **Mixtures with one image under a projection** give one mixture of a family of distributions
that factors through the projection. -/
theorem bind_eq_of_map_eq {α : Type} (p p' : PMF α) (π : α → T) (F : α → PMF γ)
    (hp : p.map π = p'.map π) (hF : ∀ a b, π a = π b → F a = F b) : p.bind F = p'.bind F := by
  obtain ⟨G, rfl⟩ : ∃ G : T → PMF γ, F = G ∘ π :=
    ⟨Function.extend π F (fun _ => p.bind F), funext fun a =>
      ((Function.FactorsThrough.extend_apply (fun a b h => hF a b h)
      (fun _ => p.bind F) a)).symm⟩
  rw [← PMF.bind_map, ← PMF.bind_map, hp]

/-- **Runs of two oracles related by a projection of the state**: when the calls of the two
oracles at states with one projection have one image, so have the runs. -/
theorem run_map_eq_of_proj (O₁ O₂ : S → Q → PMF (R × S)) (π : S → T)
    (h : ∀ σ₁ σ₂ d, π σ₁ = π σ₂ →
      (O₁ σ₁ d).map (Prod.map id π) = (O₂ σ₂ d).map (Prod.map id π))
    (Z : OracleAdv Q R β) (σ₁ σ₂ : S) (hσ : π σ₁ = π σ₂) :
    (OracleAdv.run O₁ Z σ₁).map (Prod.map id π) =
      (OracleAdv.run O₂ Z σ₂).map (Prod.map id π) := by
  classical
  let sec : T → S := fun t => if hx : ∃ τ, π τ = t then hx.choose else σ₁
  have hsec : ∀ τ, π (sec (π τ)) = π τ := fun τ => by
    have hx : ∃ τ', π τ' = π τ := ⟨τ, rfl⟩
    simp only [sec, hx, ↓reduceDIte]
    exact hx.choose_spec
  let O' : T → Q → PMF (R × T) := fun t d => (O₂ (sec t) d).map (Prod.map id π)
  rw [OracleAdv.run_map_state O₁ O' π (fun τ d => h τ (sec (π τ)) d (hsec τ).symm),
    OracleAdv.run_map_state O₂ O' π
      (fun τ d => (h τ τ d rfl).symm.trans (h τ (sec (π τ)) d (hsec τ).symm)), hσ]

/-- A run of a program whose queries keep the state ends in the state it starts from. -/
theorem run_map_eq_pure_of_allQ (O : S → Q → PMF (R × S)) (P : Q → Prop) (g : S → γ)
    (hO : ∀ σ d, P d → ∃ a, O σ d = PMF.pure (a, σ)) (Z : OracleAdv Q R β) (hZ : AllQ P Z)
    (σ : S) : (OracleAdv.run O Z σ).map (fun x => g x.2) = PMF.pure (g σ) := by
  induction Z with
  | ret a => simp only [OracleAdv.run_ret, PMF.pure_map]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.map_bind, fun b => ih b (hZ b), PMF.bind_const]
  | query d k ih =>
    obtain ⟨a, ha⟩ := hO σ d hZ.1
    rw [OracleAdv.run_query, ha, PMF.pure_bind]
    exact ih a (hZ.2 a)

/-- **Runs of a program in two phases related by a projection of the state**: the calls of the
first phase are related by the projection, the calls of the second keep the state, and the
observation `g` factors through the projection. -/
theorem run_map_eq_of_proj_phased (O₁ O₂ : S → Q → PMF (R × S)) (π : S → T) (P₁ P₂ : Q → Prop)
    (g : S → γ) (hg : ∀ σ₁ σ₂, π σ₁ = π σ₂ → g σ₁ = g σ₂)
    (h₁ : ∀ σ₁ σ₂ d, P₁ d → π σ₁ = π σ₂ →
      (O₁ σ₁ d).map (Prod.map id π) = (O₂ σ₂ d).map (Prod.map id π))
    (h₂ : ∀ σ d, P₂ d → (∃ a, O₁ σ d = PMF.pure (a, σ)) ∧ ∃ a, O₂ σ d = PMF.pure (a, σ))
    (Z : OracleAdv Q R β) (hZ : Phased P₁ P₂ Z) (σ₁ σ₂ : S) (hσ : π σ₁ = π σ₂) :
    (OracleAdv.run O₁ Z σ₁).map (fun x => g x.2) =
      (OracleAdv.run O₂ Z σ₂).map (fun x => g x.2) := by
  induction Z generalizing σ₁ σ₂ with
  | ret a => simp only [OracleAdv.run_ret, PMF.pure_map, hg σ₁ σ₂ hσ]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.map_bind]
    exact congrArg _ (funext fun b => ih b (hZ b) σ₁ σ₂ hσ)
  | query d k ih =>
    rcases hZ with ⟨hd, hk⟩ | ⟨hd, hk⟩
    · have e : ∀ x : R × S, (OracleAdv.run O₂ (k x.1) x.2).map (fun x => g x.2) =
          (OracleAdv.run O₁ (k x.1) x.2).map (fun x => g x.2) :=
        fun x => (ih x.1 (hk x.1) x.2 x.2 rfl).symm
      simp only [OracleAdv.run_query, PMF.map_bind, e]
      refine bind_eq_of_map_eq _ _ (Prod.map id π) _ (h₁ σ₁ σ₂ d hd hσ) fun x y hxy => ?_
      obtain ⟨hx1, hx2⟩ := Prod.ext_iff.1 hxy
      simp only [Prod.map_fst, Prod.map_snd, id] at hx1 hx2
      rw [ih x.1 (hk x.1) x.2 y.2 hx2, hx1, e y]
    · have hA : AllQ P₂ (OracleAdv.query d k) := ⟨hd, hk⟩
      rw [run_map_eq_pure_of_allQ O₁ P₂ g (fun σ d hd => (h₂ σ d hd).1) _ hA,
        run_map_eq_pure_of_allQ O₂ P₂ g (fun σ d hd => (h₂ σ d hd).2) _ hA, hg σ₁ σ₂ hσ]

/-- **A run with a part of the state sampled afresh**: when sampling the part `F` before a call
is sampling it after the call, sampling it before a run is sampling it after the run. -/
theorem run_bind_fill (O : S → Q → PMF (R × S)) (F : S → PMF S)
    (hO : ∀ σ d, (F σ).bind (fun σ' => O σ' d) =
      (O σ d).bind fun z => (F z.2).map fun σ' => (z.1, σ'))
    (Z : OracleAdv Q R β) (σ : S) :
    (F σ).bind (fun σ' => OracleAdv.run O Z σ') =
      (OracleAdv.run O Z σ).bind fun z => (F z.2).map fun σ' => (z.1, σ') := by
  induction Z generalizing σ with
  | ret a =>
    simp only [OracleAdv.run_ret, PMF.pure_bind]
    exact PMF.bind_pure_comp _ _
  | rand p k ih =>
    simp only [OracleAdv.run_rand]
    rw [PMF.bind_comm]
    simp only [ih, PMF.bind_bind]
  | query d k ih =>
    simp only [OracleAdv.run_query]
    rw [← PMF.bind_bind, hO, PMF.bind_bind, PMF.bind_bind]
    refine congrArg _ (funext fun z => ?_)
    rw [PMF.bind_map]
    exact ih z.1 z.2

/-- A program all of whose queries satisfy `P₁` and `P₂` asks queries satisfying both. -/
theorem allQ_and {P₁ P₂ : Q → Prop} {X : OracleAdv Q R β}
    (h₁ : AllQ P₁ X) (h₂ : AllQ P₂ X) : AllQ (fun d => P₁ d ∧ P₂ d) X := by
  induction X with
  | ret a => trivial
  | rand p k ih => exact fun x => ih x (h₁ x) (h₂ x)
  | query d k ih => exact ⟨⟨h₁.1, h₂.1⟩, fun a => ih a (h₁.2 a) (h₂.2 a)⟩

section TwoOracles

variable {S₁ S₂ υ : Type}

/-- **A run against two oracles related by a sampled map of the state**: when sampling the
state of the first oracle from that of the second by `F` before a call is the call of the second
followed by `F`, at the queries satisfying `P` and the states satisfying `Inv`, the same holds
for a run of a program whose queries satisfy `P`. -/
theorem run_bind_fill₂ (O₁ : S₁ → Q → PMF (R × S₁)) (O₂ : S₂ → Q → PMF (R × S₂))
    (F : S₂ → PMF S₁) (P : Q → Prop) (Inv : S₂ → Prop)
    (hO : ∀ σ d, Inv σ → P d → (F σ).bind (fun σ' => O₁ σ' d) =
      (O₂ σ d).bind fun z => (F z.2).map fun σ' => (z.1, σ'))
    (hI : ∀ σ d, Inv σ → P d → ∀ z ∈ (O₂ σ d).support, Inv z.2)
    (Z : OracleAdv Q R β) (hZ : AllQ P Z) (σ : S₂) (hσ : Inv σ) :
    (F σ).bind (fun σ' => OracleAdv.run O₁ Z σ') =
      (OracleAdv.run O₂ Z σ).bind fun z => (F z.2).map fun σ' => (z.1, σ') := by
  induction Z generalizing σ with
  | ret a =>
    simp only [OracleAdv.run_ret, PMF.pure_bind]
    exact PMF.bind_pure_comp _ _
  | rand p k ih =>
    simp only [OracleAdv.run_rand]
    rw [PMF.bind_comm]
    simp only [fun b => ih b (hZ b) σ hσ, PMF.bind_bind]
  | query d k ih =>
    simp only [OracleAdv.run_query]
    rw [← PMF.bind_bind, hO σ d hσ hZ.1, PMF.bind_bind, PMF.bind_bind]
    refine PMF.bind_congr_support _ _ _ fun z hz => ?_
    rw [PMF.bind_map]
    exact ih z.1 (hZ.2 z.1) z.2 (hI σ d hσ hZ.1 z hz)

/-- The sampled map `F` of states under the state of a protocol. -/
noncomputable def liftF (F : S₂ → PMF S₁) (x : υ × S₂) : PMF (υ × S₁) :=
  (F x.2).map fun σ' => (x.1, σ')

/-- **The sampled map of the state under a protocol**: the relation of `run_bind_fill₂` between
two oracles passes to their composites with a protocol whose programs ask queries satisfying
`P'`. -/
theorem simOracle_bind_fill (impl : υ → Q → OracleAdv Q' R' (R × υ))
    (O₁ : S₁ → Q' → PMF (R' × S₁)) (O₂ : S₂ → Q' → PMF (R' × S₂))
    (F : S₂ → PMF S₁) (P : Q → Prop) (P' : Q' → Prop) (Inv : S₂ → Prop)
    (himpl : ∀ u d, P d → AllQ P' (impl u d))
    (hO : ∀ σ d, Inv σ → P' d → (F σ).bind (fun σ' => O₁ σ' d) =
      (O₂ σ d).bind fun z => (F z.2).map fun σ' => (z.1, σ'))
    (hI : ∀ σ d, Inv σ → P' d → ∀ z ∈ (O₂ σ d).support, Inv z.2)
    (x : υ × S₂) (d : Q) (hx : Inv x.2) (hd : P d) :
    (liftF F x).bind (fun x' => OracleAdv.simOracle impl O₁ x' d) =
      (OracleAdv.simOracle impl O₂ x d).bind fun z => (liftF F z.2).map fun x' => (z.1, x') := by
  have h := run_bind_fill₂ O₁ O₂ F P' Inv hO hI (impl x.1 d) (himpl x.1 d hd) x.2 hx
  have h' := congrArg (PMF.map fun y : (R × υ) × S₁ => (y.1.1, (y.1.2, y.2))) h
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at h'
  simp only [liftF, OracleAdv.simOracle, PMF.bind_map, Function.comp_def, PMF.map_comp]
  exact h'

/-- The invariant of the states of the second oracle passes to the composite with a
protocol. -/
theorem simOracle_inv (impl : υ → Q → OracleAdv Q' R' (R × υ))
    (O₂ : S₂ → Q' → PMF (R' × S₂)) (P : Q → Prop) (P' : Q' → Prop) (Inv : S₂ → Prop)
    (himpl : ∀ u d, P d → AllQ P' (impl u d))
    (hI : ∀ σ d, Inv σ → P' d → ∀ z ∈ (O₂ σ d).support, Inv z.2)
    (x : υ × S₂) (d : Q) (hx : Inv x.2) (hd : P d) :
    ∀ z ∈ (OracleAdv.simOracle impl O₂ x d).support, Inv z.2.2 := by
  intro z hz
  simp only [OracleAdv.simOracle, PMF.support_map, Set.mem_image] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact AllQ.run_inv O₂ Inv P' (fun s q hs hq => hI s q hs hq)
    (impl x.1 d) (himpl x.1 d hd) x.2 hx y hy

end TwoOracles

/-- A counter that a call raises by at most one is raised by at most `n` in a run of a program
of at most `n` queries. -/
theorem run_support_count_le (O : S → Q → PMF (R × S)) (c : S → ℕ)
    (hO : ∀ σ d, ∀ x ∈ (O σ d).support, c x.2 ≤ c σ + 1) (Z : OracleAdv Q R β) (n : ℕ)
    (hZ : Z.IsQueryBound n) (σ : S) :
    ∀ x ∈ (OracleAdv.run O Z σ).support, c x.2 ≤ c σ + n := by
  induction Z generalizing n σ with
  | ret a =>
    intro x hx
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx
    subst hx
    exact Nat.le_add_right _ _
  | rand p k ih =>
    intro x hx
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hx
    obtain ⟨b, -, hx⟩ := hx
    exact ih b n (hZ b) σ x hx
  | query d k ih =>
    intro x hx
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    cases n with
    | zero => exact hZ.elim
    | succ n =>
      have h1 := ih y.1 n (hZ y.1) y.2 x hx
      have h2 := hO σ d y hy
      omega

end Phased

/-! ## Bounds on probabilities of events -/

section Bounds

variable {α α' ζ : Type}

/-- A mixture gives an outcome at most a bound of every component of the support. -/
theorem bind_apply_le_of_support (p : PMF α) (Qf : α → PMF ζ) (z : ζ) (c : ℝ≥0∞)
    (h : ∀ a ∈ p.support, Qf a z ≤ c) : (p.bind Qf) z ≤ c := by
  rw [PMF.bind_apply]
  calc ∑' a, p a * Qf a z ≤ ∑' a, p a * c :=
        tsum_le_tsum fun a => by
          by_cases ha : a ∈ p.support
          · gcongr
            exact h a ha
          · rw [(PMF.apply_eq_zero_iff p a).2 ha, zero_mul, zero_mul]
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **The union bound** for two events. -/
theorem map_or_true_le (p : PMF α) (F G : α → Bool) :
    (p.map fun x => F x || G x) true ≤ (p.map F) true + (p.map G) true := by
  simp only [PMF.map_apply]
  rw [← tsum_add]
  refine tsum_le_tsum fun a => ?_
  cases F a <;> cases G a <;> simp

/-- **The union bound for a pair of independent samples**, the second event of the second
sample only. -/
theorem bind_map_or_le (p : PMF α) (q : PMF α') (H : α → α' → Bool) (G : α' → Bool) :
    (p.bind fun a => q.map fun b => H a b || G b) true ≤
      (p.bind fun a => q.map fun b => H a b) true + (q.map G) true := by
  have e1 : (p.bind fun a => q.map fun b => H a b || G b) =
      (p.bind fun a => q.map fun b => (a, b)).map (fun x => H x.1 x.2 || G x.2) := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have e2 : (p.bind fun a => q.map fun b => H a b) =
      (p.bind fun a => q.map fun b => (a, b)).map (fun x => H x.1 x.2) := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  have e3 : q.map G = (p.bind fun a => q.map fun b => (a, b)).map (fun x => G x.2) := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  rw [e1, e2, e3]
  exact map_or_true_le _ _ _

/-- Two independent samples in either order. -/
theorem bind_map_comm {γ : Type} (p : PMF α) (q : PMF α') (g : α → α' → γ) :
    (p.bind fun a => q.map (g a)) = q.bind fun b => p.map fun a => g a b := by
  simp only [← PMF.bind_pure_comp]
  exact PMF.bind_comm _ _ _

end Bounds

/-! ## Queries of the two phases -/

/-- A `GET` of a key package. -/
def getQ : HQ N L SH SQ W A Hs Sec → Prop
  | ⟨.key _, .get _⟩ => True
  | _ => False

/-- A query of a key package that registers no key. -/
def notSet : CQ N L SH SQ W A Hs Sec → Prop
  | .set _ _ _ => False
  | _ => True

/-- A query that neither reads nor evaluates a key of `n` asks no `GET` of the key package of
`n`. -/
theorem cleanAt_notGet (n : N) (d : HQ N L SH SQ W A Hs Sec) (hd : cleanAt n d) :
    d.1 = .key n → notGet d.2 := by
  obtain ⟨i, c⟩ := d
  intro e
  have h := hd e
  cases c <;> first | exact h.elim | trivial

/-- A `GET` registers no key. -/
theorem getQ_notSet (n : N) (d : HQ N L SH SQ W A Hs Sec) (hd : getQ d) :
    d.1 = .key n → notSet d.2 := by
  obtain ⟨i, c⟩ := d
  intro _
  cases i <;> cases c <;> first | exact False.elim hd | trivial

variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec]

/-! ## The key package with separate keys for the log and the table -/

/-- The table with the honest key at `h` replaced by `v`. -/
def reTab (h : GH N SH A) (v : Sec) (σ : KPSt N L SH W A Hs Sec) : KPSt N L SH W A Hs Sec :=
  { σ with tab := Function.update σ.tab h ((σ.tab h).map fun x => if x.2 then (v, true) else x) }

/-- **One query of the split key package**: the step of the key package with sampled honest
keys, where a registration at a new handle samples a second key from `u₂` and stores it in the
table when the registered key is honest. The log and the collision test keep the first key. -/
noncomputable def splitStep (u₁ u₂ : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (pat : Pat) (σ : KPSt N L SH W A Hs Sec)
    (q : CQ N L SH SQ W A Hs Sec) : PMF (CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec) :=
  match q with
  | .set h _ _ => u₂.bind fun v => (keyStep u₁ f dom true evl pat σ q).map fun r =>
      (r.1, if (σ.tab h).isNone then reTab h v r.2 else r.2)
  | _ => keyStep u₁ f dom true evl pat σ q

/-- **The split key package of one name** as a keyed game. -/
noncomputable def splitPkg (u₁ u₂ : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (z : Option (GH N SH A × Sec)) (evl : Bool) (pat : Pat) :
    KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) where
  Key := Unit
  State := KPSt N L SH W A Hs Sec
  keyDist := PMF.pure ()
  oracle _ σ q := splitStep u₁ u₂ f dom evl pat σ q
  init := kpInit z

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] in
/-- **The collision test of pattern `F`**: the registration of a key whose value is logged
aborts and keeps the state. -/
theorem regK_F_of_logged (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool) (k : Sec)
    (hk : logHonP σ.log k ≠ none) : regK (SA := SA) .F σ h hon k = (.abort, σ) := by
  unfold regK
  rcases hl : logHonP σ.log k with _ | hon'
  · exact absurd hl hk
  · simp [patAct]

/-- A step of a key package keeps a pair of logged keys with one value. -/
theorem keyStep_dupH_mono (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (hσ : dupH σ.log = true) :
    ∀ x ∈ (keyStep (SA := SA) u f dom ideal evl p σ q).support, dupH x.2.log = true := by
  intro x hx
  rcases keyStep_log u f dom ideal evl p σ q x hx with e | ⟨_, _, _, _, -, -, -, e⟩
  · rw [e]
    exact hσ
  · rw [e, dupH_append, hσ]
    rfl

/-- The log after a step of the split key package is the log after a step of the key
package. -/
theorem splitStep_log (u₁ u₂ : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hz : z ∈ (splitStep u₁ u₂ f dom evl p σ q).support) :
    ∃ z' ∈ (keyStep (SA := SA) u₁ f dom true evl p σ q).support, z.2.log = z'.2.log := by
  cases q with
  | set h hon k =>
    simp only [splitStep, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hz
    obtain ⟨v, -, z', hz', rfl⟩ := hz
    refine ⟨z', hz', ?_⟩
    dsimp only
    split <;> rfl
  | _ => exact ⟨z, hz, rfl⟩

/-- A step of the split key package keeps a pair of logged keys with one value. -/
theorem splitStep_dupH_mono (u₁ u₂ : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec)
    (q : CQ N L SH SQ W A Hs Sec) (hσ : dupH σ.log = true) :
    ∀ x ∈ (splitStep (SA := SA) u₁ u₂ f dom evl p σ q).support, dupH x.2.log = true := by
  intro x hx
  obtain ⟨z', hz', e⟩ := splitStep_log u₁ u₂ f dom evl p σ q x hx
  rw [e]
  exact keyStep_dupH_mono u₁ f dom true evl p σ q hσ z' hz'

/-- **A step of the split key package at pattern `D` gives at most the mass of the step at
pattern `F`** to every outcome whose log holds no two keys with one value of which one is
honest. -/
theorem splitStep_D_le_F (u₁ u₂ : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (σ : KPSt N L SH W A Hs Sec)
    (q : CQ N L SH SQ W A Hs Sec) (y : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hy : dupH y.2.log = false) :
    splitStep u₁ u₂ f dom evl .D σ q y ≤ splitStep u₁ u₂ f dom evl .F σ q y := by
  cases q with
  | set h hon k =>
    simp only [splitStep, PMF.bind_apply]
    refine tsum_le_tsum fun v => mul_le_mul' le_rfl ?_
    refine map_le_map_of _ _ _ (fun r => dupH r.2.log = false) (fun x hx => ?_) y hy
    refine keyStep_D_le_F u₁ f dom true evl σ _ x ?_
    revert hx
    dsimp only
    split <;> exact id
  | _ =>
    simp only [splitStep]
    exact keyStep_D_le_F u₁ f dom true evl σ _ y hy

/-! ## Steps at pattern `D` -/

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] in
/-- An honest registration at pattern `D` stores and logs the key. -/
theorem regK_D_true (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (k : Sec) :
    regK (SA := SA) .D σ h true k = (.hdl h, { σ with
      tab := Function.update σ.tab h (some (k, true)), log := σ.log ++ [(h, k, true)] }) := by
  unfold regK
  rcases logHonP σ.log k with _ | b
  · rfl
  · cases b <;> rfl

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] in
/-- A dishonest registration at pattern `D` aborts when a dishonest key with its value is
logged, and otherwise stores and logs the key. -/
theorem regK_D_false (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (k : Sec) :
    regK (SA := SA) .D σ h false k =
      if σ.log.any (fun e => decide (e.2.1 = k) && !e.2.2) then (.abort, σ) else
        (.hdl h, { σ with
          tab := Function.update σ.tab h (some (k, false)), log := σ.log ++ [(h, k, false)] }) := by
  unfold regK logHonP
  split_ifs <;> rfl

/-- A registration at a handle with a key keeps the state. -/
theorem splitStep_set_some (u₁ u₂ : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec)
    (h : GH N SH A) (hon : Bool) (k : Sec) (x : Sec × Bool) (ht : σ.tab h = some x) :
    splitStep (SQ := SQ) (SA := SA) u₁ u₂ f dom evl p σ (.set h hon k) = PMF.pure (.hdl h, σ) := by
  simp [splitStep, keyStep, ht, PMF.pure_map, PMF.bind_const]

/-- An honest registration of the key package at pattern `D` at a new handle. -/
theorem keyStep_set_none_true (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A)
    (k : Sec) (ht : σ.tab h = none) :
    keyStep (SQ := SQ) (SA := SA) u f dom true evl .D σ (.set h true k) =
      u.map fun k' => (.hdl h, ⟨Function.update σ.tab h (some (k', true)),
        σ.log ++ [(h, k', true)], σ.rf⟩) := by
  simp only [keyStep, ht, Bool.and_self, ↓reduceIte, regK_D_true]

/-- A dishonest registration of the key package at a new handle. -/
theorem keyStep_set_none_false (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A)
    (k : Sec) (ht : σ.tab h = none) :
    keyStep (SQ := SQ) (SA := SA) u f dom true evl .D σ (.set h false k) =
      PMF.pure (regK .D σ h false k) := by
  simp [keyStep, ht, PMF.pure_map]

/-- An honest registration of the split key package at pattern `D` at a new handle: the table
holds a sample of `u₂` and the log a sample of `u₁`. -/
theorem splitStep_set_none_true (u₁ u₂ : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A)
    (k : Sec) (ht : σ.tab h = none) :
    splitStep (SQ := SQ) (SA := SA) u₁ u₂ f dom evl .D σ (.set h true k) =
      u₂.bind fun v => u₁.map fun k' => (.hdl h, ⟨Function.update σ.tab h (some (v, true)),
        σ.log ++ [(h, k', true)], σ.rf⟩) := by
  simp only [splitStep, keyStep_set_none_true u₁ f dom evl σ h k ht, ht, PMF.map_comp]
  refine congrArg _ (funext fun v => congrArg (PMF.map · u₁) (funext fun k' => ?_))
  simp [reTab, Function.update_idem]

/-- A dishonest registration of the split key package at a new handle. -/
theorem splitStep_set_none_false (u₁ u₂ : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A)
    (k : Sec) (ht : σ.tab h = none) :
    splitStep (SQ := SQ) (SA := SA) u₁ u₂ f dom evl .D σ (.set h false k) =
      PMF.pure (regK .D σ h false k) := by
  simp only [splitStep, keyStep_set_none_false u₁ f dom evl σ h k ht, ht, PMF.pure_map,
    Option.isNone_none, ↓reduceIte, regK_D_false]
  split_ifs
  · have e : Function.update σ.tab h none = σ.tab := by
      rw [← ht]
      exact Function.update_eq_self h σ.tab
    simp [reTab, ht, PMF.bind_const, e]
  · simp [reTab, Function.update_idem, PMF.bind_const]

/-- A query of the split key package that registers no key is a query of the key package. -/
theorem splitStep_notSet (u₁ u₂ : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec)
    (q : CQ N L SH SQ W A Hs Sec) (hq : notSet q) :
    splitStep (SA := SA) u₁ u₂ f dom evl p σ q = keyStep u₁ f dom true evl p σ q := by
  cases q <;> first | exact hq.elim | rfl

/-- **A step that registers no key ignores the log and keeps it.** -/
theorem keyStep_log_irrel (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (hq : notSet q) (l : List (GH N SH A × Sec × Bool)) :
    keyStep (SA := SA) u f dom ideal evl p { σ with log := l } q =
      (keyStep u f dom ideal evl p σ q).map fun z => (z.1, { z.2 with log := l }) := by
  cases q with
  | set h hon k => exact hq.elim
  | get h => rcases ht : σ.tab h with _ | x <;> simp [keyStep, ht, PMF.pure_map]
  | has h => rcases ht : σ.tab h with _ | x <;> simp [keyStep, ht, PMF.pure_map]
  | eval h x =>
    rcases ht : σ.tab h with _ | y
    · simp [keyStep, ht, PMF.pure_map]
    · by_cases hd : dom x = true
      · by_cases he : (evl && y.2) = true
        · rcases hr : σ.rf (h, x) with _ | v
          · simp [keyStep, ht, hd, he, hr, PMF.map_comp, Function.comp_def]
          · simp [keyStep, ht, hd, he, hr, PMF.pure_map]
        · simp [keyStep, ht, hd, he, PMF.pure_map]
      · simp [keyStep, ht, hd, PMF.pure_map]
  | _ => simp [keyStep, PMF.pure_map]

/-! ## The honest keys of the log are not observed -/

/-- A log entry with its key forgotten when it is honest. -/
def hideE (e : GH N SH A × Sec × Bool) : GH N SH A × Option Sec × Bool :=
  (e.1, if e.2.2 then none else some e.2.1, e.2.2)

/-- The state of a key package with the honest keys of its log forgotten. -/
def hideLog (σ : KPSt N L SH W A Hs Sec) :
    (GH N SH A → Option (Sec × Bool)) × List (GH N SH A × Option Sec × Bool) ×
      (GH N SH A × DIn L W Hs → Option Sec) :=
  (σ.tab, σ.log.map hideE, σ.rf)

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] in
/-- The test of a dishonest logged key with the value `k` reads only the dishonest keys. -/
theorem any_dis_hideE (l : List (GH N SH A × Sec × Bool)) (k : Sec) :
    l.any (fun e => decide (e.2.1 = k) && !e.2.2) =
      (l.map hideE).any (fun e => decide (e.2.1 = some k) && !e.2.2) := by
  rw [List.any_map]
  refine congrArg _ (funext fun e => ?_)
  rcases e with ⟨_, _, _ | _⟩ <;> simp [hideE]

/-- **The key package and the split key package at pattern `D` are related by `hideLog`.** -/
theorem keyStep_split_hideLog (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool)
    (σ₁ σ₂ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (hσ : hideLog σ₁ = hideLog σ₂) :
    (keyStep (SA := SA) u f dom true evl .D σ₁ q).map (Prod.map id hideLog) =
      (splitStep u u f dom evl .D σ₂ q).map (Prod.map id hideLog) := by
  obtain ⟨t, l₁, r⟩ := σ₁
  obtain ⟨t₂, l₂, r₂⟩ := σ₂
  simp only [hideLog, Prod.mk.injEq] at hσ
  obtain ⟨rfl, hl, rfl⟩ := hσ
  by_cases hq : notSet q
  · let σ₀ : KPSt N L SH W A Hs Sec := ⟨t, [], r⟩
    rw [splitStep_notSet _ _ _ _ _ _ _ _ hq,
      show (⟨t, l₁, r⟩ : KPSt N L SH W A Hs Sec) = { σ₀ with log := l₁ } from rfl,
      show (⟨t, l₂, r⟩ : KPSt N L SH W A Hs Sec) = { σ₀ with log := l₂ } from rfl,
      keyStep_log_irrel _ _ _ _ _ _ _ _ hq, keyStep_log_irrel _ _ _ _ _ _ _ _ hq]
    simp only [PMF.map_comp, Function.comp_def, Prod.map, id, hideLog, hl]
  cases q with
  | set h hon k =>
    rcases ht : t h with _ | x
    · cases hon
      · rw [keyStep_set_none_false _ _ _ _ _ _ _ ht, splitStep_set_none_false _ _ _ _ _ _ _ _ ht,
          regK_D_false, regK_D_false]
        dsimp only
        rw [any_dis_hideE l₁, any_dis_hideE l₂, hl]
        split_ifs <;> simp [PMF.pure_map, hideLog, hl]
      · rw [keyStep_set_none_true _ _ _ _ _ _ _ ht, splitStep_set_none_true _ _ _ _ _ _ _ _ ht]
        simp only [PMF.map_comp, PMF.map_bind, Function.comp_def, Prod.map, id, hideLog,
          List.map_append, List.map_cons, List.map_nil, hl, hideE, ↓reduceIte]
        rw [← PMF.bind_pure_comp]
        refine congrArg _ (funext fun v => ?_)
        exact (PMF.map_const u _).symm
    · simp [splitStep, keyStep, ht, PMF.pure_map, PMF.bind_const, hideLog, hl]
  | _ => exact (hq trivial).elim

/-! ## The honest keys of the log sampled afresh -/

/-- A log entry with its key replaced by a sample of `u` when it is honest. -/
noncomputable def fillE (u : PMF Sec) (e : GH N SH A × Sec × Bool) :
    PMF (GH N SH A × Sec × Bool) :=
  if e.2.2 then u.map fun x => (e.1, x, true) else PMF.pure e

/-- A log with each honest key replaced by an independent sample of `u`. -/
noncomputable def fillLog (u : PMF Sec) :
    List (GH N SH A × Sec × Bool) → PMF (List (GH N SH A × Sec × Bool))
  | [] => PMF.pure []
  | e :: l => (fillE u e).bind fun e' => (fillLog u l).map fun l' => e' :: l'

/-- A state of a key package with each honest key of its log replaced by an independent sample
of `u`. -/
noncomputable def fillSt (u : PMF Sec) (σ : KPSt N L SH W A Hs Sec) :
    PMF (KPSt N L SH W A Hs Sec) :=
  (fillLog u σ.log).map fun l => { σ with log := l }

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] [DecidableEq Sec] in
/-- Sampling the honest keys of a log with an entry appended samples the key of the entry
last. -/
theorem fillLog_append (u : PMF Sec) (l : List (GH N SH A × Sec × Bool))
    (e : GH N SH A × Sec × Bool) :
    fillLog u (l ++ [e]) = (fillLog u l).bind fun l' => (fillE u e).map fun e' => l' ++ [e'] := by
  induction l with
  | nil =>
    simp only [List.nil_append, fillLog, PMF.pure_map, PMF.pure_bind]
    exact PMF.bind_pure_comp _ _
  | cons a l ih =>
    simp only [List.cons_append, fillLog, ih, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def]

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] [DecidableEq Sec] in
/-- A log with sampled honest keys agrees with the log at its dishonest keys and its honesty. -/
theorem fillLog_hide (u : PMF Sec) (l : List (GH N SH A × Sec × Bool)) :
    ∀ l' ∈ (fillLog u l).support, l'.map hideE = l.map hideE := by
  induction l with
  | nil =>
    intro l' hl
    simp only [fillLog, PMF.support_pure, Set.mem_singleton_iff] at hl
    simp [hl]
  | cons e l ih =>
    intro l'' hl
    simp only [fillLog, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hl
    obtain ⟨e', he', l', hl', rfl⟩ := hl
    simp only [List.map_cons, ih l' hl', List.cons.injEq, and_true]
    unfold fillE at he'
    split at he'
    · simp only [PMF.support_map, Set.mem_image] at he'
      obtain ⟨x, -, rfl⟩ := he'
      simp [hideE, *]
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at he'
      rw [he']

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] [DecidableEq Sec] in
/-- A log without honest keys is kept. -/
theorem fillLog_of_dis (u : PMF Sec) (l : List (GH N SH A × Sec × Bool))
    (h : ∀ e ∈ l, e.2.2 = false) : fillLog u l = PMF.pure l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp [fillLog, fillE, h e List.mem_cons_self,
      ih fun e' he' => h e' (List.mem_cons_of_mem _ he'), PMF.pure_map]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- The initial state of a key package holds no honest key. -/
theorem fillSt_kpInit (u : PMF Sec) (z : Option (GH N SH A × Sec)) :
    fillSt u (kpInit (L := L) (W := W) (Hs := Hs) z) = PMF.pure (kpInit z) := by
  rw [fillSt, fillLog_of_dis u _ (by cases z <;> simp [kpInit]), PMF.pure_map]

/-- Binding a distribution to point masses is its image. -/
theorem bind_pure_eq_map {α β : Type} (p : PMF α) (g : α → β) :
    p.bind (fun a => PMF.pure (g a)) = p.map g :=
  PMF.bind_pure_comp g p

/-- **Sampling the honest keys of the log before a step of the split key package at pattern `D`
is sampling them after it**: the step reads no honest key of the log. -/
theorem splitStep_fill (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (evl : Bool) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec) :
    (fillSt u σ).bind (fun σ' => splitStep (SA := SA) u u f dom evl .D σ' q) =
      (splitStep u u f dom evl .D σ q).bind fun z => (fillSt u z.2).map fun σ' => (z.1, σ') := by
  by_cases hq : notSet q
  · have hsupp : ∀ z ∈ (keyStep (SA := SA) u f dom true evl .D σ q).support,
        z.2.log = σ.log := fun z hz =>
      (keyStep_log u f dom true evl .D σ q z hz).resolve_right
        (by rintro ⟨h, hon, k, k', rfl, -⟩; exact hq)
    have e := fun l => keyStep_log_irrel (SA := SA) u f dom true evl .D σ q hq l
    simp only [splitStep_notSet _ _ _ _ _ _ _ _ hq, fillSt, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
    conv_lhs => enter [2, x]; rw [e x]
    rw [PMF.bind_congr_support (keyStep u f dom true evl .D σ q) _
      (fun z => (fillLog u σ.log).map fun l => (z.1, { z.2 with log := l }))
      (fun z hz => by rw [hsupp z hz])]
    exact bind_map_comm _ _ _
  cases q with
  | set h hon k =>
    rcases ht : σ.tab h with _ | x
    · cases hon
      · have e : ∀ l, splitStep (SQ := SQ) (SA := SA) u u f dom evl .D { σ with log := l }
            (.set h false k) = PMF.pure (regK .D { σ with log := l } h false k) := fun l =>
          splitStep_set_none_false (σ := { σ with log := l }) u u f dom evl h k ht
        have hc : ∀ l ∈ (fillLog u σ.log).support,
            l.any (fun e => decide (e.2.1 = k) && !e.2.2) =
              σ.log.any (fun e => decide (e.2.1 = k) && !e.2.2) := fun l hl => by
          rw [any_dis_hideE, any_dis_hideE σ.log, fillLog_hide u σ.log l hl]
        simp only [fillSt, PMF.bind_map, Function.comp_def, e, regK_D_false]
        by_cases hσ : σ.log.any (fun e => decide (e.2.1 = k) && !e.2.2) = true
        · rw [PMF.bind_congr_support _ _ (fun l => PMF.pure (CA.abort, { σ with log := l }))
            (fun l hl => by simp only [(hc l hl).trans hσ, ↓reduceIte])]
          simp only [hσ, ↓reduceIte, PMF.pure_bind]
          rw [bind_pure_eq_map, PMF.map_comp]
          rfl
        · rw [PMF.bind_congr_support _ _ (fun l => PMF.pure (CA.hdl h, { σ with
            tab := Function.update σ.tab h (some (k, false)), log := l ++ [(h, k, false)] }))
            (fun l hl => by simp only [hc l hl, hσ, Bool.false_eq_true, ↓reduceIte])]
          simp only [hσ, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, fillLog_append, fillE,
            PMF.pure_map]
          rw [bind_pure_eq_map, bind_pure_eq_map, PMF.map_comp, PMF.map_comp]
          rfl
      · have e : ∀ l, splitStep (SQ := SQ) (SA := SA) u u f dom evl .D { σ with log := l }
            (.set h true k) = u.bind fun v => u.map fun k' => (.hdl h,
              ⟨Function.update σ.tab h (some (v, true)), l ++ [(h, k', true)], σ.rf⟩) := fun l =>
          splitStep_set_none_true (σ := { σ with log := l }) u u f dom evl h k ht
        simp only [fillSt, PMF.bind_map, Function.comp_def, e, PMF.bind_bind, fillLog_append,
          fillE, ↓reduceIte, PMF.map_bind, PMF.map_comp, PMF.bind_const]
        exact PMF.bind_comm _ _ _
    · have e : ∀ l, splitStep (SQ := SQ) (SA := SA) u u f dom evl .D { σ with log := l }
          (.set h hon k) =
          PMF.pure (.hdl h, { σ with log := l }) := fun l =>
        splitStep_set_some (σ := { σ with log := l }) u u f dom evl .D h hon k x ht
      simp only [fillSt, PMF.bind_map, Function.comp_def, e, PMF.pure_bind, PMF.map_comp]
      exact PMF.bind_pure_comp _ _
  | _ => exact (hq trivial).elim

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] in
/-- A sample of `u` equals a given key with probability at most the collision probability of
`u`. -/
theorem map_eq_key_le (u : PMF Sec) (k : Sec) :
    (u.map fun x => decide (x = k)) true ≤ collProb u id := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_mono _ (t := {k}) fun x hx => by simpa using hx.1).trans ?_
  rw [PMF.toOuterMeasure_apply_singleton]
  simpa [PMF.map_id] using map_apply_le_collProb u id k

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] in
/-- A log with sampled honest keys holds an honest entry with a given key with probability at
most its length times the collision probability of `u`. -/
theorem fillLog_hon_le (u : PMF Sec) (k : Sec) (l : List (GH N SH A × Sec × Bool)) :
    ((fillLog u l).map fun l' => l'.any fun e => e.2.2 && decide (e.2.1 = k)) true ≤
      l.length * collProb u id := by
  induction l with
  | nil => rw [fillLog, PMF.pure_map, PMF.pure_apply_of_ne _ _ (by simp)]; exact zero_le
  | cons e l ih =>
    simp only [fillLog, PMF.map_bind, PMF.map_comp, Function.comp_def, List.any_cons]
    refine (bind_map_or_le _ _ (fun (a : GH N SH A × Sec × Bool)
      (_ : List (GH N SH A × Sec × Bool)) => a.2.2 && decide (a.2.1 = k)) _).trans ?_
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
    refine (add_le_add ?_ ih).trans (le_of_eq (add_comm _ _))
    have hc : ∀ a : GH N SH A × Sec × Bool, (fillLog u l).map (fun _ => a.2.2 && decide (a.2.1 = k))
        = PMF.pure (a.2.2 && decide (a.2.1 = k)) := fun a => PMF.map_const _ _
    simp only [hc, bind_pure_eq_map]
    unfold fillE
    split
    · rw [PMF.map_comp]
      simpa [Function.comp_def] using map_eq_key_le u k
    · rename_i hne
      rw [PMF.pure_map, PMF.pure_apply_of_ne _ _ (by simp [(by simpa using hne : e.2.2 = false)])]
      exact zero_le

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] in
/-- A log with sampled honest keys holds two entries with one value of which one is honest with
probability at most the square of its length times the collision probability of `u`. -/
theorem fillLog_dupH_le (u : PMF Sec) (l : List (GH N SH A × Sec × Bool)) :
    ((fillLog u l).map dupH) true ≤ (l.length : ℝ≥0∞) ^ 2 * collProb u id := by
  induction l with
  | nil => rw [fillLog, PMF.pure_map, PMF.pure_apply_of_ne _ _ (by simp [dupH])]; exact zero_le
  | cons e l ih =>
    simp only [fillLog, PMF.map_bind, PMF.map_comp, Function.comp_def, dupH]
    refine (bind_map_or_le _ _ (fun (a : GH N SH A × Sec × Bool)
      (b : List (GH N SH A × Sec × Bool)) => b.any fun e' =>
        (a.2.2 || e'.2.2) && decide (e'.2.1 = a.2.1)) _).trans ?_
    have h1 : ((fillE u e).bind fun a => (fillLog u l).map fun b => b.any fun e' =>
        (a.2.2 || e'.2.2) && decide (e'.2.1 = a.2.1)) true ≤ l.length * collProb u id := by
      unfold fillE
      split
      · rw [PMF.bind_map]
        simp only [Function.comp_def, Bool.true_or, Bool.true_and]
        rw [bind_map_comm]
        refine bind_apply_le_of_support _ _ _ _ fun b hb => ?_
        have hlen : b.length = l.length := by
          simpa using congrArg List.length (fillLog_hide u l b hb)
        rw [← hlen, ← List.length_map (f := fun e : GH N SH A × Sec × Bool => e.2.1)]
        refine le_trans ?_ (toOuterMeasure_mem_list_le u _)
        rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
        refine PMF.toOuterMeasure_mono _ fun x hx => ?_
        have h := hx.1
        simp only [Set.mem_preimage, Set.mem_singleton_iff, List.any_eq_true,
          decide_eq_true_eq] at h
        obtain ⟨e', he', rfl⟩ := h
        exact List.mem_map.2 ⟨e', he', rfl⟩
      · rename_i hne
        simp only [PMF.pure_bind, (by simpa using hne : e.2.2 = false), Bool.false_or]
        exact fillLog_hon_le u e.2.1 l
    refine (add_le_add h1 ih).trans ?_
    rw [← add_mul, List.length_cons]
    gcongr
    have : l.length + l.length ^ 2 ≤ (l.length + 1) ^ 2 := by nlinarith
    exact_mod_cast this

/-! ## The split key package against the key package at pattern `F` -/

/-- **The freshness term**: twice the probability that a log of at most `q + 1` keys, with
honest keys sampled from `u`, holds two keys with one value of which one is honest. -/
noncomputable def freshBound (u : PMF Sec) (q : ℕ) : ℝ≥0∞ :=
  2 * (((q : ℝ≥0∞) + 1) ^ 2 * collProb u id)

/-- **At pattern `D` the key package and the split key package accept alike**: the honest keys
of the log are compared with no key. -/
theorem accept_keyStep_eq_split (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool)
    (Z : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool)
    (σ : KPSt N L SH W A Hs Sec) :
    ((OracleAdv.run (keyStep u f dom true evl .D) Z σ).map Prod.fst) true =
      ((OracleAdv.run (splitStep u u f dom evl .D) Z σ).map Prod.fst) true := by
  have h := congrArg (fun p => (PMF.map Prod.fst p) true)
    (run_map_eq_of_proj (keyStep (SA := SA) u f dom true evl .D) (splitStep u u f dom evl .D)
      hideLog (fun σ₁ σ₂ d hσ => keyStep_split_hideLog u f dom evl σ₁ σ₂ d hσ) Z σ σ rfl)
  simpa only [PMF.map_comp, Function.comp_def, Prod.map_fst, id] using h

/-- An entry of a table with its key forgotten when it is honest. -/
def hideV (x : Sec × Bool) : Option Sec × Bool := (if x.2 then none else some x.1, x.2)

/-- The state of a key package with the honest keys of its table forgotten. -/
def hideTab (σ : KPSt N L SH W A Hs Sec) :
    (GH N SH A → Option (Option Sec × Bool)) × List (GH N SH A × Sec × Bool) ×
      (GH N SH A × DIn L W Hs → Option Sec) :=
  (fun h => (σ.tab h).map hideV, σ.log, σ.rf)

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- The table of an update with its honest keys forgotten. -/
theorem hideV_update (t : GH N SH A → Option (Sec × Bool)) (h : GH N SH A)
    (x : Option (Sec × Bool)) :
    (fun h' => (Function.update t h x h').map (hideV (Sec := Sec))) =
      Function.update (fun h' => (t h').map hideV) h (x.map hideV) := by
  funext h'
  by_cases e : h' = h
  · subst e
    simp
  · simp [Function.update_of_ne e]

/-- The state of a key package with the table entry at `h` replaced by `x`. -/
def ovw (h : GH N SH A) (x : Option (Sec × Bool)) (σ : KPSt N L SH W A Hs Sec) :
    KPSt N L SH W A Hs Sec :=
  { σ with tab := Function.update σ.tab h x }

/-- A table entry with its key replaced by `v` when it is honest. -/
def reV (v : Sec) (x : Sec × Bool) : Sec × Bool := if x.2 then (v, true) else x

/-- The honest keys of the table at the handles `l` sampled afresh from `u`, in order. -/
noncomputable def fillAt (u : PMF Sec) :
    List (GH N SH A) → KPSt N L SH W A Hs Sec → PMF (KPSt N L SH W A Hs Sec)
  | [], σ => PMF.pure σ
  | h :: l, σ => u.bind fun v => fillAt u l (reTab h v σ)

/-- **The honest keys of the table sampled afresh** at the logged handles. -/
noncomputable def fillTab (u : PMF Sec) (σ : KPSt N L SH W A Hs Sec) :
    PMF (KPSt N L SH W A Hs Sec) :=
  fillAt u (σ.log.map Prod.fst) σ

/-- The handles with a key are the logged handles. -/
def InvK (σ : KPSt N L SH W A Hs Sec) : Prop :=
  ∀ h, (σ.tab h).isSome = true ↔ h ∈ σ.log.map Prod.fst

/-- A query of a component that neither reads nor evaluates a key. -/
def notRd : CQ N L SH SQ W A Hs Sec → Prop
  | .get _ => False
  | .eval _ _ => False
  | _ => True

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- Replacing an honest key keeps the state with the honest keys of its table forgotten. -/
theorem reTab_hide (h : GH N SH A) (v : Sec) (σ : KPSt N L SH W A Hs Sec) :
    hideTab (reTab h v σ) = hideTab σ := by
  simp only [hideTab, reTab, Prod.mk.injEq, and_true]
  funext h'
  by_cases e : h' = h
  · subst e
    rcases e2 : σ.tab h' with _ | ⟨k, b⟩
    · simp
    · cases b <;> simp [hideV]
  · simp [Function.update_of_ne e]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- Replacements at two handles commute. -/
theorem reTab_ovw_comm (h h' : GH N SH A) (hne : h' ≠ h) (v : Sec)
    (x : Option (Sec × Bool)) (σ : KPSt N L SH W A Hs Sec) :
    reTab h' v (ovw h x σ) = ovw h x (reTab h' v σ) := by
  simp [reTab, ovw, Function.update_of_ne hne, Function.update_comm hne]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- A replacement at another handle commutes with a registration. -/
theorem reTab_putK_comm (h h' : GH N SH A) (hne : h' ≠ h) (v : Sec) (hon : Bool) (k : Sec)
    (σ : KPSt N L SH W A Hs Sec) :
    reTab h' v (putK σ h hon k) = putK (reTab h' v σ) h hon k := by
  simp [reTab, putK, Function.update_of_ne hne, Function.update_comm hne]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- A run of replacements keeps the state with the honest keys of its table forgotten. -/
theorem fillAt_hide (u : PMF Sec) (l : List (GH N SH A))
    (σ : KPSt N L SH W A Hs Sec) :
    ∀ σ' ∈ (fillAt u l σ).support, hideTab σ' = hideTab σ := by
  induction l generalizing σ with
  | nil =>
    intro σ' hσ'
    simp only [fillAt, PMF.support_pure, Set.mem_singleton_iff] at hσ'
    rw [hσ']
  | cons h l ih =>
    intro σ' hσ'
    simp only [fillAt, PMF.mem_support_bind_iff] at hσ'
    obtain ⟨v, -, hv⟩ := hσ'
    rw [ih _ σ' hv, reTab_hide]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- A run of replacements at handles other than `h` commutes with the replacement of the entry
at `h`. -/
theorem fillAt_ovw (u : PMF Sec) (h : GH N SH A) (x : Option (Sec × Bool))
    (l : List (GH N SH A)) (hl : h ∉ l) (σ : KPSt N L SH W A Hs Sec) :
    fillAt u l (ovw h x σ) = (fillAt u l σ).map (ovw h x) := by
  induction l generalizing σ with
  | nil => simp only [fillAt, PMF.pure_map]
  | cons h' l ih =>
    have hne : h' ≠ h := fun e => hl (by simp [e])
    have hl' : h ∉ l := fun e => hl (by simp [e])
    simp only [fillAt, PMF.map_bind, reTab_ovw_comm h h' hne, ih hl']

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- A run of replacements at handles other than `h` commutes with a registration at `h`. -/
theorem fillAt_putK (u : PMF Sec) (h : GH N SH A) (hon : Bool) (k : Sec)
    (l : List (GH N SH A)) (hl : h ∉ l) (σ : KPSt N L SH W A Hs Sec) :
    fillAt u l (putK σ h hon k) = (fillAt u l σ).map fun σ => putK σ h hon k := by
  induction l generalizing σ with
  | nil => simp only [fillAt, PMF.pure_map]
  | cons h' l ih =>
    have hne : h' ≠ h := fun e => hl (by simp [e])
    have hl' : h ∉ l := fun e => hl (by simp [e])
    simp only [fillAt, PMF.map_bind, reTab_putK_comm h h' hne, ih hl']

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- A run of replacements with one more handle at the end. -/
theorem fillAt_append (u : PMF Sec) (h : GH N SH A) (l : List (GH N SH A))
    (σ : KPSt N L SH W A Hs Sec) :
    fillAt u (l ++ [h]) σ = (fillAt u l σ).bind fun σ' => u.map fun v => reTab h v σ' := by
  induction l generalizing σ with
  | nil =>
    simp only [List.nil_append, fillAt, PMF.pure_bind]
    exact PMF.bind_pure_comp _ _
  | cons h' l ih => simp only [List.cons_append, fillAt, PMF.bind_bind, ih]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- A second replacement at a handle forgets the first. -/
theorem reTab_tab_map_reV (e h : GH N SH A) (v a : Sec)
    (σ : KPSt N L SH W A Hs Sec) :
    ((reTab e v σ).tab h).map (reV a) = (σ.tab h).map (reV a) := by
  by_cases he : h = e
  · subst he
    rcases e2 : σ.tab h with _ | ⟨k, b⟩
    · simp [reTab, e2]
    · cases b <;> simp [reTab, e2, reV]
  · simp [reTab, Function.update_of_ne he]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- **A run of replacements absorbs one more replacement**: sampling the honest key at `h`
afresh after the run is the run, when `h` is among the handles of the run or holds no honest
key. -/
theorem fillAt_absorb (u : PMF Sec) (h : GH N SH A) (l : List (GH N SH A))
    (σ : KPSt N L SH W A Hs Sec)
    (hl : h ∈ l ∨ ∀ x, σ.tab h = some x → x.2 = false) :
    ((fillAt u l σ).bind fun σ' => u.map fun a => ovw h ((σ.tab h).map (reV a)) σ') =
      fillAt u l σ := by
  have hdis : ∀ τ : KPSt N L SH W A Hs Sec, (∀ x, τ.tab h = some x → x.2 = false) →
      ∀ a : Sec, ovw h ((τ.tab h).map (reV a)) τ = τ := by
    intro τ hd a
    have e : (τ.tab h).map (reV a) = τ.tab h := by
      rcases e2 : τ.tab h with _ | x
      · rfl
      · simp [reV, hd x e2]
    rw [e]
    simp [ovw]
  induction l generalizing σ with
  | nil =>
    have hd : ∀ x, σ.tab h = some x → x.2 = false := by
      rcases hl with hl | hl
      · simp at hl
      · exact hl
    simp only [fillAt, PMF.pure_bind, hdis σ hd]
    rw [← PMF.bind_pure_comp]
    exact PMF.bind_const _ _
  | cons e l ih =>
    simp only [fillAt, PMF.bind_bind]
    by_cases hm : h ∈ l
    · refine congrArg _ (funext fun v₀ => ?_)
      have h1 := ih (reTab e v₀ σ) (Or.inl hm)
      simp only [reTab_tab_map_reV] at h1
      exact h1
    · have e1 : ∀ v₀ : Sec, ((fillAt u l (reTab e v₀ σ)).bind fun σ' =>
          u.map fun a => ovw h ((σ.tab h).map (reV a)) σ') =
          u.bind fun a => fillAt u l (ovw h ((σ.tab h).map (reV a)) (reTab e v₀ σ)) := by
        intro v₀
        rw [bind_map_comm]
        simp only [fillAt_ovw u h _ l hm]
      simp only [e1]
      by_cases he : e = h
      · subst he
        have e2 : ∀ v₀ a : Sec, ovw e ((σ.tab e).map (reV a)) (reTab e v₀ σ) = reTab e a σ := by
          intro v₀ a
          simp only [ovw, reTab, Function.update_idem]
          rfl
        simp only [e2, PMF.bind_const]
      · have hd : ∀ x, σ.tab h = some x → x.2 = false := by
          rcases hl with hl | hl
          · simp [hm, Ne.symm he] at hl
          · exact hl
        have e2 : ∀ v₀ a : Sec, ovw h ((σ.tab h).map (reV a)) (reTab e v₀ σ) = reTab e v₀ σ := by
          intro v₀ a
          have e3 : (reTab e v₀ σ).tab h = σ.tab h := by
            simp [reTab, Function.update_of_ne (Ne.symm he)]
          have h4 := hdis (reTab e v₀ σ) (by rw [e3]; exact hd) a
          rw [e3] at h4
          exact h4
        simp only [e2, PMF.bind_const]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- The invariant of the table and the log holds at the initial state. -/
theorem invK_kpInit (z : Option (GH N SH A × Sec)) :
    InvK (kpInit (L := L) (W := W) (Hs := Hs) z) := by
  intro h
  rcases z with _ | x
  · simp [kpInit]
  · by_cases e : h = x.1 <;> simp [kpInit, e]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- A registration keeps the invariant of the table and the log. -/
theorem invK_putK (h : GH N SH A) (hon : Bool) (k : Sec)
    (σ : KPSt N L SH W A Hs Sec) (hσ : InvK σ) : InvK (putK σ h hon k) := by
  intro h'
  have h1 := hσ h'
  by_cases e : h' = h
  · subst e
    simp [putK]
  · simp only [List.mem_map] at h1
    simp [putK, e, h1]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] in
/-- **The registration of a key by its outcome**: an abort or a win that keeps the state, or
the registration; the outcome depends on the log only. -/
theorem regK_cases_log (p : Pat) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A)
    (hon : Bool) (k : Sec) :
    (∃ a : CA N SH SA A Hs Sec, ∀ σ' : KPSt N L SH W A Hs Sec, σ'.log = σ.log →
      regK p σ' h hon k = (a, σ')) ∨
    (∀ σ' : KPSt N L SH W A Hs Sec, σ'.log = σ.log →
      regK (SA := SA) p σ' h hon k = (.hdl h, putK σ' h hon k)) := by
  rcases e1 : logHonP σ.log k with _ | hon'
  · exact Or.inr fun σ' e => by simp [regK, e, e1, putK]
  · rcases e2 : patAct p hon hon' with _ | w
    · exact Or.inr fun σ' e => by simp [regK, e, e1, e2, putK]
    · exact Or.inl ⟨if w then .win else .abort, fun σ' e => by simp [regK, e, e1, e2]⟩

/-- A query that neither reads nor evaluates a key keeps the invariant of the table and the
log. -/
theorem keyStep_invK (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (ideal evl : Bool) (p : Pat)
    (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec) (hσ : InvK σ)
    (hq : notRd q) :
    ∀ z ∈ (keyStep (SA := SA) u f dom ideal evl p σ q).support, InvK z.2 := by
  intro z hz
  cases q with
  | get h => exact hq.elim
  | eval h x => exact hq.elim
  | set h hon k =>
    rcases ht : σ.tab h with _ | x
    · simp only [keyStep, ht, PMF.support_map, Set.mem_image] at hz
      obtain ⟨k', -, rfl⟩ := hz
      rcases regK_cases_log (SA := SA) p σ h hon k' with ⟨a, ha⟩ | hp
      · rw [ha σ rfl]
        exact hσ
      · rw [hp σ rfl]
        exact invK_putK h hon k' σ hσ
    · simp only [keyStep, ht, PMF.support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      exact hσ
  | has h =>
    rcases ht : σ.tab h with _ | x <;>
      simp only [keyStep, ht, PMF.support_pure, Set.mem_singleton_iff] at hz <;>
      (rw [hz]; exact hσ)
  | _ =>
    simp only [keyStep, PMF.support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hσ

/-- **The split key package after sampling the honest keys of the table afresh is the key
package followed by the sampling**, at a query that neither reads nor evaluates a key: the
honest keys of the table of the key package are used by such queries in no way. -/
theorem splitStep_fillTab (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (p : Pat)
    (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec) (hσ : InvK σ)
    (hq : notRd q) :
    ((fillTab u σ).bind fun σ' => splitStep (SA := SA) u u f dom evl p σ' q) =
      (keyStep u f dom true evl p σ q).bind fun z => (fillTab u z.2).map fun σ' => (z.1, σ') := by
  have hlog : ∀ σ' ∈ (fillTab u σ).support, σ'.log = σ.log := fun σ' h' =>
    congrArg (fun t => t.2.1) (fillAt_hide u _ σ σ' h')
  have htab : ∀ σ' ∈ (fillTab u σ).support, ∀ h, (σ'.tab h).map hideV = (σ.tab h).map hideV :=
    fun σ' h' h => congrFun (congrArg (fun t => t.1) (fillAt_hide u _ σ σ' h')) h
  cases q with
  | get h => exact hq.elim
  | eval h x => exact hq.elim
  | set h hon k =>
    rcases ht : σ.tab h with _ | x
    · have ht' : ∀ σ' ∈ (fillTab u σ).support, σ'.tab h = none := fun σ' h' => by
        simpa [ht] using htab σ' h' h
      have hnl : h ∉ σ.log.map Prod.fst := fun hm => by
        have h1 := (hσ h).2 hm
        simp [ht] at h1
      have e1 : ∀ σ' ∈ (fillTab u σ).support,
          splitStep (SQ := SQ) (SA := SA) u u f dom evl p σ' (.set h hon k) =
            (if hon then u else PMF.pure k).bind fun k' => u.map fun v =>
              ((regK (SA := SA) p σ' h hon k').1,
                reTab h v (regK (SA := SA) p σ' h hon k').2) := by
        intro σ' h'
        simp only [splitStep, keyStep, ht' σ' h', Option.isNone_none, ite_true, Bool.true_and,
          PMF.map_comp, Function.comp_def]
        exact bind_map_comm _ _ _
      rw [PMF.bind_congr_support _ _ _ e1, PMF.bind_comm]
      simp only [keyStep, ht, Bool.true_and, PMF.bind_map, Function.comp_def]
      refine congrArg _ (funext fun k' => ?_)
      rcases regK_cases_log (SA := SA) p σ h hon k' with ⟨a, ha⟩ | hp
      · rw [ha σ rfl, ← PMF.bind_pure_comp]
        refine PMF.bind_congr_support _ _ _ fun σ' h' => ?_
        rw [ha σ' (hlog σ' h')]
        have e2 : ∀ v : Sec, reTab h v σ' = σ' := by
          intro v
          have e3 : Function.update σ'.tab h none = σ'.tab := by
            rw [← ht' σ' h']
            exact Function.update_eq_self h σ'.tab
          simp [reTab, ht' σ' h', e3]
        simp only [e2]
        rw [← PMF.bind_pure_comp]
        exact PMF.bind_const _ _
      · rw [hp σ rfl]
        have e2 : fillTab u (putK σ h hon k') =
            (fillTab u σ).bind fun σ' => u.map fun v => reTab h v (putK σ' h hon k') := by
          have e3 : (putK σ h hon k').log.map Prod.fst = σ.log.map Prod.fst ++ [h] := by
            simp [putK]
          rw [fillTab, e3, fillAt_append, fillAt_putK u h hon k' _ hnl σ, PMF.bind_map]
          rfl
        rw [e2, PMF.map_bind]
        refine PMF.bind_congr_support _ _ _ fun σ' h' => ?_
        rw [hp σ' (hlog σ' h'), PMF.map_comp]
        rfl
    · have ek : keyStep (SQ := SQ) (SA := SA) u f dom true evl p σ (.set h hon k) =
          PMF.pure (.hdl h, σ) := by
        simp [keyStep, ht]
      rw [ek, PMF.pure_bind, ← PMF.bind_pure_comp]
      refine PMF.bind_congr_support _ _ _ fun σ' h' => ?_
      obtain ⟨x', hx'⟩ : ∃ x', σ'.tab h = some x' := by
        have h1 := htab σ' h' h
        rw [ht] at h1
        rcases e : σ'.tab h with _ | x'
        · simp [e] at h1
        · exact ⟨x', rfl⟩
      exact splitStep_set_some u u f dom evl p σ' h hon k x' hx'
  | has h =>
    have ek : ∃ a, keyStep (SQ := SQ) (SA := SA) u f dom true evl p σ (.has h) =
          PMF.pure (a, σ) ∧ ∀ σ' ∈ (fillTab u σ).support,
            splitStep (SQ := SQ) (SA := SA) u u f dom evl p σ' (.has h) = PMF.pure (a, σ') := by
      rcases ht : σ.tab h with _ | x
      · refine ⟨.refuse, by simp [keyStep, ht], fun σ' h' => ?_⟩
        have h1 := htab σ' h' h
        rw [ht] at h1
        have h2 : σ'.tab h = none := by simpa using h1
        simp [splitStep, keyStep, h2]
      · refine ⟨.hdl h, by simp [keyStep, ht], fun σ' h' => ?_⟩
        have h1 := htab σ' h' h
        rw [ht] at h1
        rcases e : σ'.tab h with _ | x'
        · simp [e] at h1
        · simp [splitStep, keyStep, e]
    obtain ⟨a, ea, es⟩ := ek
    rw [ea, PMF.pure_bind, PMF.bind_congr_support _ _ _ es]
    exact PMF.bind_pure_comp _ _
  | _ =>
    simp only [splitStep, keyStep, PMF.pure_bind]
    exact (PMF.bind_pure_comp _ _)

/-- **The key package and the split key package at pattern `D` are related by `hideTab`** at
the queries other than `GET`, when no input is in the domain of the evaluations. -/
theorem keyStep_split_hideTab (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (hdom : ∀ x, dom x = false) (evl : Bool)
    (σ₁ σ₂ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec) (hq : notGet q)
    (hσ : hideTab σ₁ = hideTab σ₂) :
    (keyStep (SA := SA) u f dom true evl .D σ₁ q).map (Prod.map id hideTab) =
      (splitStep u u f dom evl .D σ₂ q).map (Prod.map id hideTab) := by
  obtain ⟨t₁, l, r⟩ := σ₁
  obtain ⟨t₂, l₂, r₂⟩ := σ₂
  have hσ' := hσ
  simp only [hideTab, Prod.mk.injEq] at hσ'
  obtain ⟨ht, rfl, rfl⟩ := hσ'
  have hn : ∀ h, (t₁ h).isNone = (t₂ h).isNone := fun h => by
    simpa only [Option.isNone_map] using congrArg Option.isNone (congrFun ht h)
  cases q with
  | set h hon k =>
    have hnh := hn h
    rcases e₁ : t₁ h with _ | x₁ <;> rcases e₂ : t₂ h with _ | x₂ <;>
      simp only [e₁, e₂, Option.isNone_none, Option.isNone_some, Bool.true_eq_false,
        Bool.false_eq_true] at hnh
    · cases hon
      · rw [keyStep_set_none_false _ _ _ _ _ _ _ e₁, splitStep_set_none_false _ _ _ _ _ _ _ _ e₂,
          regK_D_false, regK_D_false]
        split_ifs <;> simp [PMF.pure_map, hideTab, hideV_update, ht]
      · rw [keyStep_set_none_true _ _ _ _ _ _ _ e₁, splitStep_set_none_true _ _ _ _ _ _ _ _ e₂]
        simp only [PMF.map_comp, PMF.map_bind, Function.comp_def, Prod.map, id, hideTab,
          hideV_update, ht, Option.map_some, hideV, ↓reduceIte, PMF.bind_const]
    · rw [splitStep_set_some _ _ _ _ _ _ _ _ _ _ x₂ e₂]
      simp [keyStep, e₁, PMF.pure_map, hσ]
  | get h => exact hq.elim
  | has h =>
    have hnh := hn h
    rcases e₁ : t₁ h with _ | x₁ <;> rcases e₂ : t₂ h with _ | x₂ <;>
      simp only [e₁, e₂, Option.isNone_none, Option.isNone_some, Bool.true_eq_false,
        Bool.false_eq_true] at hnh <;>
      simp [splitStep, keyStep, e₁, e₂, PMF.pure_map, hσ]
  | eval h x =>
    have hnh := hn h
    rcases e₁ : t₁ h with _ | x₁ <;> rcases e₂ : t₂ h with _ | x₂ <;>
      simp only [e₁, e₂, Option.isNone_none, Option.isNone_some, Bool.true_eq_false,
        Bool.false_eq_true] at hnh <;>
      simp [splitStep, keyStep, e₁, e₂, hdom, PMF.pure_map, hσ]
  | _ => simp [splitStep, keyStep, PMF.pure_map, hσ]

/-- A query that registers no key keeps the state of the key package, when no input is in the
domain of the evaluations. -/
theorem keyStep_notSet_pure (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (hdom : ∀ x, dom x = false) (evl : Bool) (p : Pat)
    (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec) (hq : notSet q) :
    ∃ a, keyStep (SA := SA) u f dom true evl p σ q = PMF.pure (a, σ) := by
  cases q with
  | set h hon k => exact hq.elim
  | get h => rcases ht : σ.tab h with _ | x <;> exact ⟨_, by simp only [keyStep, ht]; rfl⟩
  | has h => rcases ht : σ.tab h with _ | x <;> exact ⟨_, by simp only [keyStep, ht]; rfl⟩
  | eval h x =>
    rcases ht : σ.tab h with _ | y
    · exact ⟨.refuse, by simp [keyStep, ht]⟩
    · exact ⟨.refuse, by simp [keyStep, ht, hdom]⟩
  | _ => exact ⟨_, rfl⟩

/-- **The logs of the key package and of the split key package at pattern `D`** hold two keys
with one value of which one is honest with the same probability, for a program that asks no
`GET` before its last registration. -/
theorem bad_keyStep_le_split (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (hdom : ∀ x, dom x = false) (evl : Bool)
    (Z : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool)
    (hZ : Phased notGet notSet Z) (σ : KPSt N L SH W A Hs Sec) :
    ((OracleAdv.run (keyStep u f dom true evl .D) Z σ).map fun x => dupH x.2.log) true ≤
      ((OracleAdv.run (splitStep u u f dom evl .D) Z σ).map fun x => dupH x.2.log) true := by
  refine le_of_eq (congrArg (fun p : PMF Bool => p true) ?_)
  refine run_map_eq_of_proj_phased (keyStep (SA := SA) u f dom true evl .D)
    (splitStep u u f dom evl .D) hideTab notGet notSet (fun σ => dupH σ.log)
    (fun σ₁ σ₂ h => by simp only [hideTab, Prod.mk.injEq] at h; rw [h.2.1])
    (fun σ₁ σ₂ d hd hσ => keyStep_split_hideTab u f dom hdom evl σ₁ σ₂ d hd hσ)
    (fun σ d hd => ⟨keyStep_notSet_pure u f dom hdom evl .D σ d hd, by
      rw [splitStep_notSet _ _ _ _ _ _ _ _ hd]
      exact keyStep_notSet_pure u f dom hdom evl .D σ d hd⟩) Z hZ σ σ rfl

/-- **The log of the split key package at pattern `D`** holds two keys with one value of which
one is honest with probability at most `(q + 1)² · collProb u id` after `q` queries: its honest
keys are independent of the answers. -/
theorem bad_split_le (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (evl : Bool) (Z : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool) (q : ℕ)
    (hq : Z.IsQueryBound q) (z : Option (GH N SH A × Sec)) :
    ((OracleAdv.run (splitStep u u f dom evl .D) Z (kpInit z)).map
        fun x => dupH x.2.log) true ≤ ((q : ℝ≥0∞) + 1) ^ 2 * collProb u id := by
  have hF := run_bind_fill (splitStep (SA := SA) u u f dom evl .D) (fillSt u)
    (fun σ d => splitStep_fill u f dom evl σ d) Z (kpInit z)
  rw [fillSt_kpInit, PMF.pure_bind] at hF
  have hlen := run_support_count_le (splitStep (SA := SA) u u f dom evl .D)
    (fun σ => σ.log.length) (fun σ d x hx => by
      obtain ⟨z', hz', hl⟩ := splitStep_log u u f dom evl .D σ d x hx
      rcases keyStep_log u f dom true evl .D σ d z' hz' with e | ⟨h', hon, k, k', _, _, _, e⟩
      · simp only [hl, e]; omega
      · simp [hl, e]) Z q hq (kpInit z)
  have h0 : (kpInit (L := L) (W := W) (Hs := Hs) z).log.length ≤ 1 := by
    cases z <;> simp [kpInit]
  rw [hF, PMF.map_bind]
  refine bind_apply_le_of_support _ _ _ _ fun x hx => ?_
  simp only [fillSt, PMF.map_comp, Function.comp_def]
  refine (fillLog_dupH_le u x.2.log).trans ?_
  gcongr
  have := hlen x hx
  exact_mod_cast (show x.2.log.length ≤ q + 1 by omega)

/-- **The key package at pattern `F` and the split key package.** For a program that asks no
`GET` before its last registration and at most `q` queries, the acceptances differ by at most
`freshBound u q`, when no input is in the domain of the evaluations. -/
theorem keyPkg_split_le (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (hdom : ∀ x, dom x = false) (z : Option (GH N SH A × Sec)) (evl : Bool)
    (Z : OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool)
    (hZ : Phased notGet notSet Z) (q : ℕ) (hq : Z.IsQueryBound q) :
    KeyedGame.advantage (keyPkg u f dom z true evl .F) (splitPkg u u f dom z evl .F) Z ≤
      freshBound u q := by
  have h1 := accept_absDiff_le_bad (keyStep (SA := SA) u f dom true evl .D)
    (keyStep u f dom true evl .F) (fun σ => dupH σ.log)
    (keyStep_dupH_mono u f dom true evl .D)
    (fun σ d y _ hy => keyStep_D_le_F u f dom true evl σ d y hy) Z (kpInit z)
  have h2 := accept_absDiff_le_bad (splitStep (SA := SA) u u f dom evl .D)
    (splitStep u u f dom evl .F) (fun σ => dupH σ.log)
    (splitStep_dupH_mono u u f dom evl .D)
    (fun σ d y _ hy => splitStep_D_le_F u u f dom evl σ d y hy) Z (kpInit z)
  have h3 := accept_keyStep_eq_split u f dom evl Z (kpInit z)
  have h5 := bad_split_le u f dom evl Z q hq z
  have h4 := (bad_keyStep_le_split u f dom hdom evl Z hZ (kpInit z)).trans h5
  have ha₁ : (keyPkg (SQ := SQ) (SA := SA) u f dom z true evl .F).accept Z =
      ((OracleAdv.run (keyStep u f dom true evl .F) Z (kpInit z)).map Prod.fst) true := by
    change ((PMF.pure ()).bind fun _ =>
      (OracleAdv.run (keyStep u f dom true evl .F) Z (kpInit z)).map Prod.fst) true = _
    rw [PMF.pure_bind]
  have ha₂ : (splitPkg (SQ := SQ) (SA := SA) u u f dom z evl .F).accept Z =
      ((OracleAdv.run (splitStep u u f dom evl .F) Z (kpInit z)).map Prod.fst) true := by
    change ((PMF.pure ()).bind fun _ =>
      (OracleAdv.run (splitStep u u f dom evl .F) Z (kpInit z)).map Prod.fst) true = _
    rw [PMF.pure_bind]
  unfold KeyedGame.advantage freshBound
  rw [ha₁, ha₂]
  refine (absDiff_triangle _
    (((OracleAdv.run (keyStep u f dom true evl .D) Z (kpInit z)).map Prod.fst) true) _).trans ?_
  rw [two_mul]
  refine add_le_add ?_ ?_
  · rw [absDiff_comm]
    exact h1.trans h4
  · rw [h3]
    exact h2.trans h5

/-! ## The game over a family of components -/

variable [Fintype N]

/-- **The key-schedule game over the components `K`**: the latch over their indexed sum, under
the layer of every name and the adversary's interface. -/
noncomputable def gksOf (I : KDInst N L SH SQ SA W A Hs Sec)
    (K : Ix N → KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec)) :
    KeyedGame (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) :=
  ((latch (KeyedGame.isum K) endA deadA).over (layer I allN)).over (outL I)

/-- **The reduction to the key package of `n`**: the adversary of the game through the
adversary's interface, the layer of every name and the latch, with the other components of `K`
simulated. -/
noncomputable def freshRed (I : KDInst N L SH SQ SA W A Hs Sec)
    (K : Ix N → KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec)) (n : N)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    OracleAdv (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) Bool :=
  isumRed (.key n) (fun j : {j : Ix N // j ≠ .key n} => K j.1)
    ((latchProt endA deadA).simRed ((layer I allN).simRed ((outL I).simRed Y)))

/-- **The game with the split key package at `n`**: the last configuration with the key package
of `n` replaced by the split key package, whose `GET` answers a key that is independent of the
key of the collision tests. -/
noncomputable def gksFresh (I : KDInst N L SH SQ SA W A Hs Sec) (n : N) :
    KeyedGame (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) :=
  gksOf I (Function.update (comp I (cfgIdeal I)) (.key n)
    (splitPkg I.u I.u (I.f n) (I.G.dom n) (I.zeroOf n) ((cfgIdeal I).E n) .F))

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- **Replacing the component of `n`** is the advantage of the reduction `freshRed` between
the component and its replacement. -/
theorem advantage_gksOf (I : KDInst N L SH SQ SA W A Hs Sec)
    (K : Ix N → KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec)) (n : N)
    (G : KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec))
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    KeyedGame.advantage (gksOf I K) (gksOf I (Function.update K (.key n) G)) Y =
      KeyedGame.advantage (K (.key n)) G (freshRed I K n Y) := by
  have h := KeyedGame.advantage_isum_update K (.key n) G
    ((latchProt endA deadA).simRed ((layer I allN).simRed ((outL I).simRed Y)))
  unfold KeyedGame.advantage at h ⊢
  unfold gksOf
  simp only [KeyedGame.accept_over]
  exact h

/-- **The key package of `n` or its split key package** by the flag `sp`, with the state of a
key package in both cases. -/
@[reducible] noncomputable def kpF (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (sp : Bool) (n : N) :
    KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec) where
  Key := Unit
  State := KPSt N L SH W A Hs Sec
  keyDist := PMF.pure ()
  oracle _ σ q :=
    if sp then splitStep I.u I.u (I.f n) (I.G.dom n) (g.E n) Pat.F σ q
    else keyStep I.u (I.f n) (I.G.dom n) (g.I n) (g.E n) (g.P n) σ q
  init := kpInit (I.zeroOf n)

/-- **The components of the hub with the split key packages of the names in `sp`.** -/
@[reducible] noncomputable def compF (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (sp : N → Bool) : Ix N → KeyedGame (CQ N L SH SQ W A Hs Sec)
      (CA N SH SA A Hs Sec)
  | .hash => comp I g .hash
  | .src n => comp I g (.src n)
  | .key n => kpF I g (sp n) n

/-- With no split key package the components are those of the hub. -/
theorem compF_false (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) :
    compF I g (fun _ => false) = comp I g := by
  funext i
  cases i <;> rfl

/-- One more split key package is the replacement of one component. -/
theorem compF_update (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (sp : N → Bool) (a : N) :
    compF I g (Function.update sp a true) = Function.update (compF I g sp) (.key a)
      (splitPkg I.u I.u (I.f a) (I.G.dom a) (I.zeroOf a) (g.E a) Pat.F) := by
  funext i
  rcases i with _ | n | n
  · simp [compF]
  · by_cases h : n = a
    · subst h
      simp [compF, kpF, splitPkg]
    · simp [compF, h]
  · simp [compF]

/-- The state of the indexed sum with the state of the key package of `a` replaced by `c`, as
a state of the indexed sum with the split key package at `a`. -/
def mkSt (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (sp : N → Bool) (a : N)
    (s : CatCrypt.GameLang.isumState (compF I g sp)) (c : KPSt N L SH W A Hs Sec) :
    CatCrypt.GameLang.isumState (compF I g (Function.update sp a true))
  | .hash => s .hash
  | .src n => s (.src n)
  | .key n => ((s (.key n)).1, if n = a then c else (s (.key n)).2)

/-- **The honest keys of the table of `a` sampled afresh** in a state of the indexed sum. -/
noncomputable def fillI (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (sp : N → Bool) (a : N) (s : CatCrypt.GameLang.isumState (compF I g sp)) :
    PMF (CatCrypt.GameLang.isumState (compF I g (Function.update sp a true))) :=
  (fillTab I.u ((s (.key a)).2 : KPSt N L SH W A Hs Sec)).map (mkSt I g sp a s)

/-- The invariant of the table and the log of the key package of `a` in a state of the indexed
sum. -/
def InvI (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (sp : N → Bool) (a : N)
    (s : CatCrypt.GameLang.isumState (compF I g sp)) : Prop :=
  InvK ((s (.key a)).2 : KPSt N L SH W A Hs Sec)

/-- The replaced state of an update at the key package of `a`. -/
theorem mkSt_update_key_self (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (sp : N → Bool) (a : N) (s : CatCrypt.GameLang.isumState (compF I g sp))
    (o : Option Unit) (σ c c' : KPSt N L SH W A Hs Sec) :
    mkSt I g sp a (Function.update s (.key a) (o, σ)) c =
      Function.update (mkSt I g sp a s c') (.key a) (o, c) := by
  funext j
  by_cases hj : j = .key a
  · subst hj
    simp [mkSt]
  · rw [Function.update_of_ne hj]
    rcases j with _ | m | m
    · simp [mkSt]
    · have hm : m ≠ a := fun e => hj (by rw [e])
      simp [mkSt, hm]
    · simp [mkSt]

/-- The replaced state of an update at the hash. -/
theorem mkSt_update_hash (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (sp : N → Bool) (a : N) (s : CatCrypt.GameLang.isumState (compF I g sp))
    (x : Option (compF I g sp .hash).Key × (compF I g sp .hash).State)
    (c : KPSt N L SH W A Hs Sec) :
    mkSt I g sp a (Function.update s .hash x) c =
      Function.update (mkSt I g sp a s c) .hash x := by
  funext j
  by_cases hj : j = .hash
  · subst hj
    simp [mkSt]
  · rw [Function.update_of_ne hj]
    rcases j with _ | m | m
    · exact (hj rfl).elim
    · simp [mkSt]
    · simp [mkSt]

/-- The replaced state of an update at a source. -/
theorem mkSt_update_src (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (sp : N → Bool) (a n : N) (s : CatCrypt.GameLang.isumState (compF I g sp))
    (x : Option (compF I g sp (.src n)).Key × (compF I g sp (.src n)).State)
    (c : KPSt N L SH W A Hs Sec) :
    mkSt I g sp a (Function.update s (.src n) x) c =
      Function.update (mkSt I g sp a s c) (.src n) x := by
  funext j
  by_cases hj : j = .src n
  · subst hj
    simp [mkSt]
  · rw [Function.update_of_ne hj]
    rcases j with _ | m | m
    · simp [mkSt]
    · simp [mkSt]
    · simp [mkSt, Function.update_of_ne hj]

/-- The replaced state of an update at the key package of another name. -/
theorem mkSt_update_key_ne (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (sp : N → Bool) (a n : N) (hn : n ≠ a) (s : CatCrypt.GameLang.isumState (compF I g sp))
    (x : Option Unit × KPSt N L SH W A Hs Sec) (c : KPSt N L SH W A Hs Sec) :
    mkSt I g sp a (Function.update s (.key n) x) c =
      Function.update (mkSt I g sp a s c) (.key n) x := by
  funext j
  by_cases hj : j = .key n
  · subst hj
    simp [mkSt, hn]
  · rw [Function.update_of_ne hj]
    rcases j with _ | m | m
    · simp [mkSt]
    · simp [mkSt, Function.update_of_ne hj]
    · simp [mkSt]

/-- **The indexed sum with the split key package at `a`, after sampling the honest keys of the
table of `a` afresh, is the indexed sum with the key package followed by the sampling**, at a
query that neither reads nor evaluates a key of `a`. -/
theorem isum_fill (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (sp : N → Bool) (a : N) (hsp : sp a = false) (hI : g.I a = true)
    (hP : g.P a = Pat.F) (s : CatCrypt.GameLang.isumState (compF I g sp))
    (d : HQ N L SH SQ W A Hs Sec) (hs : InvI I g sp a s) (hd : cleanAt a d) :
    ((fillI I g sp a s).bind fun s' =>
        CatCrypt.GameLang.isumOracle (compF I g (Function.update sp a true)) s' d) =
      (CatCrypt.GameLang.isumOracle (compF I g sp) s d).bind fun z =>
        (fillI I g sp a z.2).map fun s' => (z.1, s') := by
  obtain ⟨i, q⟩ := d
  rcases i with _ | n | n
  · simp only [fillI, CatCrypt.GameLang.isumOracle, PMF.bind_map, Function.comp_def,
      PMF.map_comp, Function.update_of_ne (show Ix.key a ≠ (Ix.hash : Ix N) by simp),
      mkSt_update_hash]
    exact bind_map_comm (fillTab I.u ((s (.key a)).2 : KPSt N L SH W A Hs Sec))
      (CatCrypt.GameLang.lazyStep (compF I g sp .hash) (s .hash) q) fun c r =>
        ((⟨Ix.hash, r.1⟩ : HA N SH SA A Hs Sec),
          Function.update (mkSt I g sp a s c) .hash r.2)
  · by_cases hn : n = a
    · subst hn
      have hq : notRd q := by
        have h1 := hd rfl
        cases q <;> first | exact h1.elim | trivial
      have hk : ∀ o : Option Unit, o.elim (PMF.pure ()) PMF.pure = PMF.pure () := by
        rintro (_ | ⟨⟩) <;> rfl
      have hL1 : ∀ x : Option Unit × KPSt N L SH W A Hs Sec,
          CatCrypt.GameLang.lazyStep (compF I g (Function.update sp n true) (.key n)) x q =
            (splitStep I.u I.u (I.f n) (I.G.dom n) (g.E n) Pat.F x.2 q).map
              fun r => (r.1, (some (), r.2)) := by
        intro x
        simp [CatCrypt.GameLang.lazyStep, compF, kpF, hk]
      have hL0 : ∀ x : Option Unit × KPSt N L SH W A Hs Sec,
          CatCrypt.GameLang.lazyStep (compF I g sp (.key n)) x q =
            (keyStep I.u (I.f n) (I.G.dom n) true (g.E n) Pat.F x.2 q).map
              fun r => (r.1, (some (), r.2)) := by
        intro x
        simp [CatCrypt.GameLang.lazyStep, compF, kpF, hk, hsp, hI, hP]
      have hm : ∀ c : KPSt N L SH W A Hs Sec,
          mkSt I g sp n s c (.key n) = ((s (.key n)).1, c) := fun c => by simp [mkSt]
      obtain ⟨M, hA, hB⟩ : ∃ M : KPSt N L SH W A Hs Sec →
          CatCrypt.GameLang.isumState (compF I g (Function.update sp n true)),
          (∀ c c' : KPSt N L SH W A Hs Sec,
            Function.update (mkSt I g sp n s c) (.key n) (some (), c') = M c') ∧
          (∀ σ c' : KPSt N L SH W A Hs Sec,
            mkSt I g sp n (Function.update s (.key n) (some (), σ)) c' = M c') :=
        ⟨fun c' => mkSt I g sp n (Function.update s (.key n) (some (), (s (.key n)).2)) c',
          fun c c' => (mkSt_update_key_self I g sp n s (some ()) _ c' c).symm,
          fun σ c' => (mkSt_update_key_self I g sp n s (some ()) σ c' c').trans
            (mkSt_update_key_self I g sp n s (some ()) _ c' c').symm⟩
      have G4 := splitStep_fillTab (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (g.E n)
        Pat.F ((s (.key n)).2 : KPSt N L SH W A Hs Sec) q hs hq
      have e := congrArg (PMF.map fun r : CA N SH SA A Hs Sec ×
          KPSt N L SH W A Hs Sec =>
        ((⟨Ix.key n, r.1⟩ : HA N SH SA A Hs Sec), M r.2)) G4
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at e
      simp only [fillI, CatCrypt.GameLang.isumOracle, PMF.bind_map, Function.comp_def,
        PMF.map_comp, hm, hL1, hL0, Function.update_self, hA, hB]
      exact e
    · have hLe : ∀ x : Option Unit × KPSt N L SH W A Hs Sec,
          CatCrypt.GameLang.lazyStep (compF I g (Function.update sp a true) (.key n)) x q =
            CatCrypt.GameLang.lazyStep (compF I g sp (.key n)) x q := by
        intro x
        simp [CatCrypt.GameLang.lazyStep, compF, kpF, Function.update_of_ne hn]
      have hm : ∀ c : KPSt N L SH W A Hs Sec,
          mkSt I g sp a s c (.key n) = s (.key n) := fun c => by simp [mkSt, hn]
      simp only [fillI, CatCrypt.GameLang.isumOracle, PMF.bind_map, Function.comp_def,
        PMF.map_comp, Function.update_of_ne (show Ix.key a ≠ Ix.key n by simp [Ne.symm hn]),
        mkSt_update_key_ne I g sp a n hn, hm, hLe]
      exact bind_map_comm _ _ _
  · simp only [fillI, CatCrypt.GameLang.isumOracle, PMF.bind_map, Function.comp_def,
      PMF.map_comp, Function.update_of_ne (show Ix.key a ≠ Ix.src n by simp),
      mkSt_update_src]
    exact bind_map_comm (fillTab I.u ((s (.key a)).2 : KPSt N L SH W A Hs Sec))
      (CatCrypt.GameLang.lazyStep (compF I g sp (.src n)) (s (.src n)) q) fun c r =>
        ((⟨Ix.src n, r.1⟩ : HA N SH SA A Hs Sec),
          Function.update (mkSt I g sp a s c) (.src n) r.2)

/-- A query that neither reads nor evaluates a key of `a` keeps the invariant of the table and
the log of the key package of `a`. -/
theorem isum_inv (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (sp : N → Bool) (a : N) (hsp : sp a = false)
    (s : CatCrypt.GameLang.isumState (compF I g sp))
    (d : HQ N L SH SQ W A Hs Sec) (hs : InvI I g sp a s) (hd : cleanAt a d) :
    ∀ z ∈ (CatCrypt.GameLang.isumOracle (compF I g sp) s d).support, InvI I g sp a z.2 := by
  intro z hz
  obtain ⟨i, q⟩ := d
  simp only [CatCrypt.GameLang.isumOracle, PMF.support_map, Set.mem_image] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  by_cases hi : i = .key a
  · subst hi
    have hq : notRd q := by
      have h1 := hd rfl
      cases q <;> first | exact h1.elim | trivial
    simp only [CatCrypt.GameLang.lazyStep, compF, kpF, hsp, PMF.mem_support_bind_iff,
      PMF.support_map, Set.mem_image] at hr
    obtain ⟨k, -, y, hy, rfl⟩ := hr
    simp only [InvI, Function.update_self]
    exact keyStep_invK I.u (I.f a) (I.G.dom a) (g.I a) (g.E a) (g.P a) _ q hs hq y
      (by simpa using hy)
  · simp only [InvI, Function.update_of_ne (Ne.symm hi)]
    exact hs

/-- The key and honesty of an answer of a key package. -/
def keyOf : CA N SH SA A Hs Sec → Option (Sec × Bool)
  | .key k hon => some (k, hon)
  | _ => none

/-- **The oracle of the key-schedule game over the components `compF I g sp`**: the indexed
sum under the latch, the layer of every name and the adversary's interface. -/
noncomputable def oHub (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (sp : N → Bool) :
    Unit × Unit × Option Bool × CatCrypt.GameLang.isumState (compF I g sp) →
      HQ N L SH SQ W A Hs Sec →
      PMF (HA N SH SA A Hs Sec ×
        (Unit × Unit × Option Bool × CatCrypt.GameLang.isumState (compF I g sp))) :=
  OracleAdv.simOracle (outL I).impl (OracleAdv.simOracle (layer I allN).impl
    (OracleAdv.simOracle (CatCrypt.GameLang.latchProt endA deadA).impl
      (CatCrypt.GameLang.isumOracle (compF I g sp))))

/-- **A `GET` of the game is a lookup in the table**: it keeps the latch and the states of the
key packages, and answers the entry of the table when the game has not ended and the handle is
one of an output name. -/
theorem oHub_get (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (sp : N → Bool) (n : N) (h : GH N SH A) (u u' : Unit) (d : Option Bool)
    (s : CatCrypt.GameLang.isumState (compF I g sp)) :
    ∃ (a : HA N SH SA A Hs Sec) (s' : CatCrypt.GameLang.isumState (compF I g sp)),
      oHub I g sp (u, u', d, s) ⟨.key n, .get h⟩ = PMF.pure (a, (u, u', d, s')) ∧
      (∀ m, ((s' (.key m)).2 : KPSt N L SH W A Hs Sec) = (s (.key m)).2) ∧
      keyOf a.2 = if d = none ∧ h.name = n ∧ I.G.out n = true then
        ((s (.key n)).2 : KPSt N L SH W A Hs Sec).tab h else none := by
  have hk : ∀ o : Option Unit, o.elim (PMF.pure ()) PMF.pure = PMF.pure () := by
    rintro (_ | ⟨⟩) <;> rfl
  by_cases hg : h.name = n ∧ I.G.out n = true
  · cases d with
    | some b =>
      refine ⟨deadA b, s, ?_, fun _ => rfl, ?_⟩
      · simp [oHub, OracleAdv.simOracle, OProt.impl, outL, layer, CatCrypt.GameLang.latchProt,
          fwd, hg, OracleAdv.bind, PMF.pure_map]
      · cases b <;> simp [deadA, keyOf]
    | none =>
      have hs' : ∀ m, ((Function.update s (.key n) (some (), (s (.key n)).2) (.key m)).2 :
          KPSt N L SH W A Hs Sec) = (s (.key m)).2 := by
        intro m
        by_cases hm : m = n
        · subst hm
          simp
        · simp [Function.update_of_ne, hm]
      rcases ht : ((s (.key n)).2 : KPSt N L SH W A Hs Sec).tab h with _ | x
      · refine ⟨⟨.key n, .refuse⟩, Function.update s (.key n) (some (), (s (.key n)).2),
          ?_, hs', by simp [keyOf, hg]⟩
        simp [oHub, OracleAdv.simOracle, OProt.impl, outL, layer, CatCrypt.GameLang.latchProt,
          fwd, hg, OracleAdv.bind, PMF.pure_map, CatCrypt.GameLang.isumOracle,
          CatCrypt.GameLang.lazyStep, hk, splitStep, keyStep, ht, endA]
      · refine ⟨⟨.key n, .key x.1 x.2⟩, Function.update s (.key n) (some (), (s (.key n)).2),
          ?_, hs', by simp [keyOf, hg]⟩
        simp [oHub, OracleAdv.simOracle, OProt.impl, outL, layer, CatCrypt.GameLang.latchProt,
          fwd, hg, OracleAdv.bind, PMF.pure_map, CatCrypt.GameLang.isumOracle,
          CatCrypt.GameLang.lazyStep, hk, splitStep, keyStep, ht, endA]
  · refine ⟨⟨.hash, .refuse⟩, s, ?_, fun _ => rfl, by simp [keyOf, hg]⟩
    simp [oHub, OracleAdv.simOracle, OProt.impl, outL, refuse, hg, PMF.pure_map]

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- A step of the adversary's interface asks the query or none. -/
theorem outL_impl_allQ (I : KDInst N L SH SQ SA W A Hs Sec)
    (P : HQ N L SH SQ W A Hs Sec → Prop) (s : Unit) (d : HQ N L SH SQ W A Hs Sec) (hd : P d) :
    AllQ P ((outL I).impl s d) := by
  unfold OProt.impl
  refine AllQ.bind ?_ fun _ => trivial
  rcases d with ⟨_ | m | m, c⟩
  · cases c <;> exact trivial
  · cases c with
    | set h hon v =>
      cases h with
      | base m' i =>
        simp only [outL]
        split_ifs
        · exact ⟨hd, fun _ => trivial⟩
        · trivial
      | _ => exact trivial
    | get h =>
      simp only [outL]
      split_ifs
      · exact ⟨hd, fun _ => trivial⟩
      · trivial
    | xtr _ _ => exact ⟨hd, fun _ => trivial⟩
    | xpd _ _ => exact ⟨hd, fun _ => trivial⟩
    | _ => exact trivial
  · cases c with
    | srcOwn q =>
      simp only [outL]
      split_ifs
      · exact ⟨hd, fun _ => trivial⟩
      · trivial
    | _ => exact trivial

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- A name under whose key no name is derived has no child. -/
theorem chld_eq_false (I : KDInst N L SH SQ SA W A Hs Sec) (n : N)
    (hch : ∀ m, I.G.keyName m ≠ some n) (m : N) : I.G.chld n m = false := by
  have hk := hch m
  simp only [KDGraph.chld, decide_eq_false_iff_not]
  intro h
  apply hk
  simp only [KDGraph.keyParent] at h
  simp only [KDGraph.keyName]
  split at h <;> simp_all

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- **The layer of every name at a query that neither reads nor evaluates a key of `n`** asks
such queries only, when no name is derived under a key of `n`. -/
theorem layer_impl_clean (I : KDInst N L SH SQ SA W A Hs Sec) (n : N)
    (hch : ∀ m, I.G.keyName m ≠ some n) (s : Unit) (d : HQ N L SH SQ W A Hs Sec)
    (hd : cleanAt n d) : AllQ (cleanAt n) ((layer I allN).impl s d) := by
  have hf : ∀ q : HQ N L SH SQ W A Hs Sec, cleanAt n q →
      AllQ (cleanAt n) (fwd q : Pg N L SH SQ SA W A Hs Sec) :=
    fun q hq => ⟨hq, fun _ => trivial⟩
  unfold OProt.impl
  refine AllQ.bind ?_ fun _ => trivial
  rcases d with ⟨_ | m | m, c⟩
  · exact hf _ hd
  swap
  · exact hf _ hd
  cases c with
  | set h hon k =>
    simp only [layer]
    split
    · trivial
    · exact hf _ hd
  | xtr h₁ h₂ =>
    simp only [layer, allN, ↓reduceIte]
    exact allQ_doXtr I n m (fun s i hk e => hch m (by simp [KDGraph.keyName, hk, e]))
      (chld_eq_false I n hch m) h₁ h₂
  | xpd h a =>
    simp only [layer, allN, ↓reduceIte]
    exact allQ_doXpd I n m (chld_eq_false I n hch m) h a
  | _ => exact hf _ hd

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The layer of every name forwards a `GET`. -/
theorem layer_impl_get (I : KDInst N L SH SQ SA W A Hs Sec) (s : Unit)
    (d : HQ N L SH SQ W A Hs Sec) (hd : getQ d) : AllQ getQ ((layer I allN).impl s d) := by
  unfold OProt.impl
  refine AllQ.bind ?_ fun _ => trivial
  rcases d with ⟨_ | m | m, c⟩ <;> cases c <;>
    first | exact False.elim hd | exact ⟨hd, fun _ => trivial⟩

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- **The reduction of an adversary in two phases is in two phases**: when the adversary asks
no `GET` and no evaluation at `n` and then only `GET` queries, and no name is derived under a
key of `n`, the reduction to the key package of `n` asks no `GET` and then no registration. -/
theorem freshRed_phased (I : KDInst N L SH SQ SA W A Hs Sec)
    (K : Ix N → KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec)) (n : N)
    (hch : ∀ m, I.G.keyName m ≠ some n)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool)
    (hY : Phased (cleanAt n) getQ Y) : Phased notGet notSet (freshRed I K n Y) := by
  unfold freshRed isumRed OProt.simRed
  have h1 := Phased.bind (f := fun x => (OracleAdv.ret x.1 :
      OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool))
    (Phased.simulate (fun s d hd => outL_impl_allQ I (cleanAt n) s d hd)
      (fun s d hd => outL_impl_allQ I getQ s d hd) hY (outL I).init) fun _ => trivial
  have h2 := Phased.bind (f := fun x => (OracleAdv.ret x.1 :
      OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool))
    (Phased.simulate (fun s d hd => layer_impl_clean I n hch s d hd)
      (fun s d hd => layer_impl_get I s d hd) h1 (layer I allN).init) fun _ => trivial
  refine isumSim_phased _ _ _ _ _
    (Phased.mono (fun d hd => cleanAt_notGet n d hd) (fun d hd => getQ_notSet n d hd)
      (Phased.bind (f := fun x => (OracleAdv.ret x.1 :
          OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool))
        (Phased.simulate (P₁' := cleanAt n) (P₂' := getQ)
        (fun s d hd => allQ_latch endA deadA _ s d hd)
        (fun s d hd => allQ_latch endA deadA _ s d hd) h2 _) fun _ => trivial)) _

/-! ## The ideal game and the game with the split key package -/

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
/-- An output name has pattern `F` at the last configuration. -/
theorem cfgIdeal_P_out (I : KDInst N L SH SQ SA W A Hs Sec) (n : N)
    (hout : I.G.out n = true) : (cfgIdeal I).P n = .F := by
  set hs₁ := I.srcs.map Hop.src ++
    I.order.flatMap (fun p => (if I.G.srcKeyed p then [Hop.dprf p] else []) ++ [Hop.prf p])
    with hhs₁
  have hsec : secondHops I = hs₁ ++ [Hop.pat I.saltB .D, Hop.pat I.G.out .F] := rfl
  unfold cfgIdeal
  rw [hsec, List.length_append, seqOf_append,
    show ([Hop.pat I.saltB .D, Hop.pat I.G.out .F] : List (Hop N)).length = 0 + 1 + 1 from rfl]
  simp [seqOf, Hop.apply, Cfg.pat, hout]

/-- **Freshness of the keys read at a name without children, over a family of components.**
Let `n` be a name under whose keys no name is derived, and let the component of `n` in `K` be
the key package with pattern `F` that samples honest keys. For an adversary that asks no `GET`
and no evaluation at `n` and then only `GET` queries, and whose reduction to the key package of
`n` asks at most `q` queries, the game over `K` and the game over `K` with the split key package
at `n` differ by at most `freshBound I.u q`. -/
theorem get_fresh_of (I : KDInst N L SH SQ SA W A Hs Sec)
    (K : Ix N → KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec)) (n : N)
    (E : Bool)
    (hK : K (.key n) = keyPkg I.u (I.f n) (I.G.dom n) (I.zeroOf n) true E .F)
    (hch : ∀ m, I.G.keyName m ≠ some n)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool)
    (hY : Phased (cleanAt n) getQ Y) (q : ℕ) (hq : (freshRed I K n Y).IsQueryBound q) :
    KeyedGame.advantage (gksOf I K)
      (gksOf I (Function.update K (.key n)
        (splitPkg I.u I.u (I.f n) (I.G.dom n) (I.zeroOf n) E .F))) Y ≤ freshBound I.u q := by
  have hdom : ∀ x : DIn L W Hs, I.G.dom n x = false := fun x => by
    simp [KDGraph.dom, hch]
  have hk := keyPkg_split_le I.u (I.f n) (I.G.dom n) hdom (I.zeroOf n) E
    (freshRed I K n Y) (freshRed_phased I K n hch Y hY) q hq
  rw [← hK] at hk
  rw [advantage_gksOf]
  exact hk

/-- **Freshness of the keys read at an output name without children.** Let `n` be an output
name whose honest keys are sampled at the last configuration and under whose keys no name is
derived. For an adversary that asks no `GET` and no evaluation at `n` and then only `GET`
queries, and whose reduction to the key package of `n` asks at most `q` queries, the ideal
key-schedule game and the game that answers a `GET` at `n` with a key independent of the
collision tests differ by at most `freshBound I.u q`. -/
theorem get_fresh (I : KDInst N L SH SQ SA W A Hs Sec) (n : N) (hout : I.G.out n = true)
    (hI : (cfgIdeal I).I n = true) (hch : ∀ m, I.G.keyName m ≠ some n)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool)
    (hY : Phased (cleanAt n) getQ Y) (q : ℕ)
    (hq : (freshRed I (comp I (cfgIdeal I)) n Y).IsQueryBound q) :
    KeyedGame.advantage (gksIdeal I) (gksFresh I n) Y ≤ freshBound I.u q := by
  have hP := cfgIdeal_P_out I n hout
  have hc : comp I (cfgIdeal I) (.key n) =
      keyPkg I.u (I.f n) (I.G.dom n) (I.zeroOf n) true ((cfgIdeal I).E n) .F := by
    change keyPkg _ _ _ _ _ _ _ = _
    rw [hI, hP]
  have hg : (gksIdeal I).accept Y = (gksOf I (comp I (cfgIdeal I))).accept Y :=
    (sim_accept_eq I Y).symm
  have h := get_fresh_of I (comp I (cfgIdeal I)) n ((cfgIdeal I).E n) hc hch Y hY q hq
  unfold KeyedGame.advantage at h ⊢
  rw [hg]
  exact h

end CatCrypt.Crypto.KeySchedule

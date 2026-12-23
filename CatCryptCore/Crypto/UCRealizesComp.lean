/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCRealizesAsym
public import CatCryptCore.Crypto.UCStandard

/-!
# Asymptotic computational realization against D-realized environments

`RealizesComp Or X Y` states that the family `X` of reactive systems realizes the family `Y`
against every family of reactive environments whose steps and distinguisher are realized by
closed D-terms of polynomial time and size, with polynomially many activations. This is
Definition 4 of D. Unruh, *Universally Composable Quantum Multi-Party Computation* (EUROCRYPT
2010, arXiv 0910.2912), for classical machines. The class is non-uniform and relative to the
oracle `Or`, as `PolyTimeFam` is.

## Main definitions

* `EnvSized`: a reactive environment over D types realized at a time, a size and a number of
  activations.
* `RealizesComp`: asymptotic computational realization.
* `SizedEnvReduction`: a map of systems with an environment reduction that keeps the advantage
  and the class; `Hybrid.sizedEnvReduction` is the one of a hybrid context.

## Main results

* `sizedTimeAdm_first`: product strength of `SizedTimeAdm`, at one more step and seven more
  nodes.
* `RealizesAsym.realizesComp`: statistical realization gives computational realization.
* `RealizesComp.refl`, `RealizesComp.trans`: reflexivity and transitivity.
* `RealizesComp.map`: closure under polynomially bounded families of sized reductions.
* `RealizesComp.of_reduction`: from a concrete reduction to a primitive game that is
  asymptotically secure.
* `Hybrid.reduceEnv_sized_explicit`, `Hybrid.reduceEnv_sized`: the environment reduction of a
  hybrid context with D-realized steps keeps the class, at an additive constant.
* `flagEnv_sized`, `flag_not_realizesComp`: the class contains a distinguishing environment, so
  the notion separates the flag systems.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Complexity.D

open CatCrypt.Core CatCrypt.Crypto

/-! ## Product strength of sized admissibility -/

section Strength

variable {O : CTree.Oracle} {a b c : Ty}

/-- The body `(f (fst x), snd x)` of the product strength, with the closed function term `f`
weakened under the binder of `x`. -/
def firstBody (f : Tm [] (.arr a b)) : Tm [.prod a c] (.prod b c) :=
  .pair (.app f.weaken (.fst (.var .here))) (.snd (.var .here))

/-- The evaluation of `firstBody f` at a pair: the application of `f` to the first component,
paired with the second. -/
theorem firstBody_eval (f : Tm [] (.arr a b)) (p : Val (.prod a c)) :
    (firstBody (c := c) f).eval (Env.nil.cons p) =
      (f.applyEval p.1).bind fun v => .ret ((v, p.2) : Val (.prod b c)) := by
  unfold firstBody Tm.applyEval
  rw [← Tm.eval_weaken f (Env.nil.cons p)]
  rfl

/-- The realizer `λx. (f (fst x), snd x)` of the product strength: one more step. -/
def TimeRealizer.first {n : ℕ} {f : Val a → SPComp (Val b)} (r : TimeRealizer O n f) :
    TimeRealizer (a := .prod a c) (b := .prod b c) O (n + 1)
      (fun p : Val (.prod a c) =>
        SPComp.bind (f p.1) fun y => SPComp.pure ((y, p.2) : Val (.prod b c))) where
  term := .lam (firstBody r.term)
  evalCost := 0
  callCost := n
  closure := fun p => (firstBody r.term).eval (Env.nil.cons p)
  evals := rfl
  call_le := fun p => by
    rw [firstBody_eval]
    exact (cost_bind_ret_le _ _).trans (r.apply_cost_le _)
  time_le := by omega
  run_eq := fun p => by
    refine (congrArg (CTree.run O) (firstBody_eval r.term p)).trans ?_
    refine (CTree.run_bind O _ _).trans ?_
    rw [r.apply_run]
    rfl

/-- **Product strength.** An arrow realized at time `n` and size `s` acts on the first component
of a pair at time `n + 1` and size `s + 7`. -/
theorem sizedTimeAdm_first {n s : ℕ} {f : Val a → SPComp (Val b)} (hf : SizedTimeAdm O n s f)
    (hc : c.FO) :
    SizedTimeAdm (a := .prod a c) (b := .prod b c) O (n + 1) (s + 7)
      (fun p : Val (.prod a c) =>
        SPComp.bind (f p.1) fun y => SPComp.pure ((y, p.2) : Val (.prod b c))) := by
  obtain ⟨ha, hb, r, hr⟩ := hf
  refine ⟨⟨ha, hc⟩, ⟨hb, hc⟩, r.first, ?_⟩
  change (Tm.lam (firstBody (c := c) r.term)).size ≤ _
  simp only [firstBody, Tm.size, Tm.size_weaken]
  omega

end Strength

end CatCrypt.Complexity.D

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Complexity.D
open scoped ENNReal

/-! ## Part H: asymptotic computational realization against D-realized environments -/

section Sized

variable (Or : CTree.Oracle)

/-- The environment `Z` over first-order D types is realized at time `t` and size `s` with at
most `q` activations: its `next` step, its `obs` step and its distinguisher are each realized by
a closed D-term of size at most `s` within `t` steps, it makes at most `q` activations, it
starts on the empty heap and its initial state is the value of a closed term of size at most
`s`. -/
structure EnvSized (z e o : Ty) (t s q : ℕ)
    (Z : Env (Strat (Val z) (Val e) (Val o)) (Val z)) : Prop where
  /-- The choice of the next event. -/
  next : SizedTimeAdm (a := z) (b := .prod z e) Or t s Z.input.next
  /-- The observation of an output. -/
  obs : SizedTimeAdm (a := .prod z o) (b := z) Or t s fun p => Z.input.obs p.1 p.2
  /-- The distinguisher. -/
  dist : SizedTimeAdm (a := z) (b := .bool) Or t s Z.dist
  /-- The number of activations. -/
  rounds_le : Z.input.rounds ≤ q
  /-- The initial heap is empty. -/
  heap_eq : Z.heap = Heap.empty
  /-- The initial state is the value of a closed term of size at most `s` within `t` steps. A
  store is read in one step (`Prim.sget`), so an unbounded initial state would be a table of
  any function of the index. -/
  init : ∃ (m : Tm [] z) (c : ℕ), m.EvalsTo c Z.input.init ∧ c ≤ t ∧ m.size ≤ s

variable {Or}

/-- An environment realized at `(t, s, q)` is realized at every larger time, size and number of
activations. -/
theorem EnvSized.mono {z e o : Ty} {t s q t' s' q' : ℕ}
    {Z : Env (Strat (Val z) (Val e) (Val o)) (Val z)} (h : EnvSized Or z e o t s q Z)
    (ht : t ≤ t') (hs : s ≤ s') (hq : q ≤ q') : EnvSized Or z e o t' s' q' Z :=
  ⟨h.next.mono ht hs, h.obs.mono ht hs, h.dist.mono ht hs, h.rounds_le.trans hq, h.heap_eq,
    h.init.imp fun _ ⟨c, hc⟩ => ⟨c, hc.1, hc.2.1.trans ht, hc.2.2.trans hs⟩⟩

variable {τ υ ω : ℕ → Type} {e o e₁ o₁ : ℕ → Ty}

variable (Or) in
/-- The family `X` realizes the family `Y` against polynomial-time environments of D: for every
polynomially bounded `p` and every family of environments realized at time, size and number of
activations `p k`, the advantage at `k` is negligible in `k`. The class is non-uniform: the
members of a family are unrelated terms, and the initial state of each is advice of size at
most `p k`. The class is relative to the oracle `Or`, as `PolyTimeFam` is. -/
def RealizesComp (X : ∀ k, Sys (τ k) (Val (e k)) (Val (o k)))
    (Y : ∀ k, Sys (υ k) (Val (e k)) (Val (o k))) : Prop :=
  ∀ (z : ℕ → Ty) (p : ℕ → ℕ), IsPolyBound p →
    ∀ Z : ∀ k, Env (Strat (Val (z k)) (Val (e k)) (Val (o k))) (Val (z k)),
      (∀ k, EnvSized Or (z k) (e k) (o k) (p k) (p k) (p k) (Z k)) →
        IsNegligible fun k => adv (X k) (Y k) (Z k)

/-- Statistical asymptotic realization gives computational asymptotic realization. -/
theorem RealizesAsym.realizesComp {X : ∀ k, Sys (τ k) (Val (e k)) (Val (o k))}
    {Y : ∀ k, Sys (υ k) (Val (e k)) (Val (o k))} (h : RealizesAsym X Y) :
    RealizesComp Or X Y :=
  fun z p hp Z hZ => h p hp (fun k => Val (z k)) Z fun k => (hZ k).rounds_le

/-- Computational realization is reflexive. -/
theorem RealizesComp.refl (X : ∀ k, Sys (τ k) (Val (e k)) (Val (o k))) : RealizesComp Or X X :=
  (RealizesAsym.refl X).realizesComp

/-- Computational realization is transitive. -/
theorem RealizesComp.trans {X : ∀ k, Sys (τ k) (Val (e k)) (Val (o k))}
    {Y : ∀ k, Sys (υ k) (Val (e k)) (Val (o k))} {W : ∀ k, Sys (ω k) (Val (e k)) (Val (o k))}
    (h₁ : RealizesComp Or X Y) (h₂ : RealizesComp Or Y W) : RealizesComp Or X W := by
  intro z p hp Z hZ
  refine isNegligible_of_le_eventually
    (isNegligible_add (h₁ z p hp Z hZ) (h₂ z p hp Z hZ)) ⟨0, fun k _ => ?_⟩
  simp only [adv_eq]
  exact absDiff_triangle _ _ _

variable (Or) in
/-- A sized environment reduction from the interface `(e, o)` to the interface `(e₁, o₁)`: a map
of systems and a map of environments over D types in the opposite direction that keeps the
advantage and sends an environment realized at `(t, s, q)` to one realized at
`(time t, size s, rounds q)`. This is `TimeReduction` for reactive environments. -/
structure SizedEnvReduction (e o e₁ o₁ : Ty) : Type 1 where
  /-- The state of the image of a system with state `τ`. -/
  St : Type → Type
  /-- The map of systems. -/
  map : {τ : Type} → Sys τ (Val e) (Val o) → Sys (St τ) (Val e₁) (Val o₁)
  /-- The state type of the reduced environment. -/
  ctx : Ty → Ty
  /-- The environment reduction. -/
  pull : {z : Ty} → Env (Strat (Val z) (Val e₁) (Val o₁)) (Val z) →
    Env (Strat (Val (ctx z)) (Val e) (Val o)) (Val (ctx z))
  /-- The admissible systems. -/
  Adm : {τ : Type} → Sys τ (Val e) (Val o) → Prop
  /-- The advantage of `Z` between the images is the advantage of `pull Z`. -/
  adv_map : ∀ {τ υ : Type} {z : Ty} {X : Sys τ (Val e) (Val o)} {Y : Sys υ (Val e) (Val o)},
    Adm X → Adm Y → ∀ Z : Env (Strat (Val z) (Val e₁) (Val o₁)) (Val z),
      adv (map X) (map Y) Z = adv X Y (pull Z)
  /-- The time of the reduced environment. -/
  time : ℕ → ℕ
  /-- The size of the reduced environment. -/
  size : ℕ → ℕ
  /-- The activations of the reduced environment. -/
  rounds : ℕ → ℕ
  /-- The reduced environment is realized at the reduced time, size and activations. -/
  sized : ∀ {z : Ty} {t s q : ℕ} {Z : Env (Strat (Val z) (Val e₁) (Val o₁)) (Val z)},
    EnvSized Or z e₁ o₁ t s q Z → EnvSized Or (ctx z) e o (time t) (size s) (rounds q) (pull Z)

/-- The identity reduction. -/
def SizedEnvReduction.id (e o : Ty) : SizedEnvReduction Or e o e o where
  St τ := τ
  map X := X
  ctx z := z
  pull Z := Z
  Adm _ := True
  adv_map _ _ _ := rfl
  time t := t
  size s := s
  rounds q := q
  sized h := h

/-- The composite of two sized environment reductions: systems are mapped by `F` then `G`,
environments are pulled back by `G` then `F`, and the time, size and number of activations
compose as functions. A system is admissible when it is admissible for `F` and its image is
admissible for `G`. -/
def SizedEnvReduction.comp {e o e₁ o₁ e₂ o₂ : Ty} (F : SizedEnvReduction Or e o e₁ o₁)
    (G : SizedEnvReduction Or e₁ o₁ e₂ o₂) : SizedEnvReduction Or e o e₂ o₂ where
  St τ := G.St (F.St τ)
  map X := G.map (F.map X)
  ctx z := F.ctx (G.ctx z)
  pull Z := F.pull (G.pull Z)
  Adm X := F.Adm X ∧ G.Adm (F.map X)
  adv_map hX hY Z := (G.adv_map hX.2 hY.2 Z).trans (F.adv_map hX.1 hY.1 _)
  time t := F.time (G.time t)
  size s := F.size (G.size s)
  rounds q := F.rounds (G.rounds q)
  sized h := F.sized (G.sized h)

/-- **Closure under contexts, computational.** A family of sized environment reductions whose
time, size and activations are polynomially bounded sends computationally realizing families
of admissible systems to computationally realizing families. -/
theorem RealizesComp.map {X : ∀ k, Sys (τ k) (Val (e k)) (Val (o k))}
    {Y : ∀ k, Sys (υ k) (Val (e k)) (Val (o k))}
    (F : ∀ k, SizedEnvReduction Or (e k) (o k) (e₁ k) (o₁ k))
    (hF : ∃ Q : ℕ → ℕ, IsPolyBound Q ∧ ∀ k t,
      (F k).time t ≤ Q (k + t) ∧ (F k).size t ≤ Q (k + t) ∧ (F k).rounds t ≤ Q (k + t))
    (hX : ∀ k, (F k).Adm (X k)) (hY : ∀ k, (F k).Adm (Y k)) (h : RealizesComp Or X Y) :
    RealizesComp Or (fun k => (F k).map (X k)) (fun k => (F k).map (Y k)) := by
  intro z p hp Z hZ
  obtain ⟨Q, hQ, hFQ⟩ := hF
  have hneg := h (fun k => (F k).ctx (z k)) (fun k => Q (k + p k))
    (IsPolyBound.comp (IsPolyBound.add isPolyBound_id hp) hQ) (fun k => (F k).pull (Z k))
    fun k => ((F k).sized (hZ k)).mono (hFQ k _).1 (hFQ k _).2.1 (hFQ k _).2.2
  exact isNegligible_of_le_eventually hneg
    ⟨0, fun k _ => ((F k).adv_map (hX k) (hY k) (Z k)).le⟩

/-- **From a concrete reduction to computational realization.** If the advantage of every
environment is at most the advantage of the adversary `B k z Z` in a primitive game plus a
negligible `ε k`, and `B` sends an environment realized at `t` to an adversary realized within a
polynomial in `k + t`, then asymptotic security of the primitive game gives computational
asymptotic realization. -/
theorem RealizesComp.of_reduction {X : ∀ k, Sys (τ k) (Val (e k)) (Val (o k))}
    {Y : ∀ k, Sys (υ k) (Val (e k)) (Val (o k))} {c g : ℕ → Ty}
    (AdvQ : ∀ k, (Val (c k) → SPComp (Val (g k))) → ℝ≥0∞)
    (B : ∀ k (z : Ty), Env (Strat (Val z) (Val (e k)) (Val (o k))) (Val z) →
      Val (c k) → SPComp (Val (g k)))
    (ε : ℕ → ℝ≥0∞) (hε : IsNegligible ε)
    (hconc : ∀ k z Z, adv (X k) (Y k) Z ≤ AdvQ k (B k z Z) + ε k)
    (hB : ∃ Q : ℕ → ℕ, IsPolyBound Q ∧ ∀ k z Z t, EnvSized Or z (e k) (o k) t t t Z →
      SizedTimeAdm Or (Q (k + t)) (Q (k + t)) (B k z Z))
    (hQ : AsymSecure Or AdvQ) : RealizesComp Or X Y := by
  intro z p hp Z hZ
  obtain ⟨Q, hQp, hBQ⟩ := hB
  have hfam : PolyTimeFam Or (fun k => B k (z k) (Z k)) :=
    ⟨fun k => Q (k + p k), IsPolyBound.comp (IsPolyBound.add isPolyBound_id hp) hQp,
      fun k => hBQ k (z k) (Z k) (p k) (hZ k)⟩
  exact isNegligible_of_le_eventually (isNegligible_add (hQ _ hfam) hε)
    ⟨0, fun k _ => hconc k (z k) (Z k)⟩

end Sized

/-! ### The reduction of a hybrid context -/

section HybridSized

variable {Or : CTree.Oracle} {z σ e o eG oG : Ty}

/-- The reduced `next` step of a hybrid context is realized at an additive constant. -/
theorem sizedTimeAdm_reduce_next {t s a sa : ℕ} {nx : Val z → SPComp (Val z × Val e)}
    {pre : Val σ → Val e → SPComp (Val σ × Val eG)}
    (hn : SizedTimeAdm (a := z) (b := .prod z e) Or t s nx)
    (hpre : SizedTimeAdm (a := .prod σ e) (b := .prod σ eG) Or a sa fun p => pre p.1 p.2) :
    SizedTimeAdm (a := .prod z σ) (b := .prod (.prod z σ) eG) Or (t + a + 13) (s + sa + 66)
      fun zs : Val z × Val σ => SPComp.bind (nx zs.1) fun x =>
        SPComp.bind (pre zs.2 x.2) fun y => SPComp.pure ((x.1, y.1), y.2) := by
  have hz : z.FO := hn.1
  have hσ : σ.FO := hpre.1.1
  have he : e.FO := hpre.1.2
  have hg : eG.FO := hpre.2.1.2
  have h1 := sizedTimeAdm_first (c := σ) hn hσ
  have h2 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod z e) σ) (b := .prod (.prod σ e) z)
    ⟨⟨hz, he⟩, hσ⟩ ⟨⟨hσ, he⟩, hz⟩
    (.pair (.pair (.snd (.var .here)) (.snd (.fst (.var .here)))) (.fst (.fst (.var .here)))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.2, x.1.2), x.1.1)) (fun _ => rfl)
  have h3 := sizedTimeAdm_first (c := z) hpre hz
  have h4 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ eG) z)
    (b := .prod (.prod z σ) eG) ⟨⟨hσ, hg⟩, hz⟩ ⟨⟨hz, hσ⟩, hg⟩
    (.pair (.pair (.snd (.var .here)) (.fst (.fst (.var .here)))) (.snd (.fst (.var .here)))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.2, x.1.1), x.1.2)) (fun _ => rfl)
  have h := (sizedTimeAdm_bind (sizedTimeAdm_bind (sizedTimeAdm_bind h1 h2) h3) h4).mono
    (m := t + a + 13) (s' := s + sa + 66) (by omega) (by simp only [Tm.size]; omega)
  refine cast (congrArg _ (funext fun zs => ?_)) h
  simp only [bind, Val, SPComp.bind_assoc, SPComp.pure_bind]

/-- The reduced `obs` step of a hybrid context is realized at an additive constant. -/
theorem sizedTimeAdm_reduce_obs {t s a sa : ℕ} {ob : Val z → Val o → SPComp (Val z)}
    {post : Val σ → Val oG → SPComp (Val σ × Val o)}
    (ho : SizedTimeAdm (a := .prod z o) (b := z) Or t s fun p => ob p.1 p.2)
    (hpost : SizedTimeAdm (a := .prod σ oG) (b := .prod σ o) Or a sa fun p => post p.1 p.2) :
    SizedTimeAdm (a := .prod (.prod z σ) oG) (b := .prod z σ) Or (t + a + 13) (s + sa + 66)
      fun p : (Val z × Val σ) × Val oG => SPComp.bind (post p.1.2 p.2) fun r =>
        SPComp.bind (ob p.1.1 r.2) fun x => SPComp.pure (x, r.1) := by
  have hz : z.FO := ho.1.1
  have ho' : o.FO := ho.1.2
  have hσ : σ.FO := hpost.1.1
  have hg : oG.FO := hpost.1.2
  have h1 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod z σ) oG)
    (b := .prod (.prod σ oG) z) ⟨⟨hz, hσ⟩, hg⟩ ⟨⟨hσ, hg⟩, hz⟩
    (.pair (.pair (.snd (.fst (.var .here))) (.snd (.var .here))) (.fst (.fst (.var .here)))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.1.2, x.2), x.1.1)) (fun _ => rfl)
  have h2 := sizedTimeAdm_first (c := z) hpost hz
  have h3 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ o) z) (b := .prod (.prod z o) σ)
    ⟨⟨hσ, ho'⟩, hz⟩ ⟨⟨hz, ho'⟩, hσ⟩
    (.pair (.pair (.snd (.var .here)) (.snd (.fst (.var .here)))) (.fst (.fst (.var .here)))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.2, x.1.2), x.1.1)) (fun _ => rfl)
  have h4 := sizedTimeAdm_first (c := σ) ho hσ
  have h := (sizedTimeAdm_bind (sizedTimeAdm_bind (sizedTimeAdm_bind h1 h2) h3) h4).mono
    (m := t + a + 13) (s' := s + sa + 66) (by omega) (by simp only [Tm.size]; omega)
  refine cast (congrArg _ (funext fun p => ?_)) h
  simp only [bind, Val, SPComp.bind_assoc, SPComp.pure_bind]

/-- **The environment reduction of a hybrid context is sized.** For a hybrid machine over D
types whose `pre` and `post` steps are realized at time `a` and size `sa` and whose initial
state is the value of a closed term within these bounds, the reduced environment of an
environment realized at `(t, s, q)` is realized at `(t + a + 13, s + sa + 66, q)` on the state
type `.prod z σ`. -/
theorem Hybrid.reduceEnv_sized_explicit {a sa t s q : ℕ}
    (π : Hybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)) (hσ : σ.FO)
    (hinit : ∃ (m : Tm [] σ) (c : ℕ), m.EvalsTo c π.init ∧ c ≤ a ∧ m.size ≤ sa)
    (hpre : SizedTimeAdm (a := .prod σ e) (b := .prod σ eG) Or a sa fun p => π.pre p.1 p.2)
    (hpost : SizedTimeAdm (a := .prod σ oG) (b := .prod σ o) Or a sa fun p => π.post p.1 p.2)
    {Z : Env (Strat (Val z) (Val e) (Val o)) (Val z)} (hZ : EnvSized Or z e o t s q Z) :
    EnvSized Or (.prod z σ) eG oG (t + a + 13) (s + sa + 66) q (π.reduceEnv Z) where
  next := sizedTimeAdm_reduce_next hZ.next hpre
  obs := sizedTimeAdm_reduce_obs hZ.obs hpost
  dist := by
    have h1 := sizedTimeAdm_ofBody (O := Or) (a := .prod z σ) (b := z) ⟨hZ.dist.1, hσ⟩ hZ.dist.1
      (.fst (.var .here)) 0 (fun _ => le_of_eq rfl) (fun x => SPComp.pure x.1) (fun _ => rfl)
    exact (sizedTimeAdm_precomp h1 hZ.dist).mono (by omega) (by simp only [Tm.size]; omega)
  rounds_le := hZ.rounds_le
  heap_eq := hZ.heap_eq
  init := by
    obtain ⟨m₁, c₁, h₁, hc₁, hs₁⟩ := hZ.init
    obtain ⟨m₂, c₂, h₂, hc₂, hs₂⟩ := hinit
    refine ⟨.pair m₁ m₂, c₁ + c₂, ?_, by omega, by simp only [Tm.size]; omega⟩
    unfold Tm.EvalsTo at *
    change (m₁.eval Env.nil).bind (fun u => (m₂.eval Env.nil).bind fun v => CTree.ret (u, v)) = _
    rw [h₁, stepN_tick_bind, CTree.bind_ret, h₂, stepN_tick_bind, CTree.bind_ret, stepN_add]
    rfl

/-- **The environment reduction of a hybrid context is sized**, with the additive constant
bound existentially. -/
theorem Hybrid.reduceEnv_sized (Or : CTree.Oracle) {σ e o eG oG : Ty} (a sa : ℕ)
    (π : Hybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)) (hσ : σ.FO)
    (hinit : ∃ (m : Tm [] σ) (c : ℕ), m.EvalsTo c π.init ∧ c ≤ a ∧ m.size ≤ sa)
    (hpre : SizedTimeAdm (a := .prod σ e) (b := .prod σ eG) Or a sa fun p => π.pre p.1 p.2)
    (hpost : SizedTimeAdm (a := .prod σ oG) (b := .prod σ o) Or a sa fun p => π.post p.1 p.2) :
    ∃ c : ℕ, ∀ (z : Ty) (t s q : ℕ) (Z : Env (Strat (Val z) (Val e) (Val o)) (Val z)),
      EnvSized Or z e o t s q Z →
        EnvSized Or (.prod z σ) eG oG (t + a + c) (s + sa + c) q (π.reduceEnv Z) :=
  ⟨66, fun _ _ _ _ _ hZ =>
    (Hybrid.reduceEnv_sized_explicit π hσ hinit hpre hpost hZ).mono (by omega) le_rfl le_rfl⟩

/-- The hybrid context with D-realized steps as a sized environment reduction from the
interface of its subroutine to its outer interface. -/
noncomputable def Hybrid.sizedEnvReduction (a sa : ℕ)
    (π : Hybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)) (hσ : σ.FO)
    (hinit : ∃ (m : Tm [] σ) (c : ℕ), m.EvalsTo c π.init ∧ c ≤ a ∧ m.size ≤ sa)
    (hpre : SizedTimeAdm (a := .prod σ e) (b := .prod σ eG) Or a sa fun p => π.pre p.1 p.2)
    (hpost : SizedTimeAdm (a := .prod σ oG) (b := .prod σ o) Or a sa fun p => π.post p.1 p.2) :
    SizedEnvReduction Or eG oG e o where
  St τ := Val σ × τ
  map X := π.withSub X
  ctx z := .prod z σ
  pull Z := π.reduceEnv Z
  Adm _ := True
  adv_map _ _ Z := π.adv_withSub _ _ Z
  time t := t + a + 13
  size s := s + sa + 66
  rounds q := q
  sized h := Hybrid.reduceEnv_sized_explicit π hσ hinit hpre hpost h

end HybridSized

/-! ### Separating instance -/

/-- The one-round environment that sends `true` and accepts the answer. -/
noncomputable def flagEnv : Env (Strat Bool Bool Bool) Bool where
  input := ⟨1, false, fun z => SPComp.pure (z, true), fun _ o => SPComp.pure o,
    fun _ => SPComp.pure_noFail _, fun _ _ => SPComp.pure_noFail _⟩
  heap := Heap.empty
  dist := SPComp.pure

/-- The flag environment is in the class: realized at time and size `8` with one activation. -/
theorem flagEnv_sized (Or : CTree.Oracle) : EnvSized Or .bool .bool .bool 8 8 1 flagEnv where
  next := (sizedTimeAdm_ofBody (a := .bool) (b := .prod .bool .bool) trivial ⟨trivial, trivial⟩
    (.pair (.var .here) (.lit .bool true)) 0 (fun _ => le_of_eq rfl) _ (fun _ => rfl)).mono
      (by decide) (by simp [Tm.size, FTy.bits])
  obs := (sizedTimeAdm_ofBody (a := .prod .bool .bool) (b := .bool) ⟨trivial, trivial⟩ trivial
    (.snd (.var .here)) 0 (fun _ => le_of_eq rfl) _ (fun _ => rfl)).mono
      (by decide) (by simp [Tm.size])
  dist := (sizedTimeAdm_pure Or (a := .bool) trivial).mono (by decide) (by decide)
  rounds_le := le_rfl
  heap_eq := rfl
  init := ⟨.lit .bool false, 0, rfl, by decide, by simp [Tm.size, FTy.bits]⟩

/-- The constant `1` is not negligible. -/
theorem not_isNegligible_one : ¬ IsNegligible fun _ : ℕ => (1 : ℝ≥0∞) := by
  intro h
  obtain ⟨N, hN⟩ := isNegligible_iff_mul_pow_le.1 h 1
  have := hN (N + 2) (by omega)
  simp only [one_mul, pow_one] at this
  have h2 : (1 : ℝ≥0∞) < ((N + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 < N + 2)
  exact absurd this (not_le.mpr h2)

/-- **The computational notion separates distinguishable systems.** The constant families of
the flag systems are not computationally realizing: a member of the class has advantage `1` at
every security parameter. -/
theorem flag_not_realizesComp (Or : CTree.Oracle) :
    ¬ RealizesComp (τ := fun _ => Unit) (υ := fun _ => Unit) (e := fun _ => .bool)
      (o := fun _ => .bool) Or (fun _ => flagSys true) (fun _ => flagSys false) := by
  intro h
  have hneg := h (fun _ => .bool) (fun _ => 8) (isPolyBound_const 8) (fun _ => flagEnv)
    fun _ => (flagEnv_sized Or).mono le_rfl le_rfl (by decide)
  have h1 : view (flagSys true) flagEnv.input = SPComp.pure true := by
    simp [view, run, loop, flagEnv, flagSys, SPComp.map, SPComp.pure_bind]
  have h0 : view (flagSys false) flagEnv.input = SPComp.pure false := by
    simp [view, run, loop, flagEnv, flagSys, SPComp.map, SPComp.pure_bind]
  have hadv : adv (flagSys true) (flagSys false) flagEnv = 1 := by
    rw [adv_eq, h1, h0]
    simp [flagEnv, prTrue_pure, absDiff]
  exact not_isNegligible_one (isNegligible_of_le_eventually hneg ⟨0, fun _ _ => hadv.ge⟩)

end CatCrypt.Crypto.UCTransparent

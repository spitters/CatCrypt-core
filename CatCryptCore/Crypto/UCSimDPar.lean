/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCSimDMulti

/-!
# Parallel composition and the dummy adversary for simulators bounded in D

The class `MultiHybridSized` of multi-call simulators realized in D is closed under the tensor
`MultiHybrid.tensor`, and contains the forwarding simulator `MultiHybrid.idSim` at constant
bounds. Realization behind a simulator of the class composes in parallel along
`MultiHybrid.realizes_tensor_withSub_par`, and sequentially along `MultiHybrid.seq` with the
second bound taken at the D-state reduction `MultiHybrid.reduceEnvD` of the first simulator.
Realization behind the forwarding simulator is realization at the same bound (the dummy
adversary of Canetti 2001, Claim 10, and Canetti 2020), and a realization gives one behind every
multi-call simulator of the class put in front of both systems, with the reduced environment in
the class of environments.

## Main results

* `sizedTimeAdm_tensorStep`: a step of a tensor, from steps of its components.
* `MultiHybridSized.tensor`: the tensor of two simulators of the class is in the class at
  `(a + a' + 50, sa + sa' + 300)`.
* `HybridSized.ofHybrid`, `RealizesSimD.toMulti`: a one-call simulator of the class as a
  multi-call simulator of the class.
* `RealizesSimMultiD.par`, `RealizesSimD.par`: realization behind the tensor of two
  simulators of the class, for a parallel composite of systems.
* `MultiHybrid.indist_withSub_reduceEnvD`: a simulator in front of two systems keeps their
  realization, with the bound at the D-state reduction.
* `RealizesSimMultiD.realizes_seq`: sequential composition of realizations behind multi-call
  simulators of the class, behind the composite `MultiHybrid.seq`.
* `multiHybridSized_idSim`, `multiHybridSized_extendFwd`: the forwarding simulator is in the
  class at `(2, 10)`, and forwarding a port adds a constant to the bounds.
* `realizesSimMultiD_idSim_iff`: realization behind the forwarding simulator is realization at
  the same bound.
* `RealizesSimMultiD.of_idSim`: dummy-adversary completeness at D bounds.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Complexity.D
open MultiHybrid
open scoped ENNReal

/-! ## The tensor in the class -/

section Tensor

variable {Or : CTree.Oracle} {σ σ' a a' b b' c : Ty}

/-- **A step of a tensor.** The step that runs `f` on the first state for a left event and `g`
on the second state for a right event, and tags the outputs by `jl` and `jr`, is realized at
the sum of the times and of the sizes plus constants. -/
theorem sizedTimeAdm_tensorStep {n s m s' tl sl tr sr : ℕ}
    {f : Val (.prod σ a) → SPComp (Val (.prod σ b))} (hf : SizedTimeAdm Or n s f)
    {g : Val (.prod σ' a') → SPComp (Val (.prod σ' b'))} (hg : SizedTimeAdm Or m s' g)
    {jl : Val b → Val c} (hjl : SizedTimeAdm Or tl sl fun x => SPComp.pure (jl x))
    {jr : Val b' → Val c} (hjr : SizedTimeAdm Or tr sr fun x => SPComp.pure (jr x))
    {G : Val (.prod (.prod σ σ') (.sum a a')) → SPComp (Val (.prod (.prod σ σ') c))}
    (hl : ∀ x y z, G ((x, y), Sum.inl z) =
      SPComp.map (fun r => ((r.1, y), jl r.2)) (f (x, z)))
    (hr : ∀ x y z, G ((x, y), Sum.inr z) =
      SPComp.map (fun r => ((x, r.1), jr r.2)) (g (y, z))) :
    SizedTimeAdm Or (n + m + tl + tr + 40) (s + s' + sl + sr + 200) G := by
  have hσ : σ.FO := hf.1.1
  have ha : a.FO := hf.1.2
  have hb : b.FO := hf.2.1.2
  have hσ' : σ'.FO := hg.1.1
  have ha' : a'.FO := hg.1.2
  have hb' : b'.FO := hg.2.1.2
  have hc : c.FO := hjl.2.1
  have kκ := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ σ') (.sum a a'))
    (b := .sum (.prod (.prod σ a) σ') (.prod (.prod σ' a') σ)) ⟨⟨hσ, hσ'⟩, ha, ha'⟩
    ⟨⟨⟨hσ, ha⟩, hσ'⟩, ⟨hσ', ha'⟩, hσ⟩
    (.case (.snd (.var .here))
      (.inl (.pair (.pair (.fst (.fst (.var (.there .here)))) (.var .here))
        (.snd (.fst (.var (.there .here))))))
      (.inr (.pair (.pair (.snd (.fst (.var (.there .here)))) (.var .here))
        (.fst (.fst (.var (.there .here))))))) 1
    (fun v => by rcases v with ⟨_, _ | _⟩ <;> exact le_of_eq rfl)
    (fun p => SPComp.pure (match p.2 with
      | .inl x => (Sum.inl ((p.1.1, x), p.1.2) :
          Val (.sum (.prod (.prod σ a) σ') (.prod (.prod σ' a') σ)))
      | .inr x => Sum.inr ((p.1.2, x), p.1.1)))
    (fun p => by rcases p with ⟨_, _ | _⟩ <;> rfl)
  have l1 := sizedTimeAdm_first hf hσ'
  have l2 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ b) σ')
    (b := .prod b (.prod σ σ')) ⟨⟨hσ, hb⟩, hσ'⟩ ⟨hb, hσ, hσ'⟩
    (.pair (.snd (.fst (.var .here))) (.pair (.fst (.fst (.var .here))) (.snd (.var .here)))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure (x.1.2, (x.1.1, x.2))) (fun _ => rfl)
  have l3 := sizedTimeAdm_first hjl (c := .prod σ σ') ⟨hσ, hσ'⟩
  have l4 := sizedTimeAdm_ofBody (O := Or) (a := .prod c (.prod σ σ'))
    (b := .prod (.prod σ σ') c) ⟨hc, hσ, hσ'⟩ ⟨⟨hσ, hσ'⟩, hc⟩
    (.pair (.snd (.var .here)) (.fst (.var .here))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure (x.2, x.1)) (fun _ => rfl)
  have r1 := sizedTimeAdm_first hg hσ
  have r2 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ' b') σ)
    (b := .prod b' (.prod σ σ')) ⟨⟨hσ', hb'⟩, hσ⟩ ⟨hb', hσ, hσ'⟩
    (.pair (.snd (.fst (.var .here))) (.pair (.snd (.var .here)) (.fst (.fst (.var .here))))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure (x.1.2, (x.2, x.1.1))) (fun _ => rfl)
  have r3 := sizedTimeAdm_first hjr (c := .prod σ σ') ⟨hσ, hσ'⟩
  have k := (sizedTimeAdm_branch kκ
    (sizedTimeAdm_bind (sizedTimeAdm_bind (sizedTimeAdm_bind l1 l2) l3) l4)
    (sizedTimeAdm_bind (sizedTimeAdm_bind (sizedTimeAdm_bind r1 r2) r3) l4)).mono
    (m := n + m + tl + tr + 40) (s' := s + s' + sl + sr + 200) (by omega)
    (by simp only [Tm.size]; omega)
  refine cast (congrArg _ (funext fun p => ?_)) k
  rcases p with ⟨⟨x, y⟩, z | z⟩
  · rw [hl]
    simp only [Sum.elim, bind, Val, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    grind
  · rw [hr]
    simp only [Sum.elim, bind, Val, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    grind

variable {e o eG oG e' o' eG' oG' : Ty}

/-- A multi-call simulator realized at `(a, sa)` is realized at every larger time and size. -/
theorem MultiHybridSized.mono {a sa a₁ sa₁ : ℕ}
    {π : MultiHybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)}
    (h : MultiHybridSized Or σ e o eG oG a sa π) (ha : a ≤ a₁) (hs : sa ≤ sa₁) :
    MultiHybridSized Or σ e o eG oG a₁ sa₁ π :=
  ⟨h.fo, h.init.imp fun _ ⟨c, hc⟩ => ⟨c, hc.1, hc.2.1.trans ha, hc.2.2.trans hs⟩,
    h.start.mono ha hs, h.resume.mono ha hs, h.finish.mono ha hs, h.fuel_le.trans ha⟩

/-- The tag of a left decision of a tensor, at time `2` and size `14`. -/
theorem sizedTimeAdm_tagL (heG : eG.FO) (ho : o.FO) (heG' : eG'.FO) (ho' : o'.FO) :
    SizedTimeAdm (a := .sum eG o) (b := .sum (.sum eG eG') (.sum o o')) Or 2 14
      fun x => SPComp.pure (Sum.map Sum.inl Sum.inl x) :=
  (sizedTimeAdm_ofBody (O := Or) (a := .sum eG o) (b := .sum (.sum eG eG') (.sum o o'))
    ⟨heG, ho⟩ ⟨⟨heG, heG'⟩, ho, ho'⟩
    (.case (.var .here) (.inl (.inl (.var .here))) (.inr (.inl (.var .here)))) 1
    (fun v => by rcases v with _ | _ <;> exact le_of_eq rfl) _
    (fun x => by rcases x with _ | _ <;> rfl)).mono le_rfl (by simp only [Tm.size]; omega)

/-- The tag of a right decision of a tensor, at time `2` and size `14`. -/
theorem sizedTimeAdm_tagR (heG : eG.FO) (ho : o.FO) (heG' : eG'.FO) (ho' : o'.FO) :
    SizedTimeAdm (a := .sum eG' o') (b := .sum (.sum eG eG') (.sum o o')) Or 2 14
      fun x => SPComp.pure (Sum.map Sum.inr Sum.inr x) :=
  (sizedTimeAdm_ofBody (O := Or) (a := .sum eG' o') (b := .sum (.sum eG eG') (.sum o o'))
    ⟨heG', ho'⟩ ⟨⟨heG, heG'⟩, ho, ho'⟩
    (.case (.var .here) (.inl (.inr (.var .here))) (.inr (.inr (.var .here)))) 1
    (fun v => by rcases v with _ | _ <;> exact le_of_eq rfl) _
    (fun x => by rcases x with _ | _ <;> rfl)).mono le_rfl (by simp only [Tm.size]; omega)

/-- **The class is closed under the tensor**: the tensor of simulators realized at `(a, sa)`
and `(a', sa')` is realized at `(a + a' + 50, sa + sa' + 300)` on the state type
`.prod σ σ'`. -/
theorem MultiHybridSized.tensor {a sa a' sa' : ℕ}
    {π : MultiHybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)}
    {π' : MultiHybrid (Val σ') (Val e') (Val o') (Val eG') (Val oG')}
    (h : MultiHybridSized Or σ e o eG oG a sa π)
    (h' : MultiHybridSized Or σ' e' o' eG' oG' a' sa' π') :
    MultiHybridSized Or (.prod σ σ') (.sum e e') (.sum o o') (.sum eG eG') (.sum oG oG')
      (a + a' + 50) (sa + sa' + 300) (π.tensor π') where
  fo := ⟨h.fo, h'.fo⟩
  init := by
    obtain ⟨m₁, c₁, e₁, hc₁, hs₁⟩ := h.init
    obtain ⟨m₂, c₂, e₂, hc₂, hs₂⟩ := h'.init
    refine ⟨.pair m₁ m₂, c₁ + c₂, ?_, by omega, by simp only [Tm.size]; omega⟩
    exact Reflect.CEq.pair e₁ e₂
  start := by
    have heG : eG.FO := h.start.2.1.2.1
    have ho : o.FO := h.start.2.1.2.2
    have heG' : eG'.FO := h'.start.2.1.2.1
    have ho' : o'.FO := h'.start.2.1.2.2
    exact (sizedTimeAdm_tensorStep h.start h'.start (sizedTimeAdm_tagL heG ho heG' ho')
      (sizedTimeAdm_tagR heG ho heG' ho') (fun _ _ _ => rfl) (fun _ _ _ => rfl)).mono
      (by omega) (by omega)
  resume := by
    have heG : eG.FO := h.resume.2.1.2.1
    have ho : o.FO := h.resume.2.1.2.2
    have heG' : eG'.FO := h'.resume.2.1.2.1
    have ho' : o'.FO := h'.resume.2.1.2.2
    exact (sizedTimeAdm_tensorStep h.resume h'.resume (sizedTimeAdm_tagL heG ho heG' ho')
      (sizedTimeAdm_tagR heG ho heG' ho') (fun _ _ _ => rfl) (fun _ _ _ => rfl)).mono
      (by omega) (by omega)
  finish := by
    have ho : o.FO := h.finish.2.1.2
    have ho' : o'.FO := h'.finish.2.1.2
    exact (sizedTimeAdm_tensorStep h.finish h'.finish (sizedTimeAdm_inl Or ho ho')
      (sizedTimeAdm_inr Or ho ho') (fun _ _ _ => rfl) (fun _ _ _ => rfl)).mono
      (by omega) (by omega)
  fuel_le := by
    have := h.fuel_le
    have := h'.fuel_le
    change max π.fuel π'.fuel ≤ _
    omega

end Tensor

/-! ## One-call simulators as multi-call simulators -/

section OfHybrid

variable {Or : CTree.Oracle} {σ e o eG oG : Ty}

/-- A one-call simulator of the class is, as a multi-call simulator, in the class at
`(a + 10, sa + 30)`. -/
theorem HybridSized.ofHybrid {a sa : ℕ}
    {π : Hybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)}
    (h : HybridSized Or σ e o eG oG a sa π) :
    MultiHybridSized Or σ e o eG oG (a + 10) (sa + 30) (MultiHybrid.ofHybrid π) where
  fo := h.fo
  init := h.init.imp fun _ ⟨c, hc⟩ => ⟨c, hc.1, by omega, by omega⟩
  start := by
    have hσ : σ.FO := h.fo
    have hg : eG.FO := h.pre.2.1.2
    have ho : o.FO := h.post.2.1.2
    have k1 := sizedTimeAdm_ofBody (O := Or) (a := .prod σ eG) (b := .prod σ (.sum eG o))
      ⟨hσ, hg⟩ ⟨hσ, hg, ho⟩ (.pair (.fst (.var .here)) (.inl (.snd (.var .here)))) 0
      (fun _ => le_of_eq rfl) (fun x => SPComp.pure (x.1, Sum.inl x.2)) (fun _ => rfl)
    have k := (sizedTimeAdm_bind h.pre k1).mono (m := a + 10) (s' := sa + 30) (by omega)
      (by simp only [Tm.size]; omega)
    refine cast (congrArg _ (funext fun p => ?_)) k
    rfl
  resume := by
    have hσ : σ.FO := h.fo
    have hg : eG.FO := h.pre.2.1.2
    have ho : o.FO := h.post.2.1.2
    have k1 := sizedTimeAdm_ofBody (O := Or) (a := .prod σ o) (b := .prod σ (.sum eG o))
      ⟨hσ, ho⟩ ⟨hσ, hg, ho⟩ (.pair (.fst (.var .here)) (.inr (.snd (.var .here)))) 0
      (fun _ => le_of_eq rfl) (fun x => SPComp.pure (x.1, Sum.inr x.2)) (fun _ => rfl)
    have k := (sizedTimeAdm_bind h.post k1).mono (m := a + 10) (s' := sa + 30) (by omega)
      (by simp only [Tm.size]; omega)
    refine cast (congrArg _ (funext fun p => ?_)) k
    rfl
  finish := h.post.mono (by omega) (by omega)
  fuel_le := Nat.zero_le _

/-- Realization behind a one-call simulator of the class is realization behind it as a
multi-call simulator of the class. -/
theorem RealizesSimD.toMulti {τ υ : Type} {R : Sys τ (Val e) (Val o)}
    {I : Sys υ (Val eG) (Val oG)} {S : Hybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)}
    {b : (ζ : Type) → Env (Strat ζ (Val e) (Val o)) ζ → ℝ≥0∞} {a sa : ℕ}
    (h : RealizesSimD Or R I S b a sa) :
    RealizesSimMultiD Or R I (MultiHybrid.ofHybrid S) b (a + 10) (sa + 30) :=
  ⟨by rw [MultiHybrid.ofHybrid_withSub]; exact h.1, h.2.ofHybrid⟩

end OfHybrid

/-! ## Parallel composition of realizations -/

section Par

variable {Or : CTree.Oracle} {τ τ' υ υ' : Type} {σ σ' e o eG oG e' o' eG' oG' : Ty}

/-- **Parallel composition behind the tensor** (Canetti 2020, the composition of protocols run
side by side). If `X` realizes `I` behind `S` and `Y` realizes `J` behind `S'`, simulators of
the class of equal fuel, then `X.par Y` realizes `I.par J` behind the tensor of `S` and `S'`,
in the class at the bounds of `MultiHybridSized.tensor`, with the bound of `realizes_par`. -/
theorem RealizesSimMultiD.par {X : Sys τ (Val e) (Val o)} {I : Sys τ' (Val eG) (Val oG)}
    {Y : Sys υ (Val e') (Val o')} {J : Sys υ' (Val eG') (Val oG')}
    {S : MultiHybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)}
    {S' : MultiHybrid (Val σ') (Val e') (Val o') (Val eG') (Val oG')}
    {bX : (ζ : Type) → Env (Strat ζ (Val e) (Val o)) ζ → ℝ≥0∞}
    {bY : (ζ : Type) → Env (Strat ζ (Val e') (Val o')) ζ → ℝ≥0∞} {a sa a' sa' : ℕ}
    (hX : RealizesSimMultiD Or X I S bX a sa) (hY : RealizesSimMultiD Or Y J S' bY a' sa')
    (hf : S.fuel = S'.fuel) (hYn : ∀ u ev, SPComp.NoFail (Y.step u ev))
    (hSI : ∀ t ev, SPComp.NoFail ((S.withSub I).step t ev)) (idleL : Val e) (idleR : Val e')
    {oX oSI : Val o} {oY oSJ : Val o'} (hXi : IdleAt X idleL oX)
    (hSIi : IdleAt (S.withSub I) idleL oSI) (hYi : IdleAt Y idleR oY)
    (hSJi : IdleAt (S'.withSub J) idleR oSJ) :
    RealizesSimMultiD Or (σ := .prod σ σ') (e := .sum e e') (o := .sum o o')
      (eG := .sum eG eG') (oG := .sum oG oG') (X.par Y) (I.par J) (S.tensor S')
      (fun ζ Z => bX (RState υ ζ (Val e) (Val o ⊕ Val o')) ((parCtxL Y hYn).reduceEnv idleL Z) +
        bY (RState (Val σ × τ') ζ (Val e') (Val o ⊕ Val o'))
          ((parCtxR (S.withSub I) hSI).reduceEnv idleR Z))
      (a + a' + 50) (sa + sa' + 300) :=
  ⟨fun ζ => ((realizes_par hYn hSI idleL idleR hXi hSIi hYi hSJi hX.1 hY.1 ζ).triangle
    (realizes_tensor_withSub_par S S' hf I J ζ).symm).mono fun _ => by simp,
    hX.2.tensor hY.2⟩

/-- **Parallel composition of one-call simulators of the class**: the tensor of their multi-call
forms, both of fuel `0`. -/
theorem RealizesSimD.par {X : Sys τ (Val e) (Val o)} {I : Sys τ' (Val eG) (Val oG)}
    {Y : Sys υ (Val e') (Val o')} {J : Sys υ' (Val eG') (Val oG')}
    {S : Hybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)}
    {S' : Hybrid (Val σ') (Val e') (Val o') (Val eG') (Val oG')}
    {bX : (ζ : Type) → Env (Strat ζ (Val e) (Val o)) ζ → ℝ≥0∞}
    {bY : (ζ : Type) → Env (Strat ζ (Val e') (Val o')) ζ → ℝ≥0∞} {a sa a' sa' : ℕ}
    (hX : RealizesSimD Or X I S bX a sa) (hY : RealizesSimD Or Y J S' bY a' sa')
    (hYn : ∀ u ev, SPComp.NoFail (Y.step u ev))
    (hSI : ∀ t ev, SPComp.NoFail (((MultiHybrid.ofHybrid S).withSub I).step t ev))
    (idleL : Val e) (idleR : Val e') {oX oSI : Val o} {oY oSJ : Val o'}
    (hXi : IdleAt X idleL oX) (hSIi : IdleAt ((MultiHybrid.ofHybrid S).withSub I) idleL oSI)
    (hYi : IdleAt Y idleR oY) (hSJi : IdleAt ((MultiHybrid.ofHybrid S').withSub J) idleR oSJ) :
    RealizesSimMultiD Or (σ := .prod σ σ') (e := .sum e e') (o := .sum o o')
      (eG := .sum eG eG') (oG := .sum oG oG') (X.par Y) (I.par J)
      ((MultiHybrid.ofHybrid S).tensor (MultiHybrid.ofHybrid S'))
      (fun ζ Z => bX (RState υ ζ (Val e) (Val o ⊕ Val o')) ((parCtxL Y hYn).reduceEnv idleL Z) +
        bY (RState (Val σ × τ') ζ (Val e') (Val o ⊕ Val o'))
          ((parCtxR ((MultiHybrid.ofHybrid S).withSub I) hSI).reduceEnv idleR Z))
      (a + 10 + (a' + 10) + 50) (sa + 30 + (sa' + 30) + 300) :=
  hX.toMulti.par hY.toMulti rfl hYn hSI idleL idleR hXi hSIi hYi hSJi

end Par

/-! ## Sequential composition of realizations -/

section Seq

variable {Or : CTree.Oracle} {τ υ υ' : Type} {σ σ₁ σ₂ e o eM oM eG oG : Ty}

/-- **A simulator in front of two systems keeps their realization**, with the bound at the
D-state reduction of the environment, for systems idle at `idle`. -/
theorem MultiHybrid.indist_withSub_reduceEnvD {τ υ σ' E O EG OG : Type}
    (π : MultiHybrid σ' E O EG OG) (idle : EG) {oX oY : OG} {X : Sys τ EG OG}
    {Y : Sys υ EG OG} (hX : IdleAt X idle oX) (hY : IdleAt Y idle oY)
    {b : (ζ : Type) → Env (Strat ζ EG OG) ζ → ℝ≥0∞} (h : Realizes X Y b) :
    Realizes (π.withSub X) (π.withSub Y) (fun ζ Z => b (π.DState ζ) (π.reduceEnvD idle Z)) :=
  fun _ Z => (π.adv_withSub_reduceEnvD idle oX oY X Y hX hY Z).le.trans (h _ _)

/-- **Sequential composition behind multi-call simulators of the class** (Canetti 2020, the UC
theorem in its transitivity form). If `R` realizes `J` behind `S₁` and `J` realizes `I` behind
`S₂`, with `J` and `S₂` over `I` idle at `idle`, then `R` realizes `I` behind the composite
`S₁.seq S₂` with the bound `b₁` plus `b₂` at the D-state reduction of the environment by `S₁`,
which is an environment of the class when the environment is
(`MultiHybridSized.reduceEnvD_sized`). -/
theorem RealizesSimMultiD.realizes_seq {R : Sys τ (Val e) (Val o)} {J : Sys υ (Val eM) (Val oM)}
    {I : Sys υ' (Val eG) (Val oG)}
    {S₁ : MultiHybrid (Val σ₁) (Val e) (Val o) (Val eM) (Val oM)}
    {S₂ : MultiHybrid (Val σ₂) (Val eM) (Val oM) (Val eG) (Val oG)}
    {b₁ : (ζ : Type) → Env (Strat ζ (Val e) (Val o)) ζ → ℝ≥0∞}
    {b₂ : (ζ : Type) → Env (Strat ζ (Val eM) (Val oM)) ζ → ℝ≥0∞} {a₁ sa₁ a₂ sa₂ : ℕ}
    (h₁ : RealizesSimMultiD Or R J S₁ b₁ a₁ sa₁) (h₂ : RealizesSimMultiD Or J I S₂ b₂ a₂ sa₂)
    (idle : Val eM) {oJ oI : Val oM} (hJ : IdleAt J idle oJ)
    (hI : IdleAt (S₂.withSub I) idle oI) :
    Realizes R ((S₁.seq S₂).withSub I)
      (fun ζ Z => b₁ ζ Z + b₂ (S₁.DState ζ) (S₁.reduceEnvD idle Z)) := by
  have h := (h₁.1.trans (S₁.indist_withSub_reduceEnvD idle hJ hI h₂.1)).trans
    (S₁.realizes_seq_withSub S₂ I)
  exact fun ζ => (h ζ).mono fun _ => by simp

end Seq

/-! ## The dummy adversary -/

section Dummy

variable {Or : CTree.Oracle} {τ υ : Type} {σ e o eG oG : Ty}

variable (Or) in
/-- **The forwarding simulator is in the class** at `(2, 10)`, for first-order event and output
types. -/
theorem multiHybridSized_idSim (e o : Ty) (he : e.FO) (ho : o.FO) :
    MultiHybridSized Or .unit e o e o 2 10 (MultiHybrid.idSim (Val e) (Val o)) where
  fo := trivial
  init := ⟨.lit .unit (), 0, rfl, by decide, by simp [Tm.size, FTy.bits]⟩
  start := (sizedTimeAdm_ofBody (O := Or) (a := .prod .unit e) (b := .prod .unit (.sum e o))
    ⟨trivial, he⟩ ⟨trivial, he, ho⟩ (.pair (.lit .unit ()) (.inl (.snd (.var .here)))) 0
    (fun _ => le_of_eq rfl) _ (fun _ => rfl)).mono (by decide)
    (by simp [Tm.size, FTy.bits])
  resume := (sizedTimeAdm_ofBody (O := Or) (a := .prod .unit o) (b := .prod .unit (.sum e o))
    ⟨trivial, ho⟩ ⟨trivial, he, ho⟩ (.pair (.lit .unit ()) (.inr (.snd (.var .here)))) 0
    (fun _ => le_of_eq rfl) _ (fun _ => rfl)).mono (by decide)
    (by simp [Tm.size, FTy.bits])
  finish := (sizedTimeAdm_ofBody (O := Or) (a := .prod .unit o) (b := .prod .unit o)
    ⟨trivial, ho⟩ ⟨trivial, ho⟩ (.pair (.lit .unit ()) (.snd (.var .here))) 0
    (fun _ => le_of_eq rfl) _ (fun _ => rfl)).mono (by decide)
    (by simp [Tm.size, FTy.bits])
  fuel_le := Nat.zero_le _

/-- **Forwarding a port keeps the class**: the extension of a simulator of the class by
forwarding a port of first-order types is in the class at `(a + 52, sa + 310)`. -/
theorem multiHybridSized_extendFwd {eF oF : Ty} (heF : eF.FO) (hoF : oF.FO) {a sa : ℕ}
    {S : MultiHybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)}
    (h : MultiHybridSized Or σ e o eG oG a sa S) :
    MultiHybridSized Or (.prod .unit σ) (.sum eF e) (.sum oF o) (.sum eF eG) (.sum oF oG)
      (a + 52) (sa + 310) (extendFwd (Val eF) (Val oF) S) :=
  ((multiHybridSized_idSim Or eF oF heF hoF).tensor h).mono (by omega) (by omega)

/-- **Realization behind the forwarding simulator is realization at the same bound.** -/
theorem realizesSimMultiD_idSim_iff (he : e.FO) (ho : o.FO) {R : Sys τ (Val e) (Val o)}
    {I : Sys υ (Val e) (Val o)} {b : (ζ : Type) → Env (Strat ζ (Val e) (Val o)) ζ → ℝ≥0∞} :
    RealizesSimMultiD Or (σ := .unit) R I (MultiHybrid.idSim (Val e) (Val o)) b 2 10 ↔
      Realizes R I b :=
  ⟨fun h ζ => ((h.1 ζ).triangle (realizes_idSim_withSub I ζ).symm).mono fun _ => by simp,
    fun h => ⟨fun ζ => ((h ζ).triangle (realizes_idSim_withSub I ζ)).mono fun _ => by simp,
      multiHybridSized_idSim Or e o he ho⟩⟩

/-- **Dummy-adversary completeness at D bounds** (Canetti 2001, Claim 10; Canetti 2020). A
realization behind the forwarding simulator gives a realization behind every multi-call
simulator `A` of the class put in front of both systems, with the bound at the D-state reduction
of the environment by `A`; that reduction sends an environment realized at `(t, s, q)` to one
realized at the bounds of `MultiHybridSized.reduceEnvD_sized`. -/
theorem RealizesSimMultiD.of_idSim {z : Ty} (he : e.FO) (ho : o.FO) {R : Sys τ (Val e) (Val o)}
    {I : Sys υ (Val e) (Val o)} {b : (ζ : Type) → Env (Strat ζ (Val e) (Val o)) ζ → ℝ≥0∞}
    (h : RealizesSimMultiD Or (σ := .unit) R I (MultiHybrid.idSim (Val e) (Val o)) b 2 10)
    {eA oA : Ty} {a sa : ℕ} {A : MultiHybrid (Val σ) (Val eA) (Val oA) (Val e) (Val o)}
    (hA : MultiHybridSized Or σ eA oA e o a sa A) {idle : Val e}
    (hidle : ∃ (m : Tm [] e) (c : ℕ), m.EvalsTo c idle ∧ c ≤ a ∧ m.size ≤ sa)
    {oR oI : Val o} (hR : IdleAt R idle oR) (hI : IdleAt I idle oI) :
    Realizes (A.withSub R) (A.withSub I) (fun ζ Z => b (A.DState ζ) (A.reduceEnvD idle Z)) ∧
      ∀ {t s q : ℕ} {Z : Env (Strat (Val z) (Val eA) (Val oA)) (Val z)},
        EnvSized Or z eA oA t s q Z →
          EnvSized Or (dstateTy z σ e oA A.fuel) e o
            (t + 2 * a + 800 * (Nat.size (A.fuel + 1) + 1))
            (s + 2 * sa + 800 * (Nat.size A.fuel + 1)) (q * (a + 1)) (A.reduceEnvD idle Z) :=
  ⟨A.indist_withSub_reduceEnvD idle hR hI ((realizesSimMultiD_idSim_iff he ho).1 h),
    fun hZ => hA.reduceEnvD_sized hidle hZ⟩

end Dummy

end CatCrypt.Crypto.UCTransparent

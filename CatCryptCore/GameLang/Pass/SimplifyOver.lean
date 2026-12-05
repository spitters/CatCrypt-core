/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.OverImports
public import CatCryptCore.GameLang.Pass.Simplify

/-!
# `simplify` over imports

CryptoVerif's `simplify` rewrites the terms of a body under the facts of its path and prunes the
tests the facts decide (`Body.simp`, core `GameLang/Pass/Simplify.lean`). Its runs are simulated
against every oracle from equal states where the facts hold (`Body.simOver_simp`): the rewritten
terms have the values of the terms, a pruned test takes the branch the facts decide, and a call of
an imported operation asks the query of the values of its rewritten arguments, which are those of
its arguments, and writes its answer to its result variables, whose facts are killed. With the
rewritten guards, which hold where the guards hold (`Pkg.den_mapGuard`), this is soundness over
every keyed game of the imports (`simplify_sound_over`).

## Main results

* `Body.simOver_simp`, `Branches.simOver_simp` — the simulation of `simplify` against an oracle.
* `simplify_sound_over` — soundness of `simplify` over every keyed game of the imports.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

section SimplifyOver

variable (ρ : ParamVal) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (R : RuleSet S) (n : ℕ)

mutual

/-- **Simulation of `simplify` in a body against an oracle**, from equal states where the facts
hold. -/
theorem Body.simOver_simp (ι : IdxEnv) :
    ∀ (b : Body S Imp) (F : PathFacts S) (s : HSt S), F.Holds (s.1.env ι) →
      SimOver ρ O id id (b.lower ρ ι) ((b.simp R n F).lower ρ ι) s s
  | .ret ms _, F, s, hF => simOver_read (Exp.evalList_rw hF n ms) (simOver_pure _ rfl rfl)
  | .yield, _, _, _ => simOver_pure _ rfl rfl
  | .abort _, _, _, _ => simOver_event (simOver_pure _ rfl rfl)
  | .sample x t k, F, s, hF => simOver_sample fun v _ => simOver_write
      (Body.simOver_simp ι k _ _ (PathFacts.holds_kill_write hF _ _ _ (by simp)))
  | .assign x m k, F, s, hF => simOver_read (Exp.evalList_rw hF n [m]) (simOver_write
      (Body.simOver_simp ι k _ _ (PathFacts.holds_kill_write hF _ _ _ (by simp))))
  | .letPat p m k₁ k₂, F, s, hF => by
    refine simOver_read (Exp.evalList_rw hF n [m]) (simOver_matchPat rfl ?_)
    split
    · rename_i bs hbs
      exact simOver_write (Body.simOver_simp ι k₁ _ _ (PathFacts.holds_kill_write hF _ _ _
        (by rw [Pat.matchIn_vars _ p _ bs hbs]; exact fun _ h => h)))
    · exact Body.simOver_simp ι k₂ F s hF
  | .setCell c m k, F, s, hF => simOver_read (Exp.evalList_rw hF n [m])
      (simOver_setCell (Body.simOver_simp ι k _ _ (PathFacts.holds_killCell hF c _)))
  | .ite c k₁ k₂, F, s, hF => by
    have hc : (Exp.rw R F n c).eval (s.1.env ι) = c.eval (s.1.env ι) := Exp.eval_rw hF n c
    rw [Body.simp]
    split_ifs with h₁ h₂
    · refine simOver_readL ?_
      change SimOver ρ O id id (if c.eval (s.1.env ι) = S.boolVal true then _ else _) _ _ _
      rw [ite_eq_left_of_eq_true _ _ (eq_true (hc ▸ R.eval_of_knows_true hF h₁))]
      exact Body.simOver_simp ι k₁ F s hF
    · refine simOver_readL ?_
      change SimOver ρ O id id (if c.eval (s.1.env ι) = S.boolVal true then _ else _) _ _ _
      rw [ite_eq_right_of_eq_false _ _ (eq_false (hc ▸ R.eval_of_knows_false hF h₂))]
      exact Body.simOver_simp ι k₂ F s hF
    · refine simOver_read (Exp.evalList_rw hF n [c]) ?_
      change SimOver ρ O id id (if c.eval (s.1.env ι) = S.boolVal true then _ else _)
        (if c.eval (s.1.env ι) = S.boolVal true then _ else _) _ _
      split_ifs with h
      · refine Body.simOver_simp ι k₁ _ s fun cb hcb => ?_
        rcases List.mem_cons.1 hcb with rfl | hcb
        · simpa [hc] using h
        · exact hF cb hcb
      · refine Body.simOver_simp ι k₂ _ s fun cb hcb => ?_
        rcases List.mem_cons.1 hcb with rfl | hcb
        · simpa [hc] using h
        · exact hF cb hcb
  | .find bs k, F, s, hF => by
    refine simOver_find (by rw [Branches.query_simp]) fun r hr => ?_
    cases r with
    | none => exact Body.simOver_simp ι k F s hF
    | some jv =>
      obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ hr
      have hv : bs.vars jv.1 = br.1 := by
        unfold Branches.vars
        rw [hbr]
        rfl
      have hv' : (Branches.simp R n F bs).vars jv.1 = br.1 := by
        unfold Branches.vars
        rw [Branches.query_simp, hbr]
        rfl
      dsimp only
      rw [hv, hv']
      refine simOver_write (Branches.simOver_simp ι bs F jv.1 _ fun br' hbr' => ?_)
      rw [hbr, Option.some.injEq] at hbr'
      subst hbr'
      exact holds_brFacts hF br jv.2 hh
  | .event _ ms k, F, s, hF =>
    simOver_read (Exp.evalList_rw hF n ms) (simOver_event (Body.simOver_simp ι k F _ hF))
  | .insert _ ms k, F, s, hF =>
    simOver_read (Exp.evalList_rw hF n ms) (simOver_insert (Body.simOver_simp ι k F _ hF))
  | .get t ps c k₁ k₂, F, s, hF => by
    refine simOver_get rfl fun r hr => ?_
    cases r with
    | none => exact Body.simOver_simp ι k₂ F s hF
    | some bs =>
      obtain ⟨ent, -, hm, hc⟩ := getDist_mem_support s.1 ι t ps c bs hr
      refine simOver_write (Body.simOver_simp ι k₁ _ _ fun cb hcb => ?_)
      rcases List.mem_cons.1 hcb with rfl | hcb
      · simpa using hc
      · exact PathFacts.holds_kill_write hF _ _ _
          (by rw [Pat.matchList_vars _ ps ent bs hm]; exact fun _ h => h) cb hcb
  | .call xs q ms k, F, s, hF =>
    simOver_read (Exp.evalList_rw hF n ms) (simOver_call fun _ => simOver_write
      (Body.simOver_simp ι k _ _ (PathFacts.holds_kill_write hF _ _ _ fun y hy => by
        obtain ⟨yv, hyv, rfl⟩ := List.mem_map.1 hy
        exact (List.of_mem_zip hyv).1)))
  | .hybrid i p b₁ b₀, F, s, hF => by
    change SimOver ρ O _ _ (if ι.get i < ρ p then _ else _) (if ι.get i < ρ p then _ else _) _ _
    split
    · exact Body.simOver_simp ι b₁ F s hF
    · exact Body.simOver_simp ι b₀ F s hF

/-- **Simulation of `simplify` in the branches of a `find` against an oracle**, from equal states
where the facts of the chosen branch hold. -/
theorem Branches.simOver_simp (ι : IdxEnv) :
    ∀ (bs : Branches S Imp) (F : PathFacts S) (j : ℕ) (s : HSt S),
      (∀ br, bs.query[j]? = some br → (brFacts F br.1 br.2.1 br.2.2).Holds (s.1.env ι)) →
      SimOver ρ O id id (Branches.lowerAt ρ ι bs j)
        (Branches.lowerAt ρ ι (Branches.simp R n F bs) j) s s
  | .nil, _, _, _, _ => simOver_pure _ rfl rfl
  | .cons us defd c k _, F, 0, s, h => Body.simOver_simp ι k _ s (h (us, defd, c) rfl)
  | .cons _ _ _ _ rest, F, j + 1, s, h =>
    Branches.simOver_simp ι rest F j s fun br hbr => h br (by simpa [Branches.query] using hbr)

end

variable (enc : ExportEnc S I)

/-- **Soundness of `simplify` over imports.** A package and the package `simplify R h` returns
realize each other at distance `0` over every keyed game `K` of the imports. -/
theorem simplify_sound_over {P P' : Pkg S Imp I} (h : SimpHints) (hs : simplify R h P = some P')
    (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  unfold simplify at hs
  split_ifs at hs
  cases hs
  have hden : (P.simplified R h).den ρ enc = (P.mapBody (Body.simp R h.fuel [])).den ρ enc :=
    Pkg.den_mapGuard (simpGuard R h.fuel) ρ enc _ (guardHolds_simpGuard R h.fuel)
  change Realizes _ (((P.simplified R h).den ρ enc).prot.sys K) _
  rw [hden]
  exact P.realizes_sysOver_mapBody ρ enc (Body.simp R h.fuel []) id (fun _ => True) trivial rfl
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => trivial) K fun k _ _ _ _ ι _ b _ _ =>
      simOver_bind_same ρ (K.oracle k) _ (fun _ s => simOver_write
        (Body.simOver_simp ρ (K.oracle k) R h.fuel ι b [] _ fun _ hcb => by cases hcb)) _

end SimplifyOver

end CatCrypt.GameLang

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Equiv
public import CatCryptCore.Crypto.TraceEqLaws

/-!
# Simulators over one side of a game equivalence

A system keyed by the valuation of the names, with a deterministic step, is simulated by an
oracle program against one side of a game equivalence when the program, run against the game
whose key is the key of the valuation, computes the step. The oracle protocol of the program
draws its own valuation at the first activation; the names the game owns are replaced by the
game's key, which the program does not read.

## Main results

* `simOProt init prog` — the oracle protocol of a step program `prog`: it draws a valuation at
  the first activation and runs `prog` with it at every activation.
* `NameLens.keyedAt` — a system keyed by valuations, with the names a lens owns fixed to a key.
* `indist_simOProt` — the system `K.lazy (nameDist N)` realizes the system of `simOProt`
  over the game of a side with bound `0`, when the program does not read the owned names and,
  under an invariant, its run against the game from the state `σ ν t` returns the step of `K`
  and the state `σ` of the new protocol state.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N}

/-- The oracle protocol of a step program: the state is the valuation of the simulator, drawn
from `nameDist N` at the first activation, and the state of the program, from `init`; every
activation runs `prog` at the valuation. -/
noncomputable def simOProt {τ X O Q A : Type} (init : τ)
    (prog : NameVal N → τ → X → OracleAdv Q A (τ × O)) :
    OProt (Option (NameVal N) × τ) X O Q A where
  init := (none, init)
  step t e := match t with
    | (some ν, s) => (prog ν s e).bind fun p => .ret ((some ν, p.1), p.2)
    | (none, s) => .rand (nameDist N) fun ν =>
        (prog ν s e).bind fun p => .ret ((some ν, p.1), p.2)

/-- The system `K` with the names that the lens `L` owns fixed to `κ`, keyed by the valuation
of the other names. -/
def NameLens.keyedAt {K τ X O : Type} (L : NameLens N K) (S : KeyedSys (NameVal N) τ X O)
    (κ : K) : KeyedSys (NameVal N) τ X O where
  init := S.init
  step ν := S.step (L.set ν κ)
  step₀ := S.step₀
  uses := S.uses

/-- **Soundness of a step program against one side.** Let `K` be a system keyed by the
valuation, every activation of which reads the valuation and steps deterministically by
`stepK`. Let `prog` be an oracle program that does not read the names the side owns (`hloc`),
and `σ` a map to game states such that, under an invariant `Inv` that holds initially and is
preserved by `stepK`, the run of `prog ν t e` against the game with the key of `ν` from
`σ ν t` returns `stepK ν t e` and the state `σ` of the new protocol state. Then the system of
`K` and the system of `simOProt K.init prog` over the game have equal views. -/
theorem indist_simOProt {τ X O : Type} {I : GameIface N F} (S : EquivSide I)
    (K : KeyedSys (NameVal N) τ X O)
    (stepK : NameVal N → τ → X → τ × O)
    (hK : ∀ ν t e, K.step ν t e = SPComp.pure (stepK ν t e))
    (huses : ∀ t e, K.uses t e = true)
    (prog : NameVal N → τ → X → OracleAdv I.Q I.A (τ × O))
    (hloc : ∀ ν κ t e, prog (S.lens.set ν κ) t e = prog ν t e)
    (σ : NameVal N → τ → S.game.State) (Inv : NameVal N → τ → Prop)
    (hinit : ∀ ν, Inv ν K.init ∧ σ ν K.init = S.game.init)
    (hpres : ∀ ν t e, Inv ν t → Inv ν (stepK ν t e).1)
    (hrun : ∀ ν t e, Inv ν t →
      OracleAdv.run (S.game.oracle (S.lens.get ν)) (prog ν t e) (σ ν t) =
        PMF.pure (stepK ν t e, σ ν (stepK ν t e).1)) :
    Indist (K.lazy (nameDist N)) ((simOProt K.init prog).sys S.game) fun _ _ => 0 := by
  have hrunκ : ∀ κ ν t e, Inv (S.lens.set ν κ) t →
      OracleAdv.run (S.game.oracle κ) (prog ν t e) (σ (S.lens.set ν κ) t) =
        PMF.pure (stepK (S.lens.set ν κ) t e,
          σ (S.lens.set ν κ) (stepK (S.lens.set ν κ) t e).1) := by
    intro κ ν t e h
    have := hrun (S.lens.set ν κ) t e h
    rwa [hloc, S.lens.get_set] at this
  have hO : ∀ (κ : S.game.Key) {ζ : Type} (Z : Strat ζ X O),
      view (((simOProt K.init prog).keyed S.game).withKey κ) Z =
        SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
          view (K.withKey (S.lens.set ν κ)) Z := by
    intro κ ζ Z
    refine (view_eq_of_stepMap_on ((S.lens.keyedAt K κ).lazy (nameDist N))
      (((simOProt K.init prog).keyed S.game).withKey κ)
      (fun t => match t.1 with
        | none => t.2 = K.init
        | some ν => Inv (S.lens.set ν κ) t.2)
      (fun t => (t, match t.1 with
        | none => S.game.init
        | some ν => σ (S.lens.set ν κ) t.2))
      rfl rfl ?_ ?_ Z).symm.trans ?_
    · rintro ⟨_ | ν, t⟩ e hI
      · refine ⟨NameVal N, sampleFrom (ofPMF (nameDist N)), fun ν =>
          ((some ν, (stepK (S.lens.set ν κ) t e).1), (stepK (S.lens.set ν κ) t e).2), ?_,
          fun ν => ?_⟩
        · simp [KeyedSys.lazy, KeyedSys.lazyStep, NameLens.keyedAt, huses, hK, SPComp.pure_bind]
        · simp only at hI ⊢
          subst hI
          exact hpres _ _ _ (hinit _).1
      · refine ⟨Unit, SPComp.pure (), fun _ =>
          ((some ν, (stepK (S.lens.set ν κ) t e).1), (stepK (S.lens.set ν κ) t e).2), ?_,
          fun _ => hpres _ _ _ hI⟩
        simp [KeyedSys.lazy, KeyedSys.lazyStep, NameLens.keyedAt, hK, SPComp.pure_bind]
    · rintro ⟨_ | ν, t⟩ e hI
      · simp only at hI
        subst hI
        have h0 : ∀ ν, OracleAdv.run (S.game.oracle κ) (prog ν K.init e) S.game.init =
            PMF.pure (stepK (S.lens.set ν κ) K.init e,
              σ (S.lens.set ν κ) (stepK (S.lens.set ν κ) K.init e).1) := by
          intro ν
          rw [← (hinit (S.lens.set ν κ)).2]
          exact hrunκ κ ν K.init e (hinit _).1
        simp only [KeyedSys.lazy, KeyedSys.lazyStep, NameLens.keyedAt, huses, ite_true, hK,
          OProt.keyed, KeyedSys.withKey, OProt.plugStep, simOProt, OracleAdv.run_rand,
          OracleAdv.run_bind, h0, PMF.pure_bind, OracleAdv.run_ret]
        rw [sampleFrom_ofPMF_bind]
        simp [sampleFrom_ofPMF_pure, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
      · simp only [KeyedSys.lazy, KeyedSys.lazyStep, NameLens.keyedAt, hK,
          OProt.keyed, KeyedSys.withKey, OProt.plugStep, simOProt, OracleAdv.run_bind,
          hrunκ κ ν t e hI, PMF.pure_bind, OracleAdv.run_ret]
        simp [sampleFrom_ofPMF_pure, SPComp.map, SPComp.pure_bind]
    · rw [KeyedSys.view_lazy _ _ (fun _ t e h => by simp [NameLens.keyedAt, huses] at h),
        nameDist, ofPMF_uniformFintype, sampleFrom_uniform]
      rfl
  have hv : ∀ {ζ : Type} (Z : Strat ζ X O),
      view (K.lazy (nameDist N)) Z = view ((simOProt K.init prog).sys S.game) Z := by
    intro ζ Z
    rw [KeyedSys.view_lazy _ _ (fun _ t e h => by simp [huses] at h), OProt.sys,
      KeyedSys.view_lazy _ _ (fun _ _ _ h => by simp [OProt.keyed] at h), S.key_eq]
    simp only [hO]
    rw [SPComp.isPure_bind_comm_left _ _ _ (sampleFrom_isPure _),
      S.lens.sample_bind_set fun ν => view (K.withKey ν) Z, nameDist, ofPMF_uniformFintype,
      sampleFrom_uniform]
  intro ζ
  have : (view (K.lazy (nameDist N)) : Strat ζ X O → SPComp ζ) =
      view ((simOProt K.init prog).sys S.game) := funext hv
  rw [this]
  exact DistC.refl _

end CatCrypt.Crypto.SquirrelLogic

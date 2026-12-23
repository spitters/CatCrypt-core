/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Seq
public import CatCryptCore.GameLang.InitMap

/-!
# Permuting the initial draws of a game

The pass `permInit l` replaces the list of initial draws of a game by a permutation `l` of it;
the two games are indistinguishable with bound zero. Entered into `Seq` as a certified step, it
lets a second `crypto` step match a game whose initial draws a first `crypto` step put in another
order.

## Main definitions

* `permInit` — the pass: the game with its draws of the first activation set to `l`.
* `PassCert.permInit` — the certified pass, with bound `0`.

## Main results

* `runL_initFold_perm` — draws of distinct variables in another order have the same run.
* `permInit_spec`, `permInit_eq_some` — the pass returns a result exactly under its two checks.
* `permInit_sound` — a game and its image under `permInit` are indistinguishable with bound `0`.
* `Seq.run_crypto_permInit_crypto` — two `crypto` steps with a `permInit` between them run in the
  checker.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Draws in another order -/

/-- The run of a first draw followed by a program: the draw, then the run of the other draws from
the written memory. -/
theorem runL_initFold_cons (ρ : ParamVal) {α : Type} (F : Prog S (ImpSig.empty S) α)
    (xt : Var × S.Ty) (l : List (Var × S.Ty)) (st : HSt S) :
    runL ρ (PFunctor.FreeM.bind (initFold (xt :: l) (.pure ())) fun _ => F) st =
      (S.dist xt.2).bind fun v =>
        runL ρ (PFunctor.FreeM.bind (initFold l (.pure ())) fun _ => F)
          (st.1.write [] [(xt.1, ⟨xt.2, v⟩)], st.2) := by
  rfl

/-- **Draws of distinct variables in another order** have the same run. -/
theorem runL_initFold_perm (ρ : ParamVal) {α : Type} (F : Prog S (ImpSig.empty S) α)
    {l l' : List (Var × S.Ty)} (h : l.Perm l') :
    (l.map Prod.fst).Nodup → ∀ st : HSt S,
      runL ρ (PFunctor.FreeM.bind (initFold l (.pure ())) fun _ => F) st =
        runL ρ (PFunctor.FreeM.bind (initFold l' (.pure ())) fun _ => F) st := by
  induction h with
  | nil => simp
  | cons x _ ih =>
    intro hn st
    simp only [runL_initFold_cons]
    exact congrArg _ (funext fun v => ih (List.nodup_cons.mp hn).2 _)
  | swap x y l =>
    intro hn st
    have hxy : y.1 ≠ x.1 := by grind
    simp only [runL_initFold_cons]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun w => congrArg _ (funext fun v => ?_))
    rw [Mem.write_swap _ _ hxy]
  | trans h₁ _ ih₁ ih₂ =>
    intro hn st
    exact (ih₁ hn st).trans (ih₂ ((List.Perm.map Prod.fst h₁).nodup_iff.mp hn) st)

/-! ## The permutation pass -/

/-- **The draws of the first activation in another order.** The game with the draws `l`, when `l`
is a permutation of the draws of the game and these draw distinct variables. -/
def permInit (l : List (Var × S.Ty)) (G : Game S I) : Option (Game S I) :=
  if decide (l.Perm G.init) && decide (G.init.map Prod.fst).Nodup then some (G.withInit l)
  else none

/-- A result of `permInit` is the game with the permuted draws, of distinct variables. -/
theorem permInit_spec {l : List (Var × S.Ty)} {G G' : Game S I} (h : permInit l G = some G') :
    l.Perm G.init ∧ (G.init.map Prod.fst).Nodup ∧ G' = G.withInit l := by
  unfold permInit at h
  grind

/-- The pass `permInit` accepts a permutation of the draws of distinct variables. -/
theorem permInit_eq_some {l : List (Var × S.Ty)} {G : Game S I} (hp : l.Perm G.init)
    (hn : (G.init.map Prod.fst).Nodup) : permInit l G = some (G.withInit l) := by
  unfold permInit
  grind

/-- The guards of a game do not depend on the order of its draws of the first activation. -/
theorem permInit_guardOk (ρ : ParamVal) (G : Game S I) {l : List (Var × S.Ty)}
    (h : l.Perm G.init) (st : DenSt S) (o : I.Orc) (ĩ : List ℕ) (vs : List (Val S)) :
    ((G.mapBody id).withInit l).guardOk ρ st.mem st.avail o ĩ vs =
      G.guardOk ρ st.mem st.avail o ĩ vs := by
  rw [Pkg.mapBody_id]
  have hm : ∀ m : Mem S, m.erase (l.map Prod.fst) = m.erase (G.init.map Prod.fst) := by
    intro m
    simp only [Mem.erase, Mem.mk.injEq, and_true]
    funext x
    grind
  unfold Pkg.guardOk
  simp only [Pkg.withInit, hm]
  rfl

/-- The call programs of a game and of the game with its draws in another order have the same
run. -/
theorem permInit_callProg (ρ : ParamVal) (G : Game S I) {l : List (Var × S.Ty)}
    (h : l.Perm G.init) (hn : (G.init.map Prod.fst).Nodup) (st : DenSt S) (ι : IdxEnv)
    (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S (ImpSig.empty S)) :
    Sim ρ id id (G.callProg ρ st.started ι xs vs b)
      (((G.mapBody id).withInit l).callProg ρ st.started ι xs vs (id b))
      (st.mem, []) (id st.mem, []) := by
  rw [Pkg.mapBody_id]
  unfold Sim
  cases hs : st.started
  · simp only [Pkg.callProg, Pkg.withInit, Pkg.initProg, Bool.false_eq_true, ite_false, id]
    exact congrArg (PMF.map _) (runL_initFold_perm ρ _ h.symm hn _)
  · simp only [Pkg.callProg, Pkg.withInit, ite_true, id]

/-- **Soundness of `permInit`.** A game and the game with its draws of the first activation in
another order are indistinguishable with bound `0`. -/
theorem permInit_sound (ρ : ParamVal) (enc : ExportEnc S I) {l : List (Var × S.Ty)}
    {G G' : Game S I} (h : permInit l G = some G') :
    Indist (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  obtain ⟨hperm, hnd, rfl⟩ := permInit_spec h
  have key := Pkg.indist_mapBody_withInit ρ enc G id l id (fun _ _ => True) trivial rfl
    (fun st _ _ => permInit_guardOk ρ G hperm st) (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun st _ _ _ a ι xs b _ _ _ => permInit_callProg ρ G hperm hnd st ι xs _ b)
  rwa [Pkg.mapBody_id] at key

/-- **The certified pass of `permInit`**, with bound `0`. -/
def PassCert.permInit (l : List (Var × S.Ty)) : PassCert S I where
  pass := GameLang.permInit l
  Hyp _ _ _ := True
  bound _ _ _ := fun _ _ => 0
  sound ρ enc _ _ _ _ h := permInit_sound ρ enc h

/-- The pass reverses the two draws of a game, at any signature, when they draw distinct
variables. -/
example (x y : Var × S.Ty) (hxy : x.1 ≠ y.1) :
    permInit [y, x] ({ init := [x, y], cells := [], oracles := .nil, sites := [] } : Game S I) =
      some { init := [y, x], cells := [], oracles := .nil, sites := [] } :=
  permInit_eq_some (List.Perm.swap x y []) (by simpa using hxy)

/-! ## Two `crypto` steps in the checker -/

/-- **Two `crypto` steps chain through `permInit`.** When the first step returns `G₁`, the draws
`l` are those of `G₁` in the order of the second plugged context, and the second step returns
`G₂` from `G₁` with the draws `l`, the checker runs the three steps from `G` to `G₂`. -/
theorem Seq.run_crypto_permInit_crypto [fin : Finite I.Orc] {E₁ E₂ : CvEquiv S}
    {C₁ : CryptoCtx S E₁ I} {C₂ : CryptoCtx S E₂ I} {l : List (Var × S.Ty)}
    {G G₁ G₁' G₂ : Game S I} (h₁ : crypto E₁ C₁ G = some G₁) (hp : permInit l G₁ = some G₁')
    (h₂ : crypto E₂ C₂ G₁' = some G₂) (w₁ : G₁.wfB = true) (w₁' : G₁'.wfB = true)
    (w₂ : G₂.wfB = true) :
    Seq.run [@Step.crypto _ _ Rule.Valid E₁ C₁ fin, .cert (PassCert.permInit l),
      @Step.crypto _ _ Rule.Valid E₂ C₂ fin] G = some G₂ := by
  simp only [Seq.run, Step.run, Step.pass, PassCert.permInit, h₁, hp, h₂, w₁, w₁', w₂,
    Option.bind_some, ↓reduceIte]

end CatCrypt.GameLang

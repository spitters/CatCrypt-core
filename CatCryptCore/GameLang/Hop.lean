/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Seq

/-!
# Single exact hops found by search

The exact passes of the game language whose parameter is not fixed by the result game are
enumerated over candidate parameters read from the first game; a hop between two games is
proved by evaluating, in the kernel, whether one candidate step maps the first game to the
second. The enumerations use structural recursion, so that `decide +kernel` reduces them.

## Main definitions

* `Body.paths`, `Branches.paths` — the paths of the nodes of a body.
* `Body.samples`, `Body.assigns` — the variables of the `sample` and the `assign` nodes of a
  body.
* `Pkg.bodyPaths`, `Pkg.samples`, `Pkg.assigns` — the same over the declaration bodies of a
  package, without repetition.
* `Step.freeCands` — the candidate steps `lazify x`, `moveUp x`, `moveDown [x]` and `swap p`,
  whose soundness has no hypothesis.
* `Step.sizedCands` — the candidate steps `removeAssign x`, `moveDownE [x]`, `dropDead [x]` and
  `exactHop G'`, whose soundness needs the argument bound of the encoding.
* `Step.HypFree`, `Step.isExact` — the steps whose hypothesis is `True` and whose bound is `0`.
* `Step.boundTo` — the bound of a step towards a known result game.

## Main results

* `hopFree_sound` — a free candidate that maps `G` to `G'` gives `G` and `G'` indistinguishable
  with bound `0`.
* `hopSized_sound` — the same for a sized candidate, for a well-formed `G` and an encoding with
  argument bounds at `G` and `G'`.
* `Seq.hyp_of_free`, `Seq.bound_eq_zero` — a sequence of steps without hypothesis has its
  hypotheses at every game, and a sequence of exact steps has bound `0`.
* `Step.sound_to` — soundness of a step with the bound `Step.boundTo` towards its result game.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Enumerations over bodies -/

mutual

/-- The paths of the nodes of a body, the root first. The children of `find bs k` are the
branch bodies, then `k`, as in `Body.child?`. -/
def Body.paths : Body S Imp → List Path
  | .ret .. | .yield | .abort _ => [[]]
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k
  | .call _ _ _ k => [] :: k.paths.map (0 :: ·)
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    [] :: (k₁.paths.map (0 :: ·) ++ k₂.paths.map (1 :: ·))
  | .find bs k => [] :: (Branches.paths bs 0 ++ k.paths.map (bs.length :: ·))

/-- The paths of the nodes of the branch bodies of a `find`, the first branch numbered `i`. -/
def Branches.paths : Branches S Imp → ℕ → List Path
  | .nil, _ => []
  | .cons _ _ _ k rest, i => k.paths.map (i :: ·) ++ Branches.paths rest (i + 1)

end

mutual

/-- The variables of the `sample` nodes of a body. -/
def Body.samples : Body S Imp → List Var
  | .ret .. | .yield | .abort _ => []
  | .sample x _ k => x :: k.samples
  | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k | .call _ _ _ k => k.samples
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.samples ++ k₂.samples
  | .find bs k => Branches.samples bs ++ k.samples

/-- The variables of the `sample` nodes of the branch bodies of a `find`. -/
def Branches.samples : Branches S Imp → List Var
  | .nil => []
  | .cons _ _ _ k rest => k.samples ++ Branches.samples rest

end

mutual

/-- The variables of the `assign` nodes of a body. -/
def Body.assigns : Body S Imp → List Var
  | .ret .. | .yield | .abort _ => []
  | .assign x _ k => x :: k.assigns
  | .sample _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k | .call _ _ _ k => k.assigns
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.assigns ++ k₂.assigns
  | .find bs k => Branches.assigns bs ++ k.assigns

/-- The variables of the `assign` nodes of the branch bodies of a `find`. -/
def Branches.assigns : Branches S Imp → List Var
  | .nil => []
  | .cons _ _ _ k rest => k.assigns ++ Branches.assigns rest

end

/-- The paths of the nodes of the declaration bodies of a package, without repetition. -/
def Pkg.bodyPaths (P : Pkg S Imp I) : List Path :=
  (P.decls.flatMap fun d => d.2.2.paths).eraseDups

/-- The variables of the `sample` nodes of the declaration bodies of a package, without
repetition. -/
def Pkg.samples (P : Pkg S Imp I) : List Var :=
  (P.decls.flatMap fun d => d.2.2.samples).eraseDups

/-- The variables of the `assign` nodes of the declaration bodies of a package, without
repetition. -/
def Pkg.assigns (P : Pkg S Imp I) : List Var :=
  (P.decls.flatMap fun d => d.2.2.assigns).eraseDups

/-! ## Candidate steps -/

/-- **The free candidates** of a game: `lazify x` and `moveUp x` at the variables of its draws,
`moveDown [x]` at its definitions, and `swap p` at the paths of its nodes. -/
def Step.freeCands (G : Game S I) : List (Step S I) :=
  G.samples.map .lazify ++ G.samples.map .moveUp ++ G.allDefs.map (fun x => .moveDown [x]) ++
    G.bodyPaths.map .swap

/-- **The sized candidates** of a game `G` towards a game `G'`: `removeAssign x` at the
variables of the assignments of `G` when its sites carry no facts over array reads
(`Pkg.arrNilB`), `moveDownE [x]` and `dropDead [x]` at its definitions, and `exactHop G'`. -/
def Step.sizedCands (G G' : Game S I) : List (Step S I) :=
  (if G.arrNilB then G.assigns.map .removeAssign else []) ++
    G.allDefs.map (fun x => .moveDownE [x]) ++
    G.allDefs.map (fun x => .dropDead [x]) ++ [.exactHop G']

/-! ## Soundness -/

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Soundness of the free search.** If a free candidate maps `G` to `G'`, the two games are
indistinguishable with bound `0`. -/
theorem hopFree_sound (G G' : Game S I)
    (h : (Step.freeCands G).any (fun st => decide (st.pass G = some G')) = true) :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  obtain ⟨st, hm, hp⟩ := List.any_eq_true.1 h
  have hp : st.pass G = some G' := of_decide_eq_true hp
  simp only [Step.freeCands, List.mem_append, List.mem_map] at hm
  rcases hm with ((⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) | ⟨p, -, rfl⟩
  · exact lazify_sound ρ enc x hp
  · exact moveUp_sound ρ enc x hp
  · exact moveDown_sound (ρ := ρ) enc [x] hp
  · exact swap_sound ρ enc p hp

/-- **Soundness of the sized search.** If a sized candidate maps the well-formed game `G` to
`G'`, and the encoding has argument bounds at both games, the two games are indistinguishable
with bound `0`. -/
theorem hopSized_sound (G G' : Game S I) (hG : G.wfB = true) (hS : enc.ArgsSized G)
    (hS' : enc.ArgsSized G')
    (h : (Step.sizedCands G G').any (fun st => decide (st.pass G = some G')) = true) :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  obtain ⟨st, hm, hp⟩ := List.any_eq_true.1 h
  have hp : st.pass G = some G' := of_decide_eq_true hp
  have hW := Pkg.wfB_sound G hG
  simp only [Step.sizedCands, List.mem_append, List.mem_map, List.mem_singleton,
    List.mem_ite_nil_right] at hm
  rcases hm with ((⟨hA, x, -, rfl⟩ | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩) | rfl
  · exact Step.pass_sound ρ enc (.removeAssign x) hW
      ⟨hS, Pkg.denArrKept_of_arrNil ρ enc hW hS hA⟩ hp
  · exact Step.pass_sound ρ enc (.moveDownE [x]) hW hS hp
  · exact Step.pass_sound ρ enc (.dropDead [x]) hW hS hp
  · exact Step.pass_sound ρ enc (.exactHop G') hW ⟨hS, hS'⟩ hp

/-! ## Sequences of steps -/

/-- **A step without hypothesis**: `moveDown`, `simplify`, `insertEvent`, `crypto`, `swap`,
`moveUp`, `lazify` and `checkSim`, whose hypothesis `Step.Hyp` is `True` at every game. -/
def Step.HypFree : Step S I → Bool
  | .moveDown _ | .simplify _ _ | .insertEvent .. | @Step.crypto _ _ _ _ _ _ | .swap _ | .moveUp _
  | .lazify _ | .checkSim _ _ => true
  | _ => false

/-- **An exact step**: a step other than `insertEvent`, `insertEventFel`, `simplifyColl`, `crypto`,
`cryptoLoc`, `hybrid` and `cert`, whose bound `Step.bound` is `0` at every game. -/
def Step.isExact : Step S I → Bool
  | .insertEvent .. | .insertEventFel .. | @Step.simplifyColl _ _ _ _ _ _ | @Step.crypto _ _ _ _ _ _
  | @Step.cryptoLoc _ _ _ _ _ _ _ | .hybrid .. | .cert _ => false
  | _ => true

/-- The hypothesis of a step without hypothesis holds at every game. -/
theorem Step.hyp_of_hypFree {st : Step S I} (h : st.HypFree = true) (G : Game S I) :
    st.Hyp ρ enc G := by
  cases st <;> trivial

/-- The bound of an exact step is `0` at every game. -/
theorem Step.bound_eq_zero {st : Step S I} (h : st.isExact = true) (G : Game S I) :
    st.bound ρ enc G = fun _ _ => 0 := by
  cases st <;> first | rfl | simp [Step.isExact] at h

/-- The hypotheses of a sequence of steps without hypothesis hold at every game. -/
theorem Seq.hyp_of_free {ss : List (Step S I)} (h : ∀ st ∈ ss, st.HypFree = true)
    (G : Game S I) : Seq.Hyp ρ enc ss G := by
  induction ss generalizing G with
  | nil => trivial
  | cons st ss ih =>
    exact ⟨Step.hyp_of_hypFree ρ enc (h st (by simp)) G,
      fun G' _ => ih (fun st' hm => h st' (by simp [hm])) G'⟩

/-- The bound of a sequence of exact steps is `0` at every game. -/
theorem Seq.bound_eq_zero {ss : List (Step S I)} (h : ∀ st ∈ ss, st.isExact = true)
    (G : Game S I) : Seq.bound ρ enc ss G = fun _ _ => 0 := by
  induction ss generalizing G with
  | nil => rfl
  | cons st ss ih =>
    simp only [Seq.bound]
    split
    · rename_i G' _
      rw [Step.bound_eq_zero ρ enc (h st (by simp)) G,
        ih (fun st' hm => h st' (by simp [hm])) G']
      simp
    · rfl

/-- **The bound of a step towards a known result game** `G'`: for `insertEvent`, the probability
of the event in `G'`; for the other steps, `Step.bound` at `G`. -/
noncomputable def Step.boundTo (st : Step S I) (G G' : Game S I) : CvBound I :=
  match st with
  | .insertEvent e .. =>
    fun _ Z => prBad (G'.game ρ enc).sys ((G'.game ρ enc).evBad (enc.ev e [])) Z
  | st => st.bound ρ enc G

/-- **Soundness of a step towards its result game.** A well-formed game and the game a step
returns are indistinguishable with the bound `Step.boundTo` of the step towards that game. -/
theorem Step.sound_to (st : Step S I) {G G' : Game S I} (hG : G.wfB = true)
    (hH : st.Hyp ρ enc G) (h : st.run G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys (st.boundTo ρ enc G G') := by
  have hs := st.sound ρ enc (Pkg.wfB_sound G hG) hH h
  have hp := (Step.run_eq_some h).1
  cases st <;> first | exact hs | exact insertEvent_sound ρ enc _ _ _ _ _ hp

end CatCrypt.GameLang

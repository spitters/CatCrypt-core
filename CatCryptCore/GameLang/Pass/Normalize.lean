/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Swap
public import CatCryptCore.GameLang.Pass.Exact

/-!
# Normalization of games and exact hops

ProofFrog's normalization as a pass of the game language: a total map `normalize` on packages
whose result realizes the package with bound `0`. Two well-formed games with equal normal forms
realize each other with bound `0` (`exactHop`); on concrete games the equation of the normal
forms is closed by `decide`.

`normalize` has two stages.

* Inlining: `removeAssign x` for every variable `x` the package defines, in the order of
  `Pkg.allDefs`, each result kept when it passes `Pkg.wfB` and the package has no facts over
  array reads at its sites (`inlineStep`, `inlineAll`). An
  assignment `x <- M` whose term reads only draws of the first activation is substituted for the
  reads of `x` and removed.
* Sorting: the bottom-up rewrite of every body (`Body.rw`) by the node map `Body.sortNode`, which
  inserts the head draw or assignment into its sorted continuation: the instruction moves below
  each following draw or assignment of a smaller variable that it can be exchanged with
  (`Body.insDraw`, `Body.insAssign`, the conditions of `Body.swapHead`).

## Main results

* `inlineStep`, `inlineAll`, `inlineAll_sound`.
* `Body.insDraw`, `Body.insAssign`, `Body.sortNode`, `Body.sortNode_sound`, `Pkg.sortBodies`,
  `sortBodies_sound`.
* `normalize`, `normalize_sound`, `exactHop`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Inlining -/

/-- One inlining step: the result of `removeAssign x`, when it exists and passes `Pkg.wfB`, at a
package whose sites carry no facts over array reads (`Pkg.arrNilB`); the package itself
otherwise. Facts over array reads hold only along the system of a game (`Pkg.DenArrKept`), which
a hop between two games does not assume. -/
def inlineStep (P : Pkg S Imp I) (x : Var) : Pkg S Imp I :=
  match removeAssign x P with
  | some P' => if P'.wfB && P.arrNilB then P' else P
  | none => P

/-- The inlining stage: `inlineStep` at every variable the package defines. -/
def inlineAll (P : Pkg S Imp I) : Pkg S Imp I :=
  P.allDefs.foldl inlineStep P

/-! ## Sorting adjacent independent instructions -/

/-- The draw `x <-R t` inserted into a body: moved below each following draw or assignment of a
variable smaller than `x` that it can be exchanged with. -/
def Body.insDraw (x : Var) (t : S.Ty) : Body S Imp → Body S Imp
  | .sample y u k =>
    if y < x then .sample y u (k.insDraw x t) else .sample x t (.sample y u k)
  | .assign y m k =>
    if y < x ∧ m.occurs x = false then .assign y m (k.insDraw x t)
    else .sample x t (.assign y m k)
  | b => .sample x t b

/-- The assignment `x <- m` inserted into a body: moved below each following draw or assignment
of a variable smaller than `x` that it can be exchanged with. -/
def Body.insAssign (x : Var) (m : Exp S) : Body S Imp → Body S Imp
  | .sample y u k =>
    if y < x ∧ m.occurs y = false then .sample y u (k.insAssign x m)
    else .assign x m (.sample y u k)
  | .assign y m' k =>
    if y < x ∧ m'.occurs x = false ∧ m.occurs y = false then .assign y m' (k.insAssign x m)
    else .assign x m (.assign y m' k)
  | b => .assign x m b

/-- The node map of the sorting stage: a head draw or assignment inserted into its
continuation. -/
def Body.sortNode : Body S Imp → Option (Body S Imp)
  | .sample x t k => some (k.insDraw x t)
  | .assign x m k => some (k.insAssign x m)
  | _ => none

/-- The sorting stage: every body rewritten bottom-up by `Body.sortNode`. -/
def Pkg.sortBodies (P : Pkg S Imp I) : Pkg S Imp I :=
  P.mapBody (Body.rw Body.sortNode)

/-! ## Normalization -/

/-- **ProofFrog's normalization.** Inlining, then sorting of adjacent independent draws and
assignments by their variables. -/
def normalize (P : Pkg S Imp I) : Pkg S Imp I :=
  (inlineAll P).sortBodies

/-! ## Soundness of sorting -/

section SortSound

variable {ρ : ParamVal}

/-- A draw inserted by `Body.insDraw` keeps the runs. -/
theorem Body.leq_insDraw (x : Var) (t : S.Ty) :
    ∀ b : Body S (ImpSig.empty S), Body.LEq ρ (.sample x t b) (b.insDraw x t)
  | .sample y u k => by
    rw [Body.insDraw]
    split_ifs with h
    · exact (Body.leq_swap_ss t u k (Nat.ne_of_gt h)).trans fun ι =>
        ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ => Body.leq_insDraw x t k ι
    · exact Body.LEq.refl _ _
  | .assign y m k => by
    rw [Body.insDraw]
    split_ifs with h
    · exact (Body.leq_swap_sa t m k (Nat.ne_of_gt h.1) h.2).trans fun ι =>
        ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ => Body.leq_insDraw x t k ι
    · exact Body.LEq.refl _ _
  | .ret .. | .yield | .abort _ | .letPat .. | .setCell .. | .ite .. | .find .. | .event ..
  | .insert .. | .get .. | .call .. | .hybrid .. => Body.LEq.refl _ _

/-- An assignment inserted by `Body.insAssign` keeps the runs. -/
theorem Body.leq_insAssign (x : Var) (m : Exp S) :
    ∀ b : Body S (ImpSig.empty S), Body.LEq ρ (.assign x m b) (b.insAssign x m)
  | .sample y u k => by
    rw [Body.insAssign]
    split_ifs with h
    · exact (Body.leq_swap_as m u k (Nat.ne_of_gt h.1) h.2).trans fun ι =>
        ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ => Body.leq_insAssign x m k ι
    · exact Body.LEq.refl _ _
  | .assign y m' k => by
    rw [Body.insAssign]
    split_ifs with h
    · exact (Body.leq_swap_aa m m' k (Nat.ne_of_gt h.1) h.2.1 h.2.2).trans fun ι =>
        ProgEq.liftBind _ fun _ => ProgEq.liftBind _ fun _ => Body.leq_insAssign x m k ι
    · exact Body.LEq.refl _ _
  | .ret .. | .yield | .abort _ | .letPat .. | .setCell .. | .ite .. | .find .. | .event ..
  | .insert .. | .get .. | .call .. | .hybrid .. => Body.LEq.refl _ _

/-- The images of `Body.sortNode` have equal runs. -/
theorem Body.sortNode_sound {b b' : Body S (ImpSig.empty S)} (h : b.sortNode = some b') :
    Body.LEq ρ b b' := by
  cases b <;> simp only [Body.sortNode, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact Body.leq_insDraw _ _ _
  · exact Body.leq_insAssign _ _ _

/-- **Soundness of sorting.** A game and the game with its bodies sorted are indistinguishable
with bound `0`. -/
theorem sortBodies_sound (ρ : ParamVal) (enc : ExportEnc S I) (G : Game S I) :
    Realizes (G.game ρ enc).sys (G.sortBodies.game ρ enc).sys fun _ _ => 0 :=
  Pkg.realizes_of_leq ρ enc G _ (Body.leq_rw fun _ _ h => Body.sortNode_sound h)

end SortSound

/-! ## Soundness of inlining -/

/-- The declarations of a package with its bodies mapped. -/
theorem OSet.decls_mapBody (T : Body S Imp → Body S Imp) :
    ∀ Q : OSet S Imp I, (Q.mapBody T).decls = Q.decls.map fun d => (d.1, d.2.1, T d.2.2)
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp [OSet.mapBody, OSet.decls, OSet.decls_mapBody T Q₁, OSet.decls_mapBody T Q₂]
  | .repl _ _ Q => by simp [OSet.mapBody, OSet.decls, OSet.decls_mapBody T Q]
  | .decl .. => rfl

/-- The declarations of a package with its bodies mapped. -/
theorem Pkg.decls_mapBody (T : Body S Imp → Body S Imp) (P : Pkg S Imp I) :
    (P.mapBody T).decls = P.decls.map fun d => (d.1, d.2.1, T d.2.2) := by
  simp [Pkg.decls, Pkg.mapBody, OSet.decls_mapBody, List.map_flatMap, List.flatMap_map]

/-- The argument bound of an encoding holds at a package with its bodies mapped. -/
theorem ExportEnc.argsSized_mapBody {enc : ExportEnc S I} {P : Pkg S Imp I}
    (T : Body S Imp → Body S Imp) (h : enc.ArgsSized P) : enc.ArgsSized (P.mapBody T) := by
  intro o xs b hd a
  rw [Pkg.decls_mapBody] at hd
  obtain ⟨d, hd, he⟩ := List.mem_map.1 hd
  grind [ExportEnc.ArgsSized]

/-- A result of `removeAssign` is the package with its bodies mapped. -/
theorem removeAssign_eq_mapBody {x : Var} {P P' : Pkg S Imp I} (h : removeAssign x P = some P') :
    ∃ T : Body S Imp → Body S Imp, P' = P.mapBody T := by
  unfold removeAssign at h
  grind

section InlineSound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Soundness of an inlining step.** The result of `inlineStep` at a well-formed game under the
argument bound of the encoding is well formed, satisfies the argument bound and realizes the
game with bound `0`. -/
theorem inlineStep_sound (G : Game S I) (x : Var) (hG : G.wfB = true) (henc : enc.ArgsSized G) :
    (inlineStep G x).wfB = true ∧ enc.ArgsSized (inlineStep G x) ∧
      Realizes (G.game ρ enc).sys ((inlineStep G x).game ρ enc).sys fun _ _ => 0 := by
  have key : (removeAssign x G = some (inlineStep G x) ∧ (inlineStep G x).wfB = true ∧
      G.arrNilB = true) ∨ inlineStep G x = G := by
    unfold inlineStep
    grind
  rcases key with ⟨hr, hw, hA⟩ | he
  · obtain ⟨T, hT⟩ := removeAssign_eq_mapBody hr
    exact ⟨hw, hT ▸ ExportEnc.argsSized_mapBody T henc,
      removeAssign_sound ρ enc x (Pkg.wfB_sound _ hG) henc
        (Pkg.denArrKept_of_arrNil ρ enc (Pkg.wfB_sound _ hG) henc hA) hr⟩
  · rw [he]
    exact ⟨hG, henc, fun _ => DistC.refl _⟩

/-- Inlining steps along a list of variables keep well-formedness and the argument bound, and
realize the game with bound `0`. -/
theorem foldl_inlineStep_sound : ∀ (xs : List Var) (G : Game S I), G.wfB = true →
    enc.ArgsSized G →
    (xs.foldl inlineStep G).wfB = true ∧ enc.ArgsSized (xs.foldl inlineStep G) ∧
      Realizes (G.game ρ enc).sys ((xs.foldl inlineStep G).game ρ enc).sys fun _ _ => 0
  | [], G, hG, henc => ⟨hG, henc, fun _ => DistC.refl _⟩
  | x :: xs, G, hG, henc => by
    obtain ⟨hw, ha, hr⟩ := inlineStep_sound ρ enc G x hG henc
    obtain ⟨hw', ha', hr'⟩ := foldl_inlineStep_sound xs _ hw ha
    exact ⟨hw', ha', fun ζ => ((hr ζ).triangle (hr' ζ)).mono fun _ => by simp⟩

/-- **Soundness of inlining.** -/
theorem inlineAll_sound (G : Game S I) (hG : G.wfB = true) (henc : enc.ArgsSized G) :
    Realizes (G.game ρ enc).sys ((inlineAll G).game ρ enc).sys fun _ _ => 0 :=
  (foldl_inlineStep_sound ρ enc G.allDefs G hG henc).2.2

end InlineSound

/-! ## Soundness of normalization and exact hops -/

section NormalizeSound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Soundness of `normalize`.** A well-formed game under the argument bound of the encoding
and its normal form are indistinguishable with bound `0`. -/
theorem normalize_sound (G : Game S I) (hG : G.wfB = true) (henc : enc.ArgsSized G) :
    Realizes (G.game ρ enc).sys ((normalize G).game ρ enc).sys fun _ _ => 0 := fun ζ =>
  ((inlineAll_sound ρ enc G hG henc ζ).triangle
    (sortBodies_sound ρ enc (inlineAll G) ζ)).mono fun _ => by simp

/-- **Exact hop.** Two well-formed games under the argument bound of the encoding with equal
normal forms are indistinguishable with bound `0`. -/
theorem exactHop {G G' : Game S I} (hG : G.wfB = true) (hG' : G'.wfB = true)
    (henc : enc.ArgsSized G) (henc' : enc.ArgsSized G') (h : normalize G = normalize G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  have h₁ := normalize_sound ρ enc G hG henc
  have h₂ := normalize_sound ρ enc G' hG' henc'
  rw [← h] at h₂
  exact fun ζ => ((h₁ ζ).triangle (h₂ ζ).symm).mono fun _ => by simp

end NormalizeSound

end CatCrypt.GameLang

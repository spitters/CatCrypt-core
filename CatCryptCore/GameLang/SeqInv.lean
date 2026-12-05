/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.SplitDrawStep
public import CatCryptCore.GameLang.Pass.RemoveAssignArg
public import CatCryptCore.GameLang.Pass.DropImplied
public import CatCryptCore.GameLang.Pass.ReorderReqs
public import CatCryptCore.GameLang.SeqTyped
public import CatCryptCore.GameLang.SeqSized
public import CatCryptCore.GameLang.ConfInv

/-!
# An invariant of games along a typed step list

`Seq.HypTyped` asks the hypothesis of each step of a list at the game that precedes it, and the
intermediate games are unnamed. An invariant of games that gives the hypothesis of every step and
that every step keeps discharges them all (`seqHypTyped_of_inv`).

`SplitInv` is such an invariant for the lists made of `splitDraw`, `removeAssignArg`,
`dropImplied`, `reorderReqs`, `simplify` at typed rules, `swap`, `insertAssign` and `exactHop`: the
encoded arguments are as many as the declared arguments and have their types, the game has no
cell and no guard. Every pass of these steps returns the package with its bodies mapped
(`Pkg.mapBody`), possibly followed by a mapping of the guards, and `SplitInv` is kept by both
(`SplitInv.mapBody`, `SplitInv.mapGuard`).

## Main definitions

* `SplitInv` — the invariant.
* `StepOk` — a typed step whose hypothesis follows from the invariant and that keeps it.

## Main results

* `seqHypTyped_of_inv`, `realizes_of_stepOk` — the hypotheses of a typed list, and its
  realization, from `StepOk` of each step.
* `seqHyp_sized_exactHop`, `realizes_sized_exactHop` — lists of steps that keep the argument
  bounds, followed by an exact hop.
* `splitDraw_keeps`, `removeAssignArg_keeps`, `dropImplied_keeps`, `reorderReqs_keeps`,
  `simplify_keeps`, `swap_keeps`, `insertAssign_keeps` — each pass keeps `SplitInv`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete

section Generic

variable {S : CvSig} {I : CvIface}

/-- A step list whose steps have bound `0` has bound `0`. -/
theorem seqBound_eq_zero {Sd : Exp S → Exp S → PathFacts S → Prop} (ρ : ParamVal)
    (enc : ExportEnc S I) : ∀ (ss : List (Step S I Sd)) (G : Game S I),
      (∀ st ∈ ss, ∀ G : Game S I, st.bound ρ enc G = fun _ _ => 0) →
      Seq.bound ρ enc ss G = fun _ _ => 0
  | [], _, _ => rfl
  | st :: ss, G, h => by
    simp only [Seq.bound]
    split
    · rename_i G' _
      simp only [h st (by simp), seqBound_eq_zero ρ enc ss G' (fun st' hm => h st' (by simp [hm])),
        add_zero]
    · rfl

/-- The hypotheses of a typed step list from an invariant of games that gives the hypothesis of
each step and that each step keeps. -/
theorem seqHypTyped_of_inv (ρ : ParamVal) (enc : ExportEnc S I) (J : Game S I → Prop) :
    ∀ (ss : List (Step S I Rule.SoundTyped)),
      (∀ st ∈ ss, ∀ G : Game S I, G.WF → J G →
        st.HypTyped ρ enc G ∧ ∀ G' : Game S I, st.run G = some G' → J G') →
      ∀ G : Game S I, G.WF → J G → Seq.HypTyped ρ enc ss G
  | [], _, _, _, _ => trivial
  | st :: ss, h, G, hG, hJ =>
    ⟨(h st (by simp) G hG hJ).1, fun G' hr =>
      seqHypTyped_of_inv ρ enc J ss (fun st' hm => h st' (by simp [hm])) G' (Step.run_wf hr)
        ((h st (by simp) G hG hJ).2 G' hr)⟩

/-- The hypotheses of a list of steps of `Step.keepsSized` followed by an exact hop, from the
argument bounds at the first game and at the game of the hop. -/
theorem seqHyp_sized_exactHop (ρ : ParamVal) (enc : ExportEnc S I) {H : Game S I}
    (hH : enc.ArgsSized H) : ∀ (ss : List (Step S I)), (∀ st ∈ ss, st.keepsSized = true) →
      ∀ {G : Game S I}, enc.ArgsSized G → Seq.Hyp ρ enc (ss ++ [.exactHop H]) G
  | [], _, _, hS => ⟨⟨hS, hH⟩, fun _ _ => trivial⟩
  | st :: ss, h, _, hS =>
    ⟨Step.hyp_of_sized ρ enc (h st (by simp)) hS, fun _ hr =>
      seqHyp_sized_exactHop ρ enc hH ss (fun st' hm => h st' (by simp [hm]))
        (Step.argsSized_run (h st (by simp)) hS hr)⟩

/-- **A list of steps of `Step.keepsSized` followed by an exact hop** gives the realization of
the game of the hop at bound `0`, from the acceptance of the list and the argument bounds at its
two ends. -/
theorem realizes_sized_exactHop (ρ : ParamVal) (enc : ExportEnc S I) {G H : Game S I}
    (ss : List (Step S I)) (hk : ∀ st ∈ ss, st.keepsSized = true) (hG : G.wfB = true)
    (hS : enc.ArgsSized G) (hH : enc.ArgsSized H)
    (hr : Seq.run (ss ++ [.exactHop H]) G = some H) :
    Realizes (G.game ρ enc).sys (H.game ρ enc).sys fun _ _ => 0 := by
  have hs := Seq.sound ρ enc _ (Pkg.wfB_sound _ hG) (seqHyp_sized_exactHop ρ enc hH ss hk hS) hr
  rwa [seqBound_eq_zero ρ enc _ G (by
    intro st hm G
    rcases List.mem_append.1 hm with hm | hm
    · have := hk st hm
      cases st <;> simp only [Step.keepsSized, Bool.false_eq_true] at this <;> rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      subst hm
      rfl)] at hs

/-- **The invariant of the split lists**: the argument bounds and argument types of the encoding,
no cell, and no guard. The hypothesis of every step of a split list follows from it. -/
structure SplitInv (enc : ExportEnc S I) (G : Game S I) : Prop where
  /-- The encoded arguments are as many as the declared arguments. -/
  sized : enc.ArgsSized G
  /-- The encoded arguments have the declared types. -/
  typed : enc.ArgsTyped G
  /-- The game has no cell. -/
  cells : G.cells = []
  /-- The game has no guard. -/
  guard : ∀ T : List (Exp S) → List (Exp S), T [] = [] → G.mapGuard T = G

/-- A step whose hypothesis at typed rules follows from the invariant and that keeps it. -/
def StepOk (ρ : ParamVal) (enc : ExportEnc S I) (st : Step S I Rule.SoundTyped) : Prop :=
  ∀ G : Game S I, G.WF → SplitInv enc G →
    st.HypTyped ρ enc G ∧ ∀ G' : Game S I, st.run G = some G' → SplitInv enc G'

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-! ## The invariant under the maps of bodies and guards -/

/-- Mapping the guards and mapping the bodies of an oracle set commute. -/
theorem OSet.mapGuard_mapBody' {Imp : ImpSig S} (Tg : List (Exp S) → List (Exp S))
    (Tb : Body S Imp → Body S Imp) :
    ∀ Q : OSet S Imp I, (Q.mapBody Tb).mapGuard Tg = (Q.mapGuard Tg).mapBody Tb
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.mapBody, OSet.mapGuard, OSet.mapGuard_mapBody' Tg Tb Q₁,
      OSet.mapGuard_mapBody' Tg Tb Q₂]
  | .repl i n Q => by simp only [OSet.mapBody, OSet.mapGuard, OSet.mapGuard_mapBody' Tg Tb Q]
  | .decl _ _ _ _ => rfl

/-- Mapping the guards and mapping the bodies of a package commute. -/
theorem Pkg.mapGuard_mapBody' {Imp : ImpSig S} (Tg : List (Exp S) → List (Exp S))
    (Tb : Body S Imp → Body S Imp) (P : Pkg S Imp I) :
    (P.mapBody Tb).mapGuard Tg = (P.mapGuard Tg).mapBody Tb := by
  simp only [Pkg.mapGuard, Pkg.mapBody, List.map_map, Function.comp_def,
    OSet.mapGuard_mapBody']

/-- The invariant holds at a game with its bodies mapped. -/
theorem SplitInv.mapBody {G : Game S I} (hJ : SplitInv enc G)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) : SplitInv enc (G.mapBody T) where
  sized := ExportEnc.argsSized_mapBody T hJ.sized
  typed := by
    intro o xs b hd a
    rw [Pkg.decls_mapBody] at hd
    obtain ⟨d, hd, he⟩ := List.mem_map.1 hd
    grind [ExportEnc.ArgsTyped, hJ.typed]
  cells := hJ.cells
  guard Tg h := by rw [Pkg.mapGuard_mapBody', hJ.guard Tg h]

/-- The invariant holds at a game with its guards mapped by a map of the empty guard to itself. -/
theorem SplitInv.mapGuard {G : Game S I} (hJ : SplitInv enc G)
    (Tg : List (Exp S) → List (Exp S)) (hT : Tg [] = []) : SplitInv enc (G.mapGuard Tg) where
  sized := ExportEnc.argsSized_mapGuard Tg hJ.sized
  typed := by
    intro o xs b hd a
    rw [Pkg.decls_mapGuard] at hd
    exact hJ.typed o xs b hd a
  cells := hJ.cells
  guard T h := by rw [hJ.guard Tg hT]; exact hJ.guard T h

/-- Mapping the guards of an oracle set changes nothing when it changes nothing after mapping
the bodies. -/
theorem OSet.mapGuard_eq_of_mapBody_eq {Imp : ImpSig S} (Tg : List (Exp S) → List (Exp S))
    (Tb : Body S Imp → Body S Imp) :
    ∀ Q : OSet S Imp I, (Q.mapGuard Tg).mapBody Tb = Q.mapBody Tb → Q.mapGuard Tg = Q
  | .nil, _ => rfl
  | .par Q₁ Q₂, h => by
    simp only [OSet.mapGuard, OSet.mapBody, OSet.par.injEq] at h
    simp only [OSet.mapGuard, OSet.mapGuard_eq_of_mapBody_eq Tg Tb Q₁ h.1,
      OSet.mapGuard_eq_of_mapBody_eq Tg Tb Q₂ h.2]
  | .repl i n Q, h => by
    simp only [OSet.mapGuard, OSet.mapBody, OSet.repl.injEq, true_and] at h
    simp only [OSet.mapGuard, OSet.mapGuard_eq_of_mapBody_eq Tg Tb Q h]
  | .decl o xs b g, h => by
    simp only [OSet.mapGuard, OSet.mapBody, OSet.decl.injEq, true_and] at h
    simp only [OSet.mapGuard, h]

/-- Mapping the guards of a package changes nothing when it changes nothing after mapping the
bodies. -/
theorem Pkg.mapGuard_eq_of_mapBody_eq {Imp : ImpSig S} (Tg : List (Exp S) → List (Exp S))
    (Tb : Body S Imp → Body S Imp) (P : Pkg S Imp I)
    (h : (P.mapGuard Tg).mapBody Tb = P.mapBody Tb) : P.mapGuard Tg = P := by
  rcases P with ⟨i₀, c₀, o₀, s₀⟩
  simp only [Pkg.mapGuard, Pkg.mapBody, Pkg.mk.injEq, true_and, List.map_map,
    Function.comp_def] at h ⊢
  obtain ⟨ho, hs⟩ := h
  have hs' : ∀ e ∈ s₀, (e.1, e.2.mapGuard Tg) = e := fun e he => by
    have := (List.map_inj_left.1 hs) e he
    simp only [Prod.mk.injEq, true_and] at this
    exact Prod.ext rfl (OSet.mapGuard_eq_of_mapBody_eq Tg Tb _ this)
  exact ⟨OSet.mapGuard_eq_of_mapBody_eq Tg Tb _ ho, by rw [List.map_congr_left hs', List.map_id']⟩

/-- The invariant at a game with its bodies mapped is the invariant at the game. -/
theorem SplitInv.of_mapBody {G : Game S I}
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (hJ : SplitInv enc (G.mapBody T)) :
    SplitInv enc G where
  sized := ExportEnc.argsSized_of_mapBody T hJ.sized
  typed := by
    intro o xs b hd a
    refine hJ.typed o xs (T b) ?_ a
    rw [Pkg.decls_mapBody]
    exact List.mem_map_of_mem (f := fun d => (d.1, d.2.1, T d.2.2)) hd
  cells := hJ.cells
  guard Tg h := by
    apply Pkg.mapGuard_eq_of_mapBody_eq Tg T
    rw [← Pkg.mapGuard_mapBody']
    exact hJ.guard Tg h

/-! ## The passes -/

/-- The package `splitDraw` returns is the package with its bodies mapped. -/
theorem splitDraw_eq_mapBody {Y : Lib.SplitSyms S} {x : Var} {xs : List Var}
    {P P' : Pkg S (ImpSig.empty S) I} (h : GameLang.splitDraw Y x xs P = some P') :
    ∃ T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S), P' = P.mapBody T := by
  unfold GameLang.splitDraw splitDrawWith at h
  grind

/-- The package `removeAssignArg` returns is the package with its bodies mapped. -/
theorem removeAssignArg_eq_mapBody {x : Var} {keep : Option (Exp S)}
    {P P' : Pkg S (ImpSig.empty S) I} (h : GameLang.removeAssignArg x keep P = some P') :
    ∃ T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S), P' = P.mapBody T := by
  have hd : ∀ (Q Q' : Pkg S (ImpSig.empty S) I) (ys : List Var), dropDead ys Q = some Q' →
      ∀ T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S), Q = P.mapBody T →
        ∃ T' : Body S (ImpSig.empty S) → Body S (ImpSig.empty S), Q' = P.mapBody T' :=
    fun Q Q' ys hq T hT => by
      subst hT
      exact ⟨_, (dropDead_eq hq).trans (Pkg.mapBody_comp _ _ _)⟩
  unfold GameLang.removeAssignArg at h
  split at h
  · split at h
    · cases h
    · split_ifs at h
      · split at h
        · cases h
          exact ⟨_, rfl⟩
        · dsimp only at h
          split_ifs at h
          · exact hd _ _ _ h _ rfl
          · exact hd _ _ _ h _ (by rw [Pkg.mapBody_comp])
  · cases h

/-- `splitDraw` keeps the invariant. -/
theorem splitDraw_keeps (Y : Lib.SplitSyms S) (x : Var) (xs : List Var) {G G' : Game S I}
    (hJ : SplitInv enc G) (hr : (Step.splitDraw (Sd := Rule.SoundTyped) Y x xs).run G = some G') :
    SplitInv enc G' := by
  have hp := (Step.run_eq_some hr).1
  obtain ⟨T, rfl⟩ := splitDraw_eq_mapBody (P := G) hp
  exact hJ.mapBody enc T

/-- `removeAssignArg` keeps the invariant. -/
theorem removeAssignArg_keeps (x : Var) (keep : Option (Exp S)) {G G' : Game S I}
    (hJ : SplitInv enc G)
    (hr : (Step.removeAssignArg (Sd := Rule.SoundTyped) x keep).run G = some G') :
    SplitInv enc G' := by
  have hp := (Step.run_eq_some hr).1
  obtain ⟨T, rfl⟩ := removeAssignArg_eq_mapBody (P := G) hp
  exact hJ.mapBody enc T

/-- `dropImplied` keeps the invariant. -/
theorem dropImplied_keeps (x : Var) {G G' : Game S I} (hJ : SplitInv enc G)
    (hr : (Step.dropImplied (Sd := Rule.SoundTyped) x).run G = some G') :
    SplitInv enc G' := by
  have hp : GameLang.dropImplied x G = G' := Option.some.inj (Step.run_eq_some hr).1
  subst hp
  exact hJ.mapBody enc _

/-- `reorderReqs` keeps the invariant. -/
theorem reorderReqs_keeps (O : List (List Var)) {G G' : Game S I} (hJ : SplitInv enc G)
    (hr : (Step.reorderReqs (Sd := Rule.SoundTyped) O).run G = some G') :
    SplitInv enc G' := by
  have hp : GameLang.reorderReqs O G = G' := Option.some.inj (Step.run_eq_some hr).1
  subst hp
  exact hJ.mapBody enc _

/-- `simplify` at typed rules keeps the invariant. -/
theorem simplify_keeps (R : RuleSet S Rule.SoundTyped) (hs : SimpHints) {G G' : Game S I}
    (hJ : SplitInv enc G) (hr : (Step.simplify R hs).run G = some G') :
    SplitInv enc G' := by
  have hp : GameLang.simplify R hs G = some G' := (Step.run_eq_some hr).1
  unfold GameLang.simplify at hp
  split_ifs at hp
  cases hp
  exact (hJ.mapBody enc (Body.simp R hs.fuel [])).mapGuard enc (simpGuard R hs.fuel)
    (by simp [simpGuard])

/-- `swap` keeps the invariant. -/
theorem swap_keeps (p : Path) {G G' : Game S I} (hJ : SplitInv enc G)
    (hr : (Step.swap (Sd := Rule.SoundTyped) p).run G = some G') : SplitInv enc G' := by
  have hp : GameLang.swap p G = some G' := (Step.run_eq_some hr).1
  unfold GameLang.swap at hp
  split_ifs at hp
  cases hp
  exact hJ.mapBody enc _

/-- `insertAssign` keeps the invariant. -/
theorem insertAssign_keeps (s : Option Site) (p : Path) (x : Var) (M : Exp S) {G G' : Game S I}
    (hJ : SplitInv enc G)
    (hr : (Step.insertAssign (Sd := Rule.SoundTyped) s p x M).run G = some G') :
    SplitInv enc G' := by
  have hp : GameLang.insertAssign s p x M G = some G' := (Step.run_eq_some hr).1
  unfold GameLang.insertAssign at hp
  split at hp
  · cases hp
  · split_ifs at hp with hd
    cases hp
    have he := dropDead_eq hd
    rw [he] at hJ
    exact SplitInv.of_mapBody enc _ hJ

/-- The step `splitDraw` at the invariant. -/
theorem stepOk_splitDraw (Y : Lib.SplitSyms S) (x : Var) (xs : List Var) :
    StepOk ρ enc (.splitDraw Y x xs) :=
  fun _ _ hJ => ⟨hJ.sized, fun _ hr => splitDraw_keeps enc Y x xs hJ hr⟩

/-- The step `removeAssignArg` at the invariant, at prefix-free indices. -/
theorem stepOk_removeAssignArg (hpf : enc.IdxPrefixFree) (x : Var) (keep : Option (Exp S)) :
    StepOk ρ enc (.removeAssignArg x keep) :=
  fun _ _ hJ => ⟨⟨hJ.sized, hpf⟩, fun _ hr => removeAssignArg_keeps enc x keep hJ hr⟩

/-- The step `dropImplied` at the invariant, at prefix-free indices. -/
theorem stepOk_dropImplied (hpf : enc.IdxPrefixFree) (x : Var) :
    StepOk ρ enc (.dropImplied x) :=
  fun _ _ hJ => ⟨⟨hJ.sized, hpf⟩, fun _ hr => dropImplied_keeps enc x hJ hr⟩

/-- The step `reorderReqs` at the invariant. -/
theorem stepOk_reorderReqs (O : List (List Var)) : StepOk ρ enc (.reorderReqs O) :=
  fun _ _ hJ => ⟨trivial, fun _ hr => reorderReqs_keeps enc O hJ hr⟩

/-- The step `simplify` at typed rules at the invariant, at prefix-free indices: the hypothesis
`Step.HypTyped` of the step, from the invariant and `Pkg.denArrKept`. -/
theorem stepOk_simplify (hpf : enc.IdxPrefixFree) (R : RuleSet S Rule.SoundTyped)
    (hs : SimpHints) : StepOk ρ enc (.simplify R hs) :=
  fun _ hG hJ => ⟨⟨hJ.sized, hJ.typed, by simp [hJ.cells], hJ.guard _ (by simp [simpGuard]),
    Pkg.denArrKept hG hJ.sized hpf⟩, fun _ hr => simplify_keeps enc R hs hJ hr⟩

/-- The step `swap` at the invariant. -/
theorem stepOk_swap (p : Path) : StepOk ρ enc (.swap p) :=
  fun _ _ hJ => ⟨trivial, fun _ hr => swap_keeps enc p hJ hr⟩

/-- The step `insertAssign` at the invariant. -/
theorem stepOk_insertAssign (s : Option Site) (p : Path) (x : Var) (M : Exp S) :
    StepOk ρ enc (.insertAssign s p x M) :=
  fun _ _ hJ => ⟨hJ.sized, fun _ hr => insertAssign_keeps enc s p x M hJ hr⟩

/-- The step `exactHop` at the invariant, when the game of the hop has the invariant. -/
theorem stepOk_exactHop {H : Game S I} (hH : SplitInv enc H) : StepOk ρ enc (.exactHop H) :=
  fun _ _ hJ => ⟨⟨hJ.sized, hH.sized⟩, fun G' hr => by
    have hp := (Step.run_eq_some hr).1
    simp only [Step.pass] at hp
    split_ifs at hp
    exact Option.some.inj hp ▸ hH⟩

/-- **A typed step list at the invariant** gives the realization of the game it reaches, at the
bound of the list. -/
theorem realizes_of_stepOk (TS : S.Typed) (ss : List (Step S I Rule.SoundTyped))
    (hok : ∀ st ∈ ss, StepOk ρ enc st) {G G' : Game S I} (hG : G.wfB = true)
    (hJ : SplitInv enc G) (hr : Seq.run ss G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys (Seq.bound ρ enc ss G) :=
  Seq.sound_typed ρ enc TS ss (Pkg.wfB_sound _ hG)
    (seqHypTyped_of_inv ρ enc (SplitInv enc) ss hok G (Pkg.wfB_sound _ hG) hJ) hr

end Generic

end CatCrypt.GameLang

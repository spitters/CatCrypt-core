/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.SeqInv
public import CatCryptCore.GameLang.SigMapPassSwap
public import CatCryptCore.GameLang.HPKEArgsTyped
public import CatCryptCore.GameLang.HPKERunAll
public import CatCryptCore.GameLang.PrimSigTot
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.SplitSteps

/-!
# HPKE Base: the games related by the accepted step lists

The checker accepts five step lists of the CryptoVerif proof of HPKE Base
(`hpke.base.indcca2.ocv`), at every instance of the primitives and of the replication bounds. Each
accepted list gives a realization at bound `0` between the games at its two ends:

* instructions 7, 23 and 36 (`SA rename new without array accesses and remove assignments of
  findcond`, lists at `Rule.Valid`), chains 7 → 8, 23 → 24 and 36 → 37, through `Seq.sound`;
* instructions 24 and 25 (the split of the draw of the key tuple and its follow-up, lists at
  `Rule.SoundTyped`), chains 24 → 25 and 25 → 26, through `Seq.sound_typed`, at primitives that
  satisfy `HpkeCvSplitLaws`.

The composite `hpkeCv_indist_G23_G26` chains instructions 23, 24 and 25.

The split lists are accepted at every instance by transport of the acceptance at the closed
instance along the signature map `hpkeCvSigMap`.

## Main results

* `hpkeCv_indist_G7_G8`, `hpkeCv_indist_G23_G24`, `hpkeCv_indist_G36_G37` — the lists at
  `Rule.Valid`.
* `hpkeCv_indist_G24_G25`, `hpkeCv_indist_G25_G26` — the split lists.
* `hpkeCvSplitSteps₂₄_run_all`, `hpkeCvSplitSteps₂₅_run_all` — the checker accepts the split lists
  at every instance.
* `hpkeCv_indist_G23_G26` — the composite.

Not covered: the other instructions of the trace, and the games between them, are not related by
these theorems.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent

/-! ## The invariant at the games of the lists -/

/-- Proves `ExportEnc.ArgsSized` of `hpkeCvEnc` at the game `g` of the HPKE Base import. -/
local macro "hpke_args_sized " g:ident : tactic =>
  `(tactic| (
      intro o xs b hd a
      simp only [Pkg.decls, $g:ident, OSet.decls, List.flatMap_cons, List.cons_append,
        List.nil_append, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hd
      rcases hd with h | h | h | h <;> cases h <;> simp [hpkeCvEnc]))

variable (P : HpkeCvPrims) (N Qd Qc : ℕ)

/-- The argument bounds of the encoding at game 24. -/
theorem hpkeCvEnc_argsSized_G24 : (hpkeCvEnc P N Qd Qc).ArgsSized (hpkeCvG₂₄ P N Qd Qc) := by
  hpke_args_sized hpkeCvG₂₄

/-- The argument bounds of the encoding at game 7. -/
theorem hpkeCvEnc_argsSized_G7 : (hpkeCvEnc P N Qd Qc).ArgsSized (hpkeCvG₇ P N Qd Qc) := by
  hpke_args_sized hpkeCvG₇

/-- The argument bounds of the encoding at game 8. -/
theorem hpkeCvEnc_argsSized_G8 : (hpkeCvEnc P N Qd Qc).ArgsSized (hpkeCvG₈ P N Qd Qc) := by
  hpke_args_sized hpkeCvG₈

/-- The argument bounds of the encoding at game 23. -/
theorem hpkeCvEnc_argsSized_G23 : (hpkeCvEnc P N Qd Qc).ArgsSized (hpkeCvG₂₃ P N Qd Qc) := by
  hpke_args_sized hpkeCvG₂₃

/-- The argument bounds of the encoding at game 25. -/
theorem hpkeCvEnc_argsSized_G25 : (hpkeCvEnc P N Qd Qc).ArgsSized (hpkeCvG₂₅ P N Qd Qc) := by
  hpke_args_sized hpkeCvG₂₅

/-- The argument bounds of the encoding at game 26. -/
theorem hpkeCvEnc_argsSized_G26 : (hpkeCvEnc P N Qd Qc).ArgsSized (hpkeCvG₂₆ P N Qd Qc) := by
  hpke_args_sized hpkeCvG₂₆

/-- The argument bounds of the encoding at game 36. -/
theorem hpkeCvEnc_argsSized_G36 : (hpkeCvEnc P N Qd Qc).ArgsSized (hpkeCvG₃₆ P N Qd Qc) := by
  hpke_args_sized hpkeCvG₃₆

/-- The argument bounds of the encoding at game 37. -/
theorem hpkeCvEnc_argsSized_G37 : (hpkeCvEnc P N Qd Qc).ArgsSized (hpkeCvG₃₇ P N Qd Qc) := by
  hpke_args_sized hpkeCvG₃₇

/-- The typed interpretation of the signature of the import. -/
def hpkeCvTyped : (hpkeCvSig P).Typed := PrimSig.toCvSigTot_typed (hpkeCvPrim P)

/-- The invariant of the split lists at game 24. -/
theorem hpkeCv_splitInv_G24 : SplitInv (hpkeCvEnc P N Qd Qc) (hpkeCvG₂₄ P N Qd Qc) where
  sized := hpkeCvEnc_argsSized_G24 P N Qd Qc
  typed := hpkeCvEnc_argsTyped_G24 P N Qd Qc
  cells := rfl
  guard T hT := by
    simp only [hpkeCvG₂₄, Pkg.mapGuard, OSet.mapGuard, hT, List.map_cons, List.map_nil]

/-- The invariant of the split lists at game 25. -/
theorem hpkeCv_splitInv_G25 : SplitInv (hpkeCvEnc P N Qd Qc) (hpkeCvG₂₅ P N Qd Qc) where
  sized := hpkeCvEnc_argsSized_G25 P N Qd Qc
  typed := hpkeCvEnc_argsTyped_G25 P N Qd Qc
  cells := rfl
  guard T hT := by
    simp only [hpkeCvG₂₅, Pkg.mapGuard, OSet.mapGuard, hT, List.map_cons, List.map_nil]

/-- The invariant of the split lists at game 26. -/
theorem hpkeCv_splitInv_G26 : SplitInv (hpkeCvEnc P N Qd Qc) (hpkeCvG₂₆ P N Qd Qc) where
  sized := hpkeCvEnc_argsSized_G26 P N Qd Qc
  typed := hpkeCvEnc_argsTyped_G26 P N Qd Qc
  cells := rfl
  guard T hT := by
    simp only [hpkeCvG₂₆, Pkg.mapGuard, OSet.mapGuard, hT, List.map_cons, List.map_nil]

/-! ## The lists at `Rule.Valid`: games 7, 23 and 36 -/

/-- **Game 7 realizes game 8** at bound `0`, at every instance (`Seq.sound`). -/
theorem hpkeCv_indist_G7_G8 (ρ : ParamVal) :
    Indist ((hpkeCvG₇ P N Qd Qc).game ρ (hpkeCvEnc P N Qd Qc)).sys
      ((hpkeCvG₈ P N Qd Qc).game ρ (hpkeCvEnc P N Qd Qc)).sys fun _ _ => 0 :=
  indist_sized_exactHop ρ _ [.inlineLocal 38, .inlineLocal 39, .inlineLocal 17, .inlineLocal 44]
    (by simp [Step.keepsSized]) (hpkeCvG₇_wfB P N Qd Qc) (hpkeCvEnc_argsSized_G7 P N Qd Qc)
    (hpkeCvEnc_argsSized_G8 P N Qd Qc) (hpkeCvSteps₇_run_all P N Qd Qc)

/-- **Game 23 realizes game 24** at bound `0`, at every instance (`Seq.sound`). -/
theorem hpkeCv_indist_G23_G24 (ρ : ParamVal) :
    Indist ((hpkeCvG₂₃ P N Qd Qc).game ρ (hpkeCvEnc P N Qd Qc)).sys
      ((hpkeCvG₂₄ P N Qd Qc).game ρ (hpkeCvEnc P N Qd Qc)).sys fun _ _ => 0 :=
  indist_sized_exactHop ρ _ [.inlineLocal 30, .inlineLocal 71]
    (by simp [Step.keepsSized]) (hpkeCvG₂₃_wfB P N Qd Qc) (hpkeCvEnc_argsSized_G23 P N Qd Qc)
    (hpkeCvEnc_argsSized_G24 P N Qd Qc) (hpkeCvSteps₂₃_run_all P N Qd Qc)

/-- **Game 36 realizes game 37** at bound `0`, at every instance (`Seq.sound`). -/
theorem hpkeCv_indist_G36_G37 (ρ : ParamVal) :
    Indist ((hpkeCvG₃₆ P N Qd Qc).game ρ (hpkeCvEnc P N Qd Qc)).sys
      ((hpkeCvG₃₇ P N Qd Qc).game ρ (hpkeCvEnc P N Qd Qc)).sys fun _ _ => 0 :=
  indist_sized_exactHop ρ _ [.inlineLocal 27]
    (by simp [Step.keepsSized]) (hpkeCvG₃₆_wfB P N Qd Qc) (hpkeCvEnc_argsSized_G36 P N Qd Qc)
    (hpkeCvEnc_argsSized_G37 P N Qd Qc) (hpkeCvSteps₃₆_run_all P N Qd Qc)

/-! ## The lists at `Rule.SoundTyped`: games 24 and 25 -/

variable (h : HpkeCvSplitLaws P)

/-- Every step of the list of game 24 has its hypothesis at the invariant and keeps it. -/
theorem hpkeCv_stepOk_split24 (ρ : ParamVal) :
    ∀ st ∈ hpkeCvSplitSteps₂₄ P h N Qd Qc, StepOk ρ (hpkeCvEnc P N Qd Qc) st := by
  have hpf := hpkeCvEnc_idxPrefixFree P N Qd Qc
  intro st hm
  simp only [hpkeCvSplitSteps₂₄, Seq.hopTo, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stepOk_splitDraw ρ _ _ _ _
  · exact stepOk_removeAssignArg ρ _ hpf _ _
  · exact stepOk_simplify ρ _ hpf _ _
  · exact stepOk_swap ρ _ _
  · exact stepOk_insertAssign ρ _ _ _ _ _
  · exact stepOk_reorderReqs ρ _ _
  · exact stepOk_exactHop ρ _ (hpkeCv_splitInv_G25 P N Qd Qc)

/-- Every step of the list of game 25 has its hypothesis at the invariant and keeps it. -/
theorem hpkeCv_stepOk_split25 (ρ : ParamVal) :
    ∀ st ∈ hpkeCvSplitSteps₂₅ P h N Qd Qc, StepOk ρ (hpkeCvEnc P N Qd Qc) st := by
  have hpf := hpkeCvEnc_idxPrefixFree P N Qd Qc
  intro st hm
  simp only [hpkeCvSplitSteps₂₅, Seq.hopTo, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stepOk_splitDraw ρ _ _ _ _
  · exact stepOk_removeAssignArg ρ _ hpf _ _
  · exact stepOk_dropImplied ρ _ hpf _
  · exact stepOk_simplify ρ _ hpf _ _
  · exact stepOk_swap ρ _ _
  · exact stepOk_reorderReqs ρ _ _
  · exact stepOk_exactHop ρ _ (hpkeCv_splitInv_G26 P N Qd Qc)

/-- The bound of the list of game 24 is `0`. -/
theorem hpkeCv_bound_split24 (ρ : ParamVal) (G : Game (hpkeCvSig P) (hpkeCvIface P N Qd Qc)) :
    Seq.bound ρ (hpkeCvEnc P N Qd Qc) (hpkeCvSplitSteps₂₄ P h N Qd Qc) G = fun _ _ => 0 :=
  seqBound_eq_zero ρ _ _ _ (by
    intro st hm G
    simp only [hpkeCvSplitSteps₂₄, Seq.hopTo, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)

/-- The bound of the list of game 25 is `0`. -/
theorem hpkeCv_bound_split25 (ρ : ParamVal) (G : Game (hpkeCvSig P) (hpkeCvIface P N Qd Qc)) :
    Seq.bound ρ (hpkeCvEnc P N Qd Qc) (hpkeCvSplitSteps₂₅ P h N Qd Qc) G = fun _ _ => 0 :=
  seqBound_eq_zero ρ _ _ _ (by
    intro st hm G
    simp only [hpkeCvSplitSteps₂₅, Seq.hopTo, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)

/-- **Game 24 realizes game 25** at bound `0` (`Seq.sound_typed`), at an instance where the
checker accepts the list. -/
theorem hpkeCv_indist_G24_G25_of_run (ρ : ParamVal)
    (hrun : Seq.run (hpkeCvSplitSteps₂₄ P h N Qd Qc) (hpkeCvG₂₄ P N Qd Qc) =
      some (hpkeCvG₂₅ P N Qd Qc)) :
    Indist ((hpkeCvG₂₄ P N Qd Qc).game ρ (hpkeCvEnc P N Qd Qc)).sys
      ((hpkeCvG₂₅ P N Qd Qc).game ρ (hpkeCvEnc P N Qd Qc)).sys fun _ _ => 0 := by
  have hs := indist_of_stepOk ρ _ (hpkeCvTyped P) _ (hpkeCv_stepOk_split24 P N Qd Qc h ρ)
    (hpkeCvG₂₄_wfB P N Qd Qc) (hpkeCv_splitInv_G24 P N Qd Qc) hrun
  rwa [hpkeCv_bound_split24] at hs

/-- **Game 25 realizes game 26** at bound `0` (`Seq.sound_typed`), at an instance where the
checker accepts the list. -/
theorem hpkeCv_indist_G25_G26_of_run (ρ : ParamVal)
    (hrun : Seq.run (hpkeCvSplitSteps₂₅ P h N Qd Qc) (hpkeCvG₂₅ P N Qd Qc) =
      some (hpkeCvG₂₆ P N Qd Qc)) :
    Indist ((hpkeCvG₂₅ P N Qd Qc).game ρ (hpkeCvEnc P N Qd Qc)).sys
      ((hpkeCvG₂₆ P N Qd Qc).game ρ (hpkeCvEnc P N Qd Qc)).sys fun _ _ => 0 := by
  have hs := indist_of_stepOk ρ _ (hpkeCvTyped P) _ (hpkeCv_stepOk_split25 P N Qd Qc h ρ)
    (hpkeCvG₂₅_wfB P N Qd Qc) (hpkeCv_splitInv_G25 P N Qd Qc) hrun
  rwa [hpkeCv_bound_split25] at hs

/-- **Game 24 realizes game 25 at the closed instance** (`hpkeCvSplitSteps₂₄_run`). -/
theorem hpkeCv_indist_G24_G25_closed (ρ : ParamVal) :
    Indist ((hpkeCvG₂₄ hpkeCvPrims₀ 0 0 0).game ρ (hpkeCvEnc hpkeCvPrims₀ 0 0 0)).sys
      ((hpkeCvG₂₅ hpkeCvPrims₀ 0 0 0).game ρ (hpkeCvEnc hpkeCvPrims₀ 0 0 0)).sys fun _ _ => 0 :=
  hpkeCv_indist_G24_G25_of_run hpkeCvPrims₀ 0 0 0 hpkeCvSplitLaws₀ ρ hpkeCvSplitSteps₂₄_run

/-- **Game 25 realizes game 26 at the closed instance** (`hpkeCvSplitSteps₂₅_run`). -/
theorem hpkeCv_indist_G25_G26_closed (ρ : ParamVal) :
    Indist ((hpkeCvG₂₅ hpkeCvPrims₀ 0 0 0).game ρ (hpkeCvEnc hpkeCvPrims₀ 0 0 0)).sys
      ((hpkeCvG₂₆ hpkeCvPrims₀ 0 0 0).game ρ (hpkeCvEnc hpkeCvPrims₀ 0 0 0)).sys fun _ _ => 0 :=
  hpkeCv_indist_G25_G26_of_run hpkeCvPrims₀ 0 0 0 hpkeCvSplitLaws₀ ρ hpkeCvSplitSteps₂₅_run

/-! ## The split lists at every instance: acceptance along the signature map -/

/-- The identity on type codes, function symbols, events and tables, as a map from the signature
of an instance to that of the closed instance. -/
def hpkeCvSigMapInv : CvSig.Map (hpkeCvSig P) (hpkeCvSig hpkeCvPrims₀) where
  ty := id
  fn := id
  ev := id
  tbl := id
  ty_inj := Function.injective_id
  fn_inj := Function.injective_id
  dom_fn _ := (List.map_id _).symm
  cod_fn _ := rfl
  boolTy_eq := rfl
  idxTy_eq := rfl
  tblTy_tbl _ := (List.map_id _).symm

/-- The signature map from the closed instance is injective on games. -/
theorem hpkeCvSigMap_injective :
    Function.Injective (Pkg.mapSig (hpkeCvSigMap P) (ImpSig.Map.empty (hpkeCvSigMap P))
      (hpkeCvOrcMap P N Qd Qc) :
        Game (hpkeCvSig hpkeCvPrims₀) (hpkeCvIface hpkeCvPrims₀ 0 0 0) →
          Game (hpkeCvSig P) (hpkeCvIface P N Qd Qc)) :=
  Pkg.mapSig_injective_of_leftInv _ _ _ (m₂ := hpkeCvSigMapInv P)
    (mi₂ := ImpSig.Map.empty _) (mo₂ := fun o : HpkeCvOrc => o)
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun q => q.elim⟩ fun _ => rfl

/-- The typed rule sets of the projections are related along the signature map. -/
theorem hpkeCvProjRules_mapRel :
    RuleSet.MapRel (hpkeCvSigMap P)
      (hpkeCvProjRules_tuple_key_nonce hpkeCvPrims₀ hpkeCvSplitLaws₀)
      (hpkeCvProjRules_tuple_key_nonce P h) :=
  ⟨.cons ⟨rfl, rfl, rfl⟩ (.cons ⟨rfl, rfl, rfl⟩ .nil), rfl⟩

/-- The steps of game 24 at an instance are the images of those at the closed instance. -/
theorem hpkeCvSplitSteps₂₄_mapsTo :
    List.Forall₂ (Step.MapsTo (hpkeCvSigMap P) (hpkeCvOrcMap P N Qd Qc))
      (hpkeCvSplitSteps₂₄ hpkeCvPrims₀ hpkeCvSplitLaws₀ 0 0 0)
      (hpkeCvSplitSteps₂₄ P h N Qd Qc) := by
  have hinj := hpkeCvSigMap_injective P N Qd Qc
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))
  · exact Step.mapsTo_splitDraw_typed _ _ _ _ rfl rfl rfl 69 [75, 76]
  · exact Step.mapsTo_removeAssignArg _ _ hinj 69 none
  · exact Step.mapsTo_simplify _ _ hinj (hpkeCvProjRules_mapRel P h) {}
  · exact Step.mapsTo_swap _ _ hinj _
  · exact Step.mapsTo_insertAssign _ _ hinj _ _ _ _
  · rw [show Pkg.reqOrders (hpkeCvG₂₅ P N Qd Qc) =
        Pkg.reqOrders (hpkeCvG₂₅ hpkeCvPrims₀ 0 0 0) from
      Pkg.reqOrders_mapSig (hpkeCvSigMap P) (hpkeCvOrcMap P N Qd Qc) (hpkeCvG₂₅ hpkeCvPrims₀ 0 0 0)]
    exact Step.mapsTo_reorderReqs _ _ _
  · exact Step.mapsTo_exactHop _ _ rfl

/-- The steps of game 25 at an instance are the images of those at the closed instance. -/
theorem hpkeCvSplitSteps₂₅_mapsTo :
    List.Forall₂ (Step.MapsTo (hpkeCvSigMap P) (hpkeCvOrcMap P N Qd Qc))
      (hpkeCvSplitSteps₂₅ hpkeCvPrims₀ hpkeCvSplitLaws₀ 0 0 0)
      (hpkeCvSplitSteps₂₅ P h N Qd Qc) := by
  have hinj := hpkeCvSigMap_injective P N Qd Qc
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))))
  · exact Step.mapsTo_splitDraw_typed _ _ _ _ rfl rfl rfl 72 [77, 78]
  · exact Step.mapsTo_removeAssignArg _ _ hinj 72 (some (.app HpkeCvFn.cst_keys_t []))
  · exact Step.mapsTo_dropImplied _ _ 72
  · exact Step.mapsTo_simplify _ _ hinj (hpkeCvProjRules_mapRel P h) {}
  · exact Step.mapsTo_swap _ _ hinj _
  · rw [show Pkg.reqOrders (hpkeCvG₂₆ P N Qd Qc) =
        Pkg.reqOrders (hpkeCvG₂₆ hpkeCvPrims₀ 0 0 0) from
      Pkg.reqOrders_mapSig (hpkeCvSigMap P) (hpkeCvOrcMap P N Qd Qc) (hpkeCvG₂₆ hpkeCvPrims₀ 0 0 0)]
    exact Step.mapsTo_reorderReqs _ _ _
  · exact Step.mapsTo_exactHop _ _ rfl

/-- **The checker accepts the list of game 24 at every instance.** -/
theorem hpkeCvSplitSteps₂₄_run_all :
    Seq.run (hpkeCvSplitSteps₂₄ P h N Qd Qc) (hpkeCvG₂₄ P N Qd Qc) =
      some (hpkeCvG₂₅ P N Qd Qc) :=
  Seq.run_of_mapSig_eq _ _ (hpkeCvSplitSteps₂₄_mapsTo P N Qd Qc h) hpkeCvSplitSteps₂₄_run rfl rfl

/-- **The checker accepts the list of game 25 at every instance.** -/
theorem hpkeCvSplitSteps₂₅_run_all :
    Seq.run (hpkeCvSplitSteps₂₅ P h N Qd Qc) (hpkeCvG₂₅ P N Qd Qc) =
      some (hpkeCvG₂₆ P N Qd Qc) :=
  Seq.run_of_mapSig_eq _ _ (hpkeCvSplitSteps₂₅_mapsTo P N Qd Qc h) hpkeCvSplitSteps₂₅_run rfl rfl

include h in
/-- **Game 24 realizes game 25** at bound `0`, at every instance of the primitives satisfying
the split laws (`Seq.sound_typed`). -/
theorem hpkeCv_indist_G24_G25 (ρ : ParamVal) :
    Indist ((hpkeCvG₂₄ P N Qd Qc).game ρ (hpkeCvEnc P N Qd Qc)).sys
      ((hpkeCvG₂₅ P N Qd Qc).game ρ (hpkeCvEnc P N Qd Qc)).sys fun _ _ => 0 :=
  hpkeCv_indist_G24_G25_of_run P N Qd Qc h ρ (hpkeCvSplitSteps₂₄_run_all P N Qd Qc h)

include h in
/-- **Game 25 realizes game 26** at bound `0`, at every instance of the primitives satisfying
the split laws (`Seq.sound_typed`). -/
theorem hpkeCv_indist_G25_G26 (ρ : ParamVal) :
    Indist ((hpkeCvG₂₅ P N Qd Qc).game ρ (hpkeCvEnc P N Qd Qc)).sys
      ((hpkeCvG₂₆ P N Qd Qc).game ρ (hpkeCvEnc P N Qd Qc)).sys fun _ _ => 0 :=
  hpkeCv_indist_G25_G26_of_run P N Qd Qc h ρ (hpkeCvSplitSteps₂₅_run_all P N Qd Qc h)

/-! ## The composite from game 23 to game 26 -/

include h in
/-- **Game 23 realizes game 26** at bound `0`, at every instance of the primitives satisfying the
split laws and of the replication bounds: instructions 23, 24 and 25 of the trace. -/
theorem hpkeCv_indist_G23_G26 (ρ : ParamVal) :
    Indist ((hpkeCvG₂₃ P N Qd Qc).game ρ (hpkeCvEnc P N Qd Qc)).sys
      ((hpkeCvG₂₆ P N Qd Qc).game ρ (hpkeCvEnc P N Qd Qc)).sys fun _ _ => 0 :=
  (((hpkeCv_indist_G23_G24 P N Qd Qc ρ).trans (hpkeCv_indist_G24_G25 P N Qd Qc h ρ)).trans
    (hpkeCv_indist_G25_G26 P N Qd Qc h ρ)).mono fun _ _ => by simp

end CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase

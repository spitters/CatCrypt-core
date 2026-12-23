/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.SigMapPass
public import CatCryptCore.GameLang.FDHChain
public import CatCryptCore.GameLang.Hop
public import CatCryptCore.GameLang.SeqSized

/-!
# FDH: the accepted step lists at every instance

The checker accepts the step lists of the FDH trace at the closed instance of the primitives,
evaluated by the kernel (`fdhCvSteps₉_run` and the others of the trace import). The games and the
step lists at an instance of the primitives and of the numbers of queries are the images of those
at the closed instance along the signature map `fdhCvSigMap`, and each step of the lists commutes
with that map (`Step.MapsTo`), so each list is accepted at every instance (`Seq.run_of_mapSig_eq`).
The soundness of the checker then relates the games with bound `0`.

## Main results

* `fdhCvSteps₂_run_all`, `fdhCvSteps₉_run_all`, `fdhCvSteps₁₁_run_all`, `fdhCvSteps₁₂_run_all`,
  `fdhCvSteps₁₄_run_all`, `fdhCvSteps₁₅_run_all`, `fdhCvSteps₁₇_run_all`,
  `fdhCvSeq₁₁_₁₃_run_all`, `fdhCvSeq₁₄_₁₆_run_all` — the step lists accepted at every instance.
* `fdhCvG₉_indist_G₁₀` — `remove assignments of findcond`.
* `fdhCvG₁₁_indist_G₁₃` — `move all binders` and `remove assignments of binder pk`.
* `fdhCvG₁₄_indist_G₁₆` — `expand` and `remove assignments of findcond`.
* `fdhCvG₁₇_indist_G₁₈` — `SA rename` and `remove assignments of findcond`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

/-- `moveDownE` keeps the argument bounds of an encoding. -/
theorem ExportEnc.argsSized_moveDownE {S : CvSig} {I : CvIface} {enc : ExportEnc S I}
    {G G' : Game S I} {xs : List Var} (hS : enc.ArgsSized G) (h : moveDownE xs G = some G') :
    enc.ArgsSized G' := by
  unfold moveDownE moveDown at h
  split_ifs at h
  · simp at h
  · simp only [Option.bind_some] at h
    rw [dropDead_eq h]
    exact ExportEnc.argsSized_mapBody _ (ExportEnc.argsSized_mapBody _ hS)

end CatCrypt.GameLang

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

/-- The identity on type codes, function symbols, events and tables, as a map from the signature of
an instance to that of the closed instance. -/
def fdhCvSigMapInv : CvSig.Map (fdhCvSig P) (fdhCvSig fdhCvPrims₀) where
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
  tblTy_tbl t := t.elim

/-- The map of oracle names from the interface of the closed instance. -/
abbrev fdhCvOrcMap (qH qS : ℕ) :
    (fdhCvIface fdhCvPrims₀ 0 0).Orc → (fdhCvIface P qH qS).Orc := fun o : FdhCvOrc => o

/-- The signature map from the closed instance is injective on games. -/
theorem fdhCvSigMap_injective (qH qS : ℕ) :
    Function.Injective (Pkg.mapSig (fdhCvSigMap P) (ImpSig.Map.empty _) (fdhCvOrcMap P qH qS) :
      Game (fdhCvSig fdhCvPrims₀) (fdhCvIface fdhCvPrims₀ 0 0) →
        Game (fdhCvSig P) (fdhCvIface P qH qS)) :=
  Pkg.mapSig_injective_of_leftInv _ _ _ (m₂ := fdhCvSigMapInv P)
    (mi₂ := ImpSig.Map.empty _) (mo₂ := fun o : FdhCvOrc => o)
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun q => q.elim⟩ fun _ => rfl

/-- The rule set of the `simplify` steps at an instance is the image of that at the closed
instance. -/
theorem fdhCvRules_mapRel :
    RuleSet.MapRel (fdhCvSigMap P) (fdhCvRules fdhCvPrims₀) (fdhCvRules P) :=
  ⟨.nil, rfl⟩

/-! ## The step lists at every instance -/

/-- The steps of game 2 at an instance are the images of those at the closed instance. -/
theorem fdhCvSteps₂_mapsTo (qH qS : ℕ) :
    List.Forall₂ (Step.MapsTo (fdhCvSigMap P) (fdhCvOrcMap P qH qS))
      (fdhCvSteps₂ fdhCvPrims₀ 0 0) (fdhCvSteps₂ P qH qS) :=
  .cons (Step.mapsTo_simplify _ _ (fdhCvSigMap_injective P qH qS) (fdhCvRules_mapRel P) {})
    (.cons (Step.mapsTo_exactHop _ _ rfl) .nil)

/-- The steps of game 9 at an instance are the images of those at the closed instance. -/
theorem fdhCvSteps₉_mapsTo (qH qS : ℕ) :
    List.Forall₂ (Step.MapsTo (fdhCvSigMap P) (fdhCvOrcMap P qH qS))
      (fdhCvSteps₉ fdhCvPrims₀ 0 0) (fdhCvSteps₉ P qH qS) :=
  .cons (Step.mapsTo_inlineLocal _ _ 12) (.cons (Step.mapsTo_inlineLocal _ _ 14)
    (.cons (Step.mapsTo_exactHop _ _ rfl) .nil))

/-- The steps of game 11 at an instance are the images of those at the closed instance. -/
theorem fdhCvSteps₁₁_mapsTo (qH qS : ℕ) :
    List.Forall₂ (Step.MapsTo (fdhCvSigMap P) (fdhCvOrcMap P qH qS))
      (fdhCvSteps₁₁ fdhCvPrims₀ 0 0) (fdhCvSteps₁₁ P qH qS) :=
  .cons (Step.mapsTo_moveDownE _ _ (fdhCvSigMap_injective P qH qS) [18])
    (.cons (Step.mapsTo_exactHop _ _ rfl) .nil)

/-- The steps of game 12 at an instance are the images of those at the closed instance. -/
theorem fdhCvSteps₁₂_mapsTo (qH qS : ℕ) :
    List.Forall₂ (Step.MapsTo (fdhCvSigMap P) (fdhCvOrcMap P qH qS))
      (fdhCvSteps₁₂ fdhCvPrims₀ 0 0) (fdhCvSteps₁₂ P qH qS) :=
  .cons (Step.mapsTo_inlineLocal _ _ 8) (.cons (Step.mapsTo_exactHop _ _ rfl) .nil)

/-- The steps of game 14 at an instance are the images of those at the closed instance. -/
theorem fdhCvSteps₁₄_mapsTo (qH qS : ℕ) :
    List.Forall₂ (Step.MapsTo (fdhCvSigMap P) (fdhCvOrcMap P qH qS))
      (fdhCvSteps₁₄ fdhCvPrims₀ 0 0) (fdhCvSteps₁₄ P qH qS) :=
  .cons (Step.mapsTo_simplify _ _ (fdhCvSigMap_injective P qH qS) (fdhCvRules_mapRel P) {})
    (.cons (Step.mapsTo_exactHop _ _ rfl) .nil)

/-- The steps of game 15 at an instance are the images of those at the closed instance. -/
theorem fdhCvSteps₁₅_mapsTo (qH qS : ℕ) :
    List.Forall₂ (Step.MapsTo (fdhCvSigMap P) (fdhCvOrcMap P qH qS))
      (fdhCvSteps₁₅ fdhCvPrims₀ 0 0) (fdhCvSteps₁₅ P qH qS) :=
  .cons (Step.mapsTo_inlineLocal _ _ 26) (.cons (Step.mapsTo_inlineLocal _ _ 25)
    (.cons (Step.mapsTo_inlineLocal _ _ 23) (.cons (Step.mapsTo_exactHop _ _ rfl) .nil)))

/-- The steps of game 17 at an instance are the images of those at the closed instance. -/
theorem fdhCvSteps₁₇_mapsTo (qH qS : ℕ) :
    List.Forall₂ (Step.MapsTo (fdhCvSigMap P) (fdhCvOrcMap P qH qS))
      (fdhCvSteps₁₇ fdhCvPrims₀ 0 0) (fdhCvSteps₁₇ P qH qS) :=
  .cons (Step.mapsTo_inlineLocal _ _ 24) (.cons (Step.mapsTo_exactHop _ _ rfl) .nil)

/-- **The checker accepts `expand`** from game 2 to game 3 at every instance. -/
theorem fdhCvSteps₂_run_all (qH qS : ℕ) :
    Seq.run (fdhCvSteps₂ P qH qS) (fdhCvG₂ P qH qS) = some (fdhCvG₃ P qH qS) :=
  Seq.run_of_mapSig_eq _ _ (fdhCvSteps₂_mapsTo P qH qS) fdhCvSteps₂_run rfl rfl

/-- **The checker accepts `remove assignments of findcond`** from game 9 to game 10 at every
instance. -/
theorem fdhCvSteps₉_run_all (qH qS : ℕ) :
    Seq.run (fdhCvSteps₉ P qH qS) (fdhCvG₉ P qH qS) = some (fdhCvG₁₀ P qH qS) :=
  Seq.run_of_mapSig_eq _ _ (fdhCvSteps₉_mapsTo P qH qS) fdhCvSteps₉_run rfl rfl

/-- **The checker accepts `move all binders`** from game 11 to game 12 at every instance. -/
theorem fdhCvSteps₁₁_run_all (qH qS : ℕ) :
    Seq.run (fdhCvSteps₁₁ P qH qS) (fdhCvG₁₁ P qH qS) = some (fdhCvG₁₂ P qH qS) :=
  Seq.run_of_mapSig_eq _ _ (fdhCvSteps₁₁_mapsTo P qH qS) fdhCvSteps₁₁_run rfl rfl

/-- **The checker accepts `remove assignments of binder pk`** from game 12 to game 13 at every
instance. -/
theorem fdhCvSteps₁₂_run_all (qH qS : ℕ) :
    Seq.run (fdhCvSteps₁₂ P qH qS) (fdhCvG₁₂ P qH qS) = some (fdhCvG₁₃ P qH qS) :=
  Seq.run_of_mapSig_eq _ _ (fdhCvSteps₁₂_mapsTo P qH qS) fdhCvSteps₁₂_run rfl rfl

/-- **The checker accepts `expand`** from game 14 to game 15 at every instance. -/
theorem fdhCvSteps₁₄_run_all (qH qS : ℕ) :
    Seq.run (fdhCvSteps₁₄ P qH qS) (fdhCvG₁₄ P qH qS) = some (fdhCvG₁₅ P qH qS) :=
  Seq.run_of_mapSig_eq _ _ (fdhCvSteps₁₄_mapsTo P qH qS) fdhCvSteps₁₄_run rfl rfl

/-- **The checker accepts `remove assignments of findcond`** from game 15 to game 16 at every
instance. -/
theorem fdhCvSteps₁₅_run_all (qH qS : ℕ) :
    Seq.run (fdhCvSteps₁₅ P qH qS) (fdhCvG₁₅ P qH qS) = some (fdhCvG₁₆ P qH qS) :=
  Seq.run_of_mapSig_eq _ _ (fdhCvSteps₁₅_mapsTo P qH qS) fdhCvSteps₁₅_run rfl rfl

/-- **The checker accepts `SA rename new without array accesses and remove assignments of
findcond`** from game 17 to game 18 at every instance. -/
theorem fdhCvSteps₁₇_run_all (qH qS : ℕ) :
    Seq.run (fdhCvSteps₁₇ P qH qS) (fdhCvG₁₇ P qH qS) = some (fdhCvG₁₈ P qH qS) :=
  Seq.run_of_mapSig_eq _ _ (fdhCvSteps₁₇_mapsTo P qH qS) fdhCvSteps₁₇_run rfl rfl

/-- **The checker accepts the steps from game 11 to game 13** at every instance. -/
theorem fdhCvSeq₁₁_₁₃_run_all (qH qS : ℕ) :
    Seq.run (fdhCvSeq₁₁_₁₃ P qH qS) (fdhCvG₁₁ P qH qS) = some (fdhCvG₁₃ P qH qS) := by
  rw [fdhCvSeq₁₁_₁₃, Seq.run_append, fdhCvSteps₁₁_run_all, Option.bind_some,
    fdhCvSteps₁₂_run_all]

/-- **The checker accepts the steps from game 14 to game 16** at every instance. -/
theorem fdhCvSeq₁₄_₁₆_run_all (qH qS : ℕ) :
    Seq.run (fdhCvSeq₁₄_₁₆ P qH qS) (fdhCvG₁₄ P qH qS) = some (fdhCvG₁₆ P qH qS) := by
  rw [fdhCvSeq₁₄_₁₆, Seq.run_append, fdhCvSteps₁₄_run_all, Option.bind_some,
    fdhCvSteps₁₅_run_all]

/-! ## The games related at every instance -/

/-- A well-formed game and the game a sequence of exact steps returns realize each other with
bound `0`, under the hypotheses of the steps. -/
theorem fdhCv_indist_of_run (qH qS : ℕ) (ρ : ParamVal)
    {ss : List (Step (fdhCvSig P) (fdhCvIface P qH qS))} (hx : ∀ st ∈ ss, st.isExact = true)
    {G G' : Game (fdhCvSig P) (fdhCvIface P qH qS)} (hG : G.wfB = true)
    (h : Seq.run ss G = some G') (hH : Seq.Hyp ρ (fdhCvEnc P qH qS) ss G) :
    Indist (G.game ρ (fdhCvEnc P qH qS)).sys (G'.game ρ (fdhCvEnc P qH qS)).sys
      fun _ _ => 0 := by
  have hs := Seq.sound ρ (fdhCvEnc P qH qS) ss (Pkg.wfB_sound _ hG) hH h
  rwa [Seq.bound_eq_zero ρ _ hx] at hs

/-- The encodings of the interface give each declaration of game 9 its arguments. -/
theorem fdhCvG₉_argsSized (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsSized (fdhCvG₉ P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₉, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- The encodings of the interface give each declaration of game 10 its arguments. -/
theorem fdhCvG₁₀_argsSized (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsSized (fdhCvG₁₀ P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₁₀, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- The encodings of the interface give each declaration of game 11 its arguments. -/
theorem fdhCvG₁₁_argsSized (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsSized (fdhCvG₁₁ P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₁₁, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- The encodings of the interface give each declaration of game 12 its arguments. -/
theorem fdhCvG₁₂_argsSized (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsSized (fdhCvG₁₂ P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₁₂, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- The encodings of the interface give each declaration of game 13 its arguments. -/
theorem fdhCvG₁₃_argsSized (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsSized (fdhCvG₁₃ P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₁₃, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- The encodings of the interface give each declaration of game 14 its arguments. -/
theorem fdhCvG₁₄_argsSized (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsSized (fdhCvG₁₄ P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₁₄, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- The encodings of the interface give each declaration of game 15 its arguments. -/
theorem fdhCvG₁₅_argsSized (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsSized (fdhCvG₁₅ P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₁₅, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- The encodings of the interface give each declaration of game 16 its arguments. -/
theorem fdhCvG₁₆_argsSized (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsSized (fdhCvG₁₆ P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₁₆, fdhCvG₁₆With, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- The encodings of the interface give each declaration of game 17 its arguments. -/
theorem fdhCvG₁₇_argsSized (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsSized (fdhCvG₁₇ P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₁₇, fdhCvG₁₆With, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- The encodings of the interface give each declaration of game 18 its arguments. -/
theorem fdhCvG₁₈_argsSized (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsSized (fdhCvG₁₈ P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₁₈, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- **Games 9 and 10 of the FDH trace realize each other with bound `0`** at every instance:
CryptoVerif's `remove assignments of findcond`, the steps `fdhCvSteps₉` of the checker
(`fdhCvSteps₉_run_all`). -/
theorem fdhCvG₉_indist_G₁₀ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₉ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁₀ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have hS := fdhCvG₉_argsSized P qH qS
  refine fdhCv_indist_of_run P qH qS ρ (by simp [fdhCvSteps₉, Step.isExact])
    (fdhCvG₉_wfB P qH qS) (fdhCvSteps₉_run_all P qH qS) ⟨hS, fun G₁ h₁ => ?_⟩
  have hS₁ := Step.argsSized_run rfl hS h₁
  exact ⟨hS₁, fun G₂ h₂ =>
    ⟨⟨Step.argsSized_run rfl hS₁ h₂, fdhCvG₁₀_argsSized P qH qS⟩, fun _ _ => trivial⟩⟩

/-- **Games 11 and 13 of the FDH trace realize each other with bound `0`** at every instance:
CryptoVerif's `move all binders` and `remove assignments of binder pk`, the steps `fdhCvSteps₁₁`
and `fdhCvSteps₁₂` of the checker (`fdhCvSteps₁₁_run_all`, `fdhCvSteps₁₂_run_all`). -/
theorem fdhCvG₁₁_indist_G₁₃ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₁₁ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁₃ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have hS := fdhCvG₁₁_argsSized P qH qS
  have h₁ := fdhCv_indist_of_run P qH qS ρ (by simp [fdhCvSteps₁₁, Step.isExact])
    (fdhCvG₁₁_wfB P qH qS) (fdhCvSteps₁₁_run_all P qH qS) ⟨hS, fun G₁ h₁ =>
      ⟨⟨ExportEnc.argsSized_moveDownE hS (Step.run_eq_some h₁).1,
        fdhCvG₁₂_argsSized P qH qS⟩, fun _ _ => trivial⟩⟩
  have hS₂ := fdhCvG₁₂_argsSized P qH qS
  have h₂ := fdhCv_indist_of_run P qH qS ρ (by simp [fdhCvSteps₁₂, Step.isExact])
    (fdhCvG₁₂_wfB P qH qS) (fdhCvSteps₁₂_run_all P qH qS) ⟨hS₂, fun G₁ h₁ =>
      ⟨⟨Step.argsSized_run rfl hS₂ h₁, fdhCvG₁₃_argsSized P qH qS⟩, fun _ _ => trivial⟩⟩
  simpa using h₁.trans h₂

/-- **Games 14 and 16 of the FDH trace realize each other with bound `0`** at every instance:
CryptoVerif's `expand` and `remove assignments of findcond`, the steps `fdhCvSteps₁₄` and
`fdhCvSteps₁₅` of the checker (`fdhCvSteps₁₄_run_all`, `fdhCvSteps₁₅_run_all`). -/
theorem fdhCvG₁₄_indist_G₁₆ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₁₄ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁₆ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have hS := fdhCvG₁₄_argsSized P qH qS
  have h₁ := fdhCv_indist_of_run P qH qS ρ (by simp [fdhCvSteps₁₄, Step.isExact])
    (fdhCvG₁₄_wfB P qH qS) (fdhCvSteps₁₄_run_all P qH qS) ⟨trivial, fun G₁ h₁ =>
      ⟨⟨Step.argsSized_run rfl hS h₁, fdhCvG₁₅_argsSized P qH qS⟩, fun _ _ => trivial⟩⟩
  have hS₂ := fdhCvG₁₅_argsSized P qH qS
  have h₂ := fdhCv_indist_of_run P qH qS ρ (by simp [fdhCvSteps₁₅, Step.isExact])
    (fdhCvG₁₅_wfB P qH qS) (fdhCvSteps₁₅_run_all P qH qS) ⟨hS₂, fun G₁ h₁ => by
      have hS₃ := Step.argsSized_run rfl hS₂ h₁
      exact ⟨hS₃, fun G₂ h₂ => by
        have hS₄ := Step.argsSized_run rfl hS₃ h₂
        exact ⟨hS₄, fun G₃ h₃ =>
          ⟨⟨Step.argsSized_run rfl hS₄ h₃, fdhCvG₁₆_argsSized P qH qS⟩, fun _ _ => trivial⟩⟩⟩⟩
  simpa using h₁.trans h₂

/-- **Games 17 and 18 of the FDH trace realize each other with bound `0`** at every instance:
CryptoVerif's `SA rename new without array accesses and remove assignments of findcond`, the
steps `fdhCvSteps₁₇` of the checker (`fdhCvSteps₁₇_run_all`). -/
theorem fdhCvG₁₇_indist_G₁₈ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₁₇ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁₈ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have hS := fdhCvG₁₇_argsSized P qH qS
  exact fdhCv_indist_of_run P qH qS ρ (by simp [fdhCvSteps₁₇, Step.isExact])
    (fdhCvG₁₇_wfB P qH qS) (fdhCvSteps₁₇_run_all P qH qS) ⟨hS, fun G₁ h₁ =>
      ⟨⟨Step.argsSized_run rfl hS h₁, fdhCvG₁₈_argsSized P qH qS⟩, fun _ _ => trivial⟩⟩

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

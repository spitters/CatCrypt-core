/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.OverImports
public import CatCryptCore.GameLang.Pass.Local

/-!
# `inlineLocal` and `useVar` over imports

Local inlining (`inlineLocal`, the reads of a call-local variable `x` defined by `x <- M`
replaced by `M` and its definitions removed) and the use of a variable (`useVar`, the occurrences
of `M` after `x <- M` replaced by `x`) are sound over every keyed game of the imports.

The side condition of `inlineLocal` on a body (`Body.ilB`) refuses a call of an imported
operation, so the bodies it changes run no query; their simulation against every oracle
(`Body.simOver_il`) is that of the game pass (core `GameLang/Pass/Local.lean`), and the realization
is `Pkg.realizes_sysOver_mapBody`. `useVar` is checked by two runs of `inlineLocal` that give the
same package, so its soundness over imports is that of `inlineLocal` twice.

## Main results

* `Body.simOver_il`, `Branches.simOver_il` — the simulation of `inlineLocal` against an oracle.
* `inlineLocal_sound_over`, `useVar_sound_over` — soundness over every keyed game of the imports.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

section SimIlOver

variable (ρ : ParamVal) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) {x : Var} {M : Exp S}
  {cur : List RepIdx} {ι : IdxEnv}

mutual

/-- **Simulation of `inlineLocal` in a body.** Under the invariant of `x`, a run of a body
passing `Body.locB [x]` and `Body.ilB` and the run of the body with `M` substituted for `x` from
the memory with `x` erased agree on the outcome, the events and the memory with `x` erased. -/
theorem Body.simOver_il (hMx : M.occurs x = false) (hcur : cur.map ι.get = ι.vals) :
    ∀ (b : Body S Imp) (L : List Var) (act : Bool) (ML : Mem S)
      (e : List (S.EvName × List (Val S))),
    b.locB [x] cur L = true → b.ilB x M act = true → IlInv x M ι act ML →
    SimOver ρ O (Mem.erase [x]) id (b.lower ρ ι) ((b.rmA x M).lower ρ ι) (ML, e) (ML.erase [x], e)
  | .ret ms _, L, act, ML, e, hl, hk, hinv =>
    simOver_read (Exp.evalList_il' hMx hcur hinv L ms hl hk) (simOver_pure _ rfl rfl)
  | .yield, _, _, _, _, _, _, _ => simOver_pure _ rfl rfl
  | .abort _, _, _, _, _, _, _, _ => simOver_event (simOver_pure _ rfl rfl)
  | .sample y t k, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB] at hl
    simp only [Body.ilB, Bool.and_eq_true, bne_iff_ne, ne_eq] at hk
    refine simOver_sample fun v _ => simOver_write ?_
    rw [← Mem.erase_write [x] ι.vals _ ML (by simpa using hk.1)]
    exact Body.simOver_il hMx hcur k (y :: L) _ _ e hl hk.2
      (hinv.write _ _ (by simpa using hk.1) fun ha => by simp_all)
  | .assign y m k, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    by_cases hy : y = x
    · simp only [Body.ilB, hy, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨hm, hk⟩ := hk
      have hT : Body.rmA x M (.assign y m k) = k.rmA x M := by simp [Body.rmA, hy]
      rw [hT]
      refine simOver_readL (simOver_writeL ?_)
      rw [hy, hm]
      rw [hy] at hl
      rw [← Mem.erase_write_of_mem [x] ι.vals
        [(x, (Exp.evalList (ML.env ι) [M]).headD S.dfltVal)] ML (by simp)]
      exact Body.simOver_il hMx hcur k (x :: L) true _ e hl.2 hk
        (IlInv.write_x hMx ML _ (by simp [Exp.evalList]))
    · have hT : Body.rmA x M (.assign y m k) =
          .assign y (m.subst (raSubst x M) .idx) (k.rmA x M) := by simp [Body.rmA, hy]
      rw [hT]
      simp only [Body.ilB, hy, ↓reduceIte, Bool.and_eq_true] at hk
      refine simOver_read (Exp.evalList_il' hMx hcur hinv L [m] (by simp [Exp.locOkList, hl.1])
        (Exp.ilOkList_singleton hk.1)) (simOver_write ?_)
      rw [← Mem.erase_write [x] ι.vals _ ML (by simpa using hy)]
      exact Body.simOver_il hMx hcur k (y :: L) _ _ e hl.2 hk.2
        (hinv.write _ _ (by simpa using hy) fun ha => by simp_all)
  | .letPat p m k₁ k₂, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    simp only [Body.ilB, Bool.and_eq_true, Bool.not_eq_true'] at hk
    obtain ⟨⟨⟨⟨hpo, hpv⟩, hm⟩, hk₁⟩, hk₂⟩ := hk
    refine simOver_read (Exp.evalList_il' hMx hcur hinv L [m] (by simp [Exp.locOkList, hl.1.1.1])
      (Exp.ilOkList_singleton hm)) ?_
    refine simOver_matchPat ?_ ?_
    · refine Pat.matchIn_congr (e := (ML.erase [x]).env ι) (e' := ML.env ι) rfl rfl p _
        fun y hy => Mem.env_congr ι (Mem.erase_arr_of_not_mem [x] ML y ?_)
      simp only [List.mem_singleton]
      rintro rfl
      rw [hpo] at hy
      cases hy
    · dsimp only
      split
      · rename_i bs hbs
        have hb : ∀ b ∈ bs, b.1 ∈ p.vars := fun b hb =>
          Pat.matchIn_vars _ p _ bs hbs ▸ List.mem_map_of_mem hb
        have hbx : ∀ b ∈ bs, b.1 ≠ x := fun b hb' h => by
          have := hb b hb'
          rw [h] at this
          simp [this] at hpv
        refine simOver_write ?_
        rw [← Mem.erase_write [x] ι.vals bs ML fun b hb' => by simpa using hbx b hb']
        refine Body.simOver_il hMx hcur k₁ L _ _ e hl.1.2 hk₁ (hinv.write _ _ hbx fun ha => ?_)
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at ha
        exact ⟨ha.1, fun b hb' => ha.2 _ (hb b hb')⟩
      · exact Body.simOver_il hMx hcur k₂ L act _ e hl.2 hk₂ hinv
  | .setCell c m k, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    simp only [Body.ilB, Bool.and_eq_true] at hk
    refine simOver_read (Exp.evalList_il' hMx hcur hinv L [m] (by simp [Exp.locOkList, hl.1])
      (Exp.ilOkList_singleton hk.1)) (simOver_setCell ?_)
    exact Body.simOver_il hMx hcur k L _ _ e hl.2 hk.2 (hinv.setCell _ _ fun ha => by simp_all)
  | .ite c k₁ k₂, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    simp only [Body.ilB, Bool.and_eq_true] at hk
    refine simOver_read (Exp.evalList_il' hMx hcur hinv L [c] (by simp [Exp.locOkList, hl.1.1])
      (Exp.ilOkList_singleton hk.1.1)) ?_
    split
    · exact Body.simOver_il hMx hcur k₁ L act _ e hl.1.2 hk.1.2 hinv
    · exact Body.simOver_il hMx hcur k₂ L act _ e hl.2 hk.2 hinv
  | .find bs k, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    simp only [Body.ilB, Bool.and_eq_true] at hk
    obtain ⟨⟨hra, hbs⟩, hk⟩ := hk
    have hq := Branches.raOk_query x M bs hra
    refine simOver_find ?_ fun r _ => ?_
    · change (Branches.rmA x M bs).query.dist ρ (ML.erase [x]) ι = bs.query.dist ρ ML ι
      rw [Branches.query_rmA]
      exact FindQ.dist_congr (Mem.erase_agree [x] ML) ρ bs.query ι fun br hbr y hy => by
        simpa using (hq br hbr).1 y hy
    · cases r with
      | none => exact Body.simOver_il hMx hcur k L act _ e hl.2 hk hinv
      | some jv =>
        dsimp only
        have hv : (Branches.rmA x M bs).vars jv.1 = bs.vars jv.1 := by
          unfold Branches.vars
          rw [Branches.query_rmA]
        rw [hv]
        have hbx : ∀ b ∈ findBind (S := S) (bs.vars jv.1) jv.2, b.1 ≠ x := fun b hb => by
          obtain ⟨u, hu, hbu⟩ := mem_findBind hb
          rw [hbu]
          exact Branches.raOk_vars x M bs hra _ u hu
        refine simOver_write ?_
        rw [← Mem.erase_write [x] ι.vals _ ML fun b hb' => by simpa using hbx b hb']
        refine Branches.simOver_il hMx hcur bs jv.1 L _ _ e hl.1 hbs
          (hinv.write _ _ hbx fun ha => ?_)
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at ha
        refine ⟨ha.1, fun b hb => ?_⟩
        obtain ⟨u, hu, hbu⟩ := mem_findBind hb
        obtain ⟨br, hbr, hub⟩ := Branches.mem_vars_query bs _ u hu
        rw [hbu]
        exact ha.2 br hbr u hub
  | .event _ ms k, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    simp only [Body.ilB, Bool.and_eq_true] at hk
    exact simOver_read (Exp.evalList_il' hMx hcur hinv L ms hl.1 hk.1)
      (simOver_event (Body.simOver_il hMx hcur k L act _ _ hl.2 hk.2 hinv))
  | .insert _ ms k, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    simp only [Body.ilB, Bool.and_eq_true] at hk
    exact simOver_read (Exp.evalList_il' hMx hcur hinv L ms hl.1 hk.1)
      (simOver_insert (Body.simOver_il hMx hcur k L act _ _ hl.2 hk.2 hinv))
  | .get t ps c k₁ k₂, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    simp only [Body.ilB, Bool.and_eq_true, Bool.not_eq_true'] at hk
    obtain ⟨⟨⟨⟨hpo, hpv⟩, hco⟩, hk₁⟩, hk₂⟩ := hk
    refine simOver_get ?_ fun r hr => ?_
    · refine getDist_congr (Mem.erase_agree [x] ML) ι t ps c fun y hy => ?_
      simp only [List.mem_singleton]
      rintro rfl
      simp [hpo, hco] at hy
    · cases r with
      | none => exact Body.simOver_il hMx hcur k₂ L act _ e hl.2 hk₂ hinv
      | some bs =>
        dsimp only
        obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ hr
        have hvs := Pat.matchList_vars _ ps ent bs hm
        have hb : ∀ b ∈ bs, b.1 ∈ Pat.varsList ps := fun b hb =>
          hvs ▸ List.mem_map_of_mem hb
        have hbx : ∀ b ∈ bs, b.1 ≠ x := fun b hb' h => by
          have := hb b hb'
          rw [h] at this
          simp [this] at hpv
        refine simOver_write ?_
        rw [← Mem.erase_write [x] ι.vals bs ML fun b hb' => by simpa using hbx b hb']
        refine Body.simOver_il hMx hcur k₁ L _ _ e hl.1.2 hk₁ (hinv.write _ _ hbx fun ha => ?_)
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at ha
        exact ⟨ha.1, fun b hb' => ha.2 _ (hb b hb')⟩
  | .call .., _, _, _, _, _, hk, _ => by simp [Body.ilB] at hk
  | .hybrid i n b₁ b₀, L, act, ML, e, hl, hk, hinv => by
    simp only [Body.locB, Bool.and_eq_true] at hl
    simp only [Body.ilB, Bool.and_eq_true] at hk
    change SimOver ρ O _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    split
    · exact Body.simOver_il hMx hcur b₁ L act _ e hl.1 hk.1 hinv
    · exact Body.simOver_il hMx hcur b₀ L act _ e hl.2 hk.2 hinv

/-- **Simulation of `inlineLocal` in the branches of a `find`.** -/
theorem Branches.simOver_il (hMx : M.occurs x = false) (hcur : cur.map ι.get = ι.vals) :
    ∀ (bs : Branches S Imp) (j : ℕ) (L : List Var) (act : Bool) (ML : Mem S)
      (e : List (S.EvName × List (Val S))),
    Branches.locB [x] cur L bs = true → Branches.ilB x M act bs = true → IlInv x M ι act ML →
    SimOver ρ O (Mem.erase [x]) id (Branches.lowerAt ρ ι bs j)
      (Branches.lowerAt ρ ι (Branches.rmA x M bs) j) (ML, e) (ML.erase [x], e)
  | .nil, _, _, _, _, _, _, _, _ => simOver_pure _ rfl rfl
  | .cons _ _ _ k _, 0, L, act, ML, e, hl, hk, hinv => by
    simp only [Branches.locB, Bool.and_eq_true] at hl
    simp only [Branches.ilB, Bool.and_eq_true] at hk
    exact Body.simOver_il hMx hcur k _ act ML e hl.1.2 hk.1 hinv
  | .cons _ _ _ _ rest, j + 1, L, act, ML, e, hl, hk, hinv => by
    simp only [Branches.locB, Bool.and_eq_true] at hl
    simp only [Branches.ilB, Bool.and_eq_true] at hk
    exact Branches.simOver_il hMx hcur rest j L act ML e hl.2 hk.2 hinv

end
end SimIlOver

section InlineOver

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Soundness of `inlineLocal` over imports.** A package whose imported operations answer with
as many values as their result types, and the package `inlineLocal x` returns, realize each other
at distance `0` over every keyed game `K` of the imports. -/
theorem inlineLocal_sound_over {P P' : Pkg S Imp I} (x : Var) (hImp : Imp.WellSized)
    (henc : enc.ArgsSized P) (h : inlineLocal x P = some P') (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  unfold inlineLocal at h
  split at h
  · cases h
  rename_i M _
  split_ifs at h with hc
  cases h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨hMx, hi⟩, hw⟩, hl⟩, hall⟩ := hc
  have hP := P.wfB_sound hw
  have hx' : ∀ y ∈ P.init.map Prod.fst, y ≠ x := by
    intro y hy
    obtain ⟨yt, hyt, rfl⟩ := List.mem_map.1 hy
    simpa using List.all_eq_true.1 hi yt hyt
  refine P.realizes_sysOver_mapBody ρ enc (Body.rmA x M) (Mem.erase [x]) P.DenInv
    P.denInv_initSt (P.initMem_erase [x]) ?_ ?_ K ?_
  · intro st _ o ĩ
    refine P.guardOk_erase ρ [x] (fun av o ĩ ι g hgd c hc y hy => ?_) _ _ o ĩ
    obtain ⟨xs, b, hg⟩ := Pkg.allDecl_guard? ρ _ P hall hgd
    simp only [ilDeclOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hg
    simp only [List.mem_singleton] at hy
    exact hy ▸ hg.2 c hc
  · exact fun st o i a r hst hr => Pkg.den_body_inv ρ hP hImp henc hst o i a r hr
  · intro k st o i a ι xs b hst hinst
    obtain ⟨g, hg⟩ := Pkg.allDecl_inst? ρ _ P hall hinst
    simp only [ilDeclOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at hg
    obtain ⟨-, hn, -, -⟩ := Pkg.inst?_entry ρ hP hst hinst
    have hloc := Pkg.locB_inst? ρ hl hst hinst
    have hcur := IdxEnv.map_get ι hn
    have hcall : ∀ (ML : Mem S) (e : List (S.EvName × List (Val S))),
        SimOver ρ (K.oracle k) (Mem.erase [x]) id
          (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a)))
            fun _ => b.lower ρ ι)
          (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a)))
            fun _ => (b.rmA x M).lower ρ ι) (ML, e) (ML.erase [x], e) := by
      intro ML e
      refine simOver_write ?_
      rw [← Mem.erase_write [x] ι.vals _ ML fun bv hbv => by
        have hm := (List.of_mem_zip hbv).1
        obtain ⟨xt, hxt, he⟩ := List.mem_map.1 hm
        simpa [← he] using hg.1.1 xt hxt]
      exact Body.simOver_il ρ (K.oracle k) hMx hcur b _ false _ e hloc hg.1.2 fun h => by cases h
    unfold Pkg.callProg
    cases hstarted : st.started
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold Pkg.initProg
      exact simOver_initFold (P.init.map Prod.fst) (fun _ _ => True) (post := fun _ _ => True)
        (Rel := fun ML MR => MR = ML.erase [x])
        (fun ML MR y v hy hr => by
          rw [hr, Mem.erase_write [x] [] _ ML (by simpa using hx' y hy)])
        (fun ML MR e hr _ => by
          rw [hr]
          exact hcall ML e)
        P.init st.mem (st.mem.erase [x]) [] (fun xt hxt => List.mem_map_of_mem hxt) rfl
        (Prog.safe_true _ _ _)
    · simp only [↓reduceIte]
      exact hcall st.mem []

/-- **Soundness of `useVar` over imports.** A package whose imported operations answer with as
many values as their result types, and the package `useVar x M` returns, realize each other at
distance `0` over every keyed game `K` of the imports. -/
theorem useVar_sound_over {P P' : Pkg S Imp I} (x : Var) (M : Exp S) (hImp : Imp.WellSized)
    (henc : enc.ArgsSized P) (h : useVar x M P = some P') (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  unfold useVar at h
  split_ifs at h with hc
  cases h
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at hc
  obtain ⟨⟨H, hH⟩, heq⟩ := hc
  rw [hH] at heq
  obtain ⟨M₁, rfl⟩ := inlineLocal_eq hH
  obtain ⟨M₂, hM₂⟩ := inlineLocal_eq heq
  have henc' : enc.ArgsSized (P.useV x M) :=
    ExportEnc.argsSized_of_mapBody (Body.rmA x M₂)
      (hM₂ ▸ ExportEnc.argsSized_mapBody _ henc)
  have h := (inlineLocal_sound_over ρ enc x hImp henc hH K).trans
    fun ζ => (inlineLocal_sound_over ρ enc x hImp henc' heq K ζ).symm
  simpa using h

end InlineOver

end CatCrypt.GameLang

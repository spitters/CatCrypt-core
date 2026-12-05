/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Erase
public import CatCryptCore.GameLang.Pass.ExactOver

/-!
# Erasure of call-local variables over imports

The system over a keyed game `K` of the imports of a package that erases the arrays of a list of
variables `X` at the end of each activation (`Pkg.sysOverE`), the twin over imports of the game
`Pkg.gameE` (core `Pass/Erase.lean`). It is the lazy keying of a keyed system over the seeds of
the tree of the package (`Pkg.eraseKSys`), whose step is the activation over `K`
(`Pkg.actDistK`) followed by the erasure of `X`.

When every variable of `X` is call-local (`Pkg.locB`) and read by no guard, a package over `K`
and its erased system realize each other at distance `0` (`erase_sound_over`). Two erased
systems, the second of the package with its bodies mapped, realize each other when the call
programs simulate each other against the oracles of `K` (`Pkg.realizes_sysOverE`,
`Pkg.realizes_sysOverE_same`), so passes whose packages differ only in call-local variables are
compared through the erased systems (`realizes_of_sysOverE`). The removal of unread binders
(`dropDead`) and CryptoVerif's `move` with that removal (`moveDownE`) are sound over imports.

## Main definitions

* `Pkg.eraseKSys`, `Pkg.sysOverE` — the system over a keyed game erasing `X` at the end of each
  activation.

## Main results

* `Pkg.realizes_sysOver_sysOverE_nil` — a package over `K` and its system erasing no variable.
* `Pkg.actDistK_mapBody_erase` — coupled activations with an erasure on each side.
* `Pkg.realizes_sysOverE` — two erased systems related by a map of memories under which the call
  programs simulate each other against the oracles of `K`.
* `Body.simOver_loc` — a run of a body from a memory and from the memory with `X` erased, against
  an oracle.
* `erase_sound_over` — a package with `X` call-local and its erased system over `K`.
* `Pkg.realizes_sysOverE_same`, `realizes_of_sysOverE` — a body transformation simulated from
  equal states in the erased systems, and the comparison of two packages through them.
* `Body.simOver_dropD`, `dropDead_sound_over`, `moveDownE_sound_over` — soundness over imports of
  the removal of unread binders and of `moveDownE`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## The erased system over imports -/

section EraseOver

variable (ρ : ParamVal) (enc : ExportEnc S I) (K : KeyedGame Imp.Q Imp.A)

/-- The keyed system of a package whose memory has the arrays of `X` erased at the end of each
activation: states are a seed, a memory and a state of `K`. -/
noncomputable def Pkg.eraseKSys (P : Pkg S Imp I) (X : List Var) :
    KeyedSys K.Key (TreeSt I × Mem S × K.State) (CvCall I) (CvOut I) where
  init := (P.treeInit, P.initMem, K.init)
  step k y a := liftPMF ((P.actDistK ρ enc K k y.1 y.2.1 y.2.2 a).map fun z =>
    ((z.1.1, z.1.2.1.erase X, z.1.2.2), z.2))
  step₀ _ _ := SPComp.fail
  uses _ _ := true

/-- The system over a keyed game erasing the arrays of `X` at the end of each activation. -/
noncomputable def Pkg.sysOverE (P : Pkg S Imp I) (X : List Var) :
    Sys (Option K.Key × (TreeSt I × Mem S × K.State)) (CvCall I) (CvOut I) :=
  (P.eraseKSys ρ enc K X).lazy K.keyDist

/-- A package over a keyed game and its system erasing no variable realize each other at
distance `0`. -/
theorem Pkg.realizes_sysOver_sysOverE_nil (P : Pkg S Imp I) :
    Realizes (P.sysOver ρ enc K) (P.sysOverE ρ enc K []) fun _ _ => 0 := by
  have h₁ : Realizes (P.sysOverE ρ enc K []) (P.treeSysOver ρ enc K) fun _ _ => 0 :=
    KeyedSys.realizes_lazy_of_stepMap (P.eraseKSys ρ enc K []) _ K.keyDist
      (fun y => (P.tree ρ enc (y.1, .idle), y.2.1, y.2.2)) rfl (fun _ _ => rfl)
      (fun _ _ => rfl) fun k y a => by
        rw [treeKSys_step_of_act (P.treeActK_idle ρ enc K k y.1 y.2.1 y.2.2 a)]
        change SPComp.map _ (liftPMF _) = _
        rw [spcomp_map_liftPMF, PMF.map_comp]
        simp only [Function.comp_def, Mem.erase_nil]
  have h₃ := P.realizes_treeSysOver ρ enc K
  intro ζ
  simpa using (h₃ ζ).triangle (h₁ ζ).symm

/-- **Coupled activations with an erasure on each side.** When the call programs of the instance
available at the seed `s` are simulated against the oracle of `K` from the memory `m` and its
image under `F`, the first erasing `XL` before `F` and the second erasing `XR`, the activation of
the package with its bodies mapped from `F m` followed by erasing `XR` is the image of the
activation of the package from `m` followed by erasing `XL` and `F`. -/
theorem Pkg.actDistK_mapBody_erase (P : Pkg S Imp I) (T : Body S Imp → Body S Imp)
    (XL XR : List Var) (F : Mem S → Mem S) (k : K.Key) (s : TreeSt I) (m : Mem S) (σ : K.State)
    (a : CvCall I) (hnone : F (m.erase XL) = (F m).erase XR)
    (hguard : ∀ o ĩ vs, P.guardOk ρ (F m) s.avail o ĩ vs = P.guardOk ρ m s.avail o ĩ vs)
    (hstep : ∀ ι xs b, P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b) →
      SimOver ρ (K.oracle k) (fun m => F (m.erase XL)) (Mem.erase XR)
        (P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b)
        (P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) (T b)) (m, []) (F m, [])) :
    ((P.mapBody T).actDistK ρ enc K k s (F m) σ a).map
        (fun z => ((z.1.1, z.1.2.1.erase XR, z.1.2.2), z.2)) =
      (P.actDistK ρ enc K k s m σ a).map
        fun z => ((z.1.1, F (z.1.2.1.erase XL), z.1.2.2), z.2) := by
  have hinit : (P.mapBody T).init = P.init := rfl
  unfold Pkg.actDistK
  rw [Pkg.inst?_mapBody, Pkg.guard?_mapBody, hinit]
  by_cases hsu : (s.stopped || s.used a.1 a.2.1) = true
  · simp [hsu, PMF.pure_map, hnone]
  simp only [hsu, Bool.false_eq_true, ↓reduceIte]
  rcases hi : P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ι, xs, b⟩
  · simp [PMF.pure_map, hnone]
  rcases hg : P.guard? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ιg, g⟩
  · simp [PMF.pure_map, hnone]
  have hgd : (((F m).erase (P.init.map Prod.fst)).write ιg.vals
        ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))).guardHolds ιg g =
      ((m.erase (P.init.map Prod.fst)).write ιg.vals
        ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))).guardHolds ιg g := by
    have h := hguard a.1 (enc.idx a.1 a.2.1) (enc.arg a.1 a.2.2)
    simp only [Pkg.guardOk, Pkg.argBinds, hg, hi] at h
    exact h
  simp only [Option.map_some, hgd]
  split_ifs with hok
  · have h := congrArg (PMF.map fun x :
        (Out S × Mem S × List (S.EvName × List (Val S))) × K.State =>
      ((s.after a ι (x.1.1.1.map (enc.res a.1)) x.1.1.2, x.1.2.1, x.2),
        enc.outMsg a x.1.1 x.1.2.2)) (hstep ι xs b hi σ)
    rw [PMF.map_comp, PMF.map_comp] at h
    rw [PMF.map_comp, PMF.map_comp]
    exact h.symm
  · simp [PMF.pure_map, hnone]

/-- **The invariant along the activations, after an erasure.** An invariant of the states of the
denotation that holds after erasing `XL` from a refused state and from the final state of every
call of the denotation holds at every seed and erased memory an activation over `K` reaches. -/
theorem Pkg.inv_erase_of_mem_actDistK (P : Pkg S Imp I) (XL : List Var) (Inv : DenSt S → Prop)
    (hrefuse : ∀ st, Inv st → Inv ({ st with mem := st.mem.erase XL } : DenSt S))
    (hkeep : ∀ st o i a r, Inv st → ((P.den ρ enc).body st o i a).Returns r →
      Inv ({ r.1 with mem := r.1.mem.erase XL } : DenSt S))
    (k : K.Key) (s : TreeSt I) (m : Mem S) (σ : K.State) (a : CvCall I)
    (hinv : Inv (s.denSt m)) (z : (TreeSt I × Mem S × K.State) × CvOut I)
    (hz : z ∈ (P.actDistK ρ enc K k s m σ a).support) :
    Inv (z.1.1.denSt (z.1.2.1.erase XL)) := by
  unfold Pkg.actDistK at hz
  split_ifs at hz with hsu
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hrefuse _ hinv
  split at hz
  · rename_i ι xs b ιg g hi _
    split_ifs at hz with hok
    · rw [PMF.support_map] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      have hr := OracleAdv.returns_of_mem_support_run _ _ _ _ hx
      have hbody : ((P.den ρ enc).body (s.denSt m) a.1 a.2.1 a.2.2).Returns
          ((s.denSt m).after ι x.1.1.2 x.1.2.1, x.1.1.1.map (enc.res a.1),
            x.1.2.2.map fun ev => enc.ev ev.1 ev.2) := by
        simp only [Pkg.den, TreeSt.denSt, hi]
        exact (OracleAdv.returns_bind_iff _ _ _).2 ⟨x.1, hr, (OracleAdv.returns_ret_iff _ _).2 rfl⟩
      have h := hkeep _ _ _ _ _ hinv hbody
      have he : (s.after a ι (x.1.1.1.map (enc.res a.1)) x.1.1.2).denSt (x.1.2.1.erase XL) =
          ({ (s.denSt m).after ι x.1.1.2 x.1.2.1 with mem := x.1.2.1.erase XL } : DenSt S) := by
        rcases x.1.1.2 with _ | st <;> rfl
      exact he ▸ h
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hrefuse _ hinv
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hrefuse _ hinv

/-- **Realization between erased systems over imports.** The system of a package erasing `XL` and
the system of the package with its bodies mapped by `T` erasing `XR` realize each other at
distance `0` over `K` when, on the states of an invariant kept by the calls after the erasure and
by the erasure of a refused state, the call programs of the two packages are simulated against
the oracle of `K` at every key from a memory and its image under `F`, the first erasing `XL`
before `F` and the second erasing `XR`; the guards hold equally at a memory and its image; and `F`
keeps the initial memory. -/
theorem Pkg.realizes_sysOverE (P : Pkg S Imp I) (T : Body S Imp → Body S Imp)
    (XL XR : List Var) (F : Mem S → Mem S) (Inv : DenSt S → Prop) (h0 : Inv P.initSt)
    (hF0 : F P.initMem = P.initMem)
    (hnone : ∀ st, Inv st → F (st.mem.erase XL) = (F st.mem).erase XR)
    (hguard : ∀ st, Inv st → ∀ o ĩ vs,
      P.guardOk ρ (F st.mem) st.avail o ĩ vs = P.guardOk ρ st.mem st.avail o ĩ vs)
    (hrefuse : ∀ st, Inv st → Inv ({ st with mem := st.mem.erase XL } : DenSt S))
    (hkeep : ∀ st o i a r, Inv st → ((P.den ρ enc).body st o i a).Returns r →
      Inv ({ r.1 with mem := r.1.mem.erase XL } : DenSt S))
    (hstep : ∀ (k : K.Key) (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b, Inv st →
      P.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      SimOver ρ (K.oracle k) (fun m => F (m.erase XL)) (Mem.erase XR)
        (P.callProg ρ st.started ι xs (enc.arg o a) b)
        (P.callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, []) (F st.mem, [])) :
    Realizes (P.sysOverE ρ enc K XL) ((P.mapBody T).sysOverE ρ enc K XR) fun _ _ => 0 := by
  classical
  let Y := {y : TreeSt I × Mem S × K.State // Inv (y.1.denSt y.2.1)}
  have h0' : Inv (P.treeInit.denSt P.initMem) := h0
  let y₀ : Y := ⟨(P.treeInit, P.initMem, K.init), h0'⟩
  let lift : TreeSt I × Mem S × K.State → Y := fun y => if h : Inv (y.1.denSt y.2.1) then ⟨y, h⟩
    else y₀
  let ers : TreeSt I × Mem S × K.State → TreeSt I × Mem S × K.State :=
    fun y => (y.1, y.2.1.erase XL, y.2.2)
  have hlift : ∀ k (y : Y) a, ∀ z ∈ (P.actDistK ρ enc K k y.1.1 y.1.2.1 y.1.2.2 a).support,
      (lift (ers z.1)).1 = ers z.1 := by
    intro k y a z hz
    have h := P.inv_erase_of_mem_actDistK ρ enc K XL Inv hrefuse hkeep k _ _ _ a y.2 z hz
    simp only [lift]
    split
    · rfl
    · exact absurd h ‹_›
  let Q : KeyedSys K.Key Y (CvCall I) (CvOut I) :=
    { init := y₀
      step := fun k y a =>
        liftPMF ((P.actDistK ρ enc K k y.1.1 y.1.2.1 y.1.2.2 a).map fun z => (lift (ers z.1), z.2))
      step₀ := fun _ _ => SPComp.fail
      uses := fun _ _ => true }
  have hmap : ∀ {β : Type} (g : TreeSt I × Mem S × K.State → β) k (y : Y) a,
      (P.actDistK ρ enc K k y.1.1 y.1.2.1 y.1.2.2 a).map (fun z => (g (lift (ers z.1)).1, z.2)) =
        (P.actDistK ρ enc K k y.1.1 y.1.2.1 y.1.2.2 a).map (fun z => (g (ers z.1), z.2)) := by
    intro β g k y a
    rw [PMF.map, PMF.map]
    exact pmf_bind_congr_on_support _ fun z hz => by
      simp only [Function.comp_apply, hlift k y a z hz]
  have h₁ : Realizes (Q.lazy K.keyDist) (P.sysOverE ρ enc K XL) fun _ _ => 0 :=
    KeyedSys.realizes_lazy_of_stepMap Q (P.eraseKSys ρ enc K XL) K.keyDist Subtype.val rfl
      (fun _ _ => rfl) (fun _ _ => rfl) fun k y a => by
        change SPComp.map _ (liftPMF _) = liftPMF _
        rw [spcomp_map_liftPMF, PMF.map_comp]
        exact congrArg liftPMF (hmap id k y a)
  have h₂ : Realizes (Q.lazy K.keyDist) ((P.mapBody T).sysOverE ρ enc K XR) fun _ _ => 0 :=
    KeyedSys.realizes_lazy_of_stepMap Q ((P.mapBody T).eraseKSys ρ enc K XR) K.keyDist
      (fun y => (y.1.1, F y.1.2.1, y.1.2.2))
      (by
        change (P.treeInit, F P.initMem, K.init) = _
        rw [hF0]
        rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) fun k y a => by
        change SPComp.map _ (liftPMF _) = liftPMF _
        rw [spcomp_map_liftPMF, PMF.map_comp, P.actDistK_mapBody_erase ρ enc K T XL XR F k y.1.1
          y.1.2.1 y.1.2.2 a (hnone _ y.2) (hguard _ y.2)
          (fun ι xs b hi => hstep k _ a.1 a.2.1 a.2.2 ι xs b y.2 hi)]
        exact congrArg liftPMF (hmap (fun y => (y.1, F y.2.1, y.2.2)) k y a)
  intro ζ
  simpa using (h₁ ζ).symm.triangle (h₂ ζ)

end EraseOver

/-! ## Runs from a memory and its erasure, against an oracle -/

section SimLocOver

variable (ρ : ParamVal) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (X : List Var)
  (cur : List RepIdx) (ι : IdxEnv)

mutual

/-- **Simulation of a body from a memory and its erasure, against an oracle.** A body passing
`Body.locB` runs against `O` from memories related by `LocRel` to equal outcomes, events and
states of the oracle, and to memories equal after erasing `X`. -/
theorem Body.simOver_loc (hcur : cur.map ι.get = ι.vals) :
    ∀ (b : Body S Imp) (L : List Var) (sL sR : HSt S),
    b.locB X cur L = true → LocRel X L ι sL.1 sR.1 → sL.2 = sR.2 →
    SimOver ρ O (Mem.erase X) (Mem.erase X) (b.lower ρ ι) (b.lower ρ ι) sL sR
  | .ret ms _, L, sL, sR, hb, h, he =>
    simOver_read (Exp.evalList_loc h hcur ms hb).symm (simOver_pure _ h.erase_eq he)
  | .yield, _, _, _, _, h, he => simOver_pure _ h.erase_eq he
  | .abort _, _, _, _, _, h, he => simOver_event (simOver_pure _ h.erase_eq (by rw [he]))
  | .sample x t k, L, sL, sR, hb, h, he => simOver_sample fun v _ => simOver_write
      (Body.simOver_loc hcur k (x :: L) _ _ hb (h.write_cur [(x, ⟨t, v⟩)]) he)
  | .assign x m k, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    refine simOver_read (Exp.evalList_loc h hcur [m] (by simp [Exp.locOkList, hb.1])).symm
      (simOver_write ?_)
    exact Body.simOver_loc hcur k (x :: L) _ _ hb.2 (h.write_cur _) he
  | .letPat p m k₁ k₂, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    refine simOver_read (Exp.evalList_loc h hcur [m] (by simp [Exp.locOkList, hb.1.1.1])).symm
      (simOver_matchPat (Pat.matchIn_offX h hb.1.1.2 _).symm ?_)
    split
    · exact simOver_write (Body.simOver_loc hcur k₁ L _ _ hb.1.2 (h.write _ _) he)
    · exact Body.simOver_loc hcur k₂ L _ _ hb.2 h he
  | .setCell c m k, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    refine simOver_read (Exp.evalList_loc h hcur [m] (by simp [Exp.locOkList, hb.1])).symm
      (simOver_setCell (Body.simOver_loc hcur k L _ _ hb.2 ?_ he))
    exact ⟨h.1, h.2.1, by simp [h.2.2.1], h.2.2.2⟩
  | .ite c k₁ k₂, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    refine simOver_read (Exp.evalList_loc h hcur [c] (by simp [Exp.locOkList, hb.1.1])).symm ?_
    split
    · exact Body.simOver_loc hcur k₁ L _ _ hb.1.2 h he
    · exact Body.simOver_loc hcur k₂ L _ _ hb.2 h he
  | .find bs k, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    refine simOver_find (FindQ.dist_loc h hcur ρ _ (Branches.locB_query X cur L bs hb.1)).symm
      fun r hr => ?_
    cases r with
    | none => exact Body.simOver_loc hcur k L _ _ hb.2 h he
    | some jv =>
      obtain ⟨br, hbr, hlen⟩ := FindQ.length_of_mem_support ρ _ _ _ jv hr
      have hv : bs.vars jv.1 = br.1 := by simp [Branches.vars, hbr]
      have hw := h.write_cur (findBind (bs.vars jv.1) jv.2)
      rw [findBind_fst _ _ (by rw [hv]; exact hlen)] at hw
      exact simOver_write (Branches.simOver_loc hcur bs jv.1 L _ _ hb.1 hw he)
  | .event _ ms k, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    exact simOver_read (Exp.evalList_loc h hcur ms hb.1).symm
      (simOver_event (Body.simOver_loc hcur k L _ _ hb.2 h (by rw [he])))
  | .insert _ ms k, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    exact simOver_read (Exp.evalList_loc h hcur ms hb.1).symm
      (simOver_insert (Body.simOver_loc hcur k L _ _ hb.2
        ⟨h.1, h.2.1, h.2.2.1, by simp [h.2.2.2]⟩ he))
  | .get t ps c k₁ k₂, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    refine simOver_get (getDist_loc h hcur t ps c hb.1.1.1 hb.1.1.2).symm fun r _ => ?_
    cases r with
    | none => exact Body.simOver_loc hcur k₂ L _ _ hb.2 h he
    | some bs => exact simOver_write (Body.simOver_loc hcur k₁ L _ _ hb.1.2 (h.write _ _) he)
  | .call _ _ ms k, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    exact simOver_read (Exp.evalList_loc h hcur ms hb.1).symm
      (simOver_call fun _ => simOver_write
        (Body.simOver_loc hcur k L _ _ hb.2 (h.write _ _) he))
  | .hybrid i n b₁ b₀, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    change SimOver ρ O _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    split
    · exact Body.simOver_loc hcur b₁ L _ _ hb.1 h he
    · exact Body.simOver_loc hcur b₀ L _ _ hb.2 h he

/-- **Simulation of the branches of a `find` from a memory and its erasure, against an oracle**,
from memories related on the index variables of the branch taken. -/
theorem Branches.simOver_loc (hcur : cur.map ι.get = ι.vals) :
    ∀ (bs : Branches S Imp) (j : ℕ) (L : List Var) (sL sR : HSt S),
    Branches.locB X cur L bs = true → LocRel X ((bs.vars j).map Prod.fst ++ L) ι sL.1 sR.1 →
    sL.2 = sR.2 →
    SimOver ρ O (Mem.erase X) (Mem.erase X) (Branches.lowerAt ρ ι bs j)
      (Branches.lowerAt ρ ι bs j) sL sR
  | .nil, _, _, _, _, _, h, he => simOver_pure _ h.erase_eq he
  | .cons us _ _ k _, 0, L, sL, sR, hb, h, he => by
    simp only [Branches.locB, Bool.and_eq_true] at hb
    exact Body.simOver_loc hcur k _ sL sR hb.1.2 h he
  | .cons _ _ _ _ rest, j + 1, L, sL, sR, hb, h, he => by
    simp only [Branches.locB, Bool.and_eq_true] at hb
    exact Branches.simOver_loc hcur rest j L sL sR hb.2 h he

end

end SimLocOver

/-! ## Soundness of erasure over imports -/

section EraseSoundOver

variable (ρ : ParamVal) (enc : ExportEnc S I) (K : KeyedGame Imp.Q Imp.A)

/-- **Soundness of erasure over imports.** A well-formed package whose variables `X` are
call-local (`Pkg.locB`) and read by no guard, and its system erasing `X` at the end of each
activation, realize each other at distance `0` over every keyed game of the imports. -/
theorem erase_sound_over (X : List Var) {P : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized)
    (henc : enc.ArgsSized P) (hloc : P.locB X = true) (hg : P.allDecl (guardOffX X) = true) :
    Realizes (P.sysOver ρ enc K) (P.sysOverE ρ enc K X) fun _ _ => 0 := by
  have h2 : Realizes (P.sysOverE ρ enc K []) (P.sysOverE ρ enc K X) fun _ _ => 0 := by
    have h := Pkg.realizes_sysOverE ρ enc K P id [] X (Mem.erase X) P.DenInv P.denInv_initSt
      (P.initMem_erase X) (fun st _ => by rw [Mem.erase_nil, Mem.erase_idem])
      (fun st _ o ĩ vs => P.guardOk_erase ρ X (fun av o ĩ ι g hgd c hc y hy => by
        obtain ⟨xs, b, hd⟩ := Pkg.allDecl_guard? ρ _ P hg hgd
        simp only [guardOffX, List.all_eq_true, Bool.not_eq_true'] at hd
        exact hd c hc y hy) _ _ o ĩ vs) ?_ ?_ ?_
    · rwa [Pkg.mapBody_id] at h
    · intro st hst
      simpa only [Mem.erase_nil] using hst
    · intro st o i a r hst hr
      have := Pkg.den_body_inv ρ hP hImp henc hst o i a r hr
      simp only [Mem.erase_nil]
      exact this
    · intro k st o i a ι xs b hst hi
      obtain ⟨-, hn, hdec, -⟩ := Pkg.inst?_entry ρ hP hst hi
      have hloc' := Pkg.locB_inst? ρ hloc hst hi
      have hcur := IdxEnv.map_get ι hn
      have hF : (fun m : Mem S => (m.erase []).erase X) = Mem.erase X :=
        funext fun m => by rw [Mem.erase_nil]
      rw [hF]
      have hlen := henc o xs b hdec a
      have hfst : ((xs.map Prod.fst).zip (enc.arg o a)).map Prod.fst = xs.map Prod.fst :=
        List.map_fst_zip (by simpa using hlen)
      have hcall : ∀ ML MR : Mem S, ∀ e, LocRel X [] ι ML MR →
          SimOver ρ (K.oracle k) (Mem.erase X) (Mem.erase X)
            (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a)))
              fun _ => b.lower ρ ι)
            (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a)))
              fun _ => (id b).lower ρ ι) (ML, e) (MR, e) := by
        intro ML MR e hr
        refine simOver_write ?_
        have hw := hr.write_cur ((xs.map Prod.fst).zip (enc.arg o a))
        rw [hfst, List.append_nil] at hw
        exact Body.simOver_loc ρ (K.oracle k) X _ ι hcur b _ _ _ hloc' hw rfl
      unfold Pkg.callProg
      cases hstarted : st.started
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold Pkg.initProg
        exact simOver_initFold (P.init.map Prod.fst) (fun _ _ => True) (post := fun _ _ => True)
          (Rel := fun ML MR => LocRel X [] ι ML MR)
          (fun ML MR y v _ hr => hr.write _ _)
          (fun ML MR e hr _ => hcall ML MR e hr)
          P.init st.mem (st.mem.erase X) [] (fun xt hxt => List.mem_map_of_mem hxt)
          (LocRel.erase X ι st.mem) (Prog.safe_true _ _ _)
      · simp only [↓reduceIte]
        exact hcall st.mem (st.mem.erase X) [] (LocRel.erase X ι st.mem)
  simpa using (P.realizes_sysOver_sysOverE_nil ρ enc K).trans h2

/-- **Realization between erased systems from equal states.** The system of a package erasing `X`
and the system of the package with its bodies mapped by `T` erasing `X` realize each other at
distance `0` over `K` when the draws of the first activation are not in `X` and the body of every
instance and its image are simulated against the oracles of `K` from equal states where the
arrays of `X` are undefined outside the indices of the instance. -/
theorem Pkg.realizes_sysOverE_same (P : Pkg S Imp I) (T : Body S Imp → Body S Imp)
    (X : List Var) (hinit : ∀ y ∈ P.init, y.1 ∉ X)
    (hbody : ∀ (k : K.Key) (st : DenSt S) o ĩ ι xs b,
      P.inst? ρ st.avail o ĩ = some (ι, xs, b) →
      ∀ s : HSt S, (∀ x ∈ X, ∀ w, (w ≠ ι.vals ∨ x ∉ xs.map Prod.fst) → s.1.arr x w = none) →
      SimOver ρ (K.oracle k) (Mem.erase X) (Mem.erase X) (b.lower ρ ι) ((T b).lower ρ ι) s s) :
    Realizes (P.sysOverE ρ enc K X) ((P.mapBody T).sysOverE ρ enc K X) fun _ _ => 0 := by
  refine Pkg.realizes_sysOverE ρ enc K P T X X id (fun st => ∀ x ∈ X, ∀ w, st.mem.arr x w = none)
    (fun _ _ _ => rfl) rfl (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) ?_ ?_ ?_
  · intro st _ x hx w
    simp [Mem.erase, hx]
  · intro st o i a r _ _ x hx w
    simp [Mem.erase, hx]
  · intro k st o i a ι xs b hst hi
    change SimOver ρ (K.oracle k) (Mem.erase X) (Mem.erase X) _ _ _ _
    have hcall : ∀ ML : Mem S, ∀ e, (∀ x ∈ X, ∀ w, ML.arr x w = none) →
        SimOver ρ (K.oracle k) (Mem.erase X) (Mem.erase X)
          (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a)))
            fun _ => b.lower ρ ι)
          (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a)))
            fun _ => (T b).lower ρ ι) (ML, e) (ML, e) := by
      intro ML e hu
      refine simOver_write (hbody k st o _ ι xs b hi _ fun x hx w hw => ?_)
      rcases hw with hw | hw
      · rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inr hw)]
        exact hu x hx w
      · rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun hm => hw (by
          obtain ⟨bv, hbv, rfl⟩ := List.mem_map.1 hm
          exact (List.of_mem_zip hbv).1))]
        exact hu x hx w
    unfold Pkg.callProg
    cases hstarted : st.started
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold Pkg.initProg
      exact simOver_initFold (P.init.map Prod.fst) (fun _ _ => True) (post := fun _ _ => True)
        (Rel := fun ML MR => MR = ML ∧ ∀ x ∈ X, ∀ w, ML.arr x w = none)
        (fun ML MR y v hy hr => ⟨by rw [hr.1], fun x hx w => by
          rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by
            obtain ⟨yt, hyt, rfl⟩ := List.mem_map.1 hy
            simp only [List.map_cons, List.map_nil, List.mem_singleton]
            rintro rfl
            exact hinit yt hyt hx))]
          exact hr.2 x hx w⟩)
        (fun ML MR e hr _ => by
          rw [hr.1]
          exact hcall ML e hr.2)
        P.init st.mem st.mem [] (fun xt hxt => List.mem_map_of_mem hxt) ⟨rfl, hst⟩
        (Prog.safe_true _ _ _)
    · simp only [↓reduceIte]
      exact hcall st.mem [] hst

/-- **Comparison through the erased systems over imports.** A well-formed package and the package
with its bodies mapped by `T`, well-formed, both with the variables `X` call-local and read by no
guard, realize each other at distance `0` over `K` when their systems erasing `X` do. -/
theorem realizes_of_sysOverE (X : List Var) {P : Pkg S Imp I} (T : Body S Imp → Body S Imp)
    (hP : P.WF) (hP' : (P.mapBody T).WF) (hImp : Imp.WellSized) (henc : enc.ArgsSized P)
    (hloc : P.locB X = true) (hloc' : (P.mapBody T).locB X = true)
    (hg : P.allDecl (guardOffX X) = true)
    (hmid : Realizes (P.sysOverE ρ enc K X) ((P.mapBody T).sysOverE ρ enc K X) fun _ _ => 0) :
    Realizes (P.sysOver ρ enc K) ((P.mapBody T).sysOver ρ enc K) fun _ _ => 0 := by
  have h1 := erase_sound_over ρ enc K X hP hImp henc hloc hg
  have h3 := erase_sound_over ρ enc K X hP' hImp (ExportEnc.argsSized_mapBody T henc) hloc'
    (by rw [Pkg.allDecl_guardOffX_mapBody]; exact hg)
  have h := (h1.trans hmid).trans fun ζ => (h3 ζ).symm
  simpa using h

end EraseSoundOver

/-! ## Removal of unread binders over imports -/

section DropOver

variable (ρ : ParamVal) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (X xs : List Var)
  (ι : IdxEnv)

mutual

/-- **Simulation of `Body.dropD` against an oracle.** A body and its image run against `O` from
memories agreeing outside `X` and on the variables of the body to equal outcomes, events and
states of the oracle, and to memories equal after erasing `X`, when `xs` is contained in `X`. -/
theorem Body.simOver_dropD (hxs : ∀ x ∈ xs, x ∈ X) :
    ∀ (b : Body S Imp) (sL sR : HSt S), DropRel X b sL.1 sR.1 → sL.2 = sR.2 →
    SimOver ρ O (Mem.erase X) (Mem.erase X) (b.lower ρ ι) ((b.dropD xs).lower ρ ι) sL sR
  | .ret ms n, sL, sR, h, he => simOver_read (h.evalList ι ms fun x hx => Or.inr (by
      simp [Body.occurs, hx])) (simOver_pure _ (Mem.erase_eq_of_agree (h.mono fun _ => Or.inl)) he)
  | .yield, sL, sR, h, he => simOver_pure _ (Mem.erase_eq_of_agree (h.mono fun _ => Or.inl)) he
  | .abort _, sL, sR, h, he =>
    simOver_event (simOver_pure _ (Mem.erase_eq_of_agree (h.mono fun _ => Or.inl)) (by rw [he]))
  | .sample x t k, sL, sR, h, he => by
    simp only [Body.dropD]
    split_ifs with hc
    · simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hc
      refine simOver_sampleL fun v _ => simOver_writeL (Body.simOver_dropD hxs k _ _ ?_ he)
      refine ⟨fun y hy => ?_, by simp [h.2.1], by simp [h.2.2]⟩
      have hyx : y ≠ x := by
        rintro rfl
        rcases hy with hy | hy
        · exact hy (hxs y hc.1)
        · rw [hc.2] at hy
          cases hy
      funext w
      change (sL.1.write ι.vals _).arr y w = sR.1.arr y w
      rw [Mem.write_arr_of_not_mem _ _ _ y w (Or.inl ?_)]
      · exact congrFun (h.1 y (hy.imp id fun hy => by simp [Body.occurs, hy])) w
      · simpa using hyx
    · exact simOver_sample fun v _ => simOver_write (Body.simOver_dropD hxs k _ _
        ((h.write _ _).mono fun y hy => hy.imp id fun hy => by simp [Body.occurs, hy]) he)
  | .assign x m k, sL, sR, h, he => by
    simp only [Body.dropD]
    split_ifs with hc
    · simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hc
      refine simOver_readL (simOver_writeL (Body.simOver_dropD hxs k _ _ ?_ he))
      refine ⟨fun y hy => ?_, by simp [h.2.1], by simp [h.2.2]⟩
      have hyx : y ≠ x := by
        rintro rfl
        rcases hy with hy | hy
        · exact hy (hxs y hc.1)
        · rw [hc.2] at hy
          cases hy
      funext w
      change (sL.1.write ι.vals _).arr y w = sR.1.arr y w
      rw [Mem.write_arr_of_not_mem _ _ _ y w (Or.inl ?_)]
      · exact congrFun (h.1 y (hy.imp id fun hy => by simp [Body.occurs, hy])) w
      · simpa using hyx
    · exact simOver_read (h.evalList ι [m] fun y hy => Or.inr (by
          simp [Body.occurs, Exp.occursList] at hy ⊢; simp [hy]))
        (simOver_write (Body.simOver_dropD hxs k _ _
          ((h.write _ _).mono fun y hy => hy.imp id fun hy => by simp [Body.occurs, hy]) he))
  | .letPat p m k₁ k₂, sL, sR, h, he => by
    refine simOver_read (h.evalList ι [m] fun y hy => Or.inr (by
        simp [Body.occurs, Exp.occursList] at hy ⊢; simp [hy]))
      (simOver_matchPat (Pat.matchIn_congr (e := sL.1.env ι) (e' := sR.1.env ι) rfl
        (by simp [Mem.env, h.2.1]) p _ fun y hy => Mem.env_congr ι (h.1 y (Or.inr (by
          simp [Body.occurs, hy])))).symm ?_)
    split
    · exact simOver_write (Body.simOver_dropD hxs k₁ _ _
        ((h.write _ _).mono fun y hy => hy.imp id fun hy => by simp [Body.occurs, hy]) he)
    · exact Body.simOver_dropD hxs k₂ _ _ (h.mono fun y hy => hy.imp id fun hy => by
        simp [Body.occurs, hy]) he
  | .setCell c m k, sL, sR, h, he => by
    refine simOver_read (h.evalList ι [m] fun y hy => Or.inr (by
        simp [Body.occurs, Exp.occursList] at hy ⊢; simp [hy]))
      (simOver_setCell (Body.simOver_dropD hxs k _ _ ?_ he))
    exact ⟨fun y hy => h.1 y (hy.imp id fun hy => by simp [Body.occurs, hy]),
      by simp [h.2.1], h.2.2⟩
  | .ite c k₁ k₂, sL, sR, h, he => by
    refine simOver_read (h.evalList ι [c] fun y hy => Or.inr (by
        simp [Body.occurs, Exp.occursList] at hy ⊢; simp [hy])) ?_
    split
    · exact Body.simOver_dropD hxs k₁ _ _ (h.mono fun y hy => hy.imp id fun hy => by
        simp [Body.occurs, hy]) he
    · exact Body.simOver_dropD hxs k₂ _ _ (h.mono fun y hy => hy.imp id fun hy => by
        simp [Body.occurs, hy]) he
  | .find bs k, sL, sR, h, he => by
    refine simOver_find (by
        rw [Branches.query_dropD]
        exact (FindQ.dist_congr (h.mono fun y hy => Or.inr hy) ρ _ ι fun br hbr y hy => by
          simp [Body.occurs, Branches.occurs_of_mem_query bs br hbr y hy]).symm) fun r _ => ?_
    cases r with
    | none => exact Body.simOver_dropD hxs k _ _ (h.mono fun y hy => hy.imp id fun hy => by
        simp [Body.occurs, hy]) he
    | some jv =>
      dsimp only
      have hv : (Branches.dropD xs bs).vars jv.1 = bs.vars jv.1 := by
        unfold Branches.vars
        rw [Branches.query_dropD]
      rw [hv]
      exact simOver_write (Branches.simOver_dropD hxs bs jv.1 _ _
        ((h.write _ _).mono fun y hy => hy.imp id fun hy => by simp [Body.occurs, hy]) he)
  | .event _ ms k, sL, sR, h, he =>
    simOver_read (h.evalList ι ms fun y hy => Or.inr (by simp [Body.occurs, hy]))
      (simOver_event (Body.simOver_dropD hxs k _ _ (h.mono fun y hy => hy.imp id fun hy => by
        simp [Body.occurs, hy]) (by rw [he])))
  | .insert _ ms k, sL, sR, h, he =>
    simOver_read (h.evalList ι ms fun y hy => Or.inr (by simp [Body.occurs, hy]))
      (simOver_insert (Body.simOver_dropD hxs k _ _ ⟨fun y hy => h.1 y (hy.imp id fun hy => by
        simp [Body.occurs, hy]), h.2.1, by simp [h.2.2]⟩ he))
  | .get t ps c k₁ k₂, sL, sR, h, he => by
    refine simOver_get (getDist_congr (h.mono fun y hy => Or.inr hy) ι t ps c fun y hy => by
        simp only [Body.occurs, Bool.or_eq_true] at hy ⊢
        tauto).symm fun r _ => ?_
    cases r with
    | none => exact Body.simOver_dropD hxs k₂ _ _ (h.mono fun y hy => hy.imp id fun hy => by
        simp [Body.occurs, hy]) he
    | some bs => exact simOver_write (Body.simOver_dropD hxs k₁ _ _
        ((h.write _ _).mono fun y hy => hy.imp id fun hy => by simp [Body.occurs, hy]) he)
  | .call _ _ ms k, sL, sR, h, he =>
    simOver_read (h.evalList ι ms fun y hy => Or.inr (by simp [Body.occurs, hy]))
      (simOver_call fun _ => simOver_write (Body.simOver_dropD hxs k _ _
        ((h.write _ _).mono fun y hy => hy.imp id fun hy => by simp [Body.occurs, hy]) he))
  | .hybrid i n b₁ b₀, sL, sR, h, he => by
    change SimOver ρ O _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    split
    · exact Body.simOver_dropD hxs b₁ _ _ (h.mono fun y hy => hy.imp id fun hy => by
        simp [Body.occurs, hy]) he
    · exact Body.simOver_dropD hxs b₀ _ _ (h.mono fun y hy => hy.imp id fun hy => by
        simp [Body.occurs, hy]) he

/-- **Simulation of `Branches.dropD` against an oracle.** -/
theorem Branches.simOver_dropD (hxs : ∀ x ∈ xs, x ∈ X) :
    ∀ (bs : Branches S Imp) (j : ℕ) (sL sR : HSt S),
    Mem.AgreeOn (fun y => y ∉ X ∨ Branches.occurs y bs = true) sL.1 sR.1 → sL.2 = sR.2 →
    SimOver ρ O (Mem.erase X) (Mem.erase X) (Branches.lowerAt ρ ι bs j)
      (Branches.lowerAt ρ ι (Branches.dropD xs bs) j) sL sR
  | .nil, _, sL, sR, h, he =>
    simOver_pure _ (Mem.erase_eq_of_agree (h.mono fun _ => Or.inl)) he
  | .cons _ _ _ k _, 0, sL, sR, h, he => Body.simOver_dropD hxs k sL sR
      (h.mono fun y hy => hy.imp id fun hy => by simp [Branches.occurs, hy]) he
  | .cons _ _ _ _ rest, j + 1, sL, sR, h, he => Branches.simOver_dropD hxs rest j sL sR
      (h.mono fun y hy => hy.imp id fun hy => by simp [Branches.occurs, hy]) he

end

end DropOver

section DropDeadOver

variable (ρ : ParamVal) (enc : ExportEnc S I) (K : KeyedGame Imp.Q Imp.A)

/-- **Soundness of `dropDead` over imports.** A package and the package `dropDead xs` returns
realize each other at distance `0` over every keyed game of the imports. -/
theorem dropDead_sound_over {P P' : Pkg S Imp I} (xs : List Var) (hImp : Imp.WellSized)
    (henc : enc.ArgsSized P) (h : dropDead xs P = some P') :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  unfold dropDead at h
  split_ifs at h with hc
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨-, hw⟩, hw'⟩, hl⟩, hl'⟩, hg⟩, hi⟩ := hc
  refine realizes_of_sysOverE ρ enc K xs (Body.dropD xs) (P.wfB_sound hw) (Pkg.wfB_sound _ hw')
    hImp henc hl hl' hg (Pkg.realizes_sysOverE_same ρ enc K P (Body.dropD xs) xs
      (fun y hy hx => ?_)
      fun k _ _ _ ι _ b _ s _ => Body.simOver_dropD ρ (K.oracle k) xs xs ι (fun _ hx => hx) b s s
        ⟨fun _ _ => rfl, rfl, rfl⟩ rfl)
  have := List.all_eq_true.1 hi y hy
  simp [hx] at this

/-- **Soundness of `moveDownE` over imports.** A package and the package `moveDownE xs` returns
realize each other at distance `0` over every keyed game of the imports. -/
theorem moveDownE_sound_over {P P' : Pkg S Imp I} (xs : List Var) (hImp : Imp.WellSized)
    (henc : enc.ArgsSized P) (h : moveDownE xs P = some P') :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  unfold moveDownE at h
  obtain ⟨P₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
  have henc₁ : enc.ArgsSized P₁ := by
    unfold moveDown at h₁
    split_ifs at h₁
    cases h₁
    exact ExportEnc.argsSized_mapBody _ henc
  simpa using (moveDown_sound_over ρ enc xs h₁ K).trans
    (dropDead_sound_over ρ enc K xs hImp henc₁ h₂)

end DropDeadOver

end CatCrypt.GameLang

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.OverImports

/-!
# Soundness over imports on an invariant of the seeds

`Pkg.realizes_sysOver_mapBody` (`Pass/OverImports.lean`) takes an invariant over the states of
the denotation (`DenSt`), kept by every call of the denotation, which lets an instance run
again. The seed of the tree of a package (`TreeSt`) records the used instances and the abort
flag, and an activation refuses a call at a used instance or after an abort
(`Pkg.actDistK`). The form here takes an invariant over seeds and memories, needed only at the
activations of unused instances before an abort, so that it can contain the facts that hold only
because each instance runs once (the facts over array reads of the sites, `Pkg.DenArrInv`, core
`WF.lean`).

## Main results

* `Pkg.actDistK_mapBody_unused` — coupled activations of a package and of its bodies mapped,
  with the simulation needed only at an unused instance before an abort.
* `Pkg.realizes_sysOver_mapBody_conf` — soundness over imports of a map of bodies on an
  invariant of the seeds and memories kept by the activations of unused instances.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

section Sound

variable (ρ : ParamVal) (enc : ExportEnc S I) (P : Pkg S Imp I) (K : KeyedGame Imp.Q Imp.A)

/-- **Coupled activations at unused instances.** As `Pkg.actDistK_mapBody`, with the simulation of
the call programs needed only when the call is at an unused instance before an abort. -/
theorem Pkg.actDistK_mapBody_unused (T : Body S Imp → Body S Imp) (F : Mem S → Mem S)
    (k : K.Key) (s : TreeSt I) (m : Mem S) (σ : K.State) (a : CvCall I)
    (hguard : ∀ o ĩ vs, P.guardOk ρ (F m) s.avail o ĩ vs = P.guardOk ρ m s.avail o ĩ vs)
    (hstep : (s.stopped || s.used a.1 a.2.1) = false → ∀ ι xs b,
      P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b) →
      SimOver ρ (K.oracle k) F id (P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b)
        (P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) (T b)) (m, []) (F m, [])) :
    (P.mapBody T).actDistK ρ enc K k s (F m) σ a =
      (P.actDistK ρ enc K k s m σ a).map fun z => ((z.1.1, F z.1.2.1, z.1.2.2), z.2) := by
  by_cases hsu : (s.stopped || s.used a.1 a.2.1) = true
  · unfold Pkg.actDistK
    simp [hsu, PMF.pure_map]
  · exact P.actDistK_mapBody ρ enc K T F k s m σ a hguard (hstep (by simpa using hsu))

/-- **Soundness over imports of a map of bodies, on an invariant of the seeds.** A package and
the package with its bodies mapped by `T` realize each other at distance `0` over every keyed
game `K` of the imports when, on the seeds and memories of an invariant `Inv` kept by the
activations of unused instances before an abort, the call programs of the two packages at such
an instance are simulated against the oracle of `K` at every key from a memory and its image
under `F`, the guards hold equally at a memory and its image, and `F` keeps the initial
memory. -/
theorem Pkg.realizes_sysOver_mapBody_conf (T : Body S Imp → Body S Imp)
    (F : Mem S → Mem S) (Inv : TreeSt I → Mem S → Prop) (h0 : Inv P.treeInit P.initMem)
    (hF0 : F P.initMem = P.initMem)
    (hguard : ∀ s m, Inv s m → ∀ o ĩ vs,
      P.guardOk ρ (F m) s.avail o ĩ vs = P.guardOk ρ m s.avail o ĩ vs)
    (hkeep : ∀ k s m σ (a : CvCall I), Inv s m → (s.stopped || s.used a.1 a.2.1) = false →
      ∀ z ∈ (P.actDistK ρ enc K k s m σ a).support, Inv z.1.1 z.1.2.1)
    (hstep : ∀ (k : K.Key) (s : TreeSt I) (m : Mem S) (a : CvCall I) ι xs b, Inv s m →
      (s.stopped || s.used a.1 a.2.1) = false →
      P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b) →
      SimOver ρ (K.oracle k) F id (P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b)
        (P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) (T b)) (m, []) (F m, [])) :
    Realizes (P.sysOver ρ enc K) ((P.mapBody T).sysOver ρ enc K) fun _ _ => 0 := by
  classical
  let Y := {y : TreeSt I × Mem S × K.State // Inv y.1 y.2.1}
  let y₀ : Y := ⟨(P.treeInit, P.initMem, K.init), h0⟩
  let lift : TreeSt I × Mem S × K.State → Y := fun y => if h : Inv y.1 y.2.1 then ⟨y, h⟩
    else y₀
  have hinv : ∀ k (y : Y) a, ∀ z ∈ (P.actDistK ρ enc K k y.1.1 y.1.2.1 y.1.2.2 a).support,
      Inv z.1.1 z.1.2.1 := by
    intro k y a z hz
    by_cases hsu : (y.1.1.stopped || y.1.1.used a.1 a.2.1) = true
    · unfold Pkg.actDistK at hz
      simp only [hsu, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact y.2
    · exact hkeep k _ _ _ a y.2 (by simpa using hsu) z hz
  have hlift : ∀ k (y : Y) a, ∀ z ∈ (P.actDistK ρ enc K k y.1.1 y.1.2.1 y.1.2.2 a).support,
      (lift z.1).1 = z.1 := by
    intro k y a z hz
    have h := hinv k y a z hz
    simp only [lift]
    split
    · rfl
    · exact absurd h ‹_›
  let Q : KeyedSys K.Key Y (CvCall I) (CvOut I) :=
    { init := y₀
      step := fun k y a =>
        liftPMF ((P.actDistK ρ enc K k y.1.1 y.1.2.1 y.1.2.2 a).map fun z => (lift z.1, z.2))
      step₀ := fun _ _ => SPComp.fail
      uses := fun _ _ => true }
  have hmap : ∀ {β : Type} (g : TreeSt I × Mem S × K.State → β) k (y : Y) a,
      (P.actDistK ρ enc K k y.1.1 y.1.2.1 y.1.2.2 a).map (fun z => (g (lift z.1).1, z.2)) =
        (P.actDistK ρ enc K k y.1.1 y.1.2.1 y.1.2.2 a).map (fun z => (g z.1, z.2)) := by
    intro β g k y a
    rw [PMF.map, PMF.map]
    exact pmf_bind_congr_on_support _ fun z hz => by
      simp only [Function.comp_apply, hlift k y a z hz]
  have h₁ : Realizes (Q.lazy K.keyDist) (P.treeSysOver ρ enc K) fun _ _ => 0 :=
    KeyedSys.realizes_lazy_of_stepMap Q _ K.keyDist
      (fun y => (P.tree ρ enc (y.1.1, .idle), y.1.2.1, y.1.2.2)) rfl (fun _ _ => rfl)
      (fun _ _ => rfl) fun k y a => by
        rw [treeKSys_step_of_act (P.treeActK_idle ρ enc K k y.1.1 y.1.2.1 y.1.2.2 a)]
        change SPComp.map _ (liftPMF _) = _
        rw [spcomp_map_liftPMF, PMF.map_comp]
        exact congrArg liftPMF (hmap (fun y => (P.tree ρ enc (y.1, .idle), y.2.1, y.2.2)) k y a)
  have h₂ : Realizes (Q.lazy K.keyDist) ((P.mapBody T).treeSysOver ρ enc K) fun _ _ => 0 :=
    KeyedSys.realizes_lazy_of_stepMap Q _ K.keyDist
      (fun y => ((P.mapBody T).tree ρ enc (y.1.1, .idle), F y.1.2.1, y.1.2.2))
      (by
        change ((P.mapBody T).tree ρ enc (P.treeInit, .idle), F P.initMem, K.init) = _
        rw [hF0]
        rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) fun k y a => by
        rw [treeKSys_step_of_act ((P.mapBody T).treeActK_idle ρ enc K k y.1.1 (F y.1.2.1)
          y.1.2.2 a)]
        change SPComp.map _ (liftPMF _) = _
        rw [spcomp_map_liftPMF, PMF.map_comp, P.actDistK_mapBody_unused ρ enc K T F k y.1.1
          y.1.2.1 y.1.2.2 a (hguard _ _ y.2)
          (fun hsu ι xs b hi => hstep k _ _ a ι xs b y.2 hsu hi), PMF.map_comp]
        exact congrArg liftPMF (hmap (fun y => ((P.mapBody T).tree ρ enc (y.1, .idle), F y.2.1,
          y.2.2)) k y a)
  have h₃ := P.realizes_treeSysOver ρ enc K
  have h₄ := (P.mapBody T).realizes_treeSysOver ρ enc K
  intro ζ
  simpa using (((h₃ ζ).triangle (h₁ ζ).symm).triangle (h₂ ζ)).triangle (h₄ ζ).symm

end Sound

end CatCrypt.GameLang

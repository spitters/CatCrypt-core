/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquareKSVert

/-!
# The vertical edge of the key-schedule square: collisions of every drawn share

The collision flag `CollKS` of `TLSSquareKSVert` records a `hello` whose new client share is
the share of an impersonated server or of an exponent the source already generated. A server draws
its exponent in `kSrvRecv`, and that draw is not recorded, so the shares of the generated
exponents need not be pairwise distinct while the flag is unset. The converse of partner
correspondence needs them distinct (`sodh_rep_symm` takes `(σ.1.map G.pub).Nodup`).

This file records every draw.

* `SrcHit`: a step appends an exponent whose share lies in a given list.
* `run_srcHit_le`, `runKS_srcHit_le`, `simCoreKS_srcHit_le`, `simOrc_srcHit_le`: a program
  with at most `m` own queries of the source appends an exponent with a share in `L` with
  probability at most `m · |L| / |S|`; a step of the simulated world, with probability at most
  `|L| / |S|`.
* `dhLog`, `dhPeers`: the log of dishonest handles of the source in a state of the copy, and
  their peer shares. A share generated after a handle `(i, Y)` was logged can equal `Y`, and
  then an honest extract of two generated shares is represented by that dishonest handle: the
  sorted handle of `(c, X)` with `X` the share `i` is `(i, Y)` once the new share is `Y`.
* `xtrQ`, `layer_xtrH`, `ksCopy_dhL`, `kAdv_xtr`, `simCoreKS_dhL`: a query of the copy
  appends at most `xtrQ q` dishonest handles to the log, and an activation of the handshake
  asks at most one extract of a source handle, so a step of the simulated world logs at most one.
* `ksCopy_dhL_fresh`, `run_dhL_fresh`: the peer share of a logged handle is not the share of
  an exponent generated before the query, and, for a program without own queries of the source,
  before its run.
* `CollKS2`: a `hello` that gives a new client session the share of an impersonated server, or
  a step that appends an exponent whose share is the share of an exponent already generated or
  the peer share of a dishonest handle already logged.
* `Psi2`, `simOrc_Psi2`: the number of shares at risk, the generated exponents, the answered
  server sessions and the logged dishonest handles, grows by at most three in a step.
* `collKS2_step_le`, `run_simOrc_collKS2_le`: the step costs at most `Psi2 / |S|`, the number
  of shares at risk over `|S|`, so the flag costs at most `tlsCollBound2`, twice
  `TLSSquareGDH.tlsCollBound` (`tlsCollBound_le_tlsCollBound2`).
* `run_simOrc_world_nodup_collKS2`: at the end of every run that leaves the flag of
  `CollKS2` unset, `World` holds and the shares of the generated exponents are pairwise
  distinct.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSSquareKSVert

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.AKE.X3DHSquare (FEv FOut)
open CatCrypt.Crypto.TLS.KeySchedule (Par KSName)
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.TLSSquareKS
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open scoped ENNReal

section Measure

theorem toOuterMeasure_mono_supp {α : Type} (p : PMF α) {B B' : Set α}
    (h : ∀ a ∈ p.support, a ∈ B → a ∈ B') : p.toOuterMeasure B ≤ p.toOuterMeasure B' := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · by_cases hB : a ∈ B
    · rw [Set.indicator_of_mem hB, Set.indicator_of_mem (h a ha hB)]
    · rw [Set.indicator_of_notMem hB]; exact zero_le
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [Set.indicator, ha]

theorem toOuterMeasure_bind_le_supp {α β : Type} (p : PMF α) (f : α → PMF β) (B : Set β)
    (c : ℝ≥0∞) (h : ∀ a ∈ p.support, (f a).toOuterMeasure B ≤ c) :
    (p.bind f).toOuterMeasure B ≤ c := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc _ ≤ ∑' a, p a * c := tsum_le_tsum fun a => by
          by_cases ha : a ∈ p.support
          · gcongr; exact h a ha
          · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
    _ = c := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem toOuterMeasure_map_le_supp {α β : Type} (p : PMF α) (f : α → β) (B : Set β)
    (B' : Set α) (h : ∀ a ∈ p.support, f a ∈ B → a ∈ B') :
    (p.map f).toOuterMeasure B ≤ p.toOuterMeasure B' := by
  rw [PMF.toOuterMeasure_map_apply]
  exact toOuterMeasure_mono_supp p fun a ha hb => h a ha hb

end Measure

section SrcHit
variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A draw of a share in `L`**: from the state `st₀` of the copy to the state `st`, the
source appended an exponent whose share lies in `L`. -/
def SrcHit (L : List W) (st₀ st : (ksCopy (sodhOf G π0)).State) : Prop :=
  ∃ l, srcL G π0 st = srcL G π0 st₀ ++ l ∧ ∃ e ∈ l, G.pub e ∈ L

theorem not_srcHit_self (L : List W) (st : (ksCopy (sodhOf G π0)).State) :
    ¬ SrcHit G π0 L st st := by
  rintro ⟨l, hl, e, he, -⟩
  have : l = [] := by simpa using hl
  subst this
  cases he

/-- **A program with at most `m` own queries of the source draws a share in `L`** with
probability at most `m · |L| / |S|`. -/
theorem run_srcHit_le {α : Type} (L : List W) (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α)
    (m : ℕ) (hP : P.IsQueryBoundBy ownC m) (st : (ksCopy (sodhOf G π0)).State) :
    (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ()) P st).toOuterMeasure
      {z | SrcHit G π0 L st z.2} ≤ m * (L.length * (Fintype.card Sc : ℝ≥0∞)⁻¹) := by
  induction P generalizing m st with
  | ret a =>
    rw [OracleAdv.run_ret, PMF.toOuterMeasure_pure_apply,
      ite_eq_right (show (a, st) ∉ {z | SrcHit G π0 L st z.2} from not_srcHit_self G π0 L st)]
    exact zero_le
  | rand p k ih =>
    rw [OracleAdv.run_rand]
    exact toOuterMeasure_bind_le_supp _ _ _ _ fun b _ => ih b m (hP b) st
  | query d k ih =>
    obtain ⟨hd, hk⟩ := hP
    rw [OracleAdv.run_query]
    by_cases hown : d = ⟨.src .KEM, .srcOwn ()⟩
    · subst hown
      have h1 : ownC (⟨.src .KEM, .srcOwn ()⟩ : KQ W Tr Hs Sec) = 1 := rfl
      rw [h1] at hd hk
      have hm : ((m - 1 : ℕ) : ℝ≥0∞) * (L.length * (Fintype.card Sc : ℝ≥0∞)⁻¹) +
          L.length * (Fintype.card Sc : ℝ≥0∞)⁻¹ = m * (L.length * (Fintype.card Sc : ℝ≥0∞)⁻¹) := by
        rw [← add_one_mul]
        congr 1
        exact_mod_cast Nat.sub_add_cancel hd
      rcases ksCopy_srcOwn_cases G π0 st with ⟨stF, hF, hL⟩ | ⟨b, hF⟩
      · rw [hF, PMF.bind_map]
        refine le_trans (MeasureTheory.measure_mono (t := {z | (∃ e l', srcL G π0 z.2 =
            srcL G π0 st ++ e :: l' ∧ G.pub e ∈ L) ∨ (∃ e l', srcL G π0 z.2 =
            srcL G π0 st ++ e :: l' ∧ ∃ e' ∈ l', G.pub e' ∈ L)}) ?_) ?_
        · rintro z ⟨l, hl, e, he, hpe⟩
          rcases l with _ | ⟨e0, l'⟩
          · cases he
          · rcases List.mem_cons.1 he with rfl | he'
            · exact Or.inl ⟨e, l', hl, hpe⟩
            · exact Or.inr ⟨e0, l', hl, e, he', hpe⟩
        · rw [Set.ofPred_or]
          refine le_trans (MeasureTheory.measure_union_le _ _) ?_
          rw [← hm, add_comm]
          gcongr
          · refine toOuterMeasure_bind_le_supp _ _ _ _ fun e _ => ?_
            refine le_trans (toOuterMeasure_mono_supp _ fun z hz hB => ?_) (ih _ (m - 1) (hk _)
                (stF e))
            obtain ⟨e1, l', h2, e', he', h3⟩ := hB
            obtain ⟨l, hl, -⟩ := run_srcL_le G π0 _ (m - 1) (hk _) (stF e) z hz
            refine ⟨l, hl, e', ?_, h3⟩
            rw [hL e, h2] at hl
            simp only [List.append_assoc, List.cons_append, List.nil_append,
              List.append_cancel_left_eq, List.cons.injEq] at hl
            rw [← hl.2]; exact he'
          · refine TLSSquareGDH.toOuterMeasure_bind_uniform_le G L _ _ fun e z hz hB => ?_
            obtain ⟨e1, l', h2, h3⟩ := hB
            obtain ⟨l, hl, -⟩ := run_srcL_le G π0 _ (m - 1) (hk _) (stF e) z hz
            rw [hL e, h2] at hl
            simp only [List.append_assoc, List.cons_append, List.nil_append,
              List.append_cancel_left_eq, List.cons.injEq] at hl
            rw [← hl.1]; exact h3
      · rw [hF, PMF.pure_bind]
        refine (ih _ (m - 1) (hk _) st).trans ?_
        rw [← hm]
        exact le_self_add
    · refine toOuterMeasure_bind_le_supp _ _ _ _ fun y hy => ?_
      rcases ksCopy_srcL G π0 st d y hy with h | ⟨h, -⟩
      · refine le_trans (toOuterMeasure_mono_supp _ fun z _ hB => ?_) ((ih y.1 (m - ownC d) (hk
          y.1) y.2).trans ?_)
        · obtain ⟨l, hl, hr⟩ := hB
          exact ⟨l, by rw [hl, h], hr⟩
        · gcongr; omega
      · exact absurd h hown

/-- The same bound for a run against the copy of the simulator, from any key. -/
theorem runKS_srcHit_le {α : Type} (L : List W) (g : KGSt (sodhOf G π0))
    (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α) (m : ℕ) (hP : P.IsQueryBoundBy ownC m) :
    (runKS (sodhOf G π0) g P).toOuterMeasure {z | SrcHit G π0 L g.2 z.2.2} ≤
      m * (L.length * (Fintype.card Sc : ℝ≥0∞)⁻¹) := by
  unfold runKS
  rcases g with ⟨_ | k, st⟩
  · simp only
    refine toOuterMeasure_bind_le_supp _ _ _ _ fun k _ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    exact run_srcHit_le G π0 L P m hP st
  · simp only
    rw [PMF.toOuterMeasure_map_apply]
    exact run_srcHit_le G π0 L P m hP st

end SrcHit

section SimStep
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A property of the handshake state and of the copy is no likelier after a step of the
simulated world than after the core of the step**: the functionality call leaves both. -/
theorem simOrc_toOuterMeasure_le2 (y : KSimSt π VK SK Sig × St (TKey Sec)) (e : TOEv W Tr Sig Sec)
    (Q : KRSt W Tr VK SK Sec → KGSt π → Prop) :
    (simOrc A π y e).toOuterMeasure {x | Q x.2.1.1 x.2.1.2.1} ≤
      (simCoreKS A π y.1 e).toOuterMeasure {r | Q r.1.1 r.1.2.1} := by
  rw [simOrc, PMF.toOuterMeasure_map_apply, simWorldP, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun r => ?_
  by_cases hr : Q r.1.1 r.1.2.1
  · rw [Set.indicator_of_mem (show r ∈ {r : KSimSt π VK SK Sig × (FEv (TKey Sec) ⊕
      TOut W VK SK Sig Sec) | Q r.1.1 r.1.2.1} from hr)]
    calc _ ≤ (simCoreKS A π y.1 e) r * 1 := by
          gcongr; exact toOuterMeasure_le_one _ _
      _ = _ := mul_one _
  · rw [Set.indicator_of_notMem (show r ∉ {r : KSimSt π VK SK Sig × (FEv (TKey Sec) ⊕
      TOut W VK SK Sig Sec) | Q r.1.1 r.1.2.1} from hr)]
    refine le_of_eq ?_
    rw [mul_eq_zero]
    right
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro z hz hzB
    apply hr
    rcases hr2 : r.2 with g | o
    · rw [hr2] at hz
      simp only [PMF.support_map, Set.mem_image] at hz
      obtain ⟨kf, -, rfl⟩ := hz
      exact hzB
    · rw [hr2] at hz
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hzB

end SimStep

section SimHit
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [Fintype Sec] [Nonempty Sec] in
/-- **A step of the core of the simulator draws a share in `L`** with probability at most
`|L| / |S|`: every event runs one program with at most one own query of the source. -/
theorem simCoreKS_srcHit_le (L : List W) (y : KSimSt (sodhOf G π0) VK SK Sig)
    (e : TOEv W Tr Sig Sec) :
    (simCoreKS A (sodhOf G π0) y e).toOuterMeasure {r | SrcHit G π0 L y.2.1.2 r.1.2.1.2} ≤
      L.length * (Fintype.card Sc : ℝ≥0∞)⁻¹ := by
  have hrun : ∀ {α : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α),
      P.IsQueryBoundBy ownC 1 →
      (runKS (sodhOf G π0) y.2.1 P).toOuterMeasure {z | SrcHit G π0 L y.2.1.2 z.2.2} ≤
        L.length * (Fintype.card Sc : ℝ≥0∞)⁻¹ := fun P hP => by
    simpa using runKS_srcHit_le G π0 L y.2.1 P 1 hP
  have hpure : ∀ (r : KSimSt (sodhOf G π0) VK SK Sig × (FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec)),
      r.1.2.1.2 = y.2.1.2 →
      (PMF.pure r).toOuterMeasure {r | SrcHit G π0 L y.2.1.2 r.1.2.1.2} ≤
        L.length * (Fintype.card Sc : ℝ≥0∞)⁻¹ := fun r hr => by
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_right (show r ∉ {r : KSimSt (sodhOf G π0) VK SK Sig ×
      (FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec) | SrcHit G π0 L y.2.1.2 r.1.2.1.2} from by
        simp only [Set.mem_ofPred_eq, hr]; exact not_srcHit_self G π0 L _)]
    exact zero_le
  rcases e with h | e
  · exact hpure _ rfl
  · cases e with
    | corrupt pid =>
      by_cases hp : kPending y.1 pid = true
      · simp only [simCoreKS, hp, ↓reduceIte]
        exact hpure _ rfl
      · simp only [simCoreKS, hp, Bool.false_eq_true, ↓reduceIte]
        refine (toOuterMeasure_map_le_supp _ _ _ {z : (KRSt W Tr VK SK Sec × TOut W VK SK Sig
            Sec) × KGSt (sodhOf G π0) |
          SrcHit G π0 L y.2.1.2 z.2.2} ?_).trans
          (hrun _ (kAdv_own A _ true y.1 _))
        intro p _ hp
        exact hp
    | srvRecv sid pid X =>
      simp only [simCoreKS]
      refine (toOuterMeasure_map_le_supp _ _ _ {z : (KRSt W Tr VK SK Sec × TOut W VK SK Sig
          Sec) × KGSt (sodhOf G π0) |
          SrcHit G π0 L y.2.1.2 z.2.2} ?_).trans
        (hrun _ (kSrvRecv_own A _ y.1 _ X))
      intro p _ hp
      split at hp <;> exact hp
    | cliRecv sid pid Y sg sf =>
      simp only [simCoreKS]
      refine (toOuterMeasure_map_le_supp _ _ _ {z : (KRSt W Tr VK SK Sec × TOut W VK SK Sig
          Sec) × KGSt (sodhOf G π0) |
          SrcHit G π0 L y.2.1.2 z.2.2} ?_).trans
        (hrun _ ((kCliRecv_own A _ true y.1 _ Y sg sf).mono (by omega)))
      intro p _ hp
      exact hp
    | srvFin sid pid cfin =>
      simp only [simCoreKS]
      refine (toOuterMeasure_map_le_supp _ _ _ {z : (KRSt W Tr VK SK Sec × TOut W VK SK Sig
          Sec) × KGSt (sodhOf G π0) |
          SrcHit G π0 L y.2.1.2 z.2.2} ?_).trans
        (hrun _ ((kSrvFin_own A _ y.1 _ cfin).mono (by omega)))
      intro p _ hp
      exact hp
    | _ =>
      simp only [simCoreKS]
      refine (toOuterMeasure_map_le_supp _ _ _ {z : (KRSt W Tr VK SK Sec × TOut W VK SK Sig
          Sec) × KGSt (sodhOf G π0) |
          SrcHit G π0 L y.2.1.2 z.2.2} ?_).trans
        (hrun _ (kAdv_own A _ true y.1 _))
      intro p _ hp
      exact hp

/-- **A step of the simulated world draws a share in `L`** with probability at most
`|L| / |S|`. -/
theorem simOrc_srcHit_le (L : List W) (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec))
    (e : TOEv W Tr Sig Sec) :
    (simOrc A (sodhOf G π0) y e).toOuterMeasure {x | SrcHit G π0 L y.1.2.1.2 x.2.1.2.1.2} ≤
      L.length * (Fintype.card Sc : ℝ≥0∞)⁻¹ :=
  (simOrc_toOuterMeasure_le2 A (sodhOf G π0) y e
    fun _ g => SrcHit G π0 L y.1.2.1.2 g.2).trans (simCoreKS_srcHit_le A G π0 L y.1 e)

end SimHit

section DhLog
open CatCrypt.Crypto.TLS.KeySchedule (sodhStep SodhSt sortH dhRep)
variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The log of dishonest handles of the source in a state of the copy. -/
noncomputable def dhLog (st : (ksCopy (sodhOf G π0)).State) : List ((ℕ × W) × W) :=
  (st.2.2.2 (Ix.src KSName.KEM)).2.2.2.1

/-- The peer shares of the dishonest handles logged by the source. -/
noncomputable def dhPeers (st : (ksCopy (sodhOf G π0)).State) : List W :=
  (dhLog G π0 st).map fun p => p.1.2

/-- The log of dishonest handles in a state of the indexed sum. -/
noncomputable def dhI (s : isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames))) :
    List ((ℕ × W) × W) := (s (Ix.src KSName.KEM)).2.2.2.1

/-- **One query of the source** appends at most one dishonest handle to its log, at an extract
whose peer share is not the share of a generated exponent. -/
theorem sodhStep_dhL (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool) (σ : SodhSt Sc W Sec)
    (q : Unit ⊕ (ℕ × W) × Sec) :
    ∀ z ∈ (sodhStep G xhs u b σ q).support,
      z.2.2.1 = σ.2.1 ∨ ∃ x : (ℕ × W) × Sec, q = Sum.inr x ∧ ∃ Z,
        z.2.2.1 = σ.2.1 ++ [(x.1, Z)] ∧
        σ.1.findIdx? (fun y => decide (G.pub y = x.1.2)) = none := by
  intro z hz
  cases q with
  | inl u0 =>
    left
    simp only [sodhStep, PMF.support_map, Set.mem_image] at hz
    obtain ⟨e, -, rfl⟩ := hz
    rfl
  | inr x =>
    rcases h1 : σ.1[x.1.1]? with _ | e
    · left
      simp only [sodhStep, h1, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rfl
    · rcases h2 : σ.1.findIdx? (fun y => decide (G.pub y = x.1.2)) with _ | j
      · simp only [sodhStep, h1, h2, PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        show (dhRep σ.2.1 x.1 (G.exp x.1.2 e)).2 = σ.2.1 ∨ _
        unfold dhRep
        split
        · left; rfl
        · exact Or.inr ⟨x, rfl, G.exp x.1.2 e, rfl, h2⟩
      · cases b
        · left
          simp only [sodhStep, h1, h2, Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
            Set.mem_singleton_iff] at hz
          subst hz
          rfl
        · rcases h3 : σ.2.2 (sortH G x.1 e j, x.2) with _ | v
          · left
            simp only [sodhStep, h1, h2, h3, ↓reduceIte, PMF.support_map, Set.mem_image] at hz
            obtain ⟨v, -, rfl⟩ := hz
            rfl
          · left
            simp only [sodhStep, h1, h2, h3, ↓reduceIte, PMF.support_pure,
              Set.mem_singleton_iff] at hz
            subst hz
            rfl

/-- **A step of the source in the indexed sum** appends at most one dishonest handle to the log,
at an extract query. -/
theorem isum_src_dhL (s : isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)))
    (m : KSName) (c : CQ KSName String (ℕ × W) Unit W Tr Hs Sec)
    {x : (Σ _ : Ix KSName, CA KSName (ℕ × W) W Tr Hs Sec) ×
      isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames))}
    (hx : x ∈ (isumOracle (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)) s
      ⟨.src m, c⟩).support) :
    ∃ v, x.2 = Function.update s (.src m) v ∧
      (v.2.2.2.1 = (s (.src m)).2.2.2.1 ∨
        ∃ (sh : ℕ × W) (salt : Sec), c = .srcXtr sh salt ∧ ∃ Z,
          v.2.2.2.1 = (s (.src m)).2.2.2.1 ++ [(sh, Z)] ∧
          ((s (.src m)).2.2.1).findIdx? (fun y => decide (G.pub y = sh.2)) = none) := by
  unfold isumOracle lazyStep at hx
  rw [PMF.support_map] at hx
  obtain ⟨r', hr', rfl⟩ := hx
  rw [PMF.mem_support_bind_iff] at hr'
  obtain ⟨k, -, hr'⟩ := hr'
  rw [PMF.support_map] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  obtain ⟨x', hx', hre⟩ :=
    (mem_simOracle_impl (srcAdapt (N := KSName) (L := String) (SH := ℕ × W) (SQ := Unit)
      (SA := W) (W := W) (A := Tr) (Hs := Hs) (Sec := Sec))
      ((((IS G π0).src m).game ((cfgIdeal (IS G π0)).s m)).oracle k) _ c r).mp hr
  subst hre
  refine ⟨(some k, x'.1.1, x'.2), rfl, ?_⟩
  cases c with
  | srcOwn sq =>
    left
    simp only [srcAdapt] at hx'
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx'
    obtain ⟨y, hy, hx'⟩ := hx'
    have hy' : y ∈ (sodhStep G (π0.F.xhs) π0.u ((cfgIdeal (IS G π0)).s m) _
      (Sum.inl sq)).support := hy
    simp only [sodhStep, PMF.support_map, Set.mem_image] at hy'
    obtain ⟨e, -, rfl⟩ := hy'
    erw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx'
    subst hx'
    rfl
  | srcXtr sh salt =>
    simp only [srcAdapt] at hx'
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx'
    obtain ⟨y, hy, hx'⟩ := hx'
    have hy' : y ∈ (sodhStep G (π0.F.xhs) π0.u ((cfgIdeal (IS G π0)).s m) _
        (Sum.inr (sh, salt))).support := hy
    have h1 := sodhStep_dhL G (π0.F.xhs) π0.u _ _ _ y hy'
    rcases hyy : y.1 with a' | r2 <;> rw [hyy] at hx' <;>
      (erw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx'; subst hx') <;>
      rcases h1 with h | ⟨xq, hq, Z, hl, hfi⟩
    · exact Or.inl h
    · have hxq : xq = (sh, salt) := (Sum.inr.inj hq).symm
      subst hxq
      exact Or.inr ⟨sh, salt, rfl, Z, hl, hfi⟩
    · exact Or.inl h
    · have hxq : xq = (sh, salt) := (Sum.inr.inj hq).symm
      subst hxq
      exact Or.inr ⟨sh, salt, rfl, Z, hl, hfi⟩
  | _ =>
    left
    simp only [srcAdapt, OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx'
    subst hx'
    rfl

/-- The charge of a query of the hub: one for an extract query of a source, zero for every
other. -/
def xtrH : HQ KSName String (ℕ × W) Unit W Tr Hs Sec → ℕ
  | ⟨.src _, .srcXtr _ _⟩ => 1
  | _ => 0

/-- **A step of the hub** appends at most `xtrH q` dishonest handles to the log of the source. -/
theorem hubOrc_dhL (o : Option Bool)
    (s : isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)))
    (q : HQ KSName String (ℕ × W) Unit W Tr Hs Sec)
    (y : HA KSName (ℕ × W) W Tr Hs Sec ×
      (Option Bool × isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames))))
    (hy : y ∈ (hubOrc (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames) (o, s) q).support) :
    ∃ l, dhI G π0 y.2.2 = dhI G π0 s ++ l ∧ l.length ≤ xtrH q ∧
      ∀ p ∈ l, (srcI G π0 s).findIdx? (fun w => decide (G.pub w = p.1.2)) = none := by
  rcases hubOrc_cases _ _ _ o s q y hy with ⟨-, x, hx, rfl⟩ | ⟨b, -, rfl⟩
  · obtain ⟨i, c⟩ := q
    rcases i with _ | n | n
    · obtain ⟨r, -, -, h2⟩ := isum_hash_step _ _ _ s c hx
      refine ⟨[], ?_, by simp, by simp⟩
      simp only [dhI, h2, List.append_nil]
      rw [Function.update_of_ne (by simp)]
    · obtain ⟨r, -, -, h2⟩ := isum_key_step _ _ _ s n c hx
      refine ⟨[], ?_, by simp, by simp⟩
      simp only [dhI, h2, List.append_nil]
      rw [Function.update_of_ne (by simp)]
    · obtain ⟨v, h2, h3⟩ := isum_src_dhL G π0 s n c hx
      by_cases hn : n = KSName.KEM
      · subst hn
        rcases h3 with h3 | ⟨sh, salt, hc, Z, he, hfi⟩
        · exact ⟨[], by simpa [dhI, h2] using h3, by simp, by simp⟩
        · subst hc
          refine ⟨[(sh, Z)], by simpa [dhI, h2] using he, by simp [xtrH], ?_⟩
          simpa [srcI] using hfi
      · refine ⟨[], ?_, by simp, by simp⟩
        simp only [dhI, h2, List.append_nil]
        rw [Function.update_of_ne (by simpa [eq_comm] using hn)]
  · exact ⟨[], by simp, by simp, by simp⟩

/-- The charge of a query of the adversary's interface: one for an extract of a source handle
and for an extract query of a source, zero for every other. -/
def xtrQ : HQ KSName String (ℕ × W) Unit W Tr Hs Sec → ℕ
  | ⟨.key _, .xtr _ (.src _ _)⟩ => 1
  | ⟨.src _, .srcXtr _ _⟩ => 1
  | _ => 0

/-- A registration asks no extract query of a source. -/
theorem setK_xtrH {b : ℕ} (h : GH KSName (ℕ × W) Tr) (hon : Bool) (v : Sec) :
    (setK (N := KSName) (L := String) (SQ := Unit) (SA := W) (W := W) (Hs := Hs) (Sec := Sec)
      h hon v).IsQueryBoundBy xtrH b :=
  (fwd_isQueryBoundBy (SA := W) xtrH
    (⟨.key h.name, .set h hon v⟩ : HQ KSName String (ℕ × W) Unit W Tr Hs Sec)).mono
      (by simp [xtrH])

/-- **The extract step asks at most one extract query of a source.** -/
theorem doXtr_xtrH (I : KDInst KSName String (ℕ × W) Unit W W Tr Hs Sec) (n : KSName)
    (h₁ h₂ : GH KSName (ℕ × W) Tr) : (doXtr I n h₁ h₂).IsQueryBoundBy xtrH 1 := by
  unfold doXtr
  split <;> (try split) <;> (try split) <;>
    first
    | exact refuse_isQueryBoundBy _ _
    | exact evalK_isQueryBoundBy _ _ _ (by simp [xtrH]) fun _ _ => setK_xtrH _ _ _
    | exact getK_isQueryBoundBy _ _ (by simp [xtrH]) fun _ _ =>
        ⟨by simp [xtrH], fun x => by
          dsimp only
          split
          · exact setK_xtrH _ _ _
          · exact refuse_isQueryBoundBy _ _⟩

/-- **An extract step at a handle that is not a source handle asks none.** -/
theorem doXtr_xtrH0 (I : KDInst KSName String (ℕ × W) Unit W W Tr Hs Sec) (n : KSName)
    (h₁ h₂ : GH KSName (ℕ × W) Tr) (hs : ∀ m sh, h₂ ≠ .src m sh) :
    (doXtr I n h₁ h₂).IsQueryBoundBy xtrH 0 := by
  unfold doXtr
  split <;> (try split) <;> (try split) <;>
    first
    | exact refuse_isQueryBoundBy _ _
    | exact evalK_isQueryBoundBy _ _ _ (by simp [xtrH]) fun _ _ => setK_xtrH _ _ _
    | exact absurd rfl (hs _ _)

/-- **The expand step asks no extract query of a source.** -/
theorem doXpd_xtrH (I : KDInst KSName String (ℕ × W) Unit W W Tr Hs Sec) (n : KSName)
    (h : GH KSName (ℕ × W) Tr) (x : Tr) : (doXpd I n h x).IsQueryBoundBy xtrH 0 := by
  unfold doXpd
  split <;> (try split) <;>
    first
    | exact refuse_isQueryBoundBy _ _
    | exact hasK_isQueryBoundBy _ _ (by simp [xtrH])
        (digK_isQueryBoundBy _ _ (by simp [xtrH]) fun _ => by
          first
          | exact evalK_isQueryBoundBy _ _ _ (by simp [xtrH]) fun _ _ => setK_xtrH _ _ _
          | (split
             · exact evalK_isQueryBoundBy _ _ _ (by simp [xtrH]) fun _ _ => setK_xtrH _ _ _
             · exact refuse_isQueryBoundBy _ _))

/-- The charge of a query of the hub is at most its charge at the adversary's interface. -/
theorem xtrH_le_xtrQ (q : HQ KSName String (ℕ × W) Unit W Tr Hs Sec) : xtrH q ≤ xtrQ q := by
  obtain ⟨d, x⟩ := q
  cases d <;> cases x <;> simp [xtrH, xtrQ]

/-- **A query to the layer asks at most `xtrQ q` extract queries of a source.** -/
theorem layer_xtrH (I : KDInst KSName String (ℕ × W) Unit W W Tr Hs Sec) (S : KSName → Bool)
    (q : HQ KSName String (ℕ × W) Unit W Tr Hs Sec) :
    ((layer I S).step () q).IsQueryBoundBy xtrH (xtrQ q) := by
  obtain ⟨i, c⟩ := q
  rcases i with _ | n | n <;>
    rcases c with ⟨h, hon, v⟩ | h | h | ⟨h, y⟩ | ⟨h₁, h₂⟩ | ⟨h, a⟩ | a | sq | ⟨sh, salt⟩
  all_goals first
    | exact (fwd_isQueryBoundBy _ _).mono (xtrH_le_xtrQ _)
    | skip
  · simp only [layer]
    split
    · exact refuse_isQueryBoundBy _ _
    · exact (fwd_isQueryBoundBy _ _).mono (xtrH_le_xtrQ _)
  · simp only [layer]
    split
    · cases h₂
      case src m sh => exact (doXtr_xtrH I _ _ _).mono (by simp [xtrQ])
      all_goals exact (doXtr_xtrH0 I _ _ _ (by simp)).mono (Nat.zero_le _)
    · exact (fwd_isQueryBoundBy _ _).mono (xtrH_le_xtrQ _)
  · simp only [layer]
    split
    · exact (doXpd_xtrH I _ _ _).mono (Nat.zero_le _)
    · exact (fwd_isQueryBoundBy _ _).mono (xtrH_le_xtrQ _)

/-- **A program with at most `m` extract queries of a source** appends at most `m` dishonest
handles to the log along its run against the hub. -/
theorem run_dhL_hub {α : Type}
    (P : OracleAdv (HQ KSName String (ℕ × W) Unit W Tr Hs Sec) (HA KSName (ℕ × W) W Tr Hs Sec) α)
    (m : ℕ) (hP : P.IsQueryBoundBy xtrH m)
    (st : Option Bool × isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames))) :
    ∀ z ∈ (OracleAdv.run (hubOrc (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)) P
      st).support, ∃ l, dhI G π0 z.2.2 = dhI G π0 st.2 ++ l ∧ l.length ≤ m := by
  induction P generalizing m st with
  | ret a =>
    intro z hz
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hz
    subst hz
    exact ⟨[], by simp, by simp⟩
  | rand p k ih =>
    intro z hz
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨b, -, hz⟩ := hz
    exact ih b m (hP b) st z hz
  | query d k ih =>
    intro z hz
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨hd, hk⟩ := hP
    obtain ⟨l1, h1, hl1, -⟩ := hubOrc_dhL G π0 st.1 st.2 d y hy
    obtain ⟨l2, h2, hl2⟩ := ih y.1 (m - xtrH d) (hk y.1) y.2 z hz
    refine ⟨l1 ++ l2, ?_, ?_⟩
    · rw [h2, h1, List.append_assoc]
    · simp only [List.length_append]
      omega

/-- **One query of the copy of the key-schedule game** appends at most `xtrQ q` dishonest
handles to the log of the source. -/
theorem ksCopy_dhL (st : (ksCopy (sodhOf G π0)).State)
    (q : HQ KSName String (ℕ × W) Unit W Tr Hs Sec)
    (z : HA KSName (ℕ × W) W Tr Hs Sec × (ksCopy (sodhOf G π0)).State)
    (hz : z ∈ ((ksCopy (sodhOf G π0)).oracle () st q).support) :
    ∃ l, dhLog G π0 z.2 = dhLog G π0 st ++ l ∧ l.length ≤ xtrQ q := by
  rcases outL_step_cases (I := IS G π0) q with hq | ⟨hq, -⟩
  · have h0 := ksOracle_refuse (orc := hubOrc (IS G π0) (cfgIdeal (IS G π0))
      (inList appKeyNames)) hq st hz
    exact ⟨[], by simp only [dhLog, h0, List.append_nil], by simp⟩
  · obtain ⟨w, hw, h1, h2⟩ := ksOracle_fwd (orc := hubOrc (IS G π0) (cfgIdeal (IS G π0))
      (inList appKeyNames)) hq st hz
    obtain ⟨l, hl, hlen⟩ := run_dhL_hub G π0 _ (xtrQ q) (layer_xtrH (IS G π0) allN q) st.2.2 w hw
    refine ⟨l, ?_, hlen⟩
    simp only [dhLog, h2]
    exact hl

/-- **A program without own queries of the source** appends dishonest handles whose peer shares
are not the shares of the exponents generated before its run. -/
theorem run_dhL_hub_noOwn {α : Type}
    (P : OracleAdv (HQ KSName String (ℕ × W) Unit W Tr Hs Sec) (HA KSName (ℕ × W) W Tr Hs Sec) α)
    (m : ℕ) (hP : P.IsQueryBoundBy xtrH m) (hN : NoOwn P)
    (st : Option Bool × isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames))) :
    ∀ z ∈ (OracleAdv.run (hubOrc (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)) P
      st).support, ∃ l, dhI G π0 z.2.2 = dhI G π0 st.2 ++ l ∧ l.length ≤ m ∧
        ∀ p ∈ l, (srcI G π0 st.2).findIdx? (fun w => decide (G.pub w = p.1.2)) = none := by
  induction P generalizing m st with
  | ret a =>
    intro z hz
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hz
    subst hz
    exact ⟨[], by simp, by simp, by simp⟩
  | rand p k ih =>
    intro z hz
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨b, -, hz⟩ := hz
    exact ih b m (hP b) (hN b) st z hz
  | query d k ih =>
    intro z hz
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨hd, hk⟩ := hP
    obtain ⟨hn1, hn2⟩ := hN
    obtain ⟨l1, h1, hl1, hf1⟩ := hubOrc_dhL G π0 st.1 st.2 d y hy
    have hs : srcI G π0 y.2.2 = srcI G π0 st.2 := by
      rcases hubOrc_srcI G π0 st.1 st.2 d y hy with h | ⟨rfl, -⟩
      · exact h
      · exact absurd trivial hn1
    obtain ⟨l2, h2, hl2, hf2⟩ := ih y.1 (m - xtrH d) (hk y.1) (hn2 y.1) y.2 z hz
    refine ⟨l1 ++ l2, by rw [h2, h1, List.append_assoc], ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · intro p hp
      rcases List.mem_append.1 hp with hp1 | hp2
      · exact hf1 p hp1
      · rw [← hs]
        exact hf2 p hp2

/-- **One query of the copy appends only fresh dishonest handles**: the peer share of a handle the
query logs is not the share of an exponent generated before the query. -/
theorem ksCopy_dhL_fresh (st : (ksCopy (sodhOf G π0)).State)
    (q : HQ KSName String (ℕ × W) Unit W Tr Hs Sec)
    (z : HA KSName (ℕ × W) W Tr Hs Sec × (ksCopy (sodhOf G π0)).State)
    (hz : z ∈ ((ksCopy (sodhOf G π0)).oracle () st q).support) :
    ∃ l, dhLog G π0 z.2 = dhLog G π0 st ++ l ∧ l.length ≤ xtrQ q ∧
      ∀ p ∈ l, (srcL G π0 st).findIdx? (fun w => decide (G.pub w = p.1.2)) = none := by
  rcases outL_step_cases (I := IS G π0) q with hq | ⟨hq, -⟩
  · have h0 := ksOracle_refuse (orc := hubOrc (IS G π0) (cfgIdeal (IS G π0))
      (inList appKeyNames)) hq st hz
    exact ⟨[], by simp only [dhLog, h0, List.append_nil], by simp, by simp⟩
  · obtain ⟨w, hw, h1, h2⟩ := ksOracle_fwd (orc := hubOrc (IS G π0) (cfgIdeal (IS G π0))
      (inList appKeyNames)) hq st hz
    rcases layer_step_cases (IS G π0) q with hl | hl
    · rw [hl, mem_run_fwd] at hw
      obtain ⟨x, hx, rfl⟩ := hw
      obtain ⟨l, hlq, hlen, hf⟩ := hubOrc_dhL G π0 st.2.2.1 st.2.2.2 q x hx
      refine ⟨l, ?_, hlen.trans (xtrH_le_xtrQ q), hf⟩
      simp only [dhLog, h2]
      exact hlq
    · obtain ⟨l, hlq, hlen, hf⟩ := run_dhL_hub_noOwn G π0 _ (xtrQ q)
        (layer_xtrH (IS G π0) allN q) hl st.2.2 w hw
      refine ⟨l, ?_, hlen, hf⟩
      simp only [dhLog, h2]
      exact hlq

end DhLog

section XtrCount

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

/-- **The derivation of the handshake secrets** asks one extract of a source handle. -/
theorem hsSecrets_xtr {α : Type} (sh : ℕ × W) (t1 : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α) (k : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α)
    {n : ℕ} (hf : (fail.toAdv A).IsQueryBoundBy xtrQ n)
    (hk : ∀ hs, ((k hs).toAdv A).IsQueryBoundBy xtrQ n) :
    ((hsSecrets a0 sh t1 fail k).toAdv A).IsQueryBoundBy xtrQ (n + 1) := by
  unfold hsSecrets
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n + 1) (by simp [xtrQ]) (by omega)
    (hf.mono (by omega)) fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n + 1) (by simp [xtrQ]) (by omega)
    (hf.mono (by omega)) fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 1) (r := n) (by simp [xtrQ]) (by omega) hf fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [xtrQ]) (by omega) hf fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [xtrQ]) (by omega) hf fun _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [xtrQ]) (by omega) hf
    fun _ _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [xtrQ]) (by omega) hf
    fun _ _ => ?_
  exact hk _

/-- **The derivation of the key of a session** asks no extract of a source handle. -/
theorem appKeys_xtr {α : Type} (hHS : KHd W Tr) (tSF tCF : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α) (k : TKey Sec → HProg W Tr Hs VK SK Sig Sec α)
    {n : ℕ} (hf : (fail.toAdv A).IsQueryBoundBy xtrQ n)
    (hk : ∀ s, ((k s).toAdv A).IsQueryBoundBy xtrQ n) :
    ((appKeys a0 hHS tSF tCF fail k).toAdv A).IsQueryBoundBy xtrQ n := by
  unfold appKeys
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [xtrQ]) (by omega) hf fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [xtrQ]) (by omega) hf fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [xtrQ]) (by omega) hf fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [xtrQ]) (by omega) hf fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [xtrQ]) (by omega) hf fun _ => ?_
  refine askHdl_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [xtrQ]) (by omega) hf fun _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [xtrQ]) (by omega) hf
    fun _ _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [xtrQ]) (by omega) hf
    fun _ _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [xtrQ]) (by omega) hf
    fun _ _ => ?_
  refine askKey_isQueryBoundBy A _ _ _ (e := 0) (r := n) (by simp [xtrQ]) (by omega) hf
    fun _ _ => ?_
  exact hk _

theorem ltProg_xtr (s : KRSt W Tr VK SK Sec) (pid : PartyId)
    (k : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec
      (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec)) {n : ℕ}
    (h : ∀ l s', ((k l s').toAdv A).IsQueryBoundBy xtrQ n) :
    ((ltProg s pid k).toAdv A).IsQueryBoundBy xtrQ n := by
  unfold ltProg
  split
  · exact h _ _
  · exact keygen_isQueryBoundBy A _ _ fun l => h _ _

theorem kHello_xtr (s : KRSt W Tr VK SK Sec) (x : Inst) :
    ((kHello (Hs := Hs) (Sig := Sig) s x).toAdv A).IsQueryBoundBy xtrQ 0 := by
  unfold kHello
  split
  · split
    · split
      · trivial
      · exact ask_isQueryBoundBy A _ _ (r := 0) (e := 0) (by simp [xtrQ]) (by omega)
          fun a => by
            beta_reduce
            split
            · trivial
            · trivial
    · trivial
  · trivial

theorem kSrvRecv_xtr (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W) :
    ((kSrvRecv (Hs := Hs) A a0 s x X).toAdv A).IsQueryBoundBy xtrQ 1 := by
  unfold kSrvRecv
  split
  · split
    · refine ltProg_xtr A s _ _ fun l s₁ => ?_
      refine ask_isQueryBoundBy A _ _ (r := 1) (e := 0) (by simp [xtrQ]) (by omega) fun a => ?_
      beta_reduce
      split
      · refine sign_isQueryBoundBy A _ _ _ _ fun sg => ?_
        refine hsSecrets_xtr A a0 _ _ _ _ (n := 0) trivial fun hk => ?_
        exact fin_isQueryBoundBy A _ _ _ _ _ (fin_isQueryBoundBy A _ _ _ _ _ trivial)
      · trivial
    · trivial
  · trivial

theorem kCliRecv_xtr (filt : Bool) (s : KRSt W Tr VK SK Sec) (x : Inst) (Y : W)
    (sg : Sig) (sf : Sec) :
    ((kCliRecv (Hs := Hs) A a0 filt s x Y sg sf).toAdv A).IsQueryBoundBy xtrQ 1 := by
  unfold kCliRecv
  split
  · split
    · refine ltProg_xtr A s _ _ fun l s₁ => ?_
      refine hsSecrets_xtr A a0 _ _ _ _ (n := 0) trivial fun hk => ?_
      refine fin_isQueryBoundBy A _ _ _ _ _ ?_
      split
      · refine fin_isQueryBoundBy A _ _ _ _ _ ?_
        exact appKeys_xtr A a0 _ _ _ _ _ (n := 0) trivial fun _ => trivial
      · trivial
    · trivial
  · trivial

theorem kSrvFin_xtr (s : KRSt W Tr VK SK Sec) (x : Inst) (cfin : Sec) :
    ((kSrvFin (Hs := Hs) (Sig := Sig) A a0 s x cfin).toAdv A).IsQueryBoundBy xtrQ 0 := by
  unfold kSrvFin
  split
  · split
    · exact appKeys_xtr A a0 _ _ _ _ _ (n := 0) trivial fun _ => trivial
    · trivial
  · trivial

/-- **An activation of the adversary port** asks at most one extract of a source handle. -/
theorem kAdv_xtr (filt : Bool) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec) :
    ((kAdv (Hs := Hs) A a0 filt s e).toAdv A).IsQueryBoundBy xtrQ 1 := by
  cases e with
  | idle => trivial
  | poll => trivial
  | pub pid =>
    simp only [kAdv]
    exact ltProg_xtr A s _ _ fun _ _ => trivial
  | corrupt pid =>
    simp only [kAdv]
    split
    · trivial
    · exact ltProg_xtr A s _ _ fun _ _ => trivial
  | hello sid pid => exact (kHello_xtr A s _).mono (by omega)
  | srvRecv sid pid X => exact kSrvRecv_xtr A a0 s _ X
  | cliRecv sid pid Y sg sf => exact kCliRecv_xtr A a0 filt s _ Y sg sf
  | srvFin sid pid cfin => exact (kSrvFin_xtr A a0 s _ cfin).mono (by omega)
  | kdf _ => trivial

end XtrCount

section DhStep
variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A program asking at most `m` extracts of source handles** appends at most `m` dishonest
handles to the log of the source. -/
theorem run_dhL_le {α : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α) (m : ℕ)
    (hP : P.IsQueryBoundBy xtrQ m) (st : (ksCopy (sodhOf G π0)).State) :
    ∀ z ∈ (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ()) P st).support,
      ∃ l, dhLog G π0 z.2 = dhLog G π0 st ++ l ∧ l.length ≤ m := by
  induction P generalizing m st with
  | ret a =>
    intro z hz
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hz
    subst hz
    exact ⟨[], by simp, by simp⟩
  | rand p k ih =>
    intro z hz
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨b, -, hz⟩ := hz
    exact ih b m (hP b) st z hz
  | query d k ih =>
    intro z hz
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨hd, hk⟩ := hP
    obtain ⟨l1, h1, hl1⟩ := ksCopy_dhL G π0 st d y hy
    obtain ⟨l2, h2, hl2⟩ := ih y.1 (m - xtrQ d) (hk y.1) y.2 z hz
    refine ⟨l1 ++ l2, by rw [h2, h1, List.append_assoc], ?_⟩
    simp only [List.length_append]
    omega

/-- The same from any key of the copy of the simulator. -/
theorem runKS_dhL_le {α : Type} (g : KGSt (sodhOf G π0))
    (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α) (m : ℕ)
    (hP : P.IsQueryBoundBy xtrQ m) :
    ∀ z ∈ (runKS (sodhOf G π0) g P).support,
      ∃ l, dhLog G π0 z.2.2 = dhLog G π0 g.2 ++ l ∧ l.length ≤ m := by
  intro z hz
  unfold runKS at hz
  rcases g with ⟨_ | k, g⟩
  · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
    obtain ⟨k, -, y, hy, rfl⟩ := hz
    exact run_dhL_le G π0 P m hP g y hy
  · simp only [PMF.mem_support_map_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact run_dhL_le G π0 P m hP g y hy

/-- **A program without own queries of the source** logs only handles whose peer shares are not
the shares of the exponents generated before its run: the generated exponents do not change
along it. -/
theorem run_dhL_fresh {α : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α) (m : ℕ)
    (hP : P.IsQueryBoundBy xtrQ m) (hO : P.IsQueryBoundBy ownC 0)
    (st : (ksCopy (sodhOf G π0)).State) :
    ∀ z ∈ (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ()) P st).support,
      ∃ l, dhLog G π0 z.2 = dhLog G π0 st ++ l ∧ l.length ≤ m ∧
        ∀ p ∈ l, (srcL G π0 st).findIdx? (fun w => decide (G.pub w = p.1.2)) = none := by
  induction P generalizing m st with
  | ret a =>
    intro z hz
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hz
    subst hz
    exact ⟨[], by simp, by simp, by simp⟩
  | rand p k ih =>
    intro z hz
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨b, -, hz⟩ := hz
    exact ih b m (hP b) (hO b) st z hz
  | query d k ih =>
    intro z hz
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨hd, hk⟩ := hP
    obtain ⟨hd0, hk0⟩ := hO
    obtain ⟨l1, h1, hl1, hf1⟩ := ksCopy_dhL_fresh G π0 st d y hy
    have hs : srcL G π0 y.2 = srcL G π0 st := by
      rcases ksCopy_srcL G π0 st d y hy with h | ⟨rfl, -⟩
      · exact h
      · have : ownC (⟨.src .KEM, .srcOwn ()⟩ : KQ W Tr Hs Sec) = 1 := rfl
        omega
    obtain ⟨l2, h2, hl2, hf2⟩ := ih y.1 (m - xtrQ d) (hk y.1) ((hk0 y.1).mono (by omega)) y.2 z hz
    refine ⟨l1 ++ l2, by rw [h2, h1, List.append_assoc], ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · intro p hp
      rcases List.mem_append.1 hp with hp1 | hp2
      · exact hf1 p hp1
      · rw [← hs]
        exact hf2 p hp2

end DhStep

section DhStep2
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A step of the core of the simulator** appends at most one dishonest handle to the log of
the source. -/
theorem simCoreKS_dhL (y : KSimSt (sodhOf G π0) VK SK Sig) (e : TOEv W Tr Sig Sec) :
    ∀ r ∈ (simCoreKS A (sodhOf G π0) y e).support,
      ∃ l, dhLog G π0 r.1.2.1.2 = dhLog G π0 y.2.1.2 ++ l ∧ l.length ≤ 1 := by
  intro r hr
  rcases e with h | e
  · simp only [simCoreKS, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨[], by simp, by simp⟩
  · cases e with
    | corrupt pid =>
      by_cases hp : kPending y.1 pid = true
      · simp only [simCoreKS, hp, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hr
        subst hr
        exact ⟨[], by simp, by simp⟩
      · simp only [simCoreKS, hp, Bool.false_eq_true, ↓reduceIte, PMF.support_map,
          Set.mem_image] at hr
        obtain ⟨p, hp1, rfl⟩ := hr
        exact runKS_dhL_le G π0 y.2.1 _ 1 (kAdv_xtr A _ true y.1 _) p hp1
    | srvRecv sid pid X =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      obtain ⟨l, hl, hlen⟩ := runKS_dhL_le G π0 y.2.1 _ 1 (kSrvRecv_xtr A _ y.1 _ X) p hp1
      by_cases hc : (kImpersonated y.1 (sid, pid) X && (p.1.1.srv (sid, pid)).isSome) = true
      · simp only [hc, ↓reduceIte]
        exact ⟨l, hl, hlen⟩
      · simp only [hc, ↓reduceIte]
        exact ⟨l, hl, hlen⟩
    | cliRecv sid pid Y sg sf =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact runKS_dhL_le G π0 y.2.1 _ 1 (kCliRecv_xtr A _ true y.1 _ Y sg sf) p hp1
    | srvFin sid pid cfin =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact runKS_dhL_le G π0 y.2.1 _ 1 ((kSrvFin_xtr A _ y.1 _ cfin).mono (by omega)) p hp1
    | _ =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact runKS_dhL_le G π0 y.2.1 _ 1 (kAdv_xtr A _ true y.1 _) p hp1

/-- The number of shares at risk of a drawn share: the generated exponents, the server sessions
that have answered, and the dishonest handles logged by the source. -/
noncomputable def Psi2 (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) : ℕ :=
  Psi G π0 y + (dhLog G π0 y.1.2.1.2).length

/-- **A step of the simulated world adds at most three shares at risk**: a generated exponent, an
answered server session, and a logged dishonest handle. -/
theorem simOrc_Psi2 (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (hy : FinSrv G π0 y)
    (e : TOEv W Tr Sig Sec) :
    ∀ z ∈ (simOrc A (sodhOf G π0) y e).support,
      FinSrv G π0 z.2 ∧ Psi2 G π0 z.2 ≤ Psi2 G π0 y + 3 := by
  intro z hz
  obtain ⟨hfin, hpsi⟩ := simOrc_Psi A G π0 y hy e z hz
  refine ⟨hfin, ?_⟩
  obtain ⟨r, hr, -, h2⟩ := simOrc_core A G π0 y e z hz
  obtain ⟨l, hl, hlen⟩ := simCoreKS_dhL A G π0 y.1 e r hr
  have hd : dhLog G π0 z.2.1.2.1.2 = dhLog G π0 y.1.2.1.2 ++ l := (congrArg (dhLog G π0) h2).trans hl
  simp only [Psi2, hd, List.length_append]
  omega

theorem simInitW_psi2 :
    Psi2 G π0 (simInitW A (sodhOf G π0) : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) = 0 := by
  have h2 : dhLog G π0 (ksCopy (sodhOf G π0)).init = [] := rfl
  simp only [Psi2, (simInitW_psi A G π0).2]
  show 0 + (dhLog G π0 (ksCopy (sodhOf G π0)).init).length = 0
  rw [h2]
  simp

end DhStep2

section Bound2

/-- **The widened collision bound** of an oracle adversary with at most `n` queries: twice the
bound `TLSSquareGDH.tlsCollBound`, for at most three shares at risk per step instead of two —
a drawn share of the source, a received share of an answered server session, and a logged
dishonest handle. -/
noncomputable def tlsCollBound2 (S : Type) [Fintype S] (n : ℕ) : ℝ≥0∞ :=
  (2 * n * n : ℝ≥0∞) / Fintype.card S

theorem tlsCollBound_le_tlsCollBound2 (S : Type) [Fintype S] (n : ℕ) :
    TLSSquareGDH.tlsCollBound S n ≤ tlsCollBound2 S n := by
  unfold TLSSquareGDH.tlsCollBound tlsCollBound2
  refine ENNReal.div_le_div_right ?_ _
  rw [mul_assoc]
  exact le_mul_of_one_le_left zero_le one_le_two

end Bound2

section CollKS2
variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The collision of every draw** on the simulated world: the step gives a new client session
the share of an impersonated server, or the source appends an exponent whose share is the share of
an exponent it already generated, whether a `hello` or a server draws it, or the peer share of a
dishonest handle it already logged. The last clause is the collision that makes a fresh server
session inherit the dishonest representative of an earlier client extract. -/
def CollKS2 (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (_e : TOEv W Tr Sig Sec)
    (x : TOOut W VK SK Sig Sec × (KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec))) : Prop :=
  (∃ (c : Inst) (p : ℕ × W), y.1.1.eph c = none ∧ x.2.1.1.eph c = some p ∧
      ImpShare A y.1.1 c p.2) ∨
    SrcHit G π0 ((srcL G π0 y.1.2.1.2).map G.pub ++ dhPeers G π0 y.1.2.1.2)
      y.1.2.1.2 x.2.1.2.1.2

open Classical in
noncomputable instance (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (e : TOEv W Tr Sig Sec)
    (x : TOOut W VK SK Sig Sec × (KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec))) :
    Decidable (CollKS2 A G π0 y e x) := Classical.propDecidable _

/-- **A step of the simulated world is a collision of a draw with probability at most the number
of shares at risk over `|S|`**: the impersonated shares cost the answered server sessions, the
generated shares cost the generated exponents. -/
theorem collKS2_step_le (hT : TLSSquareGDH.TrInj A.toTrOps)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (hy : FinSrv G π0 y)
    (e : TOEv W Tr Sig Sec) :
    (simOrc A (sodhOf G π0) y e).toOuterMeasure {x | CollKS2 A G π0 y e x} ≤
      Psi2 G π0 y * (Fintype.card Sc : ℝ≥0∞)⁻¹ := by
  have h1 : (simOrc A (sodhOf G π0) y e).toOuterMeasure {x | ∃ (c : Inst) (p : ℕ × W),
      y.1.1.eph c = none ∧ x.2.1.1.eph c = some p ∧ ImpShare A y.1.1 c p.2} ≤
        ((SrvDom y.1.1).ncard : ℝ≥0∞) * (Fintype.card Sc : ℝ≥0∞)⁻¹ := by
    refine (simOrc_toOuterMeasure_le A (sodhOf G π0) y e fun s' => ∃ (c : Inst) (p : ℕ × W),
      y.1.1.eph c = none ∧ s'.eph c = some p ∧ ImpShare A y.1.1 c p.2).trans ?_
    by_cases hh : ∃ sid pid, e = .inr (.hello sid pid)
    · obtain ⟨sid, pid, rfl⟩ := hh
      obtain ⟨L1, hL1, hL1m⟩ := exists_imp_list A hT y.1.1 hy
      simp only [simCoreKS, kAdv, PMF.toOuterMeasure_map_apply]
      refine le_trans (MeasureTheory.measure_mono ?_)
        ((runKS_hello_le A G π0 y.1.2.1 y.1.1 (sid, pid) L1).trans ?_)
      · rintro z ⟨c, p, h1, h2, h3⟩
        exact ⟨c, p, h1, h2, hL1m c _ h3⟩
      · gcongr
    · push Not at hh
      have h0 : (simCoreKS A (sodhOf G π0) y.1 e).toOuterMeasure
          {r | ∃ (c : Inst) (p : ℕ × W), y.1.1.eph c = none ∧ r.1.1.eph c = some p ∧
            ImpShare A y.1.1 c p.2} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        rintro r hr ⟨c, p, h1, h2, -⟩
        exact simCoreKS_eph A (sodhOf G π0) y.1 e (fun a b => hh a b) r hr c p h1 h2
      rw [h0]
      exact zero_le
  have h2 := simOrc_srcHit_le A G π0
    ((srcL G π0 y.1.2.1.2).map G.pub ++ dhPeers G π0 y.1.2.1.2) y e
  rw [List.length_append, List.length_map, dhPeers, List.length_map] at h2
  have hU : {x | CollKS2 A G π0 y e x} = {x | ∃ (c : Inst) (p : ℕ × W),
      y.1.1.eph c = none ∧ x.2.1.1.eph c = some p ∧ ImpShare A y.1.1 c p.2} ∪
      {x | SrcHit G π0 ((srcL G π0 y.1.2.1.2).map G.pub ++ dhPeers G π0 y.1.2.1.2)
        y.1.2.1.2 x.2.1.2.1.2} := rfl
  rw [hU]
  refine (MeasureTheory.measure_union_le _ _).trans ?_
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  simp only [Psi2, Psi, Nat.cast_add]
  ring

/-- **The flag of every draw costs at most `tlsCollBound`**, by the sum form of the bound with
at most two new shares at risk per step. -/
theorem run_simOrc_collKS2_le (hT : TLSSquareGDH.TrInj A.toTrOps) {β : Type}
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) (n : ℕ) (hB : B.IsQueryBound n) :
    (OracleAdv.run (OracleAdv.flagWhen (CollKS2 A G π0) (simOrc A (sodhOf G π0))) B
      (simInitW A (sodhOf G π0), false)).toOuterMeasure {y | y.2.2 = true} ≤
        tlsCollBound2 Sc n := by
  obtain ⟨hf, -⟩ := simInitW_psi A G π0
  have h := OracleAdv.run_flagWhen_le_sum_of_inv (simOrc A (sodhOf G π0)) (CollKS2 A G π0)
    (FinSrv G π0) (Psi2 G π0) 3 (fun L => (L : ℝ≥0∞) * (Fintype.card Sc : ℝ≥0∞)⁻¹)
    (fun a b hab => by simp only; gcongr) (fun s d hs x hx => simOrc_Psi2 A G π0 s hs d x hx)
    (fun s d hs => collKS2_step_le A G π0 hT s hs d) B n hB _ hf
  refine h.trans ?_
  rw [simInitW_psi2 A G π0]
  unfold tlsCollBound2
  rw [div_eq_mul_inv, ← Finset.sum_mul]
  gcongr
  have hs : ∑ i ∈ Finset.range n, (0 + i * 3) ≤ 2 * n * n := by
    simp only [zero_add, ← Finset.sum_mul]
    calc (∑ i ∈ Finset.range n, i) * 3 ≤ (∑ i ∈ Finset.range n, i) * 2 * 2 := by omega
      _ = n * (n - 1) * 2 := by rw [Finset.sum_range_id_mul_two]
      _ ≤ n * n * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left n (Nat.sub_le n 1))
      _ = 2 * n * n := by ring
  exact_mod_cast hs

/-- **Outside the collision, an appended share is new**: no exponent that a step appends has the
share of an exponent generated before the step or the peer share of a dishonest handle logged
before it. This is the clause of `CollKS2` that a step of the simulated world uses. -/
theorem not_collKS2_new_share (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec))
    (e : TOEv W Tr Sig Sec)
    (x : TOOut W VK SK Sig Sec × (KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)))
    (hc : ¬ CollKS2 A G π0 y e x) (l : List Sc)
    (hl : srcL G π0 x.2.1.2.1.2 = srcL G π0 y.1.2.1.2 ++ l) (a : Sc) (ha : a ∈ l) :
    G.pub a ∉ (srcL G π0 y.1.2.1.2).map G.pub ∧ G.pub a ∉ dhPeers G π0 y.1.2.1.2 := by
  constructor
  · exact fun hm => hc (Or.inr ⟨l, hl, a, ha, List.mem_append_left _ hm⟩)
  · exact fun hm => hc (Or.inr ⟨l, hl, a, ha, List.mem_append_right _ hm⟩)

/-- The shares of the generated exponents, pairwise distinct. -/
def SrcNodup (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) : Prop :=
  ((srcL G π0 y.1.2.1.2).map G.pub).Nodup

/-- **A step that is not a collision of a draw** keeps `World` and the distinctness of the
generated shares. -/
theorem collKS2_step_inv (hT : TLSSquareGDH.TrInj A.toTrOps)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec))
    (hy : World A y.1.1 y.2 ∧ SrcNodup G π0 y) (e : TOEv W Tr Sig Sec)
    (x : TOOut W VK SK Sig Sec × (KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)))
    (hx : x ∈ (simOrc A (sodhOf G π0) y e).support) (hc : ¬ CollKS2 A G π0 y e x) :
    World A x.2.1.1 x.2.2 ∧ SrcNodup G π0 x.2 := by
  refine ⟨world_simOrc A (sodhOf G π0) hT y hy.1 e x hx
    fun c p h1 h2 hI => hc (Or.inl ⟨c, p, h1, h2, hI⟩), ?_⟩
  obtain ⟨r, hr, -, h2⟩ := simOrc_core A G π0 y e x hx
  obtain ⟨l, hl, hlen⟩ := simCoreKS_srcL A G π0 y.1 e r hr
  have hl' : srcL G π0 x.2.1.2.1.2 = srcL G π0 y.1.2.1.2 ++ l := (congrArg (srcL G π0) h2).trans hl
  have hn : ∀ a ∈ l, G.pub a ∉ (srcL G π0 y.1.2.1.2).map G.pub :=
    fun a ha hm => hc (Or.inr ⟨l, hl', a, ha, List.mem_append_left _ hm⟩)
  have h0 : ((srcL G π0 y.1.2.1.2).map G.pub).Nodup := hy.2
  unfold SrcNodup
  rw [hl', List.map_append]
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simpa using h0
  · rw [List.nodup_append]
    refine ⟨h0, List.nodup_singleton _, ?_⟩
    intro u hu v hv huv
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hv
    subst hv
    exact hn a List.mem_cons_self (huv ▸ hu)
  · simp at hlen

/-- **The invariant along a run of the simulated world with the flag of every draw**: at the end
of a run that ends with the flag unset, `World` holds and the shares of the generated exponents
are pairwise distinct, the hypothesis `(σ.1.map G.pub).Nodup` of `sodh_rep_symm`. -/
theorem run_simOrc_world_nodup_collKS2 (hT : TLSSquareGDH.TrInj A.toTrOps) {β : Type}
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) :
    ∀ z ∈ (OracleAdv.run (OracleAdv.flagWhen (CollKS2 A G π0) (simOrc A (sodhOf G π0))) B
      (simInitW A (sodhOf G π0), false)).support,
      z.2.2 = false → World A z.2.1.1.1 z.2.1.2 ∧ SrcNodup G π0 z.2.1 :=
  run_flagWhen_inv (simOrc A (sodhOf G π0)) (CollKS2 A G π0)
    (fun y => World A y.1.1 y.2 ∧ SrcNodup G π0 y)
    (fun s d hs x hx hb => collKS2_step_inv A G π0 hT s hs d x hx hb) B _
    ⟨world_init A, by
      change ((srcL G π0 (ksCopy (sodhOf G π0)).init).map G.pub).Nodup
      rw [show srcL G π0 (ksCopy (sodhOf G π0)).init = [] from rfl]
      exact List.nodup_nil⟩

end CollKS2

end CatCrypt.Crypto.AKE.TLSSquareKSVert

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.Worlds

/-!
# Generic key-schedule square: a stage asks each of its names once

The use-once obligation of the early sampling (`run_split_early`) for programs built from the
queries of stages. The TLS proof shows it for its two derivations, `usesOnceH_hsSecrets` and
`usesOnceH_appKeys` of `TLSSquareKSCouple`; here it is proved once for every stage.

* `usesOnce_askHdlG_off`, `usesOnce_askKeyG_off`: a query off the coordinate, followed by the
  continuation or the failure.
* `usesOnce_xpdAll_off`, `usesOnce_xpdAll_on`: the expand steps of a list of names ask the step of
  a name outside the list never, and of a name in a list without repetition once.
* `usesOnce_getAll`: the reads of keys ask no extract or expand step.
* `usesOnce_stageProg_off`, `usesOnce_stageProg_on`: **a stage asks the extract or expand step of
  `m` at most once**: never when `m` is neither its extracted name nor an output, once when `m` is
  one of its outputs and the outputs are distinct.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.KeySchedule

section StageUse

variable {N L SH SQ SA W A Hs Sec T VK SK Sig α : Type} [DecidableEq N]
  (Al : GAlg T VK SK Sig Sec) (m : N)

/-- A handle query off the coordinate keeps the use of the coordinate of its two branches. -/
theorem usesOnce_askHdlG_off (b : Bool) (q : HQ N L SH SQ W A Hs Sec)
    (fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α)
    (k : GH N SH A → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α) (hq : nuL m q = false)
    (hf : UsesOnce (nuL m) b (fail.toAdv Al)) (hk : ∀ h, UsesOnce (nuL m) b ((k h).toAdv Al)) :
    UsesOnce (nuL m) b ((askHdlG q fail k).toAdv Al) := by
  refine usesOnce_query_off _ _ _ _ hq fun a => ?_
  rcases a with ⟨i, c⟩
  cases c <;> first | exact hk _ | exact hf

/-- A key query off the coordinate keeps the use of the coordinate of its two branches. -/
theorem usesOnce_askKeyG_off (b : Bool) (q : HQ N L SH SQ W A Hs Sec)
    (fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α)
    (k : Sec → Bool → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α) (hq : nuL m q = false)
    (hf : UsesOnce (nuL m) b (fail.toAdv Al))
    (hk : ∀ v hon, UsesOnce (nuL m) b ((k v hon).toAdv Al)) :
    UsesOnce (nuL m) b ((askKeyG q fail k).toAdv Al) := by
  refine usesOnce_query_off _ _ _ _ hq fun a => ?_
  rcases a with ⟨i, c⟩
  cases c <;> first | exact hk _ _ | exact hf

variable (hp : GH N SH A) (arg : N → A) (fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α)

/-- **The expand steps of names other than `m` never ask the step of `m`.** -/
theorem usesOnce_xpdAll_off (b : Bool) (hf : UsesOnce (nuL m) b (fail.toAdv Al)) :
    ∀ (ns : List N) (k : List (GH N SH A) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α),
      m ∉ ns → (∀ hs, UsesOnce (nuL m) b ((k hs).toAdv Al)) →
      UsesOnce (nuL m) b ((xpdAll hp arg fail ns k).toAdv Al)
  | [], k, _, hk => hk []
  | n :: ns, k, hm, hk => by
    have hn : n ≠ m := fun e => hm (e ▸ List.mem_cons_self)
    refine usesOnce_askHdlG_off Al m b _ fail _ (by simp [nuL, hn]) hf fun h => ?_
    exact usesOnce_xpdAll_off b hf ns _ (fun h' => hm (List.mem_cons_of_mem _ h'))
      fun hs => hk (h :: hs)

/-- **The expand steps of a list of distinct names ask the step of `m` at most once**, when the
failure and the continuation do not ask it. -/
theorem usesOnce_xpdAll_on (hf : UsesOnce (nuL m) true (fail.toAdv Al)) :
    ∀ (ns : List N) (k : List (GH N SH A) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α),
      ns.Nodup → (∀ hs, UsesOnce (nuL m) true ((k hs).toAdv Al)) →
      UsesOnce (nuL m) false ((xpdAll hp arg fail ns k).toAdv Al)
  | [], k, _, hk => (hk []).of_true
  | n :: ns, k, hnd, hk => by
    obtain ⟨hnn, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hn : n = m
    · subst hn
      refine usesOnce_query_on _ _ _ (by simp [nuL]) fun a => ?_
      rcases a with ⟨i, c⟩
      cases c <;> first
        | exact usesOnce_xpdAll_off Al n hp arg fail true hf ns _ hnn fun hs => hk (_ :: hs)
        | exact hf
    · refine usesOnce_askHdlG_off Al m false _ fail _ (by simp [nuL, hn]) hf.of_true fun h => ?_
      exact usesOnce_xpdAll_on hf ns _ hnd' fun hs => hk (h :: hs)

/-- **The reads of keys ask no extract or expand step.** -/
theorem usesOnce_getAll (b : Bool) (hf : UsesOnce (nuL m) b (fail.toAdv Al)) :
    ∀ (hs : List (GH N SH A)) (k : List (Sec × Bool) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α),
      (∀ vs, UsesOnce (nuL m) b ((k vs).toAdv Al)) →
      UsesOnce (nuL m) b ((getAll fail hs k).toAdv Al)
  | [], k, hk => hk []
  | h :: hs, k, hk =>
    usesOnce_askKeyG_off Al m b _ fail _ rfl hf fun v hon =>
      usesOnce_getAll b hf hs _ fun vs => hk ((v, hon) :: vs)

/-- **A stage asks the steps of a name that it neither extracts nor expands never.** -/
theorem usesOnce_stageProg_off (b : Bool) (st : Stage N L) (hs hi : GH N SH A)
    (hprk : st.prk ≠ m) (hout : m ∉ st.outs.map Prod.fst)
    (hf : UsesOnce (nuL m) b (fail.toAdv Al))
    (k : GH N SH A → List (GH N SH A) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α)
    (hk : ∀ h hs', UsesOnce (nuL m) b ((k h hs').toAdv Al)) :
    UsesOnce (nuL m) b ((stageProg st hs hi arg fail k).toAdv Al) :=
  usesOnce_askHdlG_off Al m b _ fail _ (by simp [nuL, hprk]) hf fun h =>
    usesOnce_xpdAll_off Al m h arg fail b hf _ _ hout fun hs' => hk h hs'

/-- **A stage asks the step of one of its outputs at most once**, when its outputs are distinct
and its extracted name is not `m`. -/
theorem usesOnce_stageProg_on (st : Stage N L) (hs hi : GH N SH A) (hprk : st.prk ≠ m)
    (hnd : (st.outs.map Prod.fst).Nodup) (hf : UsesOnce (nuL m) true (fail.toAdv Al))
    (k : GH N SH A → List (GH N SH A) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α)
    (hk : ∀ h hs', UsesOnce (nuL m) true ((k h hs').toAdv Al)) :
    UsesOnce (nuL m) false ((stageProg st hs hi arg fail k).toAdv Al) :=
  usesOnce_askHdlG_off Al m false _ fail _ (by simp [nuL, hprk]) hf.of_true fun h =>
    usesOnce_xpdAll_on Al m h arg fail hf _ _ hnd fun hs' => hk h hs'

end StageUse

/-! ## A chain of stages -/

section Chain

variable {N L SH SQ SA W A Hs Sec T VK SK Sig α : Type}

/-- **The queries of a chain of stages**: each stage extracts from the first output of the
previous stage (the chaining key; the given salt handle for the first stage) and the input handle
of the stage, and expands its outputs. The continuation receives the output handles of every
stage. -/
def chainProg (arg : N → A) (inH : Stage N L → GH N SH A)
    (fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α) :
    List (Stage N L) → GH N SH A →
      (List (List (GH N SH A)) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α) →
        KProg N L SH SQ SA W A Hs Sec T VK SK Sig α
  | [], _, k => k []
  | st :: sts, hs, k => stageProg st hs (inH st) arg fail fun _ outs =>
      chainProg arg inH fail sts (outs.headD hs) fun rest => k (outs :: rest)

variable [DecidableEq N] (Al : GAlg T VK SK Sig Sec) (m : N) (arg : N → A)
  (inH : Stage N L → GH N SH A) (fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α)

/-- A chain of stages none of which extracts or expands `m` never asks the steps of `m`. -/
theorem usesOnce_chainProg_off (b : Bool) (hf : UsesOnce (nuL m) b (fail.toAdv Al)) :
    ∀ (sts : List (Stage N L)) (hs : GH N SH A)
      (k : List (List (GH N SH A)) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α),
      (∀ st ∈ sts, st.prk ≠ m ∧ m ∉ st.outs.map Prod.fst) →
      (∀ r, UsesOnce (nuL m) b ((k r).toAdv Al)) →
      UsesOnce (nuL m) b ((chainProg arg inH fail sts hs k).toAdv Al)
  | [], _, k, _, hk => hk []
  | st :: sts, hs, k, hst, hk => by
    obtain ⟨h1, h2⟩ := hst st List.mem_cons_self
    exact usesOnce_stageProg_off Al m arg fail b st hs (inH st) h1 h2 hf _ fun _ outs =>
      usesOnce_chainProg_off b hf sts _ _ (fun st' h => hst st' (List.mem_cons_of_mem _ h))
        fun r => hk (outs :: r)

/-- **A chain of stages asks the steps of `m` at most once**, when no stage extracts `m` and the
expanded names of the chain are distinct. -/
theorem usesOnce_chainProg_on (hf : UsesOnce (nuL m) true (fail.toAdv Al)) :
    ∀ (sts : List (Stage N L)) (hs : GH N SH A)
      (k : List (List (GH N SH A)) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α),
      (∀ st ∈ sts, st.prk ≠ m) → ((sts.flatMap Stage.outs).map Prod.fst).Nodup →
      (∀ r, UsesOnce (nuL m) true ((k r).toAdv Al)) →
      UsesOnce (nuL m) false ((chainProg arg inH fail sts hs k).toAdv Al)
  | [], _, k, _, _, hk => (hk []).of_true
  | st :: sts, hs, k, hprk, hnd, hk => by
    rw [List.flatMap_cons, List.map_append] at hnd
    have hnd1 : (st.outs.map Prod.fst).Nodup := hnd.sublist (List.sublist_append_left _ _)
    have hnd2 : ((sts.flatMap Stage.outs).map Prod.fst).Nodup :=
      hnd.sublist (List.sublist_append_right _ _)
    have hprk' : ∀ st' ∈ sts, st'.prk ≠ m := fun st' h => hprk st' (List.mem_cons_of_mem _ h)
    by_cases hm : m ∈ st.outs.map Prod.fst
    · refine usesOnce_stageProg_on Al m arg fail st hs (inH st) (hprk st List.mem_cons_self) hnd1
        hf _ fun _ outs => ?_
      refine usesOnce_chainProg_off Al m arg inH fail true hf sts _ _ (fun st' h => ⟨hprk' st' h,
        fun h' => ?_⟩) fun r => hk (outs :: r)
      have hm2 : m ∈ (sts.flatMap Stage.outs).map Prod.fst := by
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp h'
        exact List.mem_map.mpr ⟨o, List.mem_flatMap.mpr ⟨st', h, ho⟩, rfl⟩
      exact (List.nodup_append.mp hnd).2.2 _ hm _ hm2 rfl
    · exact usesOnce_stageProg_off Al m arg fail false st hs (inH st) (hprk st List.mem_cons_self)
        hm hf.of_true _ fun _ outs =>
          usesOnce_chainProg_on hf sts _ _ hprk' hnd2 fun r => hk (outs :: r)

/-- **The whole chain of a well-formed stage list asks the steps of each session-key name at
most once** (the use-once obligation of `run_split_early_spec` for the key derivation of one
session). -/
theorem usesOnce_chainProg_spec (S : KSSpec N L) (hS : S.WF) (hm : m ∈ S.keyNames)
    (hf : UsesOnce (nuL m) true (fail.toAdv Al)) (hs : GH N SH A)
    (k : List (List (GH N SH A)) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α)
    (hk : ∀ r, UsesOnce (nuL m) true ((k r).toAdv Al)) :
    UsesOnce (nuL m) false ((chainProg arg inH fail S.stages hs k).toAdv Al) := by
  have hmo : m ∈ S.outs.map Prod.fst := by
    simp only [KSSpec.keyNames, List.mem_filter] at hm
    exact hm.1
  refine usesOnce_chainProg_on Al m arg inH fail hf S.stages hs k (fun st hst e => ?_)
    hS.outs_nodup hk
  exact hS.disj m (e ▸ List.mem_map.mpr ⟨st, hst, rfl⟩) hmo

end Chain

end CatCrypt.Crypto.AKE.KSGen

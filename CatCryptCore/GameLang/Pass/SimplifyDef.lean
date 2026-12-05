/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.DefFact
public import CatCryptCore.GameLang.Pass.SimplifyElse
public import CatCryptCore.GameLang.Seq
public import CatCryptCore.GameLang.Pass.DropBranch
public import CatCryptCore.GameLang.Pass.GameOfOver
public import CatCryptCore.GameLang.SeedInv

/-!
# `simplify` with the facts at definitions

CryptoVerif's `simplify` uses, in a branch of a `find` that requires `y[e]`, the facts that hold
at the definition of `y`, including those that another oracle establishes for an array it defines.
`Body.simpDef` is `Body.simpElse` (core `Pass/SimplifyElse.lean`) with, in a branch requiring
`y[e]`, the instance at the indices `e` of every checked fact `D` at the definition of `y`
(`DefFact.inst`): the arrays of `D.defd` defined at `e` and the facts of `D` with `e` for the
indices of the declaration. A `find` whose every branch condition the facts of its branch refute
is replaced by its else body.

The instance is used only while the running call has not written `y` (the list `W` of the
variables written so far): the cells of `y` are then those of the memory before the call, where
the facts hold along the system of the game (`Pkg.defFacts_kept`), and the call extends that
memory (`DefCtx`), which keeps them (`DefFact.holdsAt_mono`).

The soundness theorem is stated for a package with imports, over every keyed game of its imports.
The pass reads arrays at indices other than the current ones, so its simulation holds only at an
unused instance: there the arguments and definitions of the instance are undefined and the call
extends the memory. The invariant of seeds and memories `Pkg.SeedInv` (`GameLang/SeedInv.lean`)
gives both, and `Pkg.realizes_sysOver_mapBody_conf` (core `Pass/OverImportsConf.lean`) asks the
simulation only there. The game form follows by `Pkg.realizes_game_of_over`.

## Main definitions

* `DefFact.inst`, `DefFacts.instAt`, `brFactsD` — the facts of a branch.
* `Body.simpDef`, `Branches.simpDef` — simplification with the facts at definitions.
* `simplifyDef`, `PassCert.simplifyDef`, `Step.simplifyDef` — the pass, its certificate, its step.

## Main results

* `DefFact.holds_inst`, `DefFacts.holds_instAt` — the instances hold where the array is defined.
* `simOver_findL` — simulation at a `find` of the left program only.
* `Pkg.defFact_step_over` — an activation keeps a fact at a definition.
* `Body.simOver_simpDef`, `Branches.simOver_simpDef` — simulation of a body against an oracle.
* `Pkg.simOver_callProg_simpDef` — simulation of the call programs at an unused instance.
* `simplifyDef_sound_over`, `simplifyDef_sound` — soundness at bound `0` over imports and on
  games, under properties of the encoding only.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Instances of the facts -/

/-- The instance of a fact at the definition of `y` at the index terms `ix` of a read `y[ix]`:
the arrays of `defd` defined at `ix`, and the facts with `ix` for the indices `is`. -/
def DefFact.inst (D : DefFact S) (ix : List (Exp S)) : PathFacts S :=
  D.defd.map (fun d => (Exp.isDef d.1 ix, true)) ++
    D.facts.map fun f => (f.1.subst (fun z jx => .var z jx) (idxLookup D.is ix), f.2)

/-- The instances of the facts `Ds` at the required arrays `defd` of a branch, for the facts
whose variable is not in `W`. -/
def DefFacts.instAt (Ds : List (DefFact S)) (W : List Var) (defd : List (Var × List (Exp S))) :
    PathFacts S :=
  defd.flatMap fun d =>
    (Ds.filter fun D => D.y == d.1 && !W.contains D.y).flatMap fun D => D.inst d.2

/-- The facts of the body of a branch `(us, defd, c)`: the instances of the facts at definitions
at its required arrays, the instances of the elsefind facts and the branch facts. -/
def brFactsD (Ds : List (DefFact S)) (F : PathFacts S) (E : ElseFacts S) (W : List Var)
    (us : List (Var × ParamId)) (defd : List (Var × List (Exp S))) (c : Exp S) : PathFacts S :=
  DefFacts.instAt Ds (us.map Prod.fst ++ W) defd ++ (E.inst us defd ++ brFacts F us defd c)

/-- The facts under which the condition of a branch `(us, defd, _)` is rewritten: those of
`brFactsD` without the condition, which hold at a candidate where the requirements are
defined. -/
def condFacts (Ds : List (DefFact S)) (F : PathFacts S) (E : ElseFacts S) (W : List Var)
    (us : List (Var × ParamId)) (defd : List (Var × List (Exp S))) : PathFacts S :=
  DefFacts.instAt Ds (us.map Prod.fst ++ W) defd ++
    (E.inst us defd ++
      (defd.map (fun d => (Exp.isDef d.1 d.2, true)) ++ F.kill (us.map Prod.fst)))

/-- **The instance of a fact holds where the array is defined**: at a memory where the fact
holds at the cell of the values of `ix`. -/
theorem DefFact.holds_inst {D : DefFact S} (hwf : D.wfB = true) {m : Mem S} {ι : IdxEnv}
    {ix : List (Exp S)} (h : D.HoldsAt m ((Exp.evalList (m.env ι) ix).map S.valIdx)) :
    (D.inst ix).Holds (m.env ι) := by
  obtain ⟨hn, hd, hf⟩ := DefFact.wf_of_wfB hwf
  obtain ⟨hl, hdef, hfact⟩ := h
  have hl' : D.is.length = ix.length := by
    rw [← hl, List.length_map, Exp.evalList_eq_map, List.length_map]
  intro cb hcb
  rcases List.mem_append.1 hcb with hcb | hcb
  · obtain ⟨d, hdm, rfl⟩ := List.mem_map.1 hcb
    have h1 := hdef d hdm
    rw [hd d hdm, DefFact.defd_zip hn hl.symm] at h1
    change decide (S.boolVal ((m.arr d.1 ((Exp.evalList (m.env ι) ix).map S.valIdx)).isSome) =
      S.boolVal true) = true
    rw [h1]
    simp
  · obtain ⟨f, hfm, rfl⟩ := List.mem_map.1 hcb
    rw [← hfact f hfm]
    dsimp only
    congr 1
    refine congrArg (· = S.boolVal true) (Exp.eval_subst_readsAt (V := D.vars) hn hl'
      (fun z _ => ?_) f.1 (hf f hfm))
    rw [DefFact.read_zip hn hl.symm]
    rfl

/-- **The instances at the required arrays of a branch hold** where the arrays are defined and
the facts whose variable is not in `W` hold. -/
theorem DefFacts.holds_instAt {Ds : List (DefFact S)} {W : List Var}
    {defd : List (Var × List (Exp S))} {m : Mem S} {ι : IdxEnv}
    (hDs : ∀ D ∈ Ds, D.y ∉ W → D.wfB = true ∧ D.Holds m)
    (hd : ∀ d ∈ defd, (m.env ι).defd d.1 (Exp.evalList (m.env ι) d.2) = true) :
    (DefFacts.instAt Ds W defd).Holds (m.env ι) := by
  intro cb hcb
  simp only [DefFacts.instAt, List.mem_flatMap, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at hcb
  obtain ⟨d, hdm, D, ⟨hDm, hy, hW⟩, hcb⟩ := hcb
  have hW' : D.y ∉ W := by simpa using hW
  obtain ⟨hwf, hH⟩ := hDs D hDm hW'
  have h1 := hd d hdm
  change ((m.arr d.1 ((Exp.evalList (m.env ι) d.2).map S.valIdx)).isSome) = true at h1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h1
  rw [← hy] at hv
  exact DefFact.holds_inst hwf (hH _ v hv) cb hcb

/-! ## The memory of a call -/

/-- The memory of a running call extends the memory `m1` before it: the variables `V` written by
the call and the variables `X` it may still write are undefined at the indices of the call in
`m1`, and the memory differs from `m1` only at cells of `V` at these indices. -/
def DefCtx (m1 : Mem S) (ι : IdxEnv) (V X : List Var) (m : Mem S) : Prop :=
  (∀ z ∈ V ++ X, m1.arr z ι.vals = none) ∧ ∀ z w, m.arr z w ≠ m1.arr z w → z ∈ V ∧ w = ι.vals

namespace DefCtx

variable {m1 m : Mem S} {ι : IdxEnv} {V X : List Var}

/-- The memory of a running call extends the memory before it. -/
theorem le (h : DefCtx m1 ι V X m) : Mem.Le m1 m := by
  intro z w v hv
  by_contra hne
  obtain ⟨hz, rfl⟩ := h.2 z w fun e => hne (e.trans hv)
  rw [h.1 z (List.mem_append_left _ hz)] at hv
  cases hv

/-- The facts whose variable the call has not written hold at its memory. -/
theorem holds (h : DefCtx m1 ι V X m) {D : DefFact S} (hwf : D.wfB = true) (hH : D.Holds m1)
    (hy : D.y ∉ V) : D.Holds m := by
  intro w v hv
  have e : m.arr D.y w = m1.arr D.y w := by
    by_contra hne
    exact hy (h.2 _ _ hne).1
  rw [e] at hv
  exact DefFact.holdsAt_mono hwf h.le (by simp [hv]) (hH w v hv)

/-- Fewer variables still to write. -/
theorem sub (h : DefCtx m1 ι V X m) {X' : List Var} (hX : ∀ z ∈ X', z ∈ X) :
    DefCtx m1 ι V X' m := by
  refine ⟨fun z hz => ?_, h.2⟩
  rcases List.mem_append.1 hz with hz | hz
  · exact h.1 z (List.mem_append_left _ hz)
  · exact h.1 z (List.mem_append_right _ (hX z hz))

/-- A write of variables `Y` still to write, at the indices of the call. -/
theorem write {W A : List Var} (h : DefCtx m1 ι (W ++ A) X m) {Y X' : List Var}
    (hY : ∀ z ∈ Y ++ X', z ∈ X) {bs : List (Var × Val S)} (hbY : ∀ z ∈ bs.map Prod.fst, z ∈ Y) :
    DefCtx m1 ι ((Y ++ W) ++ A) X' (m.write ι.vals bs) := by
  refine ⟨fun z hz => ?_, fun z w hne => ?_⟩
  · simp only [List.mem_append] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · exact h.1 z (List.mem_append_right _ (hY z (List.mem_append_left _ hz)))
    · exact h.1 z (List.mem_append_left _ (List.mem_append_left _ hz))
    · exact h.1 z (List.mem_append_left _ (List.mem_append_right _ hz))
    · exact h.1 z (List.mem_append_right _ (hY z (List.mem_append_right _ hz)))
  · by_cases hw : z ∈ bs.map Prod.fst ∧ w = ι.vals
    · exact ⟨List.mem_append_left _ (List.mem_append_left _ (hbY z hw.1)), hw.2⟩
    · rw [Mem.write_arr_of_not_mem _ _ _ _ _ (by tauto)] at hne
      obtain ⟨hz, hw⟩ := h.2 z w hne
      refine ⟨?_, hw⟩
      simp only [List.mem_append] at hz ⊢
      tauto

end DefCtx

/-! ## Simplification with the facts at definitions -/

variable {Sd : Exp S → Exp S → PathFacts S → Prop}

/-- Every branch condition of a `find` is refuted by the facts of its branch. -/
def FindQ.refutedB (Ds : List (DefFact S)) (R : RuleSet S Sd) (n : ℕ) (F : PathFacts S)
    (E : ElseFacts S) (W : List Var) (q : FindQ S) : Bool :=
  q.all fun br => R.knows (brFactsD Ds F E W br.1 br.2.1 br.2.2)
    (Exp.rw R (brFactsD Ds F E W br.1 br.2.1 br.2.2) n br.2.2) false

mutual

/-- **Simplification of a body with the facts at definitions**: `Body.simpElse` with the
instances of the facts `Ds` in the branches of `find`, for the variables not in the list `W` of
the variables written before on the path, and a `find` whose branch conditions are all refuted
replaced by its else body. -/
def Body.simpDef (Ds : List (DefFact S)) (R : RuleSet S Sd) (n : ℕ) :
    PathFacts S → ElseFacts S → List Var → Body S Imp → Body S Imp
  | F, _, _, .ret ms s => .ret (ms.map (Exp.rw R F n)) s
  | _, _, _, .yield => .yield
  | _, _, _, .abort e => .abort e
  | F, E, W, .sample x t k =>
    .sample x t (Body.simpDef Ds R n (F.kill [x]) (E.kill [x]) ([x] ++ W) k)
  | F, E, W, .assign x m k =>
    .assign x (Exp.rw R F n m) (Body.simpDef Ds R n (F.kill [x]) (E.kill [x]) ([x] ++ W) k)
  | F, E, W, .letPat p m k₁ k₂ =>
    .letPat p (Exp.rw R F n m)
      (Body.simpDef Ds R n (F.kill p.vars) (E.kill p.vars) (p.vars ++ W) k₁)
      (Body.simpDef Ds R n F E W k₂)
  | F, E, W, .setCell c m k =>
    .setCell c (Exp.rw R F n m) (Body.simpDef Ds R n (F.killCell c) (E.killCell c) W k)
  | F, E, W, .ite c k₁ k₂ =>
    if R.knows F (Exp.rw R F n c) true then Body.simpDef Ds R n F E W k₁
    else if R.knows F (Exp.rw R F n c) false then Body.simpDef Ds R n F E W k₂
    else .ite (Exp.rw R F n c) (Body.simpDef Ds R n ((Exp.rw R F n c, true) :: F) E W k₁)
      (Body.simpDef Ds R n ((Exp.rw R F n c, false) :: F) E W k₂)
  | F, E, W, .find bs k =>
    if FindQ.refutedB Ds R n F E W bs.query then
      Body.simpDef Ds R n (ElseFacts.inst bs.query [] [] ++ F) (bs.query ++ E) W k
    else
      .find (Branches.simpDef Ds R n F E W bs)
        (Body.simpDef Ds R n (ElseFacts.inst bs.query [] [] ++ F) (bs.query ++ E) W k)
  | F, E, W, .event e ms k => .event e (ms.map (Exp.rw R F n)) (Body.simpDef Ds R n F E W k)
  | F, E, W, .insert t ms k => .insert t (ms.map (Exp.rw R F n)) (Body.simpDef Ds R n F E W k)
  | F, E, W, .get t ps c k₁ k₂ =>
    .get t ps c
      (Body.simpDef Ds R n ((c, true) :: F.kill (Pat.varsList ps)) (E.kill (Pat.varsList ps))
        (Pat.varsList ps ++ W) k₁)
      (Body.simpDef Ds R n F E W k₂)
  | F, E, W, .call xs q ms k =>
    .call xs q (ms.map (Exp.rw R F n)) (Body.simpDef Ds R n (F.kill xs) (E.kill xs) (xs ++ W) k)
  | F, E, W, .hybrid i p b₁ b₀ =>
    .hybrid i p (Body.simpDef Ds R n F E W b₁) (Body.simpDef Ds R n F E W b₀)

/-- Simplification with the facts at definitions of the branches of a `find`: the condition of a
branch rewritten under `condFacts`, its body simplified under the facts of the branch. -/
def Branches.simpDef (Ds : List (DefFact S)) (R : RuleSet S Sd) (n : ℕ) :
    PathFacts S → ElseFacts S → List Var → Branches S Imp → Branches S Imp
  | _, _, _, .nil => .nil
  | F, E, W, .cons us defd c k rest =>
    .cons us defd (Exp.rw R (condFacts Ds F E W us defd) n c)
      (Body.simpDef Ds R n (brFactsD Ds F E W us defd c) (E.kill (us.map Prod.fst))
        (us.map Prod.fst ++ W) k)
      (Branches.simpDef Ds R n F E W rest)

end

/-- `Branches.simpDef` keeps the index variables and the requirements of the branches and
rewrites their conditions under `condFacts`. -/
theorem Branches.query_simpDef (Ds : List (DefFact S)) (R : RuleSet S Sd) (n : ℕ)
    (F : PathFacts S) (E : ElseFacts S) (W : List Var) :
    ∀ bs : Branches S Imp, (Branches.simpDef Ds R n F E W bs).query =
      bs.query.map fun br => (br.1, br.2.1, Exp.rw R (condFacts Ds F E W br.1 br.2.1) n br.2.2)
  | .nil => rfl
  | .cons us defd c k rest => by
    rw [Branches.simpDef, Branches.query, Branches.query, Branches.query_simpDef Ds R n F E W rest,
      List.map_cons]

/-- `Branches.simpDef` keeps the index variables of the branches. -/
theorem Branches.vars_simpDef (Ds : List (DefFact S)) (R : RuleSet S Sd) (n : ℕ)
    (F : PathFacts S) (E : ElseFacts S) (W : List Var) (bs : Branches S Imp) (j : ℕ) :
    (Branches.simpDef Ds R n F E W bs).vars j = bs.vars j := by
  unfold Branches.vars
  rw [Branches.query_simpDef, List.getElem?_map]
  cases bs.query[j]? <;> rfl

/-! ## Simulation -/

section SimDef

variable (ρ : ParamVal) (Ds : List (DefFact S)) (R : RuleSet S Sd) (n : ℕ)

/-- **The facts of the body of a chosen branch hold** after the write of its index variables, and
the memory of the call still extends the memory before it. -/
theorem brFactsD_holds {m1 : Mem S} {ι : IdxEnv} {A : List Var}
    (hDs : ∀ D ∈ Ds, D.wfB = true ∧ D.Holds m1 ∧ D.y ∉ A)
    {F : PathFacts S} {E : ElseFacts S} {W X : List Var} {s : HSt S}
    (hF : F.Holds (s.1.env ι)) (hE : E.Holds ρ s.1 ι) (hc : DefCtx m1 ι (W ++ A) X s.1)
    {us : List (Var × ParamId)} {defd : List (Var × List (Exp S))} {c : Exp S} {vs : List ℕ}
    (hvs : vs ∈ tuples (us.map fun u => ρ u.2))
    (hh : FindBr.holds s.1 ι (us, defd, c) vs = true) (hX : ∀ z ∈ us.map Prod.fst, z ∈ X) :
    (brFactsD Ds F E W us defd c).Holds ((s.1.write ι.vals (findBind us vs)).env ι) ∧
      (E.kill (us.map Prod.fst)).Holds ρ (s.1.write ι.vals (findBind us vs)) ι ∧
      DefCtx m1 ι ((us.map Prod.fst ++ W) ++ A) X (s.1.write ι.vals (findBind us vs)) := by
  have hbY : ∀ z ∈ (findBind (S := S) us vs).map Prod.fst, z ∈ us.map Prod.fst := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
    obtain ⟨u, hu, e⟩ := mem_findBind hb
    rw [e]
    exact List.mem_map_of_mem hu
  have hc' := hc.write (Y := us.map Prod.fst) (X' := X) (fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · exact hX z hz
    · exact hz) hbY
  have hd := hh
  simp only [FindBr.holds, Bool.and_eq_true, List.all_eq_true] at hd
  refine ⟨fun cb hcb => ?_, ElseFacts.holds_kill_write hE _ _ hbY, hc'⟩
  rcases List.mem_append.1 hcb with hcb | hcb
  · refine DefFacts.holds_instAt (fun D hD hy => ?_) hd.1 cb hcb
    obtain ⟨hwf, hH, hA⟩ := hDs D hD
    refine ⟨hwf, hc'.holds hwf hH fun h => ?_⟩
    simp only [List.mem_append] at h hy
    tauto
  · rcases List.mem_append.1 hcb with hcb | hcb
    · exact ElseFacts.holds_inst hE us defd vs hvs hd.1 cb hcb
    · exact holds_brFacts hF (us, defd, c) vs hh cb hcb

/-- The index variables of a chosen branch are variables a `find` defines. -/
theorem find_vars_defs {bs : Branches S Imp} {k : Body S Imp} {j : ℕ}
    {us : List (Var × ParamId)} {defd : List (Var × List (Exp S))} {c : Exp S}
    (hbr : bs.query[j]? = some (us, defd, c)) :
    ∀ z ∈ us.map Prod.fst, z ∈ (Body.find bs k).defs := by
  intro z hz
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
  have hv : u ∈ bs.vars j := by simp [Branches.vars, hbr, hu]
  simp [Body.defs, Branches.mem_vars_defs bs j u hv]

/-- **The facts of the condition of a branch hold** at a candidate below the bounds where the
required arrays are defined, after the write of the index variables. -/
theorem condFacts_holds {m1 : Mem S} {ι : IdxEnv} {A : List Var}
    (hDs : ∀ D ∈ Ds, D.wfB = true ∧ D.Holds m1 ∧ D.y ∉ A)
    {F : PathFacts S} {E : ElseFacts S} {W X : List Var} {m : Mem S}
    (hF : F.Holds (m.env ι)) (hE : E.Holds ρ m ι) (hc : DefCtx m1 ι (W ++ A) X m)
    {us : List (Var × ParamId)} {defd : List (Var × List (Exp S))} {vs : List ℕ}
    (hvs : vs ∈ tuples (us.map fun u => ρ u.2))
    (hd : ∀ d ∈ defd, ((m.write ι.vals (findBind us vs)).env ι).defd d.1
      (Exp.evalList ((m.write ι.vals (findBind us vs)).env ι) d.2) = true)
    (hX : ∀ z ∈ us.map Prod.fst, z ∈ X) :
    (condFacts Ds F E W us defd).Holds ((m.write ι.vals (findBind us vs)).env ι) := by
  have hc' := hc.write (Y := us.map Prod.fst) (X' := X) (fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · exact hX z hz
    · exact hz) (findBind_vars us vs)
  intro cb hcb
  rcases List.mem_append.1 hcb with hcb | hcb
  · refine DefFacts.holds_instAt (fun D hD hy => ?_) hd cb hcb
    obtain ⟨hwf, hH, hA⟩ := hDs D hD
    refine ⟨hwf, hc'.holds hwf hH fun h => ?_⟩
    simp only [List.mem_append] at h hy
    tauto
  · rcases List.mem_append.1 hcb with hcb | hcb
    · exact ElseFacts.holds_inst hE us defd vs hvs hd cb hcb
    · rcases List.mem_append.1 hcb with hcb | hcb
      · obtain ⟨d, hdm, rfl⟩ := List.mem_map.1 hcb
        simp [Exp.eval, hd d hdm, CvSig.boolVal]
      · exact PathFacts.holds_kill_write hF _ _ _ (findBind_vars _ _) cb hcb

/-- **Finds whose conditions hold at the same candidates draw alike**: a list of branch
conditions and one with the same index variables draw alike at two memories where each condition
and its image hold at the same index tuples below the bounds. -/
theorem FindQ.dist_congr_holds_on (q q' : FindQ S) (m m' : Mem S) (ι : IdxEnv)
    (hus : q.map Prod.fst = q'.map Prod.fst)
    (h : ∀ (j : ℕ) (br br' : FindBr S), q[j]? = some br → q'[j]? = some br' →
      ∀ vs ∈ tuples (br.1.map fun u => ρ u.2), br.holds m ι vs = br'.holds m' ι vs) :
    q.dist ρ m ι = q'.dist ρ m' ι := by
  have hc : q.cands ρ = q'.cands ρ := by
    have key : ∀ q₀ : FindQ S, q₀.cands ρ = (q₀.map Prod.fst).zipIdx.flatMap fun bj =>
        (tuples (bj.1.map fun u => ρ u.2)).map fun vs => (bj.2, vs) := by
      intro q₀
      simp [FindQ.cands, List.zipIdx_map, List.flatMap_map]
    rw [key, key, hus]
  let G : (C : List (ℕ × List ℕ)) → (ℕ × List ℕ → Bool) → PMF (Option (ℕ × List ℕ)) :=
    fun C c => (cvFind fun k : Fin C.length => c C[k]).map (Option.map fun k => C[k])
  have hG : ∀ C c c', (∀ x ∈ C, c x = c' x) → G C c = G C c' := by
    intro C c c' hcc
    have e : (fun k : Fin C.length => c C[k]) = fun k => c' C[k] :=
      funext fun k => hcc _ (List.getElem_mem _)
    simp only [G, e]
  have e₁ : q.dist ρ m ι = G (q.cands ρ) fun jv =>
      match q[jv.1]? with
      | some br => br.holds m ι jv.2
      | none => false := rfl
  have e₂ : q'.dist ρ m' ι = G (q'.cands ρ) fun jv =>
      match q'[jv.1]? with
      | some br => br.holds m' ι jv.2
      | none => false := rfl
  clear_value G
  rw [e₁, e₂, hc]
  refine hG _ _ _ ?_
  intro jv hjv
  rw [← hc] at hjv
  simp only [FindQ.cands, List.mem_flatMap, List.mem_map] at hjv
  obtain ⟨⟨br, j⟩, hbj, vs, hvs, rfl⟩ := hjv
  have h₁ : q[j]? = some br := List.mem_zipIdx_iff_getElem?.1 hbj
  dsimp only
  rw [h₁]
  cases h₂ : q'[j]? with
  | none =>
    have e := congrArg (·[j]?) hus
    simp [List.getElem?_map, h₁, h₂] at e
  | some br' => exact h j br br' h₁ h₂ vs hvs

/-- **The rewritten conditions of a `find` draw alike**: at a memory where the path facts and
the elsefind facts hold and which extends the memory before the call, the branch conditions of
`Branches.simpDef` and the original ones give the same distribution. -/
theorem Branches.dist_simpDef
    (hR : ∀ (F : PathFacts S) (e : ExpEnv S), F.Holds e → ∀ t, (Exp.rw R F n t).eval e = t.eval e)
    {ι : IdxEnv} {m1 : Mem S} {A : List Var}
    (hDs : ∀ D ∈ Ds, D.wfB = true ∧ D.Holds m1 ∧ D.y ∉ A)
    {F : PathFacts S} {E : ElseFacts S} {W X : List Var} {m : Mem S}
    (hF : F.Holds (m.env ι)) (hE : E.Holds ρ m ι) (hc : DefCtx m1 ι (W ++ A) X m)
    (bs : Branches S Imp)
    (hX : ∀ (j : ℕ) (br : FindBr S), bs.query[j]? = some br → ∀ z ∈ br.1.map Prod.fst, z ∈ X) :
    (Branches.simpDef Ds R n F E W bs).query.dist ρ m ι = bs.query.dist ρ m ι := by
  rw [Branches.query_simpDef]
  refine (FindQ.dist_congr_holds_on ρ _ _ _ _ ι (by simp [List.map_map, Function.comp_def])
    fun j br br' h₁ h₂ vs hvs => ?_).symm
  rw [List.getElem?_map, h₁, Option.map_some, Option.some.injEq] at h₂
  subst h₂
  obtain ⟨us, defd, c⟩ := br
  simp only [FindBr.holds]
  by_cases hd : ∀ d ∈ defd, ((m.write ι.vals (findBind us vs)).env ι).defd d.1
      (Exp.evalList ((m.write ι.vals (findBind us vs)).env ι) d.2) = true
  · rw [hR _ _ (condFacts_holds ρ Ds hDs hF hE hc hvs hd (hX j _ h₁)) c]
  · have hf : (defd.all fun d => ((m.write ι.vals (findBind us vs)).env ι).defd d.1
        (Exp.evalList ((m.write ι.vals (findBind us vs)).env ι) d.2)) = false := by
      simpa [List.all_eq_true] using hd
    rw [hf, Bool.false_and, Bool.false_and]

end SimDef

section FindL

variable {ρ : ParamVal} {τ : Type} {O : τ → Imp.Q → PMF (Imp.A × τ)} {FL FR : Mem S → Mem S}
  {α : Type}

/-- Simulation at a `find` of the left program only, whose result the simulation does not use. -/
theorem simOver_findL {q : FindQ S} {ι : IdxEnv} {kL : Option (ℕ × List ℕ) → Prog S Imp α}
    {pR : Prog S Imp α} {sL sR : HSt S}
    (h : ∀ r ∈ (q.dist ρ sL.1 ι).support, SimOver ρ O FL FR (kL r) pR sL sR) :
    SimOver ρ O FL FR (.liftBind (CvOp.find q ι) kL) pR sL sR := by
  intro u
  have h1 : OracleAdv.run O (Prog.run (memH ρ) (.liftBind (CvOp.find q ι) kL : Prog S Imp α) sL)
      u = (q.dist ρ sL.1 ι).bind fun r => OracleAdv.run O (Prog.run (memH ρ) (kL r) sL) u := rfl
  rw [h1, PMF.map_bind, pmf_bind_congr_on_support _ fun r hr => h r hr u, PMF.bind_const]

end FindL

section DefFactOver

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **An activation keeps a fact at a definition.** The proof of `Pkg.defFact_step` over the
outcomes of an activation. -/
theorem Pkg.defFact_step_over {P : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized)
    (henc : enc.ArgsSized P) (hpf : enc.IdxPrefixFree) {D : DefFact S}
    (hD : P.defFactOk D = true) (K : KeyedGame Imp.Q Imp.A) (k : K.Key) {s : TreeSt I}
    {m : Mem S} (σ : K.State) (a : CvCall I) (hc : P.SeedInv enc s m) (hH : D.Holds m)
    (hsu : (s.stopped || s.used a.1 a.2.1) = false)
    {z : (TreeSt I × Mem S × K.State) × CvOut I}
    (hz : z ∈ (P.actDistK ρ enc K k s m σ a).support) : D.Holds z.1.2.1 := by
  obtain ⟨hwf, hinit, hall⟩ := Pkg.defFactOk_spec hD
  have hle := (Pkg.seedInv_step_and_le ρ enc hP hImp henc hpf K k σ a hc hsu hz).2
  intro w v hv
  by_cases hold : (m.arr D.y w).isSome
  · obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 hold
    exact DefFact.holdsAt_mono hwf hle hold (hH w v' hv')
  rcases P.actDistK_support_cases ρ enc K k s m σ a hsu hz with
    ⟨-, hm⟩ | ⟨ι, xs, b, out, s', hinst, hx, -, hm⟩
  · rw [hm] at hv
    simp [hv] at hold
  rw [hm] at hv ⊢
  have hu := (Bool.or_eq_false_iff.1 hsu).2
  have hsafe := Pkg.callProg_safe ρ P s.started ι xs (enc.arg a.1 a.2.2) b (m, [])
  have hframe := Prog.run_arr_region ρ _ _ _ (Prog.Safe.mono (fun _ _ h => h)
    (fun _ _ _ => trivial) _ _ hsafe) hx
  rcases hframe D.y w with e | ⟨hz', -, -⟩ | ⟨hz', rfl⟩
  · rw [e] at hv
    change m.arr D.y w = some v at hv
    simp [hv] at hold
  · exact absurd hz' hinit
  · obtain ⟨hxs, hdef⟩ := hall _ (Pkg.inst?_declCurs ρ hc.den hinst)
    have hyb : D.y ∈ b.defs := by
      rcases List.mem_append.1 hz' with h | h
      · exact absurd h hxs
      · exact h
    obtain ⟨hcur, hok⟩ := hdef hyb
    obtain ⟨-, -, hdec, -⟩ := Pkg.inst?_entry ρ hP hc.den hinst
    have hfresh := Pkg.SeedInv.fresh_inst ρ enc hc hP hpf hu hinst D.y hz'
    rcases Prog.returns_of_safe _ _ (Pkg.callProg_dfPost hwf hcur P s.started xs
        (enc.arg a.1 a.2.2) b _ hinit hxs (henc a.1 xs b hdec a.2.2) hok hfresh) hx with h | h
    · rw [h] at hv
      cases hv
    · exact h

end DefFactOver

section SimDefOver

variable (ρ : ParamVal) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ))
  (Ds : List (DefFact S)) (R : RuleSet S Sd) (n : ℕ)

mutual

/-- **Simulation of `simplifyDef` in a body against an oracle**, from equal states where the
path facts and the elsefind facts hold and the memory extends the memory `m1` before the call, at
which the facts `Ds` hold, with the effects of `OverImports` and a case for a call of an imported
operation. -/
theorem Body.simOver_simpDef
    (hR : ∀ (F : PathFacts S) (e : ExpEnv S), F.Holds e → ∀ t, (Exp.rw R F n t).eval e = t.eval e)
    (ι : IdxEnv) (m1 : Mem S) (A : List Var)
    (hDs : ∀ D ∈ Ds, D.wfB = true ∧ D.Holds m1 ∧ D.y ∉ A) :
    ∀ (b : Body S Imp) (F : PathFacts S) (E : ElseFacts S) (W : List Var)
      (s : HSt S), F.Holds (s.1.env ι) → E.Holds ρ s.1 ι → DefCtx m1 ι (W ++ A) b.defs s.1 →
      SimOver ρ O id id (b.lower ρ ι) ((b.simpDef Ds R n F E W).lower ρ ι) s s
  | .ret ms _, F, _, _, s, hF, _, _ =>
    simOver_read (Exp.evalList_rw_of R n hR hF ms) (simOver_pure _ rfl rfl)
  | .yield, _, _, _, _, _, _, _ => simOver_pure _ rfl rfl
  | .abort _, _, _, _, _, _, _, _ => simOver_event (simOver_pure _ rfl rfl)
  | .sample x t k, F, E, W, s, hF, hE, hc => simOver_sample fun v _ => simOver_write
      (Body.simOver_simpDef hR ι m1 A hDs k _ _ _ _
        (PathFacts.holds_kill_write hF _ _ _ (by simp))
        (ElseFacts.holds_kill_write hE _ _ (by simp))
        (hc.write (Y := [x]) (fun z hz => by simpa [Body.defs] using hz) (by simp)))
  | .assign x m k, F, E, W, s, hF, hE, hc => simOver_read (Exp.evalList_rw_of R n hR hF [m])
      (simOver_write (Body.simOver_simpDef hR ι m1 A hDs k _ _ _ _
        (PathFacts.holds_kill_write hF _ _ _ (by simp))
        (ElseFacts.holds_kill_write hE _ _ (by simp))
        (hc.write (Y := [x]) (fun z hz => by simpa [Body.defs] using hz) (by simp))))
  | .letPat p m k₁ k₂, F, E, W, s, hF, hE, hc => by
    refine simOver_read (Exp.evalList_rw_of R n hR hF [m]) (simOver_matchPat rfl ?_)
    split
    · rename_i bs hbs
      have hv : ∀ y ∈ bs.map Prod.fst, y ∈ p.vars := by
        rw [Pat.matchIn_vars _ p _ bs hbs]; exact fun _ h => h
      exact simOver_write (Body.simOver_simpDef hR ι m1 A hDs k₁ _ _ _ _
        (PathFacts.holds_kill_write hF _ _ _ hv) (ElseFacts.holds_kill_write hE _ _ hv)
        (hc.write (fun z hz => by simp only [Body.defs, List.mem_append] at hz ⊢; tauto) hv))
    · exact Body.simOver_simpDef hR ι m1 A hDs k₂ F E W s hF hE
        (hc.sub fun z hz => by simp [Body.defs, hz])
  | .setCell c m k, F, E, W, s, hF, hE, hc => simOver_read (Exp.evalList_rw_of R n hR hF [m])
      (simOver_setCell (Body.simOver_simpDef hR ι m1 A hDs k _ _ _ _
        (PathFacts.holds_killCell hF c _) (ElseFacts.holds_killCell hE c _) hc))
  | .ite c k₁ k₂, F, E, W, s, hF, hE, hc => by
    have hc₁ : DefCtx m1 ι (W ++ A) k₁.defs s.1 := hc.sub fun z hz => by simp [Body.defs, hz]
    have hc₂ : DefCtx m1 ι (W ++ A) k₂.defs s.1 := hc.sub fun z hz => by simp [Body.defs, hz]
    have hc' : (Exp.rw R F n c).eval (s.1.env ι) = c.eval (s.1.env ι) := hR F _ hF c
    rw [Body.simpDef]
    split_ifs with h₁ h₂
    · refine simOver_readL ?_
      change SimOver ρ O id id (if c.eval (s.1.env ι) = S.boolVal true then _ else _) _ _ _
      rw [ite_eq_left_of_eq_true _ _ (eq_true (hc' ▸ R.eval_of_knows_true hF h₁))]
      exact Body.simOver_simpDef hR ι m1 A hDs k₁ F E W s hF hE hc₁
    · refine simOver_readL ?_
      change SimOver ρ O id id (if c.eval (s.1.env ι) = S.boolVal true then _ else _) _ _ _
      rw [ite_eq_right_of_eq_false _ _ (eq_false (hc' ▸ R.eval_of_knows_false hF h₂))]
      exact Body.simOver_simpDef hR ι m1 A hDs k₂ F E W s hF hE hc₂
    · refine simOver_read (Exp.evalList_rw_of R n hR hF [c]) ?_
      change SimOver ρ O id id (if c.eval (s.1.env ι) = S.boolVal true then _ else _)
        (if c.eval (s.1.env ι) = S.boolVal true then _ else _) _ _
      split_ifs with h
      · refine Body.simOver_simpDef hR ι m1 A hDs k₁ _ E W s (fun cb hcb => ?_) hE hc₁
        rcases List.mem_cons.1 hcb with rfl | hcb
        · simpa [hc'] using h
        · exact hF cb hcb
      · refine Body.simOver_simpDef hR ι m1 A hDs k₂ _ E W s (fun cb hcb => ?_) hE hc₂
        rcases List.mem_cons.1 hcb with rfl | hcb
        · simpa [hc'] using h
        · exact hF cb hcb
  | .find bs k, F, E, W, s, hF, hE, hc => by
    have hck : DefCtx m1 ι (W ++ A) k.defs s.1 := hc.sub fun z hz => by simp [Body.defs, hz]
    have hnone : none ∈ (bs.query.dist ρ s.1 ι).support →
        SimOver ρ O id id (k.lower ρ ι)
          ((k.simpDef Ds R n (ElseFacts.inst bs.query [] [] ++ F) (bs.query ++ E) W).lower ρ ι)
          s s := fun hr => by
      have hq := FindQ.fails_of_none_mem_support bs.query s.1 ι hr
      refine Body.simOver_simpDef hR ι m1 A hDs k _ _ W s (holds_inst_nil ρ hF hq)
        (fun br hbr => ?_) hck
      rcases List.mem_append.1 hbr with hbr | hbr
      · exact hq br hbr
      · exact hE br hbr
    rw [Body.simpDef]
    split_ifs with hrf
    · refine simOver_findL fun r hr => ?_
      cases r with
      | none => exact hnone hr
      | some jv =>
        exfalso
        obtain ⟨⟨us, defd, c⟩, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ hr
        have hvs := FindQ.mem_tuples_of_mem_support bs.query s.1 ι jv hr _ hbr
        obtain ⟨hF', -, -⟩ := brFactsD_holds ρ Ds hDs hF hE hc hvs hh (find_vars_defs hbr)
        have hk := List.all_eq_true.1 hrf _ (List.mem_of_getElem? hbr)
        have h1 := R.eval_of_knows_false hF' hk
        rw [hR _ _ hF'] at h1
        simp only [FindBr.holds, Bool.and_eq_true, decide_eq_true_eq] at hh
        exact h1 hh.2
    · refine simOver_find (Branches.dist_simpDef ρ Ds R n hR hDs hF hE hc bs
        fun _ _ hbr => find_vars_defs hbr) fun r hr => ?_
      cases r with
      | none => exact hnone hr
      | some jv =>
        obtain ⟨⟨us, defd, c⟩, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ hr
        have hvs := FindQ.mem_tuples_of_mem_support bs.query s.1 ι jv hr _ hbr
        have hv : bs.vars jv.1 = us := by
          unfold Branches.vars
          rw [hbr]
          rfl
        have hv' : (Branches.simpDef Ds R n F E W bs).vars jv.1 = us := by
          rw [Branches.vars_simpDef, hv]
        dsimp only
        rw [hv, hv']
        obtain ⟨hF', hE', hc'⟩ :=
          brFactsD_holds ρ Ds hDs hF hE hc hvs hh (find_vars_defs hbr)
        refine simOver_write (Branches.simOver_simpDef hR ι m1 A hDs bs F E W jv.1 _
          fun br' hbr' => ?_)
        rw [hbr, Option.some.injEq] at hbr'
        subst hbr'
        exact ⟨hF', hE', hc'.sub fun z hz => by simp [Body.defs, hz]⟩
  | .event _ ms k, F, E, W, s, hF, hE, hc =>
    simOver_read (Exp.evalList_rw_of R n hR hF ms)
      (simOver_event (Body.simOver_simpDef hR ι m1 A hDs k F E W _ hF hE hc))
  | .insert t ms k, F, E, W, s, hF, hE, hc =>
    simOver_read (Exp.evalList_rw_of R n hR hF ms)
      (simOver_insert (Body.simOver_simpDef hR ι m1 A hDs k F E W _ hF
        (ElseFacts.holds_insert hE t _) hc))
  | .get t ps c k₁ k₂, F, E, W, s, hF, hE, hc => by
    refine simOver_get rfl fun r hr => ?_
    cases r with
    | none =>
      exact Body.simOver_simpDef hR ι m1 A hDs k₂ F E W s hF hE
        (hc.sub fun z hz => by simp [Body.defs, hz])
    | some bs =>
      obtain ⟨ent, -, hm, hcv⟩ := getDist_mem_support s.1 ι t ps c bs hr
      have hv : ∀ y ∈ bs.map Prod.fst, y ∈ Pat.varsList ps := by
        rw [Pat.matchList_vars _ ps ent bs hm]; exact fun _ h => h
      refine simOver_write (Body.simOver_simpDef hR ι m1 A hDs k₁ _ _ _ _ (fun cb hcb => ?_)
        (ElseFacts.holds_kill_write hE _ _ hv)
        (hc.write (fun z hz => by simp only [Body.defs, List.mem_append] at hz ⊢; tauto) hv))
      rcases List.mem_cons.1 hcb with rfl | hcb
      · simpa using hcv
      · exact PathFacts.holds_kill_write hF _ _ _ hv cb hcb
  | .call xs q ms k, F, E, W, s, hF, hE, hc => by
    have hv : ∀ rs : List (Val S), ∀ y ∈ (xs.zip rs).map Prod.fst, y ∈ xs := fun rs y hy => by
      obtain ⟨yv, hyv, rfl⟩ := List.mem_map.1 hy
      exact (List.of_mem_zip hyv).1
    exact simOver_read (Exp.evalList_rw_of R n hR hF ms) (simOver_call fun _ => simOver_write
      (Body.simOver_simpDef hR ι m1 A hDs k _ _ _ _
        (PathFacts.holds_kill_write hF _ _ _ (hv _)) (ElseFacts.holds_kill_write hE _ _ (hv _))
        (hc.write (fun z hz => by simpa [Body.defs] using hz) (hv _))))
  | .hybrid i p b₁ b₀, F, E, W, s, hF, hE, hc => by
    change SimOver ρ O _ _ (if ι.get i < ρ p then _ else _) (if ι.get i < ρ p then _ else _) _ _
    split
    · exact Body.simOver_simpDef hR ι m1 A hDs b₁ F E W s hF hE
        (hc.sub fun z hz => by simp [Body.defs, hz])
    · exact Body.simOver_simpDef hR ι m1 A hDs b₀ F E W s hF hE
        (hc.sub fun z hz => by simp [Body.defs, hz])

/-- **Simulation of `simplifyDef` in the branches of a `find` against an oracle**, from equal
states where the facts of the chosen branch hold. -/
theorem Branches.simOver_simpDef
    (hR : ∀ (F : PathFacts S) (e : ExpEnv S), F.Holds e → ∀ t, (Exp.rw R F n t).eval e = t.eval e)
    (ι : IdxEnv) (m1 : Mem S) (A : List Var)
    (hDs : ∀ D ∈ Ds, D.wfB = true ∧ D.Holds m1 ∧ D.y ∉ A) :
    ∀ (bs : Branches S Imp) (F : PathFacts S) (E : ElseFacts S) (W : List Var)
      (j : ℕ) (s : HSt S),
      (∀ br, bs.query[j]? = some br →
        (brFactsD Ds F E W br.1 br.2.1 br.2.2).Holds (s.1.env ι) ∧
          (E.kill (br.1.map Prod.fst)).Holds ρ s.1 ι ∧
          DefCtx m1 ι ((br.1.map Prod.fst ++ W) ++ A) bs.defs s.1) →
      SimOver ρ O id id (Branches.lowerAt ρ ι bs j)
        (Branches.lowerAt ρ ι (Branches.simpDef Ds R n F E W bs) j) s s
  | .nil, _, _, _, _, _, _ => simOver_pure _ rfl rfl
  | .cons us defd c k _, F, E, W, 0, s, h => by
    obtain ⟨h1, h2, h3⟩ := h (us, defd, c) rfl
    exact Body.simOver_simpDef hR ι m1 A hDs k _ _ _ s h1 h2
      (h3.sub fun z hz => by simp [Branches.defs, hz])
  | .cons us defd c k rest, F, E, W, j + 1, s, h =>
    Branches.simOver_simpDef hR ι m1 A hDs rest F E W j s fun br hbr => by
      obtain ⟨h1, h2, h3⟩ := h br (by simpa [Branches.query] using hbr)
      exact ⟨h1, h2, h3.sub fun z hz => by simp [Branches.defs, hz]⟩

end

end SimDefOver

/-! ## The pass -/

/-- The package with its bodies simplified with the facts `Ds` and the terms of its guards
rewritten. -/
def Pkg.simplifiedDef (Ds : List (DefFact S)) (R : RuleSet S Sd) (h : SimpHints)
    (P : Pkg S Imp I) : Pkg S Imp I :=
  (P.mapBody (Body.simpDef Ds R h.fuel [] [] [])).mapGuard (simpGuard R h.fuel)

/-- **CryptoVerif's `simplify` with the facts at definitions.** The facts `Ds` pass the check
`Pkg.defFactOk`; the terms of every body are rewritten under the facts of their path, which
include the elsefind facts and, in a branch of a `find` that requires `y[e]`, the instances at
`e` of the facts at the definition of `y`; tests the facts decide are pruned, `find`s whose
branch conditions are all refuted are replaced by their else bodies, and the terms of the guards
are rewritten; `none` when a fact fails its check or nothing changes. -/
def simplifyDef (Ds : List (DefFact S)) (R : RuleSet S Sd) (h : SimpHints) (P : Pkg S Imp I) :
    Option (Pkg S Imp I) :=
  if (Ds.all fun D => P.defFactOk D) && !(P.simplifiedDef Ds R h == P) then
    some (P.simplifiedDef Ds R h)
  else none

section Sound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **The call programs of a package and of its bodies simplified with the facts at definitions
are simulated against an oracle** at an unused available instance of a seed and memory of the
invariant `Pkg.SeedInv` where the checked facts hold. -/
theorem Pkg.simOver_callProg_simpDef {P : Pkg S Imp I} (hP : P.WF) (hpf : enc.IdxPrefixFree)
    {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) {Ds : List (DefFact S)}
    (hD : ∀ D ∈ Ds, P.defFactOk D = true) (R : RuleSet S) (n : ℕ) {s : TreeSt I} {m : Mem S}
    (hc : P.SeedInv enc s m) (hH : ∀ D ∈ Ds, D.Holds m) {o : I.Orc} {i : I.Idx o}
    (hu : s.used o i = false) {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S Imp}
    (hi : P.inst? ρ s.avail o (enc.idx o i) = some (ι, xs, b)) (vs : List (Val S)) :
    SimOver ρ O id id (P.callProg ρ s.started ι xs vs b)
      (P.callProg ρ s.started ι xs vs (b.simpDef Ds R n [] [] [])) (m, []) (m, []) := by
  have hfresh := Pkg.SeedInv.fresh_inst ρ enc hc hP hpf hu hi
  have hdc := Pkg.inst?_declCurs ρ hc.den hi
  have hspec : ∀ D ∈ Ds, D.wfB = true ∧ D.y ∉ P.init.map Prod.fst ∧ D.y ∉ xs.map Prod.fst :=
    fun D hDm => by
      obtain ⟨hwf, hinit, hall⟩ := Pkg.defFactOk_spec (hD D hDm)
      exact ⟨hwf, hinit, (hall _ hdc).1⟩
  have inner : ∀ (ML : Mem S) (e : List (S.EvName × List (Val S))),
      (∀ D ∈ Ds, D.Holds ML) → (∀ z ∈ xs.map Prod.fst ++ b.defs, ML.arr z ι.vals = none) →
      SimOver ρ O id id
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ => b.lower ρ ι)
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ =>
          (b.simpDef Ds R n [] [] []).lower ρ ι) (ML, e) (ML, e) := by
    intro ML e hHL hfr
    refine simOver_write (Body.simOver_simpDef ρ O Ds R n (fun _ _ hF t => Exp.eval_rw hF n t) ι
      ML (xs.map Prod.fst) (fun D hDm => ⟨(hspec D hDm).1, hHL D hDm, (hspec D hDm).2.2⟩) b
      [] [] [] _ (fun _ h => by cases h) (fun _ h => by cases h)
      ⟨fun z hz => hfr z (by simpa using hz), fun z w hne => ?_⟩)
    by_contra hn
    refine hne (Mem.write_arr_of_not_mem _ _ _ _ _ ?_)
    by_cases hw : w = ι.vals
    · refine Or.inl fun hz => hn ⟨?_, hw⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      simpa using (List.of_mem_zip hp).1
    · exact Or.inr hw
  unfold Pkg.callProg
  cases hst : s.started
  · have hun := hc.unstarted hst
    obtain ⟨sd, hsd, -, -⟩ := Pkg.exists_site_of_inst? ρ hc.vals hi
    have hsh : (sd, declShape (o, xs, b)) ∈ P.shapes := by
      rw [P.shapes_eq]
      exact List.mem_map_of_mem (f := fun a => (a.1, declShape a.2)) hsd
    refine simOver_initFold (Rel := fun ML MR => ML = MR ∧ (∀ D ∈ Ds, ∀ w, ML.arr D.y w = none) ∧
        ∀ z ∈ xs.map Prod.fst ++ b.defs, ML.arr z ι.vals = none)
      (P.init.map Prod.fst) (fun _ _ => True) (post := fun _ _ => True) ?_ ?_ P.init _ _ []
      (fun xt h => List.mem_map_of_mem h)
      ⟨rfl, fun D _ w => hun _ _, hfresh⟩ (Prog.safe_true (memH ρ) _ _)
    · rintro ML MR y v hy ⟨rfl, h1, h2⟩
      refine ⟨rfl, fun D hDm w => ?_, fun z hz => ?_⟩
      · rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun h => (hspec D hDm).2.1 (by
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
          exact h ▸ hy))]
        exact h1 D hDm w
      · rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun h => hP.initApart _ hsh z
          (by simpa [declShape] using hz) (by
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
            exact h ▸ hy))]
        exact h2 z hz
    · rintro ML MR e ⟨rfl, h1, h2⟩ -
      exact inner ML e (fun D hDm w v hv => by rw [h1 D hDm w] at hv; cases hv) h2
  · exact inner _ [] hH hfresh

/-- **Soundness of `simplifyDef` over imports.** A well-formed package with sized arguments and
prefix-free indices whose imported operations answer with as many values as their result types,
and the package `simplifyDef Ds R h` returns, realize each other at distance `0` over every keyed
game `K` of the imports. -/
theorem simplifyDef_sound_over {Ds : List (DefFact S)} {R : RuleSet S} {h : SimpHints}
    {P P' : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized) (henc : enc.ArgsSized P)
    (hpf : enc.IdxPrefixFree) (hs : simplifyDef Ds R h P = some P')
    (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  unfold simplifyDef at hs
  split_ifs at hs with hc
  cases hs
  have hD : ∀ D ∈ Ds, P.defFactOk D = true := by
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    exact hc.1
  have hden : (P.simplifiedDef Ds R h).den ρ enc =
      (P.mapBody (Body.simpDef Ds R h.fuel [] [] [])).den ρ enc :=
    Pkg.den_mapGuard (simpGuard R h.fuel) ρ enc _ (guardHolds_simpGuard R h.fuel)
  change Realizes _ (((P.simplifiedDef Ds R h).den ρ enc).prot.sys K) _
  rw [hden]
  refine P.realizes_sysOver_mapBody_conf ρ enc K (Body.simpDef Ds R h.fuel [] [] []) id
    (fun s m => P.SeedInv enc s m ∧ ∀ D ∈ Ds, D.Holds m)
    ⟨P.seedInv_init enc, fun D _ w v hv => by cases hv⟩ rfl (fun _ _ _ _ _ _ => rfl)
    (fun k s m σ a hinv hsu z hz =>
      ⟨(Pkg.seedInv_step_and_le ρ enc hP hImp henc hpf K k σ a hinv.1 hsu hz).1,
        fun D hDm => Pkg.defFact_step_over ρ enc hP hImp henc hpf (hD D hDm) K k σ a hinv.1
          (hinv.2 D hDm) hsu hz⟩)
    fun k s m a ι xs b hinv hsu hi =>
      Pkg.simOver_callProg_simpDef ρ enc hP hpf (K.oracle k) hD R h.fuel hinv.1 hinv.2
        (Bool.or_eq_false_iff.1 hsu).2 hi _

/-- **Soundness of `simplifyDef`.** In a well-formed game with sized arguments and prefix-free
indices, the game and the game `simplifyDef Ds R h` returns are indistinguishable with bound
`0`. -/
theorem simplifyDef_sound {Ds : List (DefFact S)} {R : RuleSet S} {h : SimpHints}
    {G G' : Game S I} (hG : G.WF) (henc : enc.ArgsSized G) (hpf : enc.IdxPrefixFree)
    (hs : simplifyDef Ds R h G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 :=
  Pkg.realizes_game_of_over ρ enc
    (simplifyDef_sound_over ρ enc hG ImpSig.wellSized_empty henc hpf hs emptyImpKeyed)

end Sound

/-- The certified pass of `simplifyDef Ds R h`: hypothesis the sized encoded arguments and the
prefix-free indices, bound `0` (`simplifyDef_sound`). -/
def PassCert.simplifyDef (Ds : List (DefFact S)) (R : RuleSet S) (h : SimpHints) :
    PassCert S I where
  pass := GameLang.simplifyDef Ds R h
  Hyp _ enc G := enc.ArgsSized G ∧ enc.IdxPrefixFree
  bound _ _ _ _ _ := 0
  sound ρ enc _ _ hG hH hs := simplifyDef_sound ρ enc hG hH.1 hH.2 hs

/-- **The step `simplifyDef Ds R h`**: CryptoVerif's `simplify` with the facts `Ds` at the
definitions of arrays. -/
def Step.simplifyDef {Sd : Exp S → Exp S → PathFacts S → Prop} (Ds : List (DefFact S))
    (R : RuleSet S) (h : SimpHints) : Step S I Sd :=
  .cert (.simplifyDef Ds R h)

/-- The bound of the step `simplifyDef` is `0`: an unfolding lemma of `Step.simplifyDef`. -/
theorem Step.simplifyDef_bound {Sd : Exp S → Exp S → PathFacts S → Prop}
    (Ds : List (DefFact S)) (R : RuleSet S) (h : SimpHints) (ρ : ParamVal) (enc : ExportEnc S I)
    (G : Game S I) : (Step.simplifyDef (Sd := Sd) Ds R h).bound ρ enc G = fun _ _ => 0 :=
  rfl

end CatCrypt.GameLang

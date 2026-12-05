/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Simplify
public import CatCryptCore.GameLang.CryptoPkgSound

/-!
# Elsefind facts in `simplify`

CryptoVerif's `simplify` uses, in the else branch of a `find`, the facts that the failed `find`
establishes: no index tuple below the bounds satisfies a branch condition. Such an *elsefind fact*
is a branch condition `(ū, defd, c)` that fails at every index tuple below the bounds of `ū`
(`FindBr.Fails`). It is not a Boolean term of known truth value, so it is carried beside the path
facts of `Body.simp` and instantiated where it gives one:

* in a branch of a later `find` with the same index variables and bounds, whose required arrays
  include those of the fact, the chosen index tuple is below the bounds and the required arrays are
  defined, so the condition `c` of the fact is false there (`ElseFacts.inst`);
* in particular, in the else branch of the `find` itself, a branch with no index variable and no
  required array gives its condition false.

An elsefind fact is dropped at a write of a variable it mentions or of a cell it reads
(`ElseFacts.kill`, `ElseFacts.killCell`), like a path fact, so the elsefind facts of a point hold
at every run through it (`ElseFacts.Holds`).

`Body.simpElse` is `Body.simp` with the elsefind facts; the rules keep the soundness interface of
`Pass/Simplify.lean` (`Rule S Sd`): the simulation `Body.sim_simpElse` holds for every rule set
whose rewriting keeps the value of a term where the facts hold, and the soundness of the pass
`simplifyElse` is its instance at the rules sound at every environment (`Rule.Valid`).

## Main results

* `ElseFacts`, `FindBr.Fails`, `ElseFacts.Holds` — elsefind facts and their meaning.
* `FindQ.fails_of_none_mem_support` — the branch conditions of a `find` whose else branch runs
  fail.
* `ElseFacts.holds_kill_write`, `ElseFacts.holds_killCell`, `ElseFacts.holds_inst` — writes keep
  the facts that mention nothing written, and the instance of the facts in a branch holds.
* `Body.simpElse`, `Body.sim_simpElse` — simplification with elsefind facts and its simulation.
* `simplifyElse`, `simplifyElse_sound` — the pass and its soundness at bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Elsefind facts -/

/-- Elsefind facts: branch conditions of `find`s known to fail. -/
abbrev ElseFacts (S : CvSig) := List (FindBr S)

/-- **A branch condition fails**: no index tuple below the bounds of its index variables satisfies
it. -/
def FindBr.Fails (ρ : ParamVal) (m : Mem S) (ι : IdxEnv) (br : FindBr S) : Prop :=
  ∀ vs ∈ tuples (br.1.map fun u => ρ u.2), br.holds m ι vs = false

/-- The elsefind facts hold: each of their branch conditions fails. -/
def ElseFacts.Holds (ρ : ParamVal) (m : Mem S) (ι : IdxEnv) (E : ElseFacts S) : Prop :=
  ∀ br ∈ E, br.Fails ρ m ι

/-- Whether a branch condition mentions the variable `x`: as a required array, in the index
terms of a required array, or in the condition. -/
def FindBr.mentions (x : Var) (br : FindBr S) : Bool :=
  br.2.1.any (fun d => d.1 == x || Exp.occursList x d.2) || br.2.2.occurs x

/-- The elsefind facts that mention no variable of `X`. -/
def ElseFacts.kill (X : List Var) (E : ElseFacts S) : ElseFacts S :=
  E.filter fun br => X.all fun x => !br.mentions x

/-- The elsefind facts that do not read the cell `c`. -/
def ElseFacts.killCell (c : CellId) (E : ElseFacts S) : ElseFacts S :=
  E.filter fun br => !br.cellIds.contains c

/-- **The instance of the elsefind facts in a branch** with index variables `us` and required
arrays `defd`: the condition of each fact with the index variables `us` whose required arrays are
among `defd`, false. -/
def ElseFacts.inst (E : ElseFacts S) (us : List (Var × ParamId))
    (defd : List (Var × List (Exp S))) : PathFacts S :=
  E.filterMap fun br =>
    if br.1 = us ∧ br.2.1.all (fun d => decide (d ∈ defd)) = true then some (br.2.2, false)
    else none

/-! ## Meaning of the elsefind facts -/

section Meaning

variable {ρ : ParamVal}

/-- A write of variables a branch condition does not mention keeps whether it holds. -/
theorem FindBr.holds_write {m : Mem S} {ι : IdxEnv} {br : FindBr S} {X : List Var}
    (hX : ∀ x ∈ X, br.mentions x = false) (bs : List (Var × Val S))
    (hbs : ∀ y ∈ bs.map Prod.fst, y ∈ X) (vs : List ℕ) :
    br.holds (m.write ι.vals bs) ι vs = br.holds m ι vs :=
  FindBr.holds_congr (X := fun x => x ∉ bs.map Prod.fst)
    ⟨fun x hx => Mem.write_arr_eq_of_not_mem ι.vals x bs m hx, Mem.write_cell _ _ _,
      Mem.write_tbl _ _ _⟩ ι br vs fun x hx hmem => by
    have h := hX x (hbs x hmem)
    unfold FindBr.mentions at h
    rw [h] at hx
    cases hx

/-- **Writes keep the elsefind facts that mention no written variable.** -/
theorem ElseFacts.holds_kill_write {m : Mem S} {ι : IdxEnv} {E : ElseFacts S}
    (hE : E.Holds ρ m ι) (X : List Var) (bs : List (Var × Val S))
    (hbs : ∀ y ∈ bs.map Prod.fst, y ∈ X) : (E.kill X).Holds ρ (m.write ι.vals bs) ι := by
  intro br hbr vs hvs
  simp only [ElseFacts.kill, List.mem_filter, List.all_eq_true, Bool.not_eq_eq_eq_not,
    Bool.not_true] at hbr
  rw [FindBr.holds_write hbr.2 bs hbs vs]
  exact hE br hbr.1 vs hvs

/-- A write of a cell keeps whether a branch condition that does not read it holds. -/
theorem FindBr.holds_setCell {m : Mem S} {ι : IdxEnv} {br : FindBr S} {c : CellId}
    (hc : c ∉ br.cellIds) (v : Val S) (vs : List ℕ) :
    br.holds { m with cell := Function.update m.cell c v } ι vs = br.holds m ι vs :=
  FindBr.holds_congr_cells (m := { m with cell := Function.update m.cell c v }) (m' := m) rfl ι br vs
    fun d hd => Function.update_of_ne (fun h : d = c => hc (h ▸ hd)) _ _

/-- **A write of a cell keeps the elsefind facts that do not read it.** -/
theorem ElseFacts.holds_killCell {m : Mem S} {ι : IdxEnv} {E : ElseFacts S}
    (hE : E.Holds ρ m ι) (c : CellId) (v : Val S) :
    (E.killCell c).Holds ρ { m with cell := Function.update m.cell c v } ι := by
  intro br hbr vs hvs
  simp only [ElseFacts.killCell, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at hbr
  rw [FindBr.holds_setCell (by simpa using hbr.2) v vs]
  exact hE br hbr.1 vs hvs

/-- An insertion into a table keeps the elsefind facts. -/
theorem ElseFacts.holds_insert {m : Mem S} {ι : IdxEnv} {E : ElseFacts S}
    (hE : E.Holds ρ m ι) (t : S.TblName) (vs' : List (Val S)) :
    E.Holds ρ { m with tbl := Function.update m.tbl t (m.tbl t ++ [vs']) } ι := by
  intro br hbr vs hvs
  rw [FindBr.holds_congr_cells (m := { m with tbl := Function.update m.tbl t (m.tbl t ++ [vs']) })
    (m' := m) rfl ι br vs fun _ _ => rfl]
  exact hE br hbr vs hvs

/-- **The instance of the elsefind facts holds in a branch**: at the memory with the index
variables `us` written with an index tuple below their bounds, where the required arrays `defd`
are defined. -/
theorem ElseFacts.holds_inst {m : Mem S} {ι : IdxEnv} {E : ElseFacts S} (hE : E.Holds ρ m ι)
    (us : List (Var × ParamId)) (defd : List (Var × List (Exp S))) (vs : List ℕ)
    (hvs : vs ∈ tuples (us.map fun u => ρ u.2))
    (hd : ∀ d ∈ defd, ((m.write ι.vals (findBind us vs)).env ι).defd d.1
      (Exp.evalList ((m.write ι.vals (findBind us vs)).env ι) d.2) = true) :
    (E.inst us defd).Holds ((m.write ι.vals (findBind us vs)).env ι) := by
  intro cb hcb
  simp only [ElseFacts.inst, List.mem_filterMap] at hcb
  obtain ⟨br, hbr, hcb⟩ := hcb
  split_ifs at hcb with hc
  cases hcb
  obtain ⟨hus, hsub⟩ := hc
  have hf := hE br hbr vs (by rw [hus]; exact hvs)
  obtain ⟨us', defd', c'⟩ := br
  simp only at hus
  subst hus
  simp only [FindBr.holds, Bool.and_eq_false_iff, List.all_eq_false, decide_eq_false_iff_not] at hf
  simp only [List.all_eq_true, decide_eq_true_eq] at hsub
  rcases hf with ⟨d, hd', hnd⟩ | hc'
  · exact absurd (hd d (hsub d hd')) (by simpa using hnd)
  · simpa using hc'

/-- The candidates of a `find`: a branch number with an index tuple below the bounds of its
branch. -/
theorem FindQ.mem_cands {q : FindQ S} {j : ℕ} {br : FindBr S} (hj : q[j]? = some br)
    {vs : List ℕ} (hvs : vs ∈ tuples (br.1.map fun u => ρ u.2)) : (j, vs) ∈ q.cands ρ := by
  simp only [FindQ.cands, List.mem_flatMap, List.mem_map]
  exact ⟨(br, j), List.mem_zipIdx_iff_getElem?.2 hj, vs, hvs, rfl⟩

/-- A candidate chosen by a `find` is an index tuple below the bounds of the branch it names. -/
theorem FindQ.mem_tuples_of_mem_support (q : FindQ S) (m : Mem S) (ι : IdxEnv)
    (jv : ℕ × List ℕ) (h : some jv ∈ (q.dist ρ m ι).support) (br : FindBr S)
    (hbr : q[jv.1]? = some br) : jv.2 ∈ tuples (br.1.map fun u => ρ u.2) := by
  unfold FindQ.dist at h
  rw [PMF.support_map] at h
  obtain ⟨o, -, he⟩ := h
  cases o with
  | none => cases he
  | some k =>
    simp only [Option.map_some, Option.some.injEq] at he
    have hmem : jv ∈ q.cands ρ := he ▸ List.getElem_mem _
    simp only [FindQ.cands, List.mem_flatMap, List.mem_map] at hmem
    obtain ⟨⟨br', j⟩, hbj, vs, hvs, rfl⟩ := hmem
    have h' := List.mem_zipIdx_iff_getElem?.1 hbj
    simp only at hbr h'
    rw [hbr, Option.some.injEq] at h'
    subst h'
    exact hvs

/-- **The branch conditions of a `find` whose else branch runs fail.** -/
theorem FindQ.fails_of_none_mem_support (q : FindQ S) (m : Mem S) (ι : IdxEnv)
    (h : none ∈ (q.dist ρ m ι).support) : ElseFacts.Holds ρ m ι q := by
  intro br hbr vs hvs
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hbr
  unfold FindQ.dist at h
  rw [PMF.support_map] at h
  obtain ⟨o, ho, he⟩ := h
  cases o with
  | some k => cases he
  | none =>
    rw [PMF.mem_support_iff, cvFind_none_apply] at ho
    obtain ⟨k, hk⟩ := List.mem_iff_getElem.1 (FindQ.mem_cands hj hvs)
    obtain ⟨hk₁, hk₂⟩ := hk
    by_contra hne
    have hex : ∃ i : Fin (q.cands ρ).length,
        (match q[((q.cands ρ)[i]).1]? with
          | some br => br.holds m ι ((q.cands ρ)[i]).2
          | none => false) = true :=
      ⟨⟨k, hk₁⟩, by simp only [Fin.getElem_fin, hk₂, hj]; simpa using hne⟩
    exact ho (ite_eq_left_of_eq_true _ _ (eq_true hex))

end Meaning

/-! ## Simplification with elsefind facts -/

variable {Sd : Exp S → Exp S → PathFacts S → Prop}

mutual

/-- **Simplification of a body under the facts `F` and the elsefind facts `E`**: `Body.simp`,
with the elsefind facts of each failed `find` in its else branch and their instances in the
branches of later `find`s. -/
def Body.simpElse (R : RuleSet S Sd) (n : ℕ) :
    PathFacts S → ElseFacts S → Body S Imp → Body S Imp
  | F, _, .ret ms s => .ret (ms.map (Exp.rw R F n)) s
  | _, _, .yield => .yield
  | _, _, .abort e => .abort e
  | F, E, .sample x t k => .sample x t (Body.simpElse R n (F.kill [x]) (E.kill [x]) k)
  | F, E, .assign x m k =>
    .assign x (Exp.rw R F n m) (Body.simpElse R n (F.kill [x]) (E.kill [x]) k)
  | F, E, .letPat p m k₁ k₂ =>
    .letPat p (Exp.rw R F n m) (Body.simpElse R n (F.kill p.vars) (E.kill p.vars) k₁)
      (Body.simpElse R n F E k₂)
  | F, E, .setCell c m k =>
    .setCell c (Exp.rw R F n m) (Body.simpElse R n (F.killCell c) (E.killCell c) k)
  | F, E, .ite c k₁ k₂ =>
    if R.knows F (Exp.rw R F n c) true then Body.simpElse R n F E k₁
    else if R.knows F (Exp.rw R F n c) false then Body.simpElse R n F E k₂
    else .ite (Exp.rw R F n c) (Body.simpElse R n ((Exp.rw R F n c, true) :: F) E k₁)
      (Body.simpElse R n ((Exp.rw R F n c, false) :: F) E k₂)
  | F, E, .find bs k =>
    .find (Branches.simpElse R n F E bs)
      (Body.simpElse R n (ElseFacts.inst bs.query [] [] ++ F) (bs.query ++ E) k)
  | F, E, .event e ms k => .event e (ms.map (Exp.rw R F n)) (Body.simpElse R n F E k)
  | F, E, .insert t ms k => .insert t (ms.map (Exp.rw R F n)) (Body.simpElse R n F E k)
  | F, E, .get t ps c k₁ k₂ =>
    .get t ps c
      (Body.simpElse R n ((c, true) :: F.kill (Pat.varsList ps)) (E.kill (Pat.varsList ps)) k₁)
      (Body.simpElse R n F E k₂)
  | F, E, .call xs q ms k =>
    .call xs q (ms.map (Exp.rw R F n)) (Body.simpElse R n (F.kill xs) (E.kill xs) k)
  | F, E, .hybrid i p b₁ b₀ =>
    .hybrid i p (Body.simpElse R n F E b₁) (Body.simpElse R n F E b₀)

/-- Simplification with elsefind facts of the bodies of the branches of a `find`, each under its
branch facts and the instance of the elsefind facts. -/
def Branches.simpElse (R : RuleSet S Sd) (n : ℕ) :
    PathFacts S → ElseFacts S → Branches S Imp → Branches S Imp
  | _, _, .nil => .nil
  | F, E, .cons us defd c k rest =>
    .cons us defd c
      (Body.simpElse R n (E.inst us defd ++ brFacts F us defd c) (E.kill (us.map Prod.fst)) k)
      (Branches.simpElse R n F E rest)

end

/-- `Branches.simpElse` keeps the branch conditions. -/
theorem Branches.query_simpElse (R : RuleSet S Sd) (n : ℕ) (F : PathFacts S) (E : ElseFacts S) :
    ∀ bs : Branches S Imp, (Branches.simpElse R n F E bs).query = bs.query
  | .nil => rfl
  | .cons us defd c k rest => by
    rw [Branches.simpElse, Branches.query, Branches.query, Branches.query_simpElse R n F E rest]

/-! ## Simulation -/

section SimElse

variable (ρ : ParamVal) (R : RuleSet S Sd) (n : ℕ)

/-- Rewriting keeps the values of a list of terms, from the soundness of the rewriting. -/
theorem Exp.evalList_rw_of
    (hR : ∀ (F : PathFacts S) (e : ExpEnv S), F.Holds e → ∀ t, (Exp.rw R F n t).eval e = t.eval e)
    {F : PathFacts S} {e : ExpEnv S} (hF : F.Holds e)
    (ms : List (Exp S)) : Exp.evalList e (ms.map (Exp.rw R F n)) = Exp.evalList e ms := by
  simp [Exp.evalList_eq_map, hR F e hF]

/-- The facts of the else branch of a `find` hold where its branch conditions fail. -/
theorem holds_inst_nil {m : Mem S} {ι : IdxEnv} {F : PathFacts S} (hF : F.Holds (m.env ι))
    {q : FindQ S} (hq : ElseFacts.Holds ρ m ι q) :
    (ElseFacts.inst q [] [] ++ F).Holds (m.env ι) := by
  intro cb hcb
  rcases List.mem_append.1 hcb with hcb | hcb
  · exact ElseFacts.holds_inst hq [] [] [] (by simp [tuples]) (by simp) cb hcb
  · exact hF cb hcb

mutual

/-- **Simulation of `simplify` with elsefind facts in a body**, from equal states where the facts
and the elsefind facts hold. -/
theorem Body.sim_simpElse
    (hR : ∀ (F : PathFacts S) (e : ExpEnv S), F.Holds e → ∀ t, (Exp.rw R F n t).eval e = t.eval e)
    (ι : IdxEnv) :
    ∀ (b : Body S (ImpSig.empty S)) (F : PathFacts S) (E : ElseFacts S) (s : HSt S),
      F.Holds (s.1.env ι) → E.Holds ρ s.1 ι →
      Sim ρ id id (b.lower ρ ι) ((b.simpElse R n F E).lower ρ ι) s s
  | .ret ms _, F, _, s, hF, _ => sim_read (Exp.evalList_rw_of R n hR hF ms) (sim_pure _ rfl rfl)
  | .yield, _, _, _, _, _ => sim_pure _ rfl rfl
  | .abort _, _, _, _, _, _ => sim_event (sim_pure _ rfl rfl)
  | .sample x t k, F, E, s, hF, hE => sim_sample fun v _ => sim_write
      (Body.sim_simpElse hR ι k _ _ _ (PathFacts.holds_kill_write hF _ _ _ (by simp))
        (ElseFacts.holds_kill_write hE _ _ (by simp)))
  | .assign x m k, F, E, s, hF, hE => sim_read (Exp.evalList_rw_of R n hR hF [m]) (sim_write
      (Body.sim_simpElse hR ι k _ _ _ (PathFacts.holds_kill_write hF _ _ _ (by simp))
        (ElseFacts.holds_kill_write hE _ _ (by simp))))
  | .letPat p m k₁ k₂, F, E, s, hF, hE => by
    refine sim_read (Exp.evalList_rw_of R n hR hF [m]) (sim_matchPat rfl ?_)
    split
    · rename_i bs hbs
      have hv : ∀ y ∈ bs.map Prod.fst, y ∈ p.vars := by
        rw [Pat.matchIn_vars _ p _ bs hbs]; exact fun _ h => h
      exact sim_write (Body.sim_simpElse hR ι k₁ _ _ _ (PathFacts.holds_kill_write hF _ _ _ hv)
        (ElseFacts.holds_kill_write hE _ _ hv))
    · exact Body.sim_simpElse hR ι k₂ F E s hF hE
  | .setCell c m k, F, E, s, hF, hE => sim_read (Exp.evalList_rw_of R n hR hF [m])
      (sim_setCell (Body.sim_simpElse hR ι k _ _ _ (PathFacts.holds_killCell hF c _)
        (ElseFacts.holds_killCell hE c _)))
  | .ite c k₁ k₂, F, E, s, hF, hE => by
    have hc : (Exp.rw R F n c).eval (s.1.env ι) = c.eval (s.1.env ι) := hR F _ hF c
    rw [Body.simpElse]
    split_ifs with h₁ h₂
    · refine sim_readL ?_
      change Sim ρ id id (if c.eval (s.1.env ι) = S.boolVal true then _ else _) _ _ _
      rw [ite_eq_left_of_eq_true _ _ (eq_true (hc ▸ R.eval_of_knows_true hF h₁))]
      exact Body.sim_simpElse hR ι k₁ F E s hF hE
    · refine sim_readL ?_
      change Sim ρ id id (if c.eval (s.1.env ι) = S.boolVal true then _ else _) _ _ _
      rw [ite_eq_right_of_eq_false _ _ (eq_false (hc ▸ R.eval_of_knows_false hF h₂))]
      exact Body.sim_simpElse hR ι k₂ F E s hF hE
    · refine sim_read (Exp.evalList_rw_of R n hR hF [c]) ?_
      change Sim ρ id id (if c.eval (s.1.env ι) = S.boolVal true then _ else _)
        (if c.eval (s.1.env ι) = S.boolVal true then _ else _) _ _
      split_ifs with h
      · refine Body.sim_simpElse hR ι k₁ _ E s (fun cb hcb => ?_) hE
        rcases List.mem_cons.1 hcb with rfl | hcb
        · simpa [hc] using h
        · exact hF cb hcb
      · refine Body.sim_simpElse hR ι k₂ _ E s (fun cb hcb => ?_) hE
        rcases List.mem_cons.1 hcb with rfl | hcb
        · simpa [hc] using h
        · exact hF cb hcb
  | .find bs k, F, E, s, hF, hE => by
    refine sim_find (by rw [Branches.query_simpElse]) fun r hr => ?_
    cases r with
    | none =>
      have hq := FindQ.fails_of_none_mem_support bs.query s.1 ι hr
      refine Body.sim_simpElse hR ι k _ _ s (holds_inst_nil ρ hF hq) fun br hbr => ?_
      rcases List.mem_append.1 hbr with hbr | hbr
      · exact hq br hbr
      · exact hE br hbr
    | some jv =>
      obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ hr
      have hvs := FindQ.mem_tuples_of_mem_support bs.query s.1 ι jv hr br hbr
      have hv : bs.vars jv.1 = br.1 := by
        unfold Branches.vars
        rw [hbr]
        rfl
      have hv' : (Branches.simpElse R n F E bs).vars jv.1 = br.1 := by
        unfold Branches.vars
        rw [Branches.query_simpElse, hbr]
        rfl
      dsimp only
      rw [hv, hv']
      refine sim_write (Branches.sim_simpElse hR ι bs F E jv.1 _ fun br' hbr' => ?_)
      rw [hbr, Option.some.injEq] at hbr'
      subst hbr'
      refine ⟨fun cb hcb => ?_, ElseFacts.holds_kill_write hE _ _ (findBind_vars _ _)⟩
      rcases List.mem_append.1 hcb with hcb | hcb
      · refine ElseFacts.holds_inst hE br.1 br.2.1 jv.2 hvs (fun d hd => ?_) cb hcb
        simp only [FindBr.holds, Bool.and_eq_true, List.all_eq_true] at hh
        exact hh.1 d hd
      · exact holds_brFacts hF br jv.2 hh cb hcb
  | .event _ ms k, F, E, s, hF, hE =>
    sim_read (Exp.evalList_rw_of R n hR hF ms) (sim_event (Body.sim_simpElse hR ι k F E _ hF hE))
  | .insert t ms k, F, E, s, hF, hE =>
    sim_read (Exp.evalList_rw_of R n hR hF ms)
      (sim_insert (Body.sim_simpElse hR ι k F E _ hF (ElseFacts.holds_insert hE t _)))
  | .get t ps c k₁ k₂, F, E, s, hF, hE => by
    refine sim_get rfl fun r hr => ?_
    cases r with
    | none => exact Body.sim_simpElse hR ι k₂ F E s hF hE
    | some bs =>
      obtain ⟨ent, -, hm, hc⟩ := getDist_mem_support s.1 ι t ps c bs hr
      have hv : ∀ y ∈ bs.map Prod.fst, y ∈ Pat.varsList ps := by
        rw [Pat.matchList_vars _ ps ent bs hm]; exact fun _ h => h
      refine sim_write (Body.sim_simpElse hR ι k₁ _ _ _ (fun cb hcb => ?_)
        (ElseFacts.holds_kill_write hE _ _ hv))
      rcases List.mem_cons.1 hcb with rfl | hcb
      · simpa using hc
      · exact PathFacts.holds_kill_write hF _ _ _ hv cb hcb
  | .call _ q _ _, _, _, _, _, _ => by cases q
  | .hybrid i p b₁ b₀, F, E, s, hF, hE => by
    change Sim ρ _ _ (if ι.get i < ρ p then _ else _) (if ι.get i < ρ p then _ else _) _ _
    split
    · exact Body.sim_simpElse hR ι b₁ F E s hF hE
    · exact Body.sim_simpElse hR ι b₀ F E s hF hE

/-- **Simulation of `simplify` with elsefind facts in the branches of a `find`**, from equal
states where the facts and the elsefind facts of the chosen branch hold. -/
theorem Branches.sim_simpElse
    (hR : ∀ (F : PathFacts S) (e : ExpEnv S), F.Holds e → ∀ t, (Exp.rw R F n t).eval e = t.eval e)
    (ι : IdxEnv) :
    ∀ (bs : Branches S (ImpSig.empty S)) (F : PathFacts S) (E : ElseFacts S) (j : ℕ) (s : HSt S),
      (∀ br, bs.query[j]? = some br →
        (E.inst br.1 br.2.1 ++ brFacts F br.1 br.2.1 br.2.2).Holds (s.1.env ι) ∧
          (E.kill (br.1.map Prod.fst)).Holds ρ s.1 ι) →
      Sim ρ id id (Branches.lowerAt ρ ι bs j)
        (Branches.lowerAt ρ ι (Branches.simpElse R n F E bs) j) s s
  | .nil, _, _, _, _, _ => sim_pure _ rfl rfl
  | .cons us defd c k _, F, E, 0, s, h =>
    Body.sim_simpElse hR ι k _ _ s (h (us, defd, c) rfl).1 (h (us, defd, c) rfl).2
  | .cons _ _ _ _ rest, F, E, j + 1, s, h =>
    Branches.sim_simpElse hR ι rest F E j s fun br hbr => h br (by simpa [Branches.query] using hbr)

end

end SimElse

/-! ## The pass -/

/-- The package with its bodies simplified with elsefind facts and the terms of its guards
rewritten. -/
def Pkg.simplifiedElse (R : RuleSet S Sd) (h : SimpHints) (P : Pkg S Imp I) : Pkg S Imp I :=
  (P.mapBody (Body.simpElse R h.fuel [] [])).mapGuard (simpGuard R h.fuel)

/-- **CryptoVerif's `simplify` with elsefind facts.** The terms of every body are rewritten by
the rules under the facts of their path, which include the instances of the elsefind facts,
tests the facts decide are pruned, and the terms of the guards are rewritten; `none` when nothing
changes. -/
def simplifyElse (R : RuleSet S Sd) (h : SimpHints) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  if P.simplifiedElse R h = P then none else some (P.simplifiedElse R h)

/-- **Soundness of `simplifyElse`.** A game and the game `simplifyElse R h` returns are
indistinguishable with bound `0`. -/
theorem simplifyElse_sound (ρ : ParamVal) (R : RuleSet S) (enc : ExportEnc S I)
    {G G' : Game S I} (h : SimpHints) (hs : simplifyElse R h G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold simplifyElse at hs
  split_ifs at hs
  cases hs
  have hden : (G.simplifiedElse R h).den ρ enc =
      (G.mapBody (Body.simpElse R h.fuel [] [])).den ρ enc :=
    Pkg.den_mapGuard (simpGuard R h.fuel) ρ enc _ (guardHolds_simpGuard R h.fuel)
  have hgame : (G.simplifiedElse R h).game ρ enc =
      (G.mapBody (Body.simpElse R h.fuel [] [])).game ρ enc :=
    congrArg (fun C => C.over (noOracle Unit) ()) hden
  rw [hgame]
  refine Pkg.realizes_mapBody ρ enc G (Body.simpElse R h.fuel [] []) id (fun _ => True) trivial rfl
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => trivial) fun st o i a ι ys b _ _ => ?_
  exact sim_bind_same ρ _ (fun _ s => sim_write
    (Body.sim_simpElse ρ R h.fuel (fun _ _ hF t => Exp.eval_rw hF h.fuel t) ι b [] [] _
      (fun _ hcb => by cases hcb) (fun _ hbr => by cases hbr))) _

end CatCrypt.GameLang

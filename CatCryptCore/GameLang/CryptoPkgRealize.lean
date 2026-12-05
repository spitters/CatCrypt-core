/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoPkgSound
public import CatCryptCore.GameLang.Pass.Event
public import CatCryptCore.GameLang.Pass.Sim

/-!
# The inlining theorem

The plug `C.plugPkg L` of a side package `L` into a context `C` and the context over the
replication `!_q L` realize one another at distance `0` (`Pkg.plugPkg_realizes`), when `q` bounds
the calls of the context. The proof composes two halves:

* the plugged context is a delayed draw of the context over the side game `Pkg.sideKeyed`
  (`plugPkg_delayedDraw`): a configuration of the plugged context projects to a configuration of
  the context (`plugPkgConf`, by the projection `Pkg.plugProj` of the memory) and the state of the
  side game, and the key of `L` is drawn at the first activation (`plugPkgCond`);
* the context over the replication and over the side game realize one another
  (`Pkg.realizes_sysOver_repl_sideKeyed`).

The projection needs the index environments of the instances of the context to bind each
replication index once, with the replication indices of their sites. The Boolean site check
`Pkg.siteCurOk` gives this as the invariant `Pkg.AvailOk` of the availability.

## Main results

* `Pkg.siteCurOk`, `Pkg.AvailOk`, `Pkg.inst?_siteCurOk` — the site check and its invariant.
* `Pkg.plugProj`, `Pkg.plugProj_inst` — the projection of a plugged memory and the facts of an
  instance.
* `den_body_started_plugPkg`, `den_body_unstarted_plugPkg`, `den_body_support_plugPkg` — calls
  of a plugged context.
* `plugPkg_delayedDraw`, `Pkg.plugPkg_view`, `Pkg.plugPkg_realizes_sideKeyed`,
  `Pkg.plugPkg_realizes`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform

variable {S : CvSig}

/-! ## Definitions of plugged bodies -/

section PlugDefs

/-- The values of the replication indices of an environment that binds each index once. -/
theorem IdxEnv.map_get_of_nodup : ∀ ι : IdxEnv, (ι.map Prod.fst).Nodup →
    (ι.map Prod.fst).map (IdxEnv.get ι) = ι.vals
  | [], _ => rfl
  | a :: ι, h => by
    rw [List.map_cons, List.nodup_cons] at h
    have ih := IdxEnv.map_get_of_nodup ι h.2
    have hg : ∀ i ∈ ι.map Prod.fst, IdxEnv.get (a :: ι) i = IdxEnv.get ι i := fun i hi => by
      have hne : (a.1 == i) = false := by
        simp only [beq_eq_false_iff_ne]
        rintro rfl
        exact h.1 hi
      simp [IdxEnv.get, hne]
    simp only [List.map_cons, IdxEnv.vals] at ih ⊢
    rw [List.map_congr_left hg, ih]
    simp [IdxEnv.get]

mutual

/-- Substitution keeps the variables of a pattern. -/
theorem Pat.vars_subst (σ : Var → List (Exp S) → Exp S) (τ : RepIdx → Exp S) :
    ∀ p : Pat S, (p.subst σ τ).vars = p.vars
  | .var _ _ => by simp only [Pat.subst, Pat.vars]
  | .eq _ => by simp only [Pat.subst, Pat.vars]
  | .app f ps => by rw [Pat.subst_app, Pat.vars, Pat.vars, Pat.varsList_map_subst σ τ ps]

/-- `Pat.vars_subst` on lists of patterns. -/
theorem Pat.varsList_map_subst (σ : Var → List (Exp S) → Exp S) (τ : RepIdx → Exp S) :
    ∀ ps : List (Pat S), Pat.varsList (ps.map (Pat.subst σ τ)) = Pat.varsList ps
  | [] => rfl
  | p :: ps => by
    rw [List.map_cons, Pat.varsList, Pat.varsList, Pat.vars_subst σ τ p,
      Pat.varsList_map_subst σ τ ps]

end

mutual

/-- Renaming the bound variables of a pattern renames its variables. -/
theorem Pat.vars_renB (r : Var → Var) : ∀ p : Pat S, (p.renB r).vars = p.vars.map r
  | .var _ _ => rfl
  | .eq _ => rfl
  | .app f ps => by rw [Pat.renB, Pat.vars, Pat.vars, Pat.varsList_renBList r ps]

/-- `Pat.vars_renB` on lists of patterns. -/
theorem Pat.varsList_renBList (r : Var → Var) :
    ∀ ps : List (Pat S), Pat.varsList (Pat.renBList r ps) = (Pat.varsList ps).map r
  | [] => rfl
  | p :: ps => by
    rw [Pat.renBList, Pat.varsList, Pat.varsList, Pat.vars_renB r p, Pat.varsList_renBList r ps,
      List.map_append]

end

variable {Imp : ImpSig S}

/-- The definitions of a substituted and renamed side body are its definitions renamed. -/
theorem Body.defs_subst_renB (σ : Var → List (Exp S) → Exp S) (τ : RepIdx → Exp S)
    (r : Var → Var) : ∀ b : Body S Imp, b.sideB = true →
      ((b.subst σ τ).renB r).defs = b.defs.map r
  | .ret .., _ => rfl
  | .sample _ _ k, hb | .assign _ _ k, hb => by
    simp only [Body.sideB] at hb
    simp only [Body.subst, Body.renB, Body.defs, List.map_cons, Body.defs_subst_renB σ τ r k hb]
  | .setCell _ _ k, hb | .insert _ _ k, hb => by
    simp only [Body.sideB] at hb
    simp only [Body.subst, Body.renB, Body.defs, Body.defs_subst_renB σ τ r k hb]
  | .letPat p _ k₁ k₂, hb => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    simp only [Body.subst, Body.renB, Body.defs, List.map_append, Pat.vars_renB, Pat.vars_subst,
      Body.defs_subst_renB σ τ r k₁ hb.1, Body.defs_subst_renB σ τ r k₂ hb.2]
  | .ite _ k₁ k₂, hb => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    simp only [Body.subst, Body.renB, Body.defs, List.map_append,
      Body.defs_subst_renB σ τ r k₁ hb.1, Body.defs_subst_renB σ τ r k₂ hb.2]
  | .get _ ps _ k₁ k₂, hb => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    simp only [Body.subst, Body.renB, Body.defs, List.map_append, Pat.varsList_renBList,
      Pat.varsList_map_subst, Body.defs_subst_renB σ τ r k₁ hb.1,
      Body.defs_subst_renB σ τ r k₂ hb.2]
  | .yield, hb | .abort _, hb | .find .., hb | .event .., hb | .call .., hb | .hybrid .., hb => by
    simp [Body.sideB] at hb

/-- The definitions of a chain of assignments followed by `k`. -/
theorem Body.defs_foldr_assign (k : Body S Imp) : ∀ (l : List (Var × Exp S)) (y : Var),
    y ∈ (l.foldr (fun xm b => Body.assign xm.1 xm.2 b) k).defs → y ∈ l.map Prod.fst ∨ y ∈ k.defs
  | [], y, h => Or.inr h
  | xm :: l, y, h => by
    have ih := Body.defs_foldr_assign k l y
    simp only [List.foldr_cons, Body.defs, List.mem_cons] at h
    simp only [List.map_cons, List.mem_cons]
    grind

/-- The definitions of a side body with its returns assigned to `xs` and followed by `k`: those of
the body, `xs` and those of `k`. -/
theorem Body.defs_retAssign (xs : List Var) (k : Body S Imp) : ∀ b : Body S Imp, b.sideB = true →
    ∀ y ∈ (b.retAssign xs k).defs, y ∈ b.defs ∨ y ∈ xs ∨ y ∈ k.defs
  | .ret ms _, _, y, hy => by
    rcases Body.defs_foldr_assign k (xs.zip ms) y hy with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      exact Or.inr (Or.inl (List.of_mem_zip hp).1)
    · exact Or.inr (Or.inr h)
  | .sample _ _ b, hb, y, hy | .assign _ _ b, hb, y, hy => by
    simp only [Body.sideB] at hb
    have ih := Body.defs_retAssign xs k b hb y
    simp only [Body.retAssign, Body.defs, List.mem_cons] at hy ⊢
    grind
  | .setCell _ _ b, hb, y, hy | .insert _ _ b, hb, y, hy => by
    simp only [Body.sideB] at hb
    have ih := Body.defs_retAssign xs k b hb y
    simp only [Body.retAssign, Body.defs] at hy ⊢
    grind
  | .letPat _ _ b₁ b₂, hb, y, hy | .ite _ b₁ b₂, hb, y, hy | .get _ _ _ b₁ b₂, hb, y, hy => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    have ih₁ := Body.defs_retAssign xs k b₁ hb.1 y
    have ih₂ := Body.defs_retAssign xs k b₂ hb.2 y
    simp only [Body.retAssign, Body.defs, List.mem_append] at hy ⊢
    grind
  | .yield, hb, _, _ | .abort _, hb, _, _ | .find .., hb, _, _ | .event .., hb, _, _
  | .call .., hb, _, _ | .hybrid .., hb, _, _ => by simp [Body.sideB] at hb

mutual

/-- A variable of a pattern occurs in it. -/
theorem Pat.occurs_of_mem_vars : ∀ (p : Pat S) (x : Var), x ∈ p.vars → p.occurs x = true
  | .var y _, x, h => by simp_all [Pat.vars, Pat.occurs]
  | .eq _, x, h => by simp [Pat.vars] at h
  | .app f ps, x, h => by
    obtain ⟨p, hp, hpx⟩ := Pat.occurs_of_mem_varsList ps x h
    simp only [Pat.occurs_app, List.any_eq_true]
    exact ⟨⟨p, hp⟩, List.mem_attach _ _, hpx⟩

/-- A variable of a list of patterns occurs in one of them. -/
theorem Pat.occurs_of_mem_varsList : ∀ (ps : List (Pat S)) (x : Var), x ∈ Pat.varsList ps →
    ∃ p ∈ ps, p.occurs x = true
  | [], x, h => by simp [Pat.varsList] at h
  | p :: ps, x, h => by
    rw [Pat.varsList, List.mem_append] at h
    rcases h with h | h
    · exact ⟨p, by simp, Pat.occurs_of_mem_vars p x h⟩
    · obtain ⟨q, hq, hqx⟩ := Pat.occurs_of_mem_varsList ps x h
      exact ⟨q, by simp [hq], hqx⟩

end

mutual

/-- A variable a body defines occurs in it. -/
theorem Body.occurs_of_mem_defs : ∀ (b : Body S Imp) (x : Var), x ∈ b.defs → b.occurs x = true
  | .ret .., x, h | .yield, x, h | .abort _, x, h => by simp [Body.defs] at h
  | .sample y _ k, x, h | .assign y _ k, x, h => by
    have ih := Body.occurs_of_mem_defs k x
    simp only [Body.defs, List.mem_cons] at h
    simp only [Body.occurs, Bool.or_eq_true, beq_iff_eq]
    grind
  | .setCell _ _ k, x, h | .event _ _ k, x, h | .insert _ _ k, x, h => by
    have ih := Body.occurs_of_mem_defs k x
    simp only [Body.defs] at h
    simp [Body.occurs, ih h]
  | .letPat p _ k₁ k₂, x, h => by
    have ih₁ := Body.occurs_of_mem_defs k₁ x
    have ih₂ := Body.occurs_of_mem_defs k₂ x
    have hp := Pat.occurs_of_mem_vars p x
    simp only [Body.defs, List.mem_append] at h
    simp only [Body.occurs, Bool.or_eq_true]
    grind
  | .ite _ k₁ k₂, x, h | .hybrid _ _ k₁ k₂, x, h => by
    have ih₁ := Body.occurs_of_mem_defs k₁ x
    have ih₂ := Body.occurs_of_mem_defs k₂ x
    simp only [Body.defs, List.mem_append] at h
    simp only [Body.occurs, Bool.or_eq_true]
    grind
  | .get _ ps _ k₁ k₂, x, h => by
    have ih₁ := Body.occurs_of_mem_defs k₁ x
    have ih₂ := Body.occurs_of_mem_defs k₂ x
    simp only [Body.defs, List.mem_append] at h
    simp only [Body.occurs, Bool.or_eq_true, List.any_eq_true]
    rcases h with (h | h) | h
    · obtain ⟨p, hp, hpx⟩ := Pat.occurs_of_mem_varsList ps x h
      exact Or.inl (Or.inl (Or.inl ⟨p, hp, hpx⟩))
    · exact Or.inl (Or.inr (ih₁ h))
    · exact Or.inr (ih₂ h)
  | .find bs k, x, h => by
    have ih₁ := Branches.occurs_of_mem_defs bs x
    have ih₂ := Body.occurs_of_mem_defs k x
    simp only [Body.defs, List.mem_append] at h
    simp only [Body.occurs, Bool.or_eq_true]
    grind
  | .call xs _ _ k, x, h => by
    have ih := Body.occurs_of_mem_defs k x
    simp only [Body.defs, List.mem_append] at h
    simp only [Body.occurs, Bool.or_eq_true, List.contains_iff_mem]
    grind

/-- A variable the branches of a `find` define occurs in them. -/
theorem Branches.occurs_of_mem_defs : ∀ (bs : Branches S Imp) (x : Var), x ∈ bs.defs →
    Branches.occurs x bs = true
  | .nil, x, h => by simp [Branches.defs] at h
  | .cons us _ _ k rest, x, h => by
    have ih₁ := Body.occurs_of_mem_defs k x
    have ih₂ := Branches.occurs_of_mem_defs rest x
    simp only [Branches.defs, List.mem_append, List.mem_map] at h
    simp only [Branches.occurs, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
    grind

end

variable (ρ : ParamVal)

mutual

/-- **A run of a body ends at its return sites.** Every outcome of a run of a body whose return
sites are in `X` that ends at a site ends at a site of `X`. -/
theorem Body.lower_sites (ι : IdxEnv) (X : List Site) : ∀ (b : Body S Imp),
    (∀ n ∈ b.retSites, n ∈ X) → ∀ s : HSt S,
    Prog.Safe (memH ρ) (fun _ _ => True) (fun out _ => ∀ n, out.2 = some n → n ∈ X)
      (b.lower ρ ι) s
  | .ret ms n, hX, s => ⟨trivial, fun _ _ n' hn => by
      simp only [Option.some.injEq] at hn
      exact hn ▸ hX n (by simp [Body.retSites])⟩
  | .yield, _, s => fun _ hn => by simp at hn
  | .abort e, _, s => ⟨trivial, fun _ _ _ hn => by simp at hn⟩
  | .sample x t k, hX, s =>
    ⟨trivial, fun _ _ => ⟨trivial,
      fun _ _ => Body.lower_sites ι X k (fun y hy => hX y (by simp [Body.retSites, hy])) _⟩⟩
  | .assign x m k, hX, s =>
    ⟨trivial, fun _ _ => ⟨trivial,
      fun _ _ => Body.lower_sites ι X k (fun y hy => hX y (by simp [Body.retSites, hy])) _⟩⟩
  | .letPat p m k₁ k₂, hX, s => by
    refine ⟨trivial, fun _ _ => ⟨trivial, fun r _ => ?_⟩⟩
    rcases r with ⟨_ | bs, s'⟩
    · exact Body.lower_sites ι X k₂ (fun y hy => hX y (by simp [Body.retSites, hy])) _
    · exact ⟨trivial, fun _ _ =>
        Body.lower_sites ι X k₁ (fun y hy => hX y (by simp [Body.retSites, hy])) _⟩
  | .setCell c m k, hX, s =>
    ⟨trivial, fun _ _ => ⟨trivial,
      fun _ _ => Body.lower_sites ι X k (fun y hy => hX y (by simp [Body.retSites, hy])) _⟩⟩
  | .ite c k₁ k₂, hX, s => by
    refine ⟨trivial, fun r _ => ?_⟩
    dsimp only
    split
    · exact Body.lower_sites ι X k₁ (fun y hy => hX y (by simp [Body.retSites, hy])) _
    · exact Body.lower_sites ι X k₂ (fun y hy => hX y (by simp [Body.retSites, hy])) _
  | .find bs k, hX, s => by
    refine ⟨trivial, fun r _ => ?_⟩
    rcases r with ⟨_ | jv, s'⟩
    · exact Body.lower_sites ι X k (fun y hy => hX y (by simp [Body.retSites, hy])) _
    · exact ⟨trivial, fun _ _ => Branches.lowerAt_sites ι X bs
        (fun y hy => hX y (by simp [Body.retSites, hy])) jv.1 _⟩
  | .event e ms k, hX, s =>
    ⟨trivial, fun _ _ => ⟨trivial,
      fun _ _ => Body.lower_sites ι X k (fun y hy => hX y (by simp [Body.retSites, hy])) _⟩⟩
  | .insert t ms k, hX, s =>
    ⟨trivial, fun _ _ => ⟨trivial,
      fun _ _ => Body.lower_sites ι X k (fun y hy => hX y (by simp [Body.retSites, hy])) _⟩⟩
  | .get t ps c k₁ k₂, hX, s => by
    refine ⟨trivial, fun r _ => ?_⟩
    rcases r with ⟨_ | bs, s'⟩
    · exact Body.lower_sites ι X k₂ (fun y hy => hX y (by simp [Body.retSites, hy])) _
    · exact ⟨trivial, fun _ _ =>
        Body.lower_sites ι X k₁ (fun y hy => hX y (by simp [Body.retSites, hy])) _⟩
  | .call xs q ms k, hX, s =>
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial,
      fun _ _ => Body.lower_sites ι X k (fun y hy => hX y (by simp [Body.retSites, hy])) _⟩⟩⟩
  | .hybrid i n b₁ b₀, hX, s => by
    simp only [Body.lower]
    split
    · exact Body.lower_sites ι X b₁ (fun y hy => hX y (by simp [Body.retSites, hy])) _
    · exact Body.lower_sites ι X b₀ (fun y hy => hX y (by simp [Body.retSites, hy])) _

/-- `Body.lower_sites` on the branches of a `find`. -/
theorem Branches.lowerAt_sites (ι : IdxEnv) (X : List Site) : ∀ (bs : Branches S Imp),
    (∀ n ∈ Branches.retSites bs, n ∈ X) → ∀ (j : ℕ) (s : HSt S),
    Prog.Safe (memH ρ) (fun _ _ => True) (fun out _ => ∀ n, out.2 = some n → n ∈ X)
      (Branches.lowerAt ρ ι bs j) s
  | .nil, _, _, _ => fun _ hn => by simp at hn
  | .cons _ _ _ k _, hX, 0, s =>
    Body.lower_sites ι X k (fun y hy => hX y (by simp [Branches.retSites, hy])) s
  | .cons _ _ _ _ rest, hX, j + 1, s =>
    Branches.lowerAt_sites ι X rest (fun y hy => hX y (by simp [Branches.retSites, hy])) j s

end

/-- The return sites of a chain of assignments followed by `k` are those of `k`. -/
theorem Body.retSites_foldr_assign (k : Body S Imp) : ∀ l : List (Var × Exp S),
    (l.foldr (fun xm b => Body.assign xm.1 xm.2 b) k).retSites = k.retSites
  | [] => rfl
  | xm :: l => by
    rw [List.foldr_cons, Body.retSites, Body.retSites_foldr_assign k l]

mutual

/-- A body with its returns assigned and followed by `k` returns to the sites of `k`. -/
theorem Body.retSites_retAssign (xs : List Var) (k : Body S Imp) : ∀ b : Body S Imp,
    ∀ n ∈ (b.retAssign xs k).retSites, n ∈ k.retSites
  | .ret ms _, n, h => by rwa [Body.retAssign, Body.retSites_foldr_assign] at h
  | .yield, n, h | .abort _, n, h => by simp [Body.retAssign, Body.retSites] at h
  | .sample _ _ b, n, h | .assign _ _ b, n, h | .setCell _ _ b, n, h | .event _ _ b, n, h
  | .insert _ _ b, n, h | .call _ _ _ b, n, h => by
    simp only [Body.retAssign, Body.retSites] at h
    exact Body.retSites_retAssign xs k b n h
  | .letPat _ _ b₁ b₂, n, h | .ite _ b₁ b₂, n, h | .get _ _ _ b₁ b₂, n, h
  | .hybrid _ _ b₁ b₂, n, h => by
    simp only [Body.retAssign, Body.retSites, List.mem_append] at h
    rcases h with h | h
    · exact Body.retSites_retAssign xs k b₁ n h
    · exact Body.retSites_retAssign xs k b₂ n h
  | .find bs b, n, h => by
    simp only [Body.retAssign, Body.retSites, List.mem_append] at h
    rcases h with h | h
    · exact Branches.retSites_retAssign xs k bs n h
    · exact Body.retSites_retAssign xs k b n h

/-- `Body.retSites_retAssign` on the branches of a `find`. -/
theorem Branches.retSites_retAssign (xs : List Var) (k : Body S Imp) : ∀ bs : Branches S Imp,
    ∀ n ∈ Branches.retSites (Branches.retAssign bs xs k), n ∈ k.retSites
  | .nil, n, h => by simp [Branches.retAssign, Branches.retSites] at h
  | .cons _ _ _ b rest, n, h => by
    simp only [Branches.retAssign, Branches.retSites, List.mem_append] at h
    rcases h with h | h
    · exact Body.retSites_retAssign xs k b n h
    · exact Branches.retSites_retAssign xs k rest n h

end

section Plugged

variable {q' : Imp.Op → ℕ} (L : Game S (slotIface S Imp.Op q')) (cur : List RepIdx)

mutual

/-- A plugged body returns to the sites of the body. -/
theorem Body.retSites_plugPkg : ∀ b : Body S Imp, ∀ n ∈ (b.plugPkg L cur).retSites,
    n ∈ b.retSites
  | .ret .., n, h | .yield, n, h | .abort _, n, h => by
    simp_all [Body.plugPkg, Body.retSites]
  | .sample _ _ b, n, h | .assign _ _ b, n, h | .setCell _ _ b, n, h | .event _ _ b, n, h
  | .insert _ _ b, n, h => by
    simp only [Body.plugPkg, Body.retSites] at h ⊢
    exact Body.retSites_plugPkg b n h
  | .letPat _ _ b₁ b₂, n, h | .ite _ b₁ b₂, n, h | .get _ _ _ b₁ b₂, n, h
  | .hybrid _ _ b₁ b₂, n, h => by
    simp only [Body.plugPkg, Body.retSites, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Body.retSites_plugPkg b₁ n h)
    · exact Or.inr (Body.retSites_plugPkg b₂ n h)
  | .find bs b, n, h => by
    simp only [Body.plugPkg, Body.retSites, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Branches.retSites_plugPkg bs n h)
    · exact Or.inr (Body.retSites_plugPkg b n h)
  | .call xs o ms b, n, h => by
    simp only [Body.plugPkg] at h
    simp only [Body.retSites]
    split at h
    · exact Body.retSites_plugPkg b n (Body.retSites_retAssign _ _ _ n h)
    · simp [Body.retSites] at h

/-- `Body.retSites_plugPkg` on the branches of a `find`. -/
theorem Branches.retSites_plugPkg : ∀ bs : Branches S Imp,
    ∀ n ∈ Branches.retSites (Branches.plugPkg L cur bs), n ∈ Branches.retSites bs
  | .nil, n, h => by simp [Branches.plugPkg, Branches.retSites] at h
  | .cons _ _ _ b rest, n, h => by
    simp only [Branches.plugPkg, Branches.retSites, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (Body.retSites_plugPkg b n h)
    · exact Or.inr (Branches.retSites_plugPkg rest n h)

end

mutual

/-- At every call site of a body whose calls can take `L`, the tagged temporaries are not
variables of the context and not draws of the first activation of `L`. -/
theorem Body.plugPkgOk_callSites (occ : Var → Bool) : ∀ b : Body S Imp,
    b.plugPkgOk L occ = true → ∀ s ∈ b.callSites, ∀ d, L.oracles.declOf? s.2 = some d →
      ∀ t ∈ d.2.defs, occ (plugTag s.1 t) = false ∧ plugTag s.1 t ∉ L.init.map Prod.fst
  | .ret .., _, s, hs | .yield, _, s, hs | .abort _, _, s, hs => by simp [Body.callSites] at hs
  | .sample _ _ k, h, s, hs | .assign _ _ k, h, s, hs | .setCell _ _ k, h, s, hs
  | .event _ _ k, h, s, hs | .insert _ _ k, h, s, hs => by
    simp only [Body.plugPkgOk] at h
    simp only [Body.callSites] at hs
    exact Body.plugPkgOk_callSites occ k h s hs
  | .letPat _ _ k₁ k₂, h, s, hs | .ite _ k₁ k₂, h, s, hs | .get _ _ _ k₁ k₂, h, s, hs
  | .hybrid _ _ k₁ k₂, h, s, hs => by
    simp only [Body.plugPkgOk, Bool.and_eq_true] at h
    simp only [Body.callSites, List.mem_append] at hs
    rcases hs with hs | hs
    · exact Body.plugPkgOk_callSites occ k₁ h.1 s hs
    · exact Body.plugPkgOk_callSites occ k₂ h.2 s hs
  | .find bs k, h, s, hs => by
    simp only [Body.plugPkgOk, Bool.and_eq_true] at h
    simp only [Body.callSites, List.mem_append] at hs
    rcases hs with hs | hs
    · exact Branches.plugPkgOk_callSites occ bs h.1 s hs
    · exact Body.plugPkgOk_callSites occ k h.2 s hs
  | .call xs o ms k, h, s, hs => by
    simp only [Body.plugPkgOk, Bool.and_eq_true] at h
    simp only [Body.callSites, List.mem_cons] at hs
    rcases hs with rfl | hs
    · intro d hd t ht
      exact (Pkg.sideCallOk_decl hd h.1).2.2.2.2 t ht
    · exact Body.plugPkgOk_callSites occ k h.2 s hs

/-- `Body.plugPkgOk_callSites` on the branches of a `find`. -/
theorem Branches.plugPkgOk_callSites (occ : Var → Bool) : ∀ bs : Branches S Imp,
    Branches.plugPkgOk L occ bs = true → ∀ s ∈ Branches.callSites bs, ∀ d,
      L.oracles.declOf? s.2 = some d →
      ∀ t ∈ d.2.defs, occ (plugTag s.1 t) = false ∧ plugTag s.1 t ∉ L.init.map Prod.fst
  | .nil, _, s, hs => by simp [Branches.callSites] at hs
  | .cons _ _ _ k rest, h, s, hs => by
    simp only [Branches.plugPkgOk, Bool.and_eq_true] at h
    simp only [Branches.callSites, List.mem_append] at hs
    rcases hs with hs | hs
    · exact Body.plugPkgOk_callSites occ k h.1 s hs
    · exact Branches.plugPkgOk_callSites occ rest h.2 s hs

end

end Plugged

end PlugDefs

/-! ## Instances and guards of a context -/

section CtxInst

variable {Imp : ImpSig S} {I : CvIface}

/-- **The site check of a context**, on an oracle set under the replication indices `cur`: the
replication indices are distinct from those of `cur`, and every return of a body goes to a site
whose oracle set has the replication indices of the body. -/
def OSet.siteCurOk (C : Pkg S Imp I) (cur : List RepIdx) : OSet S Imp I → Bool
  | .nil => true
  | .par Q₁ Q₂ => Q₁.siteCurOk C cur && Q₂.siteCurOk C cur
  | .repl i _ Q => !cur.contains i && Q.siteCurOk C (cur ++ [i])
  | .decl _ _ b _ => b.retSites.all fun n => C.siteCur (some n) == cur

/-- **The site check of a context**: in the initial oracle set and in the oracle set of each site
under the replication indices of the site, which are distinct, the replication indices are
distinct and every return goes to a site with the replication indices of the returning body
(`OSet.siteCurOk`). -/
def Pkg.siteCurOk (C : Pkg S Imp I) : Bool :=
  C.oracles.siteCurOk C [] && C.sites.all fun e =>
    decide (C.siteCur (some e.1)).Nodup && e.2.siteCurOk C (C.siteCur (some e.1))

/-- An availability whose index environments have distinct replication indices, those of their
sites. -/
def Pkg.AvailOk (C : Pkg S Imp I) (av : AvailMap) : Prop :=
  ∀ st pre ι, av st pre = some ι → ι.map Prod.fst = C.siteCur st ∧ (ι.map Prod.fst).Nodup

variable (ρ : ParamVal)

/-- The instance of an oracle set passing the site check: a declaration of the oracle set, with
distinct replication indices, whose returns go to sites with these replication indices. -/
theorem OSet.inst?_siteCurOk (C : Pkg S Imp I) : ∀ (Q : OSet S Imp I) (ι₀ : IdxEnv) (o : I.Orc)
    (ĩ : List ℕ) {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S Imp},
    Q.siteCurOk C (ι₀.map Prod.fst) = true → (ι₀.map Prod.fst).Nodup →
    Q.inst? ρ ι₀ o ĩ = some (ι, xs, b) →
      (o, xs, b) ∈ Q.decls ∧ (ι.map Prod.fst).Nodup ∧
        ∀ n ∈ b.retSites, C.siteCur (some n) = ι.map Prod.fst
  | .nil, _, _, _, _, _, _, _, _, h => by cases h
  | .par Q₁ Q₂, ι₀, o, ĩ, _, _, _, hc, hn, h => by
    simp only [OSet.siteCurOk, Bool.and_eq_true] at hc
    rw [OSet.inst?] at h
    simp only [OSet.decls, List.mem_append]
    cases h' : Q₁.inst? ρ ι₀ o ĩ with
    | none =>
      rw [h', Option.none_or] at h
      obtain ⟨h1, h2, h3⟩ := OSet.inst?_siteCurOk C Q₂ ι₀ o ĩ hc.2 hn h
      exact ⟨Or.inr h1, h2, h3⟩
    | some r =>
      rw [h', Option.some_or] at h
      rw [h] at h'
      obtain ⟨h1, h2, h3⟩ := OSet.inst?_siteCurOk C Q₁ ι₀ o ĩ hc.1 hn h'
      exact ⟨Or.inl h1, h2, h3⟩
  | .repl i n Q, ι₀, o, v :: ĩ, _, _, _, hc, hn, h => by
    simp only [OSet.siteCurOk, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hc
    rw [OSet.inst?] at h
    split at h
    · have hk : (ι₀ ++ [(i, v)]).map Prod.fst = ι₀.map Prod.fst ++ [i] := by simp
      have hn' : ((ι₀ ++ [(i, v)]).map Prod.fst).Nodup := by
        rw [hk, List.nodup_append]
        refine ⟨hn, List.nodup_singleton i, fun a ha b hb => ?_⟩
        simp only [List.mem_singleton] at hb
        subst hb
        exact fun e => hc.1 (e ▸ ha)
      obtain ⟨h1, h2, h3⟩ := OSet.inst?_siteCurOk C Q _ o ĩ (hk ▸ hc.2) hn' h
      exact ⟨by simpa [OSet.decls] using h1, h2, h3⟩
    · cases h
  | .repl _ _ _, _, _, [], _, _, _, _, _, h => by cases h
  | .decl o' xs' b' g, ι₀, o, ĩ, _, _, _, hc, hn, h => by
    rw [OSet.inst?] at h
    split at h
    · rename_i hcond
      cases h
      obtain ⟨rfl, -⟩ := hcond
      simp only [OSet.siteCurOk, List.all_eq_true, beq_iff_eq] at hc
      exact ⟨by simp [OSet.decls], hn, hc⟩
    · cases h

/-- **The instance of a context passing the site check**, under an availability whose index
environments have the replication indices of their sites: a declaration of the context, with
distinct replication indices, whose returns go to sites with these replication indices. -/
theorem Pkg.inst?_siteCurOk {C : Pkg S Imp I} (hC : C.siteCurOk = true) {av : AvailMap}
    (hav : C.AvailOk av) {o : I.Orc} {ĩ : List ℕ} {ι : IdxEnv} {xs : List (Var × S.Ty)}
    {b : Body S Imp} (h : C.inst? ρ av o ĩ = some (ι, xs, b)) :
    (o, xs, b) ∈ C.decls ∧ (ι.map Prod.fst).Nodup ∧
      ∀ n ∈ b.retSites, C.siteCur (some n) = ι.map Prod.fst := by
  simp only [Pkg.siteCurOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hC
  unfold Pkg.inst? at h
  obtain ⟨sp, -, hsp⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hsp
  obtain ⟨ι₀, hav₀, Q, hQ, hi⟩ := hsp
  obtain ⟨hcur, hnd⟩ := hav _ _ _ hav₀
  rcases sp with ⟨_ | n, pre⟩
  · simp only [Pkg.oset?, Option.some.injEq] at hQ
    subst hQ
    have hc : C.oracles.siteCurOk C (ι₀.map Prod.fst) = true := by
      rw [hcur]
      exact hC.1
    obtain ⟨h1, h2, h3⟩ := OSet.inst?_siteCurOk ρ C _ ι₀ o _ hc hnd hi
    exact ⟨by simp [Pkg.decls, h1], h2, h3⟩
  · simp only [Pkg.oset?, Option.map_eq_some_iff] at hQ
    obtain ⟨e, he, rfl⟩ := hQ
    have hem := List.mem_of_find?_eq_some he
    have heq : e.1 = n := by simpa using List.find?_some he
    have hc : e.2.siteCurOk C (ι₀.map Prod.fst) = true := by
      rw [hcur, ← heq]
      exact (hC.2 e hem).2
    obtain ⟨h1, h2, h3⟩ := OSet.inst?_siteCurOk ρ C _ ι₀ o _ hc hnd hi
    exact ⟨by simp only [Pkg.decls, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨e, hem, h1⟩,
      h2, h3⟩

/-- The facts of a declaration of an oracle set: the variables of its body and its arguments
occur in the oracle set, and its cells, tables and call sites are those of the oracle set, and
its calls can take a side package when those of the oracle set can. -/
theorem OSet.decl_facts {q' : Imp.Op → ℕ} (L : Game S (slotIface S Imp.Op q')) (occ : Var → Bool) :
    ∀ (Q : OSet S Imp I) (d : I.Orc × List (Var × S.Ty) × Body S Imp), d ∈ Q.decls →
      (∀ x, d.2.2.occurs x = true → Q.occurs x = true) ∧ (∀ x ∈ d.2.1, Q.occurs x.1 = true) ∧
      (∀ c ∈ d.2.2.cellIds, c ∈ Q.cellIds) ∧ (∀ t ∈ d.2.2.tblNames, t ∈ Q.tblNames) ∧
      (∀ s ∈ d.2.2.callSites, s ∈ Q.callSites) ∧
      (Q.plugPkgOk L occ = true → d.2.2.plugPkgOk L occ = true)
  | .nil, d, h => by simp [OSet.decls] at h
  | .par Q₁ Q₂, d, h => by
    simp only [OSet.decls, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := OSet.decl_facts L occ Q₁ d h
      exact ⟨fun x hx => by simp [OSet.occurs, h1 x hx], fun x hx => by simp [OSet.occurs, h2 x hx],
        fun c hc => by simp [OSet.cellIds, h3 c hc], fun t ht => by simp [OSet.tblNames, h4 t ht],
        fun s hs => by simp [OSet.callSites, h5 s hs], fun hok => h6 (by
          simp only [OSet.plugPkgOk, Bool.and_eq_true] at hok
          exact hok.1)⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := OSet.decl_facts L occ Q₂ d h
      exact ⟨fun x hx => by simp [OSet.occurs, h1 x hx], fun x hx => by simp [OSet.occurs, h2 x hx],
        fun c hc => by simp [OSet.cellIds, h3 c hc], fun t ht => by simp [OSet.tblNames, h4 t ht],
        fun s hs => by simp [OSet.callSites, h5 s hs], fun hok => h6 (by
          simp only [OSet.plugPkgOk, Bool.and_eq_true] at hok
          exact hok.2)⟩
  | .repl _ _ Q, d, h => by
    simp only [OSet.decls] at h
    simpa [OSet.occurs, OSet.cellIds, OSet.tblNames, OSet.callSites, OSet.plugPkgOk] using
      OSet.decl_facts L occ Q d h
  | .decl o xs b g, d, h => by
    simp only [OSet.decls, List.mem_singleton] at h
    subst h
    refine ⟨fun x hx => by simp [OSet.occurs, hx], fun x hx => ?_, fun c hc => ?_,
      fun t ht => ?_, fun s hs => ?_, fun hok => ?_⟩
    · simp only [OSet.occurs, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      exact Or.inl ⟨x, hx, rfl⟩
    all_goals simp_all [OSet.cellIds, OSet.tblNames, OSet.callSites, OSet.plugPkgOk]

/-- **The facts of a declaration of a context**: the variables of its body and its arguments occur
in the context, its cells, tables and call sites are those of the context, and its calls can take
a side package when those of the context can. -/
theorem Pkg.decl_facts {q' : Imp.Op → ℕ} (L : Game S (slotIface S Imp.Op q')) (C : Pkg S Imp I)
    (d : I.Orc × List (Var × S.Ty) × Body S Imp) (h : d ∈ C.decls) :
    (∀ x, d.2.2.occurs x = true → C.occurs x = true) ∧ (∀ x ∈ d.2.1, C.occurs x.1 = true) ∧
      (∀ c ∈ d.2.2.cellIds, c ∈ C.cellIds) ∧ (∀ t ∈ d.2.2.tblNames, t ∈ C.tblNames) ∧
      (∀ s ∈ d.2.2.callSites, s ∈ C.callSites) ∧
      (C.plugPkgOk L = true → d.2.2.plugPkgOk L (C.occurs ·) = true) := by
  simp only [Pkg.decls, List.mem_append, List.mem_flatMap] at h
  rcases h with h | ⟨e, he, h⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := OSet.decl_facts L (C.occurs ·) _ d h
    exact ⟨fun x hx => by simp [Pkg.occurs, h1 x hx], fun x hx => by simp [Pkg.occurs, h2 x hx],
      fun c hc => by simp [Pkg.cellIds, h3 c hc], fun t ht => by simp [Pkg.tblNames, h4 t ht],
      fun s hs => by simp [Pkg.callSites, h5 s hs], fun hok => h6 (by
        simp only [Pkg.plugPkgOk, Bool.and_eq_true] at hok
        exact hok.1.2)⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := OSet.decl_facts L (C.occurs ·) _ d h
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun c hc => ?_, fun t ht => ?_, fun s hs => ?_,
      fun hok => h6 ?_⟩
    · simp only [Pkg.occurs, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨e, he, h1 x hx⟩
    · simp only [Pkg.occurs, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨e, he, h2 x hx⟩
    · simp only [Pkg.cellIds, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨e, he, h3 c hc⟩
    · simp only [Pkg.tblNames, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨e, he, h4 t ht⟩
    · simp only [Pkg.callSites, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨e, he, h5 s hs⟩
    · simp only [Pkg.plugPkgOk, Bool.and_eq_true, List.all_eq_true] at hok
      exact hok.2 e he

/-- The calls of an oracle set that can take a side package: at every call site the tagged
temporaries are not variables of the context and not draws of the first activation. -/
theorem OSet.plugPkgOk_callSites {q' : Imp.Op → ℕ} (L : Game S (slotIface S Imp.Op q'))
    (occ : Var → Bool) : ∀ Q : OSet S Imp I, Q.plugPkgOk L occ = true →
      ∀ s ∈ Q.callSites, ∀ d, L.oracles.declOf? s.2 = some d →
        ∀ t ∈ d.2.defs, occ (plugTag s.1 t) = false ∧ plugTag s.1 t ∉ L.init.map Prod.fst
  | .nil, _, s, hs => by simp [OSet.callSites] at hs
  | .par Q₁ Q₂, h, s, hs => by
    simp only [OSet.plugPkgOk, Bool.and_eq_true] at h
    simp only [OSet.callSites, List.mem_append] at hs
    rcases hs with hs | hs
    · exact OSet.plugPkgOk_callSites L occ Q₁ h.1 s hs
    · exact OSet.plugPkgOk_callSites L occ Q₂ h.2 s hs
  | .repl _ _ Q, h, s, hs => OSet.plugPkgOk_callSites L occ Q h s hs
  | .decl _ _ b _, h, s, hs => Body.plugPkgOk_callSites L occ b h s hs

/-- **The tagged temporaries of a context that can take a side package** are not variables of the
context and not draws of the first activation of the side. -/
theorem Pkg.plugTags_fresh {q' : Imp.Op → ℕ} {L : Game S (slotIface S Imp.Op q')}
    {C : Pkg S Imp I} (hok : C.plugPkgOk L = true) {y : Var} (hy : y ∈ C.plugTags L) :
    C.occurs y = false ∧ y ∉ L.init.map Prod.fst := by
  simp only [Pkg.plugPkgOk, Bool.and_eq_true, List.all_eq_true] at hok
  simp only [Pkg.plugTags, List.mem_flatMap] at hy
  obtain ⟨s, hs, hy⟩ := hy
  split at hy
  · rename_i d hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    simp only [Pkg.callSites, List.mem_append, List.mem_flatMap] at hs
    rcases hs with hs | ⟨e, he, hs⟩
    · exact OSet.plugPkgOk_callSites L _ _ hok.1.2 s hs d hd t ht
    · exact OSet.plugPkgOk_callSites L _ _ (hok.2 e he) s hs d hd t ht
  · simp at hy

/-- The guard of an instance of an oracle set: guards of the oracle set, reading cells of it. -/
theorem OSet.guard?_facts : ∀ (Q : OSet S Imp I) (ι₀ : IdxEnv) (o : I.Orc) (ĩ : List ℕ)
    {ι : IdxEnv} {g : List (Exp S)}, Q.guard? ρ ι₀ o ĩ = some (ι, g) →
      (∀ e ∈ g, e ∈ Q.guards) ∧ ∀ c ∈ Exp.cellIdsList g, c ∈ Q.cellIds
  | .nil, _, _, _, _, _, h => by cases h
  | .par Q₁ Q₂, ι₀, o, ĩ, _, _, h => by
    rw [OSet.guard?] at h
    cases h' : Q₁.guard? ρ ι₀ o ĩ with
    | none =>
      rw [h', Option.none_or] at h
      obtain ⟨h1, h2⟩ := OSet.guard?_facts Q₂ ι₀ o ĩ h
      exact ⟨fun e he => by simp [OSet.guards, h1 e he],
        fun c hc => by simp [OSet.cellIds, h2 c hc]⟩
    | some r =>
      rw [h', Option.some_or] at h
      rw [h] at h'
      obtain ⟨h1, h2⟩ := OSet.guard?_facts Q₁ ι₀ o ĩ h'
      exact ⟨fun e he => by simp [OSet.guards, h1 e he],
        fun c hc => by simp [OSet.cellIds, h2 c hc]⟩
  | .repl i n Q, ι₀, o, v :: ĩ, _, _, h => by
    rw [OSet.guard?] at h
    split at h
    · exact OSet.guard?_facts Q _ o ĩ h
    · cases h
  | .repl _ _ _, _, _, [], _, _, h => by cases h
  | .decl o' xs' b' g', ι₀, o, ĩ, _, _, h => by
    rw [OSet.guard?] at h
    split at h
    · cases h
      exact ⟨fun e he => by simpa [OSet.guards] using he,
        fun c hc => by simp [OSet.cellIds, hc]⟩
    · cases h

/-- **The guard of an instance of a context**: guards of the context, reading cells of it. -/
theorem Pkg.guard?_facts (C : Pkg S Imp I) {av : AvailMap} {o : I.Orc} {ĩ : List ℕ}
    {ι : IdxEnv} {g : List (Exp S)} (h : C.guard? ρ av o ĩ = some (ι, g)) :
    (∀ e ∈ g, e ∈ C.guards) ∧ ∀ c ∈ Exp.cellIdsList g, c ∈ C.cellIds := by
  unfold Pkg.guard? at h
  obtain ⟨sp, -, hsp⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hsp
  obtain ⟨ι₀, -, Q, hQ, hi⟩ := hsp
  obtain ⟨h1, h2⟩ := OSet.guard?_facts ρ Q _ _ _ hi
  rcases sp with ⟨_ | n, pre⟩
  · simp only [Pkg.oset?, Option.some.injEq] at hQ
    subst hQ
    exact ⟨fun e he => by simp [Pkg.guards, h1 e he],
      fun c hc => by simp [Pkg.cellIds, h2 c hc]⟩
  · simp only [Pkg.oset?, Option.map_eq_some_iff] at hQ
    obtain ⟨e, he, rfl⟩ := hQ
    have hem := List.mem_of_find?_eq_some he
    refine ⟨fun x hx => ?_, fun c hc => ?_⟩
    · simp only [Pkg.guards, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨e, hem, h1 x hx⟩
    · simp only [Pkg.cellIds, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨e, hem, h2 c hc⟩

end CtxInst

/-! ## The keys of a side package in a plugged memory -/

section Keys

/-- The typed key of the draws of the first activation of `L` read from a memory at the empty
index list. -/
def Pkg.keyRead {J : CvIface} (L : Game S J) (M : Mem S) : TKey S L.init :=
  TKey.ofList L.init ((L.init.map Prod.fst).map fun x => (M.arr x []).getD S.dfltVal)

variable {J : CvIface} {L : Game S J}

/-- A memory holding the keys `k` reads them back. -/
theorem Pkg.keyRead_of_keysAtS (hn : (L.init.map Prod.fst).Nodup) {k : TKey S L.init}
    {M : Mem S} (h : KeysAtS L k M) : L.keyRead M = k := by
  have e : (L.init.map Prod.fst).map (fun x => (M.arr x []).getD S.dfltVal) = k.toList := by
    rw [List.map_congr_left fun x hx => by rw [h x hx]]
    simp only [Pkg.keyMem, keyBinds]
    exact Mem.read_write_zip _ _ _ hn (by simp [TKey.length_toList])
  simp only [Pkg.keyRead, e, TKey.ofList_toList]

/-- Writing the values of a typed key to the draws of the first activation, the memory holds
the key. -/
theorem KeysAtS.write_keys (hn : (L.init.map Prod.fst).Nodup) (k : TKey S L.init) (M : Mem S) :
    KeysAtS L k (M.write [] ((L.init.map Prod.fst).zip k.toList)) := by
  intro y hy
  have h1 := Mem.write_zip_arr id [] y (L.init.map Prod.fst) k.toList M hn
  have h2 := Mem.write_zip_arr id [] y (L.init.map Prod.fst) k.toList (Mem.empty S) hn
  rw [List.map_id] at h1 h2
  simp only [Pkg.keyMem, keyBinds]
  rw [h1, h2]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1
    (lookup_zip_isSome (ms := k.toList) hy (by simp [TKey.length_toList]))
  simp [hv]

end Keys

/-! ## The projection of a plugged context -/

section PlugProjCtx

variable {Op : Type} [DecidableEq Op] {q : Op → ℕ} {argTy resTy : Op → List S.Ty}
  {I : CvIface}

/-- **The projection of the memory of a plugged context**: the keys of `L` and the tagged
temporaries of the call sites of `C` erased; the cells and tables of `L` form the state of the
side, at the initial values of `C` in the context and of `L` elsewhere. -/
def Pkg.plugProj {Imp : ImpSig S} {q' : Imp.Op → ℕ} (C : Pkg S Imp I)
    (L : Game S (slotIface S Imp.Op q')) : PlugProj S where
  E := L.init.map Prod.fst ++ C.plugTags L
  cs c := (L.cells.map Prod.fst).contains c
  ts t := L.tblNames.contains t
  c0 := C.initMem.cell
  l0 := L.initMem.cell

mutual

/-- A variable neither defined by a body nor a tagged temporary of its call sites is not defined
by the plugged body. -/
theorem Body.not_mem_defs_plugPkg {L : Game S (slotIface S Op q)} {nq : Op → ParamId}
    (hL : L.SideB = true) (hside : L.sideOk nq = true) (cur : List RepIdx) (occ : Var → Bool)
    (y : Var) : ∀ b : Body S (slotImp S Op argTy resTy), b.plugPkgOk L occ = true → y ∉ b.defs →
      (∀ s ∈ b.callSites, ∀ d, L.oracles.declOf? s.2 = some d → ∀ t ∈ d.2.defs,
        plugTag s.1 t ≠ y) → y ∉ (b.plugPkg L cur).defs
  | .ret .., _, _, _ | .yield, _, _, _ | .abort _, _, _, _ => by simp [Body.plugPkg, Body.defs]
  | .sample x _ k, hok, hy, ht | .assign x _ k, hok, hy, ht => by
    simp only [Body.plugPkgOk] at hok
    simp only [Body.defs, List.mem_cons, not_or] at hy
    simp only [Body.callSites] at ht
    simp only [Body.plugPkg, Body.defs, List.mem_cons, not_or]
    exact ⟨hy.1, Body.not_mem_defs_plugPkg hL hside cur occ y k hok hy.2 ht⟩
  | .setCell _ _ k, hok, hy, ht | .event _ _ k, hok, hy, ht | .insert _ _ k, hok, hy, ht => by
    simp only [Body.plugPkgOk] at hok
    simp only [Body.defs] at hy
    simp only [Body.callSites] at ht
    simp only [Body.plugPkg, Body.defs]
    exact Body.not_mem_defs_plugPkg hL hside cur occ y k hok hy ht
  | .letPat p _ k₁ k₂, hok, hy, ht => by
    simp only [Body.plugPkgOk, Bool.and_eq_true] at hok
    simp only [Body.defs, List.mem_append, not_or] at hy
    simp only [Body.callSites, List.mem_append] at ht
    simp only [Body.plugPkg, Body.defs, List.mem_append, not_or]
    exact ⟨⟨hy.1.1, Body.not_mem_defs_plugPkg hL hside cur occ y k₁ hok.1 hy.1.2
      fun s hs => ht s (Or.inl hs)⟩,
      Body.not_mem_defs_plugPkg hL hside cur occ y k₂ hok.2 hy.2 fun s hs => ht s (Or.inr hs)⟩
  | .ite _ k₁ k₂, hok, hy, ht | .hybrid _ _ k₁ k₂, hok, hy, ht => by
    simp only [Body.plugPkgOk, Bool.and_eq_true] at hok
    simp only [Body.defs, List.mem_append, not_or] at hy
    simp only [Body.callSites, List.mem_append] at ht
    simp only [Body.plugPkg, Body.defs, List.mem_append, not_or]
    exact ⟨Body.not_mem_defs_plugPkg hL hside cur occ y k₁ hok.1 hy.1 fun s hs => ht s (Or.inl hs),
      Body.not_mem_defs_plugPkg hL hside cur occ y k₂ hok.2 hy.2 fun s hs => ht s (Or.inr hs)⟩
  | .get _ ps _ k₁ k₂, hok, hy, ht => by
    simp only [Body.plugPkgOk, Bool.and_eq_true] at hok
    simp only [Body.defs, List.mem_append, not_or] at hy
    simp only [Body.callSites, List.mem_append] at ht
    simp only [Body.plugPkg, Body.defs, List.mem_append, not_or]
    exact ⟨⟨hy.1.1, Body.not_mem_defs_plugPkg hL hside cur occ y k₁ hok.1 hy.1.2
      fun s hs => ht s (Or.inl hs)⟩,
      Body.not_mem_defs_plugPkg hL hside cur occ y k₂ hok.2 hy.2 fun s hs => ht s (Or.inr hs)⟩
  | .find bs k, hok, hy, ht => by
    simp only [Body.plugPkgOk, Bool.and_eq_true] at hok
    simp only [Body.defs, List.mem_append, not_or] at hy
    simp only [Body.callSites, List.mem_append] at ht
    simp only [Body.plugPkg, Body.defs, List.mem_append, not_or]
    exact ⟨Branches.not_mem_defs_plugPkg hL hside cur occ y bs hok.1 hy.1
      fun s hs => ht s (Or.inl hs),
      Body.not_mem_defs_plugPkg hL hside cur occ y k hok.2 hy.2 fun s hs => ht s (Or.inr hs)⟩
  | .call xs o ms k, hok, hy, ht => by
    simp only [Body.plugPkgOk, Bool.and_eq_true] at hok
    simp only [Body.defs, List.mem_append, not_or] at hy
    simp only [Body.callSites, List.mem_cons] at ht
    obtain ⟨i, n, xsL, b, hd, hdo⟩ :=
      sideDecl_of_sideCallOk (argTy := argTy) (resTy := resTy) hside hok.1
    have hL' := hL
    simp only [Pkg.SideB, Bool.and_eq_true] at hL'
    have hb : b.sideB = true := OSet.sideB_sideDecl _ hL'.1.1.1.2 hd
    have hplug : (Body.call xs o ms k).plugPkg L cur =
        b.callAt (xsL.map Prod.fst) xs ms cur (k.plugPkg L cur) := by
      simp only [Body.plugPkg]
      split
      · rename_i d hd'
        have := hdo.symm.trans hd'
        cases this
        rfl
      · rename_i hd'
        have := hdo.symm.trans hd'
        cases this
    rw [hplug]
    intro hm
    rcases Body.defs_retAssign xs _ _ (Body.sideB_subst_renB _ _ _ b hb) y hm with h | h | h
    · rw [Body.defs_subst_renB _ _ _ b hb] at h
      obtain ⟨t, htd, rfl⟩ := List.mem_map.1 h
      have hrt : plugRen xs b.defs t = plugTag xs t := by simp [plugRen, htd]
      exact ht (xs, o) (Or.inl rfl) (xsL, b) hdo t htd hrt.symm
    · exact hy.1 h
    · exact Body.not_mem_defs_plugPkg hL hside cur occ y k hok.2 hy.2
        (fun s hs => ht s (Or.inr hs)) h

/-- `Body.not_mem_defs_plugPkg` on the branches of a `find`. -/
theorem Branches.not_mem_defs_plugPkg {L : Game S (slotIface S Op q)} {nq : Op → ParamId}
    (hL : L.SideB = true) (hside : L.sideOk nq = true) (cur : List RepIdx) (occ : Var → Bool)
    (y : Var) : ∀ bs : Branches S (slotImp S Op argTy resTy), Branches.plugPkgOk L occ bs = true →
      y ∉ bs.defs → (∀ s ∈ Branches.callSites bs, ∀ d, L.oracles.declOf? s.2 = some d →
        ∀ t ∈ d.2.defs, plugTag s.1 t ≠ y) → y ∉ (Branches.plugPkg L cur bs).defs
  | .nil, _, _, _ => by simp [Branches.plugPkg, Branches.defs]
  | .cons us _ _ k rest, hok, hy, ht => by
    simp only [Branches.plugPkgOk, Bool.and_eq_true] at hok
    simp only [Branches.defs, List.mem_append, not_or] at hy
    simp only [Branches.callSites, List.mem_append] at ht
    simp only [Branches.plugPkg, Branches.defs, List.mem_append, not_or]
    exact ⟨⟨hy.1.1, Body.not_mem_defs_plugPkg hL hside cur occ y k hok.1 hy.1.2
      fun s hs => ht s (Or.inl hs)⟩,
      Branches.not_mem_defs_plugPkg hL hside cur occ y rest hok.2 hy.2
        fun s hs => ht s (Or.inr hs)⟩

end

/-- **The facts of an instance of a context that takes a side package**, under an availability
whose index environments have the replication indices of their sites: its body can take `L`
and does not mention the erased variables, the cells or the tables of `L`; its tagged temporaries
are erased; its arguments are not erased; the plugged body defines no key of `L`; its replication
indices are distinct; and its returns go to sites with these replication indices. -/
theorem Pkg.plugProj_inst (ρ : ParamVal) {C : Pkg S (slotImp S Op argTy resTy) I}
    {L : Game S (slotIface S Op q)} {nq : Op → ParamId} (hL : L.SideB = true)
    (hside : L.sideOk nq = true) (hok : C.plugPkgOk L = true) (hsep : C.plugSepOk L = true)
    (hC : C.siteCurOk = true) {av : AvailMap} (hav : C.AvailOk av) {o : I.Orc} {ĩ : List ℕ}
    {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S (slotImp S Op argTy resTy)}
    (h : C.inst? ρ av o ĩ = some (ι, xs, b)) :
    b.plugPkgOk L (C.occurs ·) = true ∧ (∀ x ∈ (C.plugProj L).E, b.occurs x = false) ∧
      (∀ c ∈ b.cellIds, (C.plugProj L).cs c = false) ∧
      (∀ t ∈ b.tblNames, (C.plugProj L).ts t = false) ∧
      (∀ s ∈ b.callSites, ∀ d, L.oracles.declOf? s.2 = some d → ∀ t ∈ d.2.defs,
        plugTag s.1 t ∈ (C.plugProj L).E) ∧
      (∀ x ∈ xs, x.1 ∉ (C.plugProj L).E) ∧
      (∀ y ∈ L.init.map Prod.fst, y ∉ (b.plugPkg L (ι.map Prod.fst)).defs) ∧
      (ι.map Prod.fst).map (IdxEnv.get ι) = ι.vals ∧
      ∀ n ∈ b.retSites, C.siteCur (some n) = ι.map Prod.fst ∧ (ι.map Prod.fst).Nodup := by
  obtain ⟨hdec, hnd, hret⟩ := Pkg.inst?_siteCurOk ρ hC hav h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Pkg.decl_facts L C _ hdec
  have hbok : b.plugPkgOk L (C.occurs ·) = true := h6 hok
  have hkey : ∀ y ∈ L.init.map Prod.fst, C.occurs y = false := fun y hy => by
    have hok' := hok
    simp only [Pkg.plugPkgOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok'
    exact hok'.1.1.1.2 y hy
  have hE : ∀ x ∈ (C.plugProj L).E, C.occurs x = false := fun x hx => by
    simp only [Pkg.plugProj, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hkey x hx
    · exact (Pkg.plugTags_fresh hok hx).1
  refine ⟨hbok, fun x hx => ?_, fun c hc => ?_, fun t ht => ?_, fun s hs d hd t ht => ?_,
    fun x hx hxE => ?_, fun y hy => ?_, IdxEnv.map_get_of_nodup ι hnd, fun n hn => ⟨hret n hn, hnd⟩⟩
  · cases hb : b.occurs x
    · rfl
    · have := h1 x hb
      rw [hE x hx] at this
      cases this
  · simpa [Pkg.plugProj] using Pkg.plugSepOk_cell hsep (h3 c hc)
  · simpa [Pkg.plugProj] using Pkg.plugSepOk_tbl hsep (h4 t ht)
  · refine List.mem_append_right _ ?_
    simp only [Pkg.plugTags, List.mem_flatMap]
    refine ⟨s, h5 s hs, ?_⟩
    split
    · rename_i d' hd'
      cases hd'.symm.trans hd
      exact List.mem_map_of_mem ht
    · rename_i hd'
      cases hd'.symm.trans hd
  · have := h2 x hx
    rw [hE x.1 hxE] at this
    cases this
  · refine Body.not_mem_defs_plugPkg hL hside _ (C.occurs ·) y b hbok (fun hyd => ?_)
      fun s hs d hd t ht e => ?_
    · have := h1 y (Body.occurs_of_mem_defs b y hyd)
      rw [hkey y hy] at this
      cases this
    · exact (Body.plugPkgOk_callSites L _ b hbok s hs d hd t ht).2 (e ▸ hy)

/-- The erased variables of the projection of a context that takes a side package do not occur
in the context. -/
theorem Pkg.plugProj_E {Imp : ImpSig S} {q' : Imp.Op → ℕ} {L : Game S (slotIface S Imp.Op q')}
    {C : Pkg S Imp I} (hok : C.plugPkgOk L = true) :
    ∀ x ∈ (C.plugProj L).E, C.occurs x = false := fun x hx => by
  simp only [Pkg.plugProj, List.mem_append] at hx
  rcases hx with hx | hx
  · have hok' := hok
    simp only [Pkg.plugPkgOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok'
    exact hok'.1.1.1.2 x hx
  · exact (Pkg.plugTags_fresh hok hx).1

end PlugProjCtx

/-! ## Calls of a plugged context -/

section DenPlug

/-- The state of the denotation of the context in a state of the plugged context: the memory
projected to the context. -/
def PlugProj.den (J : PlugProj S) (st : DenSt S) : DenSt S := { st with mem := J.mem st.mem }

/-- Writes of variables of `E` keep the projection to the context. -/
theorem PlugProj.mem_write_of_mem {J : PlugProj S} (M : Mem S) (ĩ : List ℕ)
    (bs : List (Var × Val S)) (hb : ∀ b ∈ bs, b.1 ∈ J.E) : J.mem (M.write ĩ bs) = J.mem M := by
  refine Mem.ext_fields ?_ ?_ ?_
  · change ((M.write ĩ bs).erase J.E).arr = (M.erase J.E).arr
    rw [Mem.erase_write_of_mem _ _ _ _ hb]
  · funext c
    simp [PlugProj.mem, Mem.write_cell]
  · funext t
    simp [PlugProj.mem, Mem.write_tbl]

variable {Imp : ImpSig S} {ρ : ParamVal} {J : PlugProj S}
  {O : SideSt S → Imp.Q → PMF (Imp.A × SideSt S)}

/-- **Simulation with a read of the final memory**: a simulation against the side game, with a
read `key` of the final memory constant on the outcomes of the left run. -/
theorem SimAtS.withKeys {α K : Type} {M : Mem S} {pL : Prog S (ImpSig.empty S) α}
    {pR : Prog S Imp α} (key : Mem S → K) (k : K) (h : SimAtS ρ J O M pL pR)
    (evs : List (S.EvName × List (Val S)))
    (hk : ∀ z ∈ (runL ρ pL (M, evs)).support, key z.1.2.1 = k) :
    (runL ρ pL (M, evs)).map (fun r => ((r.1.1, (J.mem r.1.2.1, r.1.2.2), J.side r.1.2.1),
        key r.1.2.1)) =
      (runS ρ O pR (J.mem M, evs) (J.side M)).map fun r => ((r.1.1, r.1.2, r.2), k) := by
  have e : (runL ρ pL (M, evs)).map (fun r => ((r.1.1, (J.mem r.1.2.1, r.1.2.2),
      J.side r.1.2.1), key r.1.2.1)) = (runL ρ pL (M, evs)).map ((fun x => (x, k)) ∘
        fun r => (r.1.1, (J.mem r.1.2.1, r.1.2.2), J.side r.1.2.1)) := by
    rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    exact pmf_bind_congr_support _ fun z hz => by simp [hk z hz]
  rw [e, ← PMF.map_comp, h evs, PMF.map_comp]
  rfl

/-- Simulation against the side game at draws of variables outside `E` followed by simulating
programs. -/
theorem simAtS_initFold {J' : CvIface} {L : Game S J'} {k : TKey S L.init} {α : Type}
    {FL : Prog S (ImpSig.empty S) α} {FR : Prog S Imp α}
    (hJk : ∀ y ∈ L.init.map Prod.fst, y ∈ J.E)
    (hF : ∀ M, KeysAtS L k M → SimAtS ρ J O M FL FR) :
    ∀ (l : List (Var × S.Ty)) (M : Mem S), (∀ xt ∈ l, xt.1 ∉ J.E) → KeysAtS L k M →
      SimAtS ρ J O M (PFunctor.FreeM.bind (initFold l (.pure ())) fun _ => FL)
        (PFunctor.FreeM.bind (initFold l (.pure ())) fun _ => FR)
  | [], M, _, hk => hF M hk
  | xt :: l, M, hl, hk => by
    have hb : ∀ v : S.Car xt.2, ∀ b ∈ [(xt.1, (⟨xt.2, v⟩ : Val S))], b.1 ∉ J.E :=
      fun v b hb => by
        simp only [List.mem_singleton] at hb
        subst hb
        exact hl xt (by simp)
    exact simAtS_sample fun v => simAtS_write (hb v) (simAtS_initFold hJk hF l _
      (fun xt' h' => hl xt' (by simp [h']))
      (hk.write _ _ fun b' hb' hk' => hb v b' hb' (hJk _ hk')))

/-- A write of arguments other than `y` followed by a body that does not define `y` writes no
array cell of `y`. -/
theorem callBody_noWr (ρ : ParamVal) (y : Var) (ι : IdxEnv) (bs : List (Var × Val S))
    (b : Body S (ImpSig.empty S)) (hb : ∀ p ∈ bs, p.1 ≠ y) (hd : y ∉ b.defs) (s : HSt S) :
    Prog.Safe (memH ρ) (fun op _ => op.NoWr y) (fun _ _ => True)
      (.liftBind (CvOp.write ι.vals bs) fun _ => b.lower ρ ι) s := by
  refine ⟨hb, fun r _ => Prog.Safe.mono (fun op _ hw => ?_) (fun _ _ _ => trivial) _ _
    (Body.lower_writes ρ ι b.defs b (fun _ h => h) r.2)⟩
  cases op
  case write w bs' => exact fun bv hbv e => hd (e ▸ hw.2 bv hbv)
  all_goals trivial

/-- The keys of `L` after a run writing no array cell of a key, from a memory holding them. -/
theorem keysAtS_of_noWr {J' : CvIface} {L : Game S J'} {k : TKey S L.init} {α : Type}
    {p : Prog S (ImpSig.empty S) α} {s : HSt S}
    (hs : ∀ y ∈ L.init.map Prod.fst,
      Prog.Safe (memH ρ) (fun op _ => op.NoWr y) (fun _ _ => True) p s)
    (hk : KeysAtS L k s.1) : ∀ z ∈ (runL ρ p s).support, KeysAtS L k z.1.2.1 :=
  fun z hz y hy => by
    have h' := Prog.run_arr_noWr ρ y p s (hs y hy)
      (OracleAdv.returns_of_mem_support_run _ _ _ _ hz)
    rw [congrFun h' []]
    exact hk y hy

end DenPlug

section DenPlugCall

variable {Op : Type} [DecidableEq Op] {q : Op → ℕ} {argTy resTy : Op → List S.Ty}
  {I : CvIface} (ρ ρL : ParamVal) (enc : ExportEnc S I) (dflt : List (Val S))
  {C : Pkg S (slotImp S Op argTy resTy) I} {L : Game S (slotIface S Op q)} {nq : Op → ParamId}

/-- **A call of a started plugged context.** From a started state whose memory holds the keys `k`
of `L`, under an availability with the replication indices of the sites, a call of the plugged
context runs as the call of the context against the side game with the key `k` from the
projected state, and keeps the keys. -/
theorem den_body_started_plugPkg (hL : L.SideB = true) (hside : L.sideOk nq = true)
    (hok : C.plugPkgOk L = true) (hsep : C.plugSepOk L = true) (hC : C.siteCurOk = true)
    (st : DenSt S) (hst : st.started = true) (hav : C.AvailOk st.avail) (k : TKey S L.init)
    (hk : KeysAtS L k st.mem) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) :
    (OracleAdv.run (noOracle Unit) (((C.plugPkg L).den ρ enc).body st o i a) ()).map
        (fun y => ((((C.plugProj L).den y.1.1, y.1.2), (C.plugProj L).side y.1.1.mem),
          L.keyRead y.1.1.mem)) =
      (OracleAdv.run ((L.sideKeyed ρL dflt).oracle k)
        ((C.den ρ enc).body ((C.plugProj L).den st) o i a) ((C.plugProj L).side st.mem)).map
        fun y => (y, k) := by
  have hav' : ∀ st' pre ι, st.avail st' pre = some ι → ι.map Prod.fst = C.siteCur st' :=
    fun a b c h => (hav a b c h).1
  have hnd : (L.init.map Prod.fst).Nodup := by
    have hok' := hok
    simp only [Pkg.plugPkgOk, Bool.and_eq_true, decide_eq_true_eq] at hok'
    exact hok'.1.1.1.1
  have hJk : ∀ y ∈ L.init.map Prod.fst, y ∈ (C.plugProj L).E :=
    fun y hy => List.mem_append_left _ hy
  simp only [Pkg.den]
  rw [Pkg.inst?_plugPkg L ρ C st.avail hav']
  have e1 : ((C.plugProj L).den st).avail = st.avail := rfl
  have e2 : ((C.plugProj L).den st).started = st.started := rfl
  rw [e1, e2]
  cases hi : C.inst? ρ st.avail o (enc.idx o i) with
  | none =>
    change PMF.map _ (PMF.pure _) = PMF.map _ (PMF.pure _)
    refine (PMF.pure_map _ _).trans (Eq.trans ?_ (PMF.pure_map _ _).symm)
    exact congrArg PMF.pure (Prod.ext rfl (Pkg.keyRead_of_keysAtS hnd hk))
  | some r =>
    obtain ⟨ι, xs, b⟩ := r
    obtain ⟨hbok, ho, hc, ht, hs, hxs, hkd, hcur, -⟩ :=
      Pkg.plugProj_inst ρ hL hside hok hsep hC hav hi
    dsimp only [Option.map_some]
    rw [hst]
    refine (congrArg (PMF.map _) (run_bind_ret (noOracle Unit) _ _ ())).trans ?_
    refine Eq.trans ?_ (congrArg (PMF.map _) (run_bind_ret _ _ _ _)).symm
    have hb : ∀ bv ∈ (xs.map Prod.fst).zip (enc.arg o a), bv.1 ∉ (C.plugProj L).E :=
      fun bv hbv => by
        obtain ⟨x, hx, hxe⟩ := List.mem_map.1 (List.of_mem_zip hbv).1
        exact hxe ▸ hxs x hx
    have hsim : SimAtS (Imp := slotImp S Op argTy resTy) ρ (C.plugProj L)
        ((L.sideKeyed ρL dflt).oracle k) st.mem
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a))) fun _ =>
          (b.plugPkg L (ι.map Prod.fst)).lower ρ ι)
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a))) fun _ =>
          b.lower ρ ι) :=
      simAtS_write hb (Body.simAtS_plugPkg ρ ρL dflt hL hside (fun _ => rfl) (fun _ => rfl) hJk
        k hcur (C.occurs ·) b hbok ho hc ht hs _
        (hk.write _ _ fun b' hb' hk' => hb b' hb' (hJk _ hk')))
    have hkeys : ∀ z ∈ (runL ρ (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip
        (enc.arg o a))) fun _ => (b.plugPkg L (ι.map Prod.fst)).lower ρ ι) (st.mem, [])).support,
        L.keyRead z.1.2.1 = k := fun z hz =>
      Pkg.keyRead_of_keysAtS hnd (keysAtS_of_noWr (fun y hy => callBody_noWr ρ y ι _ _
        (fun p hp e => hb p hp (e ▸ hJk y hy)) (hkd y hy) _) hk z hz)
    have h := congrArg (PMF.map fun z : (Out S × (Mem S × List (S.EvName × List (Val S))) ×
        SideSt S) × TKey S L.init =>
      (((((C.plugProj L).den st).after ι z.1.1.2 z.1.2.1.1, CvRet.map (enc.res o) z.1.1.1,
        List.map (fun ev => enc.ev ev.1 ev.2) z.1.2.1.2), z.1.2.2), z.2))
      (SimAtS.withKeys L.keyRead k hsim [] hkeys)
    rw [PMF.map_comp, PMF.map_comp] at h
    refine (PMF.map_comp _ _ _).trans (h.trans ?_)
    symm
    exact PMF.map_comp _ _ _

/-- **The first call of a plugged context.** From a state that has not started, under an
availability with the replication indices of the sites, a call of an available instance of the
plugged context draws the key of `L` and then runs as the call of the context against the side
game with this key from the projected state; afterwards the memory holds the key drawn. -/
theorem den_body_unstarted_plugPkg (hL : L.SideB = true) (hside : L.sideOk nq = true)
    (hok : C.plugPkgOk L = true) (hsep : C.plugSepOk L = true) (hC : C.siteCurOk = true)
    (st : DenSt S) (hst : st.started = false) (hav : C.AvailOk st.avail) (o : I.Orc)
    (i : I.Idx o) (a : I.Arg o) (hinst : (C.inst? ρ st.avail o (enc.idx o i)).isSome = true) :
    (OracleAdv.run (noOracle Unit) (((C.plugPkg L).den ρ enc).body st o i a) ()).map
        (fun y => ((((C.plugProj L).den y.1.1, y.1.2), (C.plugProj L).side y.1.1.mem),
          L.keyRead y.1.1.mem)) =
      (tkeyDist L.init).bind fun k =>
        (OracleAdv.run ((L.sideKeyed ρL dflt).oracle k)
          ((C.den ρ enc).body ((C.plugProj L).den st) o i a) ((C.plugProj L).side st.mem)).map
          fun y => (y, k) := by
  have hav' : ∀ st' pre ι, st.avail st' pre = some ι → ι.map Prod.fst = C.siteCur st' :=
    fun a b c h => (hav a b c h).1
  have hnd : (L.init.map Prod.fst).Nodup := by
    have hok' := hok
    simp only [Pkg.plugPkgOk, Bool.and_eq_true, decide_eq_true_eq] at hok'
    exact hok'.1.1.1.1
  have hJk : ∀ y ∈ L.init.map Prod.fst, y ∈ (C.plugProj L).E :=
    fun y hy => List.mem_append_left _ hy
  have hinit : ∀ xt ∈ C.init, xt.1 ∉ (C.plugProj L).E := fun xt hxt hE => by
    have := Pkg.plugProj_E hok _ hE
    simp only [Pkg.occurs, Bool.or_eq_false_iff, List.any_eq_false, beq_iff_eq] at this
    exact this.1.1 xt hxt rfl
  simp only [Pkg.den]
  rw [Pkg.inst?_plugPkg L ρ C st.avail hav']
  have e1 : ((C.plugProj L).den st).avail = st.avail := rfl
  have e2 : ((C.plugProj L).den st).started = st.started := rfl
  rw [e1, e2]
  cases hi : C.inst? ρ st.avail o (enc.idx o i) with
  | none => rw [hi] at hinst; cases hinst
  | some r =>
    obtain ⟨ι, xs, b⟩ := r
    obtain ⟨hbok, ho, hc, ht, hs, hxs, hkd, hcur, -⟩ :=
      Pkg.plugProj_inst ρ hL hside hok hsep hC hav hi
    dsimp only [Option.map_some]
    rw [hst]
    refine (congrArg (PMF.map _) (run_bind_ret (noOracle Unit) _ _ ())).trans ?_
    refine (PMF.map_comp _ _ _).trans ?_
    have e : (C.plugPkg L).initProg = initFold L.init (initFold C.init (.pure ())) :=
      List.foldr_append
    have hLk := runL_initFold_keys (ρ := ρ) (initFold C.init (.pure ()))
      (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a))) fun _ =>
        (b.plugPkg L (ι.map Prod.fst)).lower ρ ι) L.init st.mem []
    rw [← e] at hLk
    refine (congrArg (PMF.map _) hLk).trans ?_
    rw [PMF.map_bind, keyListDist_eq_initDist, ← tkeyDist_map_toList, PMF.bind_map]
    refine congrArg _ (funext fun k => ?_)
    refine Eq.trans ?_ (congrArg (PMF.map _) (run_bind_ret _ _ _ _)).symm
    have hb : ∀ bv ∈ (xs.map Prod.fst).zip (enc.arg o a), bv.1 ∉ (C.plugProj L).E :=
      fun bv hbv => by
        obtain ⟨x, hx, hxe⟩ := List.mem_map.1 (List.of_mem_zip hbv).1
        exact hxe ▸ hxs x hx
    have hkM := KeysAtS.write_keys hnd k st.mem
    have hsim := simAtS_initFold (Imp := slotImp S Op argTy resTy) (ρ := ρ) (J := C.plugProj L)
      (O := (L.sideKeyed ρL dflt).oracle k) (k := k)
      (FL := .liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a))) fun _ =>
        (b.plugPkg L (ι.map Prod.fst)).lower ρ ι)
      (FR := .liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a))) fun _ =>
        b.lower ρ ι) hJk
      (fun M hM => simAtS_write hb (Body.simAtS_plugPkg ρ ρL dflt hL hside (fun _ => rfl)
        (fun _ => rfl) hJk k hcur (C.occurs ·) b hbok ho hc ht hs _
        (hM.write _ _ fun b' hb' hk' => hb b' hb' (hJk _ hk'))))
      C.init _ hinit hkM
    have hkeys : ∀ z ∈ (runL ρ (PFunctor.FreeM.bind (initFold C.init (.pure ())) fun _ =>
        .liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a))) fun _ =>
          (b.plugPkg L (ι.map Prod.fst)).lower ρ ι)
        (st.mem.write [] ((L.init.map Prod.fst).zip k.toList), [])).support,
        L.keyRead z.1.2.1 = k := fun z hz =>
      Pkg.keyRead_of_keysAtS hnd (keysAtS_of_noWr (fun y hy => Prog.Safe.bind _ _ _
        (mid := fun _ _ => True)
        (initFold_noWr ρ y C.init _ fun hm => by
          obtain ⟨xt, hxt, rfl⟩ := List.mem_map.1 hm
          exact hinit xt hxt (hJk _ hy))
        fun _ _ _ => callBody_noWr ρ y ι _ _
          (fun p hp e => hb p hp (e ▸ hJk y hy)) (hkd y hy) _) hkM z hz)
    have hsimK := SimAtS.withKeys L.keyRead k hsim [] hkeys
    rw [PlugProj.mem_write_of_mem _ _ _ fun p hp => hJk _ (List.of_mem_zip hp).1,
      PlugProj.side_write] at hsimK
    have h := congrArg (PMF.map fun z : (Out S × (Mem S × List (S.EvName × List (Val S))) ×
        SideSt S) × TKey S L.init =>
      (((((C.plugProj L).den st).after ι z.1.1.2 z.1.2.1.1, CvRet.map (enc.res o) z.1.1.1,
        List.map (fun ev => enc.ev ev.1 ev.2) z.1.2.1.2), z.1.2.2), z.2)) hsimK
    rw [PMF.map_comp, PMF.map_comp] at h
    refine h.trans ?_
    symm
    exact PMF.map_comp _ _ _

/-- **The states after a call of a plugged context.** After a call of an available instance, the
state has started, its availability has the replication indices of the sites, and its memory holds
the keys of `L`: those held before when the state had started, some keys otherwise. -/
theorem den_body_support_plugPkg (hL : L.SideB = true) (hside : L.sideOk nq = true)
    (hok : C.plugPkgOk L = true) (hsep : C.plugSepOk L = true) (hC : C.siteCurOk = true)
    (st : DenSt S) (hav : C.AvailOk st.avail) (o : I.Orc) (i : I.Idx o) (a : I.Arg o)
    (hinst : (C.inst? ρ st.avail o (enc.idx o i)).isSome = true)
    (y : (DenSt S × CvRet (I.Res o) × List I.Ev) × Unit)
    (hy : y ∈ (OracleAdv.run (noOracle Unit) (((C.plugPkg L).den ρ enc).body st o i a)
      ()).support) :
    y.1.1.started = true ∧ C.AvailOk y.1.1.avail ∧
      (st.started = true → ∀ k, KeysAtS L k st.mem → KeysAtS L k y.1.1.mem) ∧
      (st.started = false → ∃ k, KeysAtS L k y.1.1.mem) := by
  have hav' : ∀ st' pre ι, st.avail st' pre = some ι → ι.map Prod.fst = C.siteCur st' :=
    fun a b c h => (hav a b c h).1
  have hnd : (L.init.map Prod.fst).Nodup := by
    have hok' := hok
    simp only [Pkg.plugPkgOk, Bool.and_eq_true, decide_eq_true_eq] at hok'
    exact hok'.1.1.1.1
  have hJk : ∀ y ∈ L.init.map Prod.fst, y ∈ (C.plugProj L).E :=
    fun y hy => List.mem_append_left _ hy
  have hinit : ∀ xt ∈ C.init, xt.1 ∉ (C.plugProj L).E := fun xt hxt hE => by
    have := Pkg.plugProj_E hok _ hE
    simp only [Pkg.occurs, Bool.or_eq_false_iff, List.any_eq_false, beq_iff_eq] at this
    exact this.1.1 xt hxt rfl
  simp only [Pkg.den] at hy
  rw [Pkg.inst?_plugPkg L ρ C st.avail hav'] at hy
  cases hi : C.inst? ρ st.avail o (enc.idx o i) with
  | none => rw [hi] at hinst; cases hinst
  | some r =>
    obtain ⟨ι, xs, b⟩ := r
    obtain ⟨-, -, -, -, -, hxs, hkd, -, hret⟩ := Pkg.plugProj_inst ρ hL hside hok hsep hC hav hi
    rw [hi] at hy
    dsimp only [Option.map_some] at hy
    erw [run_bind_ret (noOracle Unit) _ _ (), PMF.support_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hb : ∀ bv ∈ (xs.map Prod.fst).zip (enc.arg o a), bv.1 ∉ (C.plugProj L).E :=
      fun bv hbv => by
        obtain ⟨x, hx, hxe⟩ := List.mem_map.1 (List.of_mem_zip hbv).1
        exact hxe ▸ hxs x hx
    refine ⟨rfl, fun st' pre ι' h' => ?_, fun hst k hk => ?_, fun hst => ?_⟩
    · -- availability after the call
      have hsite : ∀ n, x.1.1.2 = some n → n ∈ b.retSites := by
        have hr := OracleAdv.returns_of_mem_support_run _ _ _ _ hx
        have hsafe : Prog.Safe (memH ρ) (fun _ _ => True)
            (fun out _ => ∀ n, out.2 = some n → n ∈ b.retSites)
            ((C.plugPkg L).callProg ρ st.started ι xs (enc.arg o a)
              (b.plugPkg L (ι.map Prod.fst))) (st.mem, []) := by
          unfold Pkg.callProg
          refine Prog.Safe.bind _ _ _ (mid := fun _ _ => True)
            (Prog.safe_true (memH ρ) _ _)
            fun _ _ _ => ⟨trivial, fun r _ => Body.lower_sites ρ ι b.retSites _
              (Body.retSites_plugPkg L _ b) r.2⟩
        exact Prog.returns_of_safe _ _ hsafe (s' := x.1.2) hr
      rcases hs : x.1.1.2 with _ | s0
      · simp only [DenSt.after, hs] at h'
        exact hav _ _ _ h'
      · simp only [DenSt.after, hs] at h'
        by_cases hn : st' = some s0
        · subst hn
          rw [Function.update_self] at h'
          by_cases hp : pre = ι.vals
          · subst hp
            rw [Function.update_self, Option.some.injEq] at h'
            subst h'
            exact ⟨(hret s0 (hsite s0 hs)).1.symm, (hret s0 (hsite s0 hs)).2⟩
          · rw [Function.update_of_ne hp] at h'
            exact hav _ _ _ h'
        · rw [Function.update_of_ne hn] at h'
          exact hav _ _ _ h'
    · -- keys after a started call
      simp only [Pkg.callProg, hst, ↓reduceIte] at hx
      exact keysAtS_of_noWr (fun y hy => callBody_noWr ρ y ι _ _
        (fun p hp e => hb p hp (e ▸ hJk y hy)) (hkd y hy) _) hk x hx
    · -- keys after the first call
      simp only [Pkg.callProg, hst, Bool.false_eq_true, ↓reduceIte] at hx
      have e : (C.plugPkg L).initProg = initFold L.init (initFold C.init (.pure ())) :=
        List.foldr_append
      have hLk := runL_initFold_keys (ρ := ρ) (initFold C.init (.pure ()))
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a))) fun _ =>
          (b.plugPkg L (ι.map Prod.fst)).lower ρ ι) L.init st.mem []
      rw [← e] at hLk
      change x ∈ (runL ρ _ (st.mem, [])).support at hx
      rw [hLk, keyListDist_eq_initDist, ← tkeyDist_map_toList, PMF.bind_map,
        PMF.mem_support_bind_iff] at hx
      obtain ⟨k, -, hx⟩ := hx
      refine ⟨k, keysAtS_of_noWr (fun y hy => Prog.Safe.bind _ _ _
        (mid := fun _ _ => True)
        (initFold_noWr ρ y C.init _ fun hm => by
          obtain ⟨xt, hxt, rfl⟩ := List.mem_map.1 hm
          exact hinit xt hxt (hJk _ hy))
        fun _ _ _ => callBody_noWr ρ y ι _ _
          (fun p hp e => hb p hp (e ▸ hJk y hy)) (hkd y hy) _)
        (KeysAtS.write_keys hnd k st.mem) x hx⟩

/-- **The guards of a plugged context against the projected memory.** The guard of an instance
of the context holds against the memory projected to the context exactly when it holds against
the memory with the keys of `L` erased. -/
theorem Pkg.guardOk_plugProj (hsep : C.plugSepOk L = true)
    (M : Mem S) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) (vs : List (Val S)) :
    C.guardOk ρ ((C.plugProj L).mem M) av o ĩ vs =
      C.guardOk ρ (M.erase (L.init.map Prod.fst)) av o ĩ vs := by
  unfold Pkg.guardOk
  cases hg : C.guard? ρ av o ĩ with
  | none => rfl
  | some r =>
    obtain ⟨ι, g⟩ := r
    obtain ⟨hgg, hgc⟩ := Pkg.guard?_facts ρ C hg
    simp only [Mem.guardHolds]
    refine list_all_congr _ _ _ fun e he => ?_
    have hev : e.eval (((((C.plugProj L).mem M).erase (C.init.map Prod.fst)).write ι.vals
          (C.argBinds ρ av o ĩ vs)).env ι) =
        e.eval ((((M.erase (L.init.map Prod.fst)).erase (C.init.map Prod.fst)).write ι.vals
          (C.argBinds ρ av o ĩ vs)).env ι) := by
      refine Exp.eval_congr_mem ι e (fun x hx => Mem.write_arr_congr_at _ _ _ _ x ?_)
        fun c hc => ?_
      · by_cases hxi : x ∈ C.init.map Prod.fst
        · simp [Mem.erase, hxi]
        · by_cases hxk : x ∈ L.init.map Prod.fst
          · simp [Mem.erase, PlugProj.mem, Pkg.plugProj, hxk]
          · have hxt : x ∉ C.plugTags L := fun ht => by
              have := Pkg.plugSepOk_guard hsep (hgg e he) ht
              rw [hx] at this
              cases this
            simp [Mem.erase, PlugProj.mem, Pkg.plugProj, hxi, hxk, hxt]
      · have hcs := Pkg.plugSepOk_cell hsep (hgc c (Exp.mem_cellIdsList he hc))
        simp [Mem.write_cell, Mem.erase, PlugProj.mem, Pkg.plugProj, hcs]
    rw [hev]

end DenPlugCall

/-! ## The plugged context as a delayed draw of the context over the side game -/

section PlugSystem

variable {Op : Type} [DecidableEq Op] {q : Op → ℕ} {argTy resTy : Op → List S.Ty}
  {I : CvIface} (ρ ρL : ParamVal) (enc : ExportEnc S I) (dflt : List (Val S))
  (C : Pkg S (slotImp S Op argTy resTy) I) (L : Game S (slotIface S Op q))

/-- The configuration of the context over the side game of a configuration of the plugged
context: the state with the memory projected to the context, and the cells and tables of `L`. -/
def plugPkgConf (c : CvConf ((C.plugPkg L).game ρ enc)) :
    CvConf (C.den ρ enc).skel × SideSt S :=
  (⟨(C.plugProj L).den c.st.1, c.used, c.log, c.stopped⟩, (C.plugProj L).side c.st.1.mem)

/-- The distribution of the key of `L` given a configuration of the plugged context: the key in
its memory once it has started, a draw from `tkeyDist` before. -/
noncomputable def plugPkgKeyD (c : CvConf ((C.plugPkg L).game ρ enc)) : PMF (TKey S L.init) :=
  if c.st.1.started then PMF.pure (L.keyRead c.st.1.mem) else tkeyDist L.init

/-- The distribution of the key and the configuration of the context over the side game given a
configuration of the plugged context. -/
noncomputable def plugPkgCond (c : CvConf ((C.plugPkg L).game ρ enc)) :
    CatCrypt.Prob.SDistr (TKey S L.init × (CvConf (C.den ρ enc).skel × SideSt S)) :=
  ofPMF ((plugPkgKeyD ρ enc C L c).map fun k => (k, plugPkgConf ρ enc C L c))

/-- The invariant of the configurations of a plugged context: the availability has the
replication indices of the sites, and once started the memory holds the key it reads. -/
def plugPkgInv (c : CvConf ((C.plugPkg L).game ρ enc)) : Prop :=
  C.AvailOk c.st.1.avail ∧
    (c.st.1.started = true → KeysAtS L (L.keyRead c.st.1.mem) c.st.1.mem)

variable {ρ enc C L}

/-- A possible outcome of a lifted distribution is in its support. -/
theorem mem_support_of_isOutcome_liftPMF {α : Type} {p : PMF α} {a : α}
    (h : IsOutcome (liftPMF p) a) : a ∈ p.support := by
  obtain ⟨hp, hp', h⟩ := h
  have hm : some (a, hp') ∈ (p.map fun x => some (x, hp)).support := h
  rw [PMF.support_map] at hm
  obtain ⟨x, hx, e⟩ := hm
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  exact e.1 ▸ hx

/-- A call is refused by the plugged context exactly when the context refuses it at the projected
configuration. -/
theorem plugPkg_blocked (hsep : C.plugSepOk L = true)
    (c : CvConf ((C.plugPkg L).game ρ enc)) (hc : C.AvailOk c.st.1.avail) (a : CvCall I) :
    (C.den ρ enc).skel.blocked (plugPkgConf ρ enc C L c).1 a =
      ((C.plugPkg L).game ρ enc).blocked c a := by
  have hav' : ∀ st' pre ι, c.st.1.avail st' pre = some ι → ι.map Prod.fst = C.siteCur st' :=
    fun a b d h => (hc a b d h).1
  simp only [CvGame.blocked, plugPkgConf, Pkg.den, PlugProj.den]
  rw [Pkg.inst?_plugPkg L ρ C c.st.1.avail hav', Option.isSome_map,
    Pkg.guardOk_plugPkg L ρ C, Pkg.guardOk_plugProj ρ hsep]

/-- A step of a game, as a lifted distribution. -/
theorem Pkg.game_step_liftPMF (G : Game S I) (c : CvConf (G.game ρ enc)) (a : CvCall I) :
    (G.game ρ enc).sys.step c a =
      liftPMF (if (G.game ρ enc).blocked c a then PMF.pure (c, (none, []))
        else ((OracleAdv.run (noOracle Unit) ((G.den ρ enc).body c.st.1 a.1 a.2.1 a.2.2)
          c.st.2).map fun x => ((x.1.1, x.2), x.1.2)).map ((G.game ρ enc).ans c a)) := by
  split
  · rename_i hb
    rw [sys_step_blocked _ c a hb, liftPMF_pure]
  · rename_i hb
    exact G.game_step_unblocked ρ enc c a (Bool.eq_false_of_ne_true hb)

variable (argTy resTy) in
/-- The oracle of the side game of `L` at the queries and answers of the imports of the
context. -/
noncomputable def Pkg.sideOracleS (ρL : ParamVal) (dflt : List (Val S))
    (L : Game S (slotIface S Op q)) : TKey S L.init → SideSt S →
      (slotImp S Op argTy resTy).Q → PMF ((slotImp S Op argTy resTy).A × SideSt S) :=
  fun k σ e => (L.sideKeyed ρL dflt).oracle k σ e

variable (argTy resTy) in
/-- The side game of `L` at the queries and answers of the imports of the context: `Pkg.sideKeyed`
with its interface read through `slotImp`. -/
@[reducible] noncomputable def Pkg.sideKeyedS (ρL : ParamVal) (dflt : List (Val S))
    (L : Game S (slotIface S Op q)) :
    KeyedGame (slotImp S Op argTy resTy).Q (slotImp S Op argTy resTy).A where
  Key := TKey S L.init
  State := SideSt S
  keyDist := tkeyDist L.init
  init := (L.initMem.cell, L.initMem.tbl)
  oracle := L.sideOracleS argTy resTy ρL dflt

/-- A step of the system of the context over the side game with a fixed key, as a lifted
distribution. -/
theorem plugPkg_keyed_withKey_step (k : TKey S L.init)
    (τ : CvConf (C.den ρ enc).skel × SideSt S) (a : CvCall I) :
    (((C.den ρ enc).prot.keyed (L.sideKeyedS argTy resTy ρL dflt)).withKey k).step τ a =
      liftPMF ((OracleAdv.run ((L.sideKeyedS argTy resTy ρL dflt).oracle k)
        ((C.den ρ enc).prot.step τ.1 a) τ.2).map fun x => ((x.1.1, x.2), x.1.2)) := by
  rw [← liftPMF_bind_pure, ← sampleFrom_ofPMF_eq_liftPMF]
  rfl

/-- An unrefused call of a plugged context has an instance of the context. -/
theorem plugPkg_inst_isSome (c : CvConf ((C.plugPkg L).game ρ enc))
    (hc : C.AvailOk c.st.1.avail) (a : CvCall I)
    (hb : ((C.plugPkg L).game ρ enc).blocked c a = false) :
    (C.inst? ρ c.st.1.avail a.1 (enc.idx a.1 a.2.1)).isSome = true := by
  have hav' : ∀ st' pre ι, c.st.1.avail st' pre = some ι → ι.map Prod.fst = C.siteCur st' :=
    fun a b d h => (hc a b d h).1
  have h := hb
  simp only [CvGame.blocked, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
  have h2 : ((C.plugPkg L).inst? ρ c.st.1.avail a.1 (enc.idx a.1 a.2.1)).isSome = true := h.1.2
  rw [Pkg.inst?_plugPkg L ρ C _ hav', Option.isSome_map] at h2
  exact h2

/-- The memory of the plugged context at its start, projected to the context, is the memory of the
context at its start. -/
theorem plugProj_initMem : (C.plugProj L).mem (C.plugPkg L).initMem = C.initMem := by
  refine Mem.ext_fields ?_ (funext fun c => ?_) ?_
  · funext x
    change (if x ∈ (C.plugProj L).E then fun _ => none else fun _ => none) = fun _ => none
    split <;> rfl
  · simp only [PlugProj.mem, Pkg.plugProj]
    by_cases h : (L.cells.map Prod.fst).contains c = true
    · exact ite_eq_left h
    · refine (ite_eq_right h).trans ?_
      have hn : L.cells.find? (·.1 == c) = none := by
        rw [List.find?_eq_none]
        intro x hx e
        simp only [beq_iff_eq] at e
        exact h (by grind)
      simp only [Pkg.initMem, Pkg.plugPkg, List.find?_append, hn, Option.none_or]
  · funext t
    change (if _ then [] else []) = []
    exact ite_self _

/-- The state of the side in the memory of the plugged context at its start is the initial state
of the side game. -/
theorem plugProj_side_initMem :
    (C.plugProj L).side (C.plugPkg L).initMem = (L.initMem.cell, L.initMem.tbl) := by
  refine Prod.ext (funext fun c => ?_) (funext fun t => ?_)
  · simp only [PlugProj.side, Pkg.plugProj]
    by_cases h : (L.cells.map Prod.fst).contains c = true
    · refine (ite_eq_left h).trans ?_
      have hs : (L.cells.find? (·.1 == c)).isSome = true := by
        rw [List.find?_isSome]
        simp only [List.contains_iff_mem, List.mem_map] at h
        obtain ⟨x, hx, e⟩ := h
        exact ⟨x, hx, by simp [e]⟩
      obtain ⟨ctm, hctm⟩ := Option.isSome_iff_exists.1 hs
      simp only [Pkg.initMem, Pkg.plugPkg, List.find?_append, hctm, Option.some_or]
    · exact ite_eq_right h
  · change (if _ then [] else []) = []
    exact ite_self _

/-- **The plugged context is a delayed draw of the context over the side game.** The plugged
context draws the key of `L` at its first activation; the system of the context's protocol over
the side game with a given key has it from the start. -/
theorem plugPkg_delayedDraw {nq : Op → ParamId} (hL : L.SideB = true)
    (hside : L.sideOk nq = true) (hok : C.plugPkgOk L = true) (hsep : C.plugSepOk L = true)
    (hC : C.siteCurOk = true) :
    Sys.DelayedDraw ((C.plugPkg L).game ρ enc).sys
      (fun k => ((C.den ρ enc).prot.keyed (L.sideKeyedS argTy resTy ρL dflt)).withKey k)
      (tkeyDist L.init)
      (plugPkgInv ρ enc C L) (plugPkgCond ρ enc C L) where
  init_inv := by
    refine ⟨fun st pre ι h => ?_, fun h => by cases h⟩
    have h' : (if st = none ∧ pre = [] then some [] else none : Option IdxEnv) = some ι := h
    split_ifs at h' with hs
    cases h'
    obtain ⟨rfl, -⟩ := hs
    exact ⟨rfl, List.nodup_nil⟩
  init := by
    have hi : plugPkgConf ρ enc C L ((C.plugPkg L).game ρ enc).sys.init =
        ((C.den ρ enc).prot.keyed (L.sideKeyedS argTy resTy ρL dflt)).init := by
      simp only [plugPkgConf, OProt.keyed, CvCtx.prot, CvGame.sys, Pkg.den, PlugProj.den,
        Pkg.initSt, plugProj_initMem, plugProj_side_initMem]
    have hns : (((C.plugPkg L).game ρ enc).sys.init).st.1.started = false := rfl
    simp only [plugPkgCond, plugPkgKeyD, hns, hi, Bool.false_eq_true, ↓reduceIte]
    refine Eq.trans ?_ (sdistr_bind_map_some (tkeyDist L.init) id _).symm
    unfold ofPMF
    rw [PMF.map_comp]
    rfl
  mass c := mass_ofPMF _
  pres c a hc qq hq := by
    have hnd : (L.init.map Prod.fst).Nodup := by
      have hok' := hok
      simp only [Pkg.plugPkgOk, Bool.and_eq_true, decide_eq_true_eq] at hok'
      exact hok'.1.1.1.1
    rw [Pkg.game_step_liftPMF] at hq
    have hq' := mem_support_of_isOutcome_liftPMF hq
    split at hq'
    · rw [PMF.mem_support_pure_iff] at hq'
      subst hq'
      exact hc
    · rename_i hb
      have hav := plugPkg_inst_isSome c hc.1 a (Bool.eq_false_of_ne_true hb)
      rw [PMF.support_map] at hq'
      obtain ⟨y', hy', rfl⟩ := hq'
      rw [PMF.support_map] at hy'
      obtain ⟨y, hy, rfl⟩ := hy'
      have hu : c.st.2 = () := rfl
      rw [hu] at hy
      obtain ⟨-, havl, hk1, hk2⟩ := den_body_support_plugPkg ρ enc hL hside hok hsep hC c.st.1
        hc.1 a.1 a.2.1 a.2.2 hav y hy
      refine ⟨havl, fun _ => ?_⟩
      change KeysAtS L (L.keyRead y.1.1.mem) y.1.1.mem
      cases hs : c.st.1.started
      · obtain ⟨k, hk⟩ := hk2 hs
        rw [Pkg.keyRead_of_keysAtS hnd hk]
        exact hk
      · have hk' := hk1 hs _ (hc.2 hs)
        rw [Pkg.keyRead_of_keysAtS hnd hk']
        exact hk'
  step c a hc := by
    simp only [plugPkgCond, sampleFrom_ofPMF_eq_liftPMF, map_liftPMF, liftPMF_bind_liftPMF,
      Pkg.game_step_liftPMF]
    simp only [plugPkg_keyed_withKey_step (ρL := ρL) (dflt := dflt), map_liftPMF,
      liftPMF_bind_liftPMF]
    congr 1
    simp only [PMF.map_comp, PMF.bind_map, Function.comp_def]
    have hu : c.st.2 = () := rfl
    rw [hu]
    by_cases hb : ((C.plugPkg L).game ρ enc).blocked c a = true
    · have hb' := (plugPkg_blocked hsep c hc.1 a).trans hb
      simp only [hb, ↓reduceIte, PMF.pure_bind]
      simp only [CvCtx.prot, hb', ↓reduceIte]
      simp only [OracleAdv.run_ret, PMF.pure_map]
      exact (PMF.bind_pure_comp _ _).symm
    · have hb0 := Bool.eq_false_of_ne_true hb
      have hb' : (C.den ρ enc).skel.blocked (plugPkgConf ρ enc C L c).1 a = false :=
        (plugPkg_blocked hsep c hc.1 a).trans hb0
      have hav := plugPkg_inst_isSome c hc.1 a hb0
      simp only [hb0, Bool.false_eq_true, ↓reduceIte, PMF.bind_map]
      simp only [CvCtx.prot, hb', Bool.false_eq_true, ↓reduceIte, run_bind_ret, PMF.map_comp]
      refine Eq.trans (pmf_bind_congr_support _ (g := fun y :
          (DenSt S × CvRet (I.Res a.1) × List I.Ev) × Unit => PMF.pure
            ((L.keyRead y.1.1.mem, plugPkgConf ρ enc C L
              (((C.plugPkg L).game ρ enc).ans c a ((y.1.1, y.2), y.1.2)).1),
              (((C.plugPkg L).game ρ enc).ans c a ((y.1.1, y.2), y.1.2)).2)) fun y hy => ?_) ?_
      · have hst := (den_body_support_plugPkg ρ enc hL hside hok hsep hC c.st.1 hc.1 a.1 a.2.1
          a.2.2 hav y hy).1
        change PMF.map _ (if y.1.1.started = true then PMF.pure (L.keyRead y.1.1.mem)
          else tkeyDist L.init) = _
        simp only [hst, ↓reduceIte, PMF.pure_map]
      · refine (PMF.bind_pure_comp _ _).trans ?_
        let Φ' : ((DenSt S × CvRet (I.Res a.1) × List I.Ev) × SideSt S) × TKey S L.init →
            (TKey S L.init × CvConf (C.den ρ enc).skel × SideSt S) × CvOut I := fun z =>
          ((z.2, ((C.den ρ enc).skel.ans (plugPkgConf ρ enc C L c).1 a z.1.1).1, z.1.2),
            ((C.den ρ enc).skel.ans (plugPkgConf ρ enc C L c).1 a z.1.1).2)
        cases hs : c.st.1.started
        · have h := congrArg (PMF.map Φ') (den_body_unstarted_plugPkg ρ ρL enc dflt hL hside hok
            hsep hC c.st.1 hs hc.1 a.1 a.2.1 a.2.2 hav)
          have hk : plugPkgKeyD ρ enc C L c = tkeyDist L.init := by
            simp [plugPkgKeyD, hs]
          refine Eq.trans ?_ (h.trans ((PMF.map_bind _ _ _).trans ?_))
          · symm
            exact PMF.map_comp _ _ _
          · refine Eq.trans ?_ (congrArg (fun p => PMF.bind p _) hk).symm
            exact congrArg _ (funext fun k => PMF.map_comp _ _ _)
        · have h := congrArg (PMF.map Φ') (den_body_started_plugPkg ρ ρL enc dflt hL hside hok
            hsep hC c.st.1 hs hc.1 _ (hc.2 hs) a.1 a.2.1 a.2.2)
          have hk : plugPkgKeyD ρ enc C L c = PMF.pure (L.keyRead c.st.1.mem) := by
            simp [plugPkgKeyD, hs]
          refine Eq.trans ?_ (h.trans ((PMF.map_comp _ _ _).trans ?_))
          · symm
            exact PMF.map_comp _ _ _
          · refine Eq.trans ?_ (congrArg (fun p => PMF.bind p _) hk).symm
            symm
            exact PMF.pure_bind _ _

/-- **Views of a plugged context.** The game of a context with a side package plugged has the
views of the context over the side game of the package. -/
theorem Pkg.plugPkg_view {nq : Op → ParamId} (hL : L.SideB = true)
    (hside : L.sideOk nq = true) (hok : C.plugPkgOk L = true) (hsep : C.plugSepOk L = true)
    (hC : C.siteCurOk = true) {ζ : Type} (Z : Strat ζ (CvCall I) (CvOut I)) :
    view ((C.plugPkg L).game ρ enc).sys Z =
      view ((C.den ρ enc).prot.sys (L.sideKeyedS argTy resTy ρL dflt)) Z := by
  rw [(plugPkg_delayedDraw ρL dflt hL hside hok hsep hC).view_eq Z, OProt.sys,
    KeyedSys.view_lazy _ _ (fun _ _ _ h => by simp [OProt.keyed] at h) Z]

/-- **The plugged context and the context over the side game** realize one another at
distance `0`. -/
theorem Pkg.plugPkg_realizes_sideKeyed {nq : Op → ParamId} (hL : L.SideB = true)
    (hside : L.sideOk nq = true) (hok : C.plugPkgOk L = true) (hsep : C.plugSepOk L = true)
    (hC : C.siteCurOk = true) :
    Realizes ((C.plugPkg L).game ρ enc).sys (C.sysOver ρ enc (L.sideKeyed ρL dflt))
        (fun _ _ => 0) ∧
      Realizes (C.sysOver ρ enc (L.sideKeyed ρL dflt)) ((C.plugPkg L).game ρ enc).sys
        (fun _ _ => 0) := by
  have hv : ∀ ζ : Type, (view ((C.plugPkg L).game ρ enc).sys :
      Strat ζ (CvCall I) (CvOut I) → SPComp ζ) =
      view (C.sysOver ρ enc (L.sideKeyed ρL dflt)) :=
    fun ζ => funext fun Z => Pkg.plugPkg_view ρL dflt hL hside hok hsep hC Z
  refine ⟨fun ζ => ?_, fun ζ => ?_⟩
  · rw [hv ζ]
    exact DistC.refl _
  · rw [← hv ζ]
    exact DistC.refl _

/-- **The inlining theorem.** Under the side conditions, when the grade `q` bounds the calls of the
context, the context with the side package `L` plugged and the context over the replication
`!_q L` realize one another at distance `0`. -/
theorem Pkg.plugPkg_realizes [Fintype I.Orc] {nq : Op → ParamId} (hok : C.plugPkgOk L = true)
    (hsep : C.plugSepOk L = true) (hL : L.SideB = true) (hside : L.sideOk nq = true)
    (hC : C.siteCurOk = true) (hρ : ∀ o, ρL (nq o) = q o)
    (hdecl : ∀ o, (L.oracles.sideDecl? o).isSome = true)
    (hq : ∀ o, C.callBound ρ enc o ≤ q o) :
    Realizes ((C.plugPkg L).game ρ enc).sys (C.sysOver ρ enc (L.repl ρL dflt))
        (fun _ _ => 0) ∧
      Realizes (C.sysOver ρ enc (L.repl ρL dflt)) ((C.plugPkg L).game ρ enc).sys
        (fun _ _ => 0) := by
  obtain ⟨h₁, h₂⟩ := Pkg.plugPkg_realizes_sideKeyed ρL dflt hL hside hok hsep hC
  obtain ⟨h₃, h₄⟩ := Pkg.realizes_sysOver_repl_sideKeyed ρ ρL enc C L nq dflt hL hside hρ hdecl hq
  refine ⟨fun ζ => ?_, fun ζ => ?_⟩
  · simpa using (h₁.trans h₄) ζ
  · simpa using (h₃.trans h₂) ζ

end PlugSystem

end CatCrypt.GameLang

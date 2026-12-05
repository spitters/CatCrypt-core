/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Crypto

/-!
# Eagerization of the draws of the initial oracle

`eagerize σ G` moves the first `σ.head` draws of the body of the initial oracle of `G` into the
draws of the first activation (`init`), in front of those of `G`. It applies when the initial
oracle set of `G` is a single declaration outside every replication, the moved variables are
neither drawn at the first activation nor arguments of the oracle, and no guard of `G` reads them
(`eagerOk`). The first activation of such a game is a call of its initial oracle, so the moved
draws run at the same call in both games: the eagerized game realizes the game at distance `0`
(`eagerize_sound`), under an encoding that sends at most one index of each oracle to the empty
index list.

This is CryptoVerif's placement of key draws at the head of the initial oracle (`Ostart`) as the
keys of a `crypto` step, whose left side draws its keys in `init` (`Pkg.plugPkg`).

## Main results

* `Body.prependDraws`, `Body.headDraws` — a body preceded by draws, and the draws at the head of a
  body.
* `OSet.guardOccurs`, `Pkg.guardOccurs` — whether a variable occurs in a guard.
* `Mem.write_comm` — writes of disjoint variables commute.
* `runL_lower_prependDraws` — the run of a body preceded by draws as a draw of their values.
* `EagerSpec`, `eagerOk`, `eagerize`, `eagerize_eq_some` — the eagerization and its shape.
* `Pkg.realizes_eager`, `eagerize_sound` — its soundness at distance `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Draws at the head of a body -/

/-- The body `k` preceded by the draws `ds`, in order. -/
def Body.prependDraws (ds : List (Var × S.Ty)) (k : Body S Imp) : Body S Imp :=
  ds.foldr (fun xt b => .sample xt.1 xt.2 b) k

/-- The first `n` draws at the head of a body and the rest of the body; `none` when the body does
not begin with `n` draws. -/
def Body.headDraws : ℕ → Body S Imp → Option (List (Var × S.Ty) × Body S Imp)
  | 0, b => some ([], b)
  | n + 1, .sample x t k => (Body.headDraws n k).map fun r => ((x, t) :: r.1, r.2)
  | _ + 1, _ => none

/-- A body is its draws at the head followed by the rest of the body. -/
theorem Body.eq_prependDraws_of_headDraws (n : ℕ) :
    ∀ (b : Body S Imp) (ds : List (Var × S.Ty)) (k : Body S Imp),
      b.headDraws n = some (ds, k) → b = Body.prependDraws ds k := by
  induction n with
  | zero =>
    intro b ds k h
    simp only [Body.headDraws, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | succ n ih =>
    intro b ds k h
    cases b <;> simp only [Body.headDraws, reduceCtorEq] at h
    rename_i x t k'
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨r, hr, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [ih k' r.1 r.2 hr]
    rfl

/-! ## Variables in guards -/

/-- Whether the variable `x` occurs in a guard of an oracle set. -/
def OSet.guardOccurs (x : Var) : OSet S Imp I → Bool
  | .nil => false
  | .par Q₁ Q₂ => Q₁.guardOccurs x || Q₂.guardOccurs x
  | .repl _ _ Q => Q.guardOccurs x
  | .decl _ _ _ g => Exp.occursList x g

/-- Whether the variable `x` occurs in a guard of a package. -/
def Pkg.guardOccurs (x : Var) (P : Pkg S Imp I) : Bool :=
  P.oracles.guardOccurs x || P.sites.any fun e => e.2.guardOccurs x

/-- A guard found in an oracle set without `x` in its guards does not read `x`. -/
theorem OSet.occursList_of_guard? (ρ : ParamVal) (x : Var) :
    ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ) (ι' : IdxEnv) (g : List (Exp S)),
      Q.guard? ρ ι o ĩ = some (ι', g) → Q.guardOccurs x = false → Exp.occursList x g = false
  | .nil, _, _, _, _, _, h, _ => by simp [OSet.guard?] at h
  | .par Q₁ Q₂, ι, o, ĩ, ι', g, h, hx => by
    simp only [OSet.guardOccurs, Bool.or_eq_false_iff] at hx
    simp only [OSet.guard?, Option.or_eq_some_iff] at h
    rcases h with h | ⟨-, h⟩
    · exact OSet.occursList_of_guard? ρ x Q₁ _ _ _ _ _ h hx.1
    · exact OSet.occursList_of_guard? ρ x Q₂ _ _ _ _ _ h hx.2
  | .repl i n Q, ι, o, v :: ĩ, ι', g, h, hx => by
    simp only [OSet.guard?] at h
    split at h
    · exact OSet.occursList_of_guard? ρ x Q _ _ _ _ _ h hx
    · cases h
  | .repl .., _, _, [], _, _, h, _ => by simp [OSet.guard?] at h
  | .decl o' _ _ g', ι, o, ĩ, ι', g, h, hx => by
    simp only [OSet.guard?] at h
    split at h
    · cases h
      exact hx
    · cases h

/-- A guard found in a package without `x` in its guards does not read `x`. -/
theorem Pkg.occursList_of_guard? (ρ : ParamVal) (x : Var) (P : Pkg S Imp I) (av : AvailMap)
    (o : I.Orc) (ĩ : List ℕ) (ι' : IdxEnv) (g : List (Exp S))
    (h : P.guard? ρ av o ĩ = some (ι', g)) (hx : P.guardOccurs x = false) :
    Exp.occursList x g = false := by
  obtain ⟨sp, -, hsp⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hsp
  obtain ⟨ι, -, Q, hQ, hg⟩ := hsp
  refine OSet.occursList_of_guard? ρ x Q _ _ _ _ _ hg ?_
  simp only [Pkg.guardOccurs, Bool.or_eq_false_iff, List.any_eq_false] at hx
  rcases sp with ⟨_ | s, pre⟩
  · simp only [Pkg.oset?, Option.some.injEq] at hQ
    subst hQ
    exact hx.1
  · simp only [Pkg.oset?, Option.map_eq_some_iff] at hQ
    obtain ⟨e, he, rfl⟩ := hQ
    have hm := List.mem_of_find?_eq_some he
    simpa using hx.2 e hm

/-! ## Writes of disjoint variables -/

/-- A write of a list is the write of its head followed by the write of its tail. -/
theorem Mem.write_cons (m : Mem S) (ĩ : List ℕ) (b : Var × Val S) (bs : List (Var × Val S)) :
    m.write ĩ (b :: bs) = (m.write ĩ [b]).write ĩ bs := rfl

/-- Writes of two distinct variables commute. -/
theorem Mem.write_single_comm (m : Mem S) (ĩ : List ℕ) (b c : Var × Val S) (h : b.1 ≠ c.1) :
    (m.write ĩ [b]).write ĩ [c] = (m.write ĩ [c]).write ĩ [b] := by
  simp only [Mem.write, Mem.mk.injEq, and_true]
  grind [Function.update_comm, Function.update_of_ne]

/-- A write of one variable commutes with writes of other variables. -/
theorem Mem.write_single_comm_list (ĩ : List ℕ) (c : Var × Val S) :
    ∀ (as : List (Var × Val S)) (m : Mem S), (∀ a ∈ as, a.1 ≠ c.1) →
      (m.write ĩ [c]).write ĩ as = (m.write ĩ as).write ĩ [c]
  | [], _, _ => rfl
  | a :: as, m, h => by
    rw [Mem.write_cons (m.write ĩ [c]) ĩ a as,
      Mem.write_single_comm m ĩ c a (Ne.symm (h a (by simp))),
      Mem.write_single_comm_list ĩ c as _ (fun a' ha' => h a' (by simp [ha'])),
      ← Mem.write_cons m ĩ a as]

/-- Writes of disjoint variables commute. -/
theorem Mem.write_comm (ĩ : List ℕ) :
    ∀ (as bs : List (Var × Val S)) (m : Mem S), (∀ a ∈ as, ∀ b ∈ bs, a.1 ≠ b.1) →
      (m.write ĩ as).write ĩ bs = (m.write ĩ bs).write ĩ as
  | _, [], _, _ => rfl
  | as, b :: bs, m, h => by
    rw [Mem.write_cons (m.write ĩ as) ĩ b bs,
      ← Mem.write_single_comm_list ĩ b as m (fun a ha => h a ha b (by simp)),
      Mem.write_comm ĩ as bs _ (fun a ha b' hb' => h a ha b' (by simp [hb'])),
      ← Mem.write_cons m ĩ b bs]

/-! ## Runs of draws -/

variable (ρ : ParamVal)

/-- **The draws at the head of a body as a draw of their values.** Running a body preceded by
the draws `ds` is drawing their values from `keyListDist` and running the body on the memory with
the values written at the current indices. -/
theorem runL_lower_prependDraws (ι : IdxEnv) (K : Body S (ImpSig.empty S)) :
    ∀ (ds : List (Var × S.Ty)) (M : Mem S) (evs : List (S.EvName × List (Val S))),
      runL ρ ((Body.prependDraws ds K).lower ρ ι) (M, evs) =
        (keyListDist ds).bind fun kd =>
          runL ρ (K.lower ρ ι) (M.write ι.vals ((ds.map Prod.fst).zip kd), evs)
  | [], M, evs => by
    rw [keyListDist, PMF.pure_bind]
    rfl
  | xt :: ds, M, evs => by
    have h1 : runL ρ ((Body.prependDraws (xt :: ds) K).lower ρ ι) (M, evs) =
        (S.dist xt.2).bind fun v => runL ρ ((Body.prependDraws ds K).lower ρ ι)
          (M.write ι.vals [(xt.1, ⟨xt.2, v⟩)], evs) := rfl
    rw [h1, keyListDist, PMF.bind_bind]
    refine congrArg _ (funext fun v => ?_)
    rw [runL_lower_prependDraws ι K ds, PMF.bind_map]
    rfl

/-- The run of a write followed by a program is the run of the program on the written memory. -/
theorem runL_liftBind_write {α : Type} (ĩ : List ℕ) (bs : List (Var × Val S))
    (F : (cvEff S (ImpSig.empty S)).B (CvOp.write ĩ bs) → Prog S (ImpSig.empty S) α) (M : Mem S)
    (evs : List (S.EvName × List (Val S))) :
    runL ρ (.liftBind (CvOp.write ĩ bs) F) (M, evs) = runL ρ (F ()) (M.write ĩ bs, evs) := rfl

/-- The variables written by bindings of the variables `xs` are among `xs`. -/
theorem fst_mem_of_mem_zip {α : Type} {xs : List Var} {vs : List α} {b : Var × α}
    (h : b ∈ xs.zip vs) : b.1 ∈ xs :=
  (List.of_mem_zip h).1

/-- **The first call of the eagerized initial oracle.** From a state whose initial draws have
not run, the call program of the initial oracle of the game with the draws `ds` at the head of
its body runs as the call program of the game with `ds` drawn first at the first activation. -/
theorem runL_callProg_eager (G : Game S I) (o : I.Orc) (ds xs : List (Var × S.Ty))
    (k : Body S (ImpSig.empty S)) (g : List (Exp S)) (vs : List (Val S)) (M : Mem S)
    (hdi : ∀ x ∈ ds.map Prod.fst, x ∉ G.init.map Prod.fst)
    (hdx : ∀ x ∈ ds.map Prod.fst, x ∉ xs.map Prod.fst) :
    runL ρ (G.callProg ρ false [] xs vs (Body.prependDraws ds k)) (M, []) =
      runL ρ (({ G with init := ds ++ G.init, oracles := .decl o xs k g } : Game S I).callProg
        ρ false [] xs vs k) (M, []) := by
  simp only [Pkg.callProg, Bool.false_eq_true, ite_false, Pkg.initProg]
  have hf : initFold (ds ++ G.init) (.pure () : Prog S (ImpSig.empty S) Unit) =
      initFold ds (initFold G.init (.pure ())) := by
    simp [initFold, List.foldr_append]
  rw [hf, runL_initFold_keys, runL_initFold_keys]
  simp only [runL_initFold_keys]
  have hp : ∀ F : Unit → Prog S (ImpSig.empty S) (Out S),
      (PFunctor.FreeM.pure () : Prog S (ImpSig.empty S) Unit).bind F = F () := fun _ => rfl
  have hv : IdxEnv.vals ([] : IdxEnv) = [] := rfl
  simp only [hp, hv, runL_liftBind_write, runL_lower_prependDraws]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun kd => congrArg _ (funext fun kk => ?_))
  have hAD : ∀ a ∈ (xs.map Prod.fst).zip vs, ∀ b ∈ (ds.map Prod.fst).zip kd, a.1 ≠ b.1 := by
    intro a ha b hb heq
    exact hdx b.1 (fst_mem_of_mem_zip hb) (heq ▸ fst_mem_of_mem_zip ha)
  have hND : ∀ a ∈ (G.init.map Prod.fst).zip kk, ∀ b ∈ (ds.map Prod.fst).zip kd, a.1 ≠ b.1 := by
    intro a ha b hb heq
    exact hdi b.1 (fst_mem_of_mem_zip hb) (heq ▸ fst_mem_of_mem_zip ha)
  rw [Mem.write_comm [] _ _ _ hAD, Mem.write_comm [] _ _ M hND]

/-! ## Instances and guards of a package with another body of its initial oracle -/

section Inst

variable {P P' : Pkg S Imp I} {o : I.Orc} {xs : List (Var × S.Ty)} {b b' : Body S Imp}
  {g : List (Exp S)}

/-- Packages with the same sites have the same site list. -/
theorem Pkg.siteList_congr (hs : P'.sites = P.sites) : P'.siteList = P.siteList := by
  simp [Pkg.siteList, hs]

/-- Packages with the same sites have the same oracle sets at the sites. -/
theorem Pkg.oset?_some_congr (hs : P'.sites = P.sites) (s : Site) :
    P'.oset? (some s) = P.oset? (some s) := by
  simp [Pkg.oset?, hs]

/-- The instance of the initial oracle of a package whose initial oracle set is one declaration,
under an availability of the initial oracle set at the empty index list. -/
theorem Pkg.inst?_initDecl (ho : P.oracles = .decl o xs b g) (av : AvailMap)
    (h00 : av none [] = some []) : P.inst? ρ av o [] = some ([], xs, b) := by
  simp [Pkg.inst?, Pkg.siteList, Pkg.oset?, ho, h00, OSet.inst?]

/-- Packages with the same sites whose initial oracle sets are declarations of the same oracle
that differ in their bodies have the same instances other than the initial one, under an
availability of the initial oracle set at the empty index list only. -/
theorem Pkg.inst?_initDecl_congr (hs : P'.sites = P.sites) (ho : P.oracles = .decl o xs b g)
    (ho' : P'.oracles = .decl o xs b' g) (av : AvailMap)
    (h0 : ∀ pre, pre ≠ [] → av none pre = none) (a : I.Orc) (ĩ : List ℕ)
    (hc : ¬(a = o ∧ ĩ = [])) : P'.inst? ρ av a ĩ = P.inst? ρ av a ĩ := by
  unfold Pkg.inst?
  rw [Pkg.siteList_congr hs]
  congr 1
  funext sp
  rcases sp with ⟨_ | s, pre⟩
  · by_cases hpre : pre = []
    · subst hpre
      have hc' : ¬(o = a ∧ ĩ = []) := fun h => hc ⟨h.1.symm, h.2⟩
      simp only [Pkg.oset?, ho, ho', Option.bind_some, OSet.inst?, List.length_nil,
        List.drop_zero, hc', ↓reduceIte]
    · simp [h0 pre hpre]
  · simp only [Pkg.oset?_some_congr hs]

/-- Before any return, a package whose initial oracle set is one declaration has no instance
other than the initial one. -/
theorem Pkg.inst?_initDecl_none (ho : P.oracles = .decl o xs b g) (av : AvailMap)
    (h0 : ∀ pre, pre ≠ [] → av none pre = none) (hsite : ∀ s pre, av (some s) pre = none)
    (a : I.Orc) (ĩ : List ℕ) (hc : ¬(a = o ∧ ĩ = [])) : P.inst? ρ av a ĩ = none := by
  unfold Pkg.inst?
  rw [List.findSome?_eq_none_iff]
  rintro ⟨_ | s, pre⟩ -
  · by_cases hpre : pre = []
    · subst hpre
      have hc' : ¬(o = a ∧ ĩ = []) := fun h => hc ⟨h.1.symm, h.2⟩
      simp [Pkg.oset?, ho, OSet.inst?, hc']
    · simp [h0 pre hpre]
  · simp [hsite]

/-- Packages with the same sites whose initial oracle sets are declarations that differ in their
bodies have the same guards. -/
theorem Pkg.guard?_initDecl_congr (hs : P'.sites = P.sites) (ho : P.oracles = .decl o xs b g)
    (ho' : P'.oracles = .decl o xs b' g) (av : AvailMap) (a : I.Orc) (ĩ : List ℕ) :
    P'.guard? ρ av a ĩ = P.guard? ρ av a ĩ := by
  unfold Pkg.guard?
  rw [Pkg.siteList_congr hs]
  congr 1
  funext sp
  rcases sp with ⟨_ | s, pre⟩
  · simp [Pkg.oset?, ho, ho', OSet.guard?]
  · simp only [Pkg.oset?_some_congr hs]

/-- Packages with the same sites whose initial oracle sets are declarations of the same oracle
with the same arguments that differ in their bodies bind the arguments of a call alike. -/
theorem Pkg.argBinds_initDecl_congr (hs : P'.sites = P.sites) (ho : P.oracles = .decl o xs b g)
    (ho' : P'.oracles = .decl o xs b' g) (av : AvailMap) (a : I.Orc) (ĩ : List ℕ)
    (vs : List (Val S)) : P'.argBinds ρ av a ĩ vs = P.argBinds ρ av a ĩ vs := by
  have h : (P'.inst? ρ av a ĩ).map (fun t => t.2.1) = (P.inst? ρ av a ĩ).map (fun t => t.2.1) := by
    unfold Pkg.inst?
    rw [Pkg.siteList_congr hs, List.map_findSome?, List.map_findSome?]
    congr 1
    funext sp
    rcases sp with ⟨_ | s, pre⟩
    · cases av none pre <;> simp [Pkg.oset?, ho, ho', OSet.inst?]
    · simp only [Function.comp_apply, Pkg.oset?_some_congr hs]
  unfold Pkg.argBinds
  cases h1 : P'.inst? ρ av a ĩ <;> cases h2 : P.inst? ρ av a ĩ <;> simp_all

/-- Memories agreeing on the array of `x` agree on it after the same writes. -/
private theorem Mem.write_arr_congr_of_eq (m m' : Mem S) (ĩ : List ℕ) (bs : List (Var × Val S))
    (x : Var) (h : m.arr x = m'.arr x) : (m.write ĩ bs).arr x = (m'.write ĩ bs).arr x := by
  induction bs generalizing m m' with
  | nil => exact h
  | cons c bs ih =>
    apply ih
    by_cases hc : x = c.1
    · subst hc
      simp [h]
    · simp [Function.update, hc, h]

/-- **The guards of the eagerized package.** With the draws `ds` added in front of the draws of
the first activation, and no guard reading them, the guards hold as before. -/
theorem Pkg.guardOk_eager (ds : List (Var × S.Ty)) (hs : P'.sites = P.sites)
    (ho : P.oracles = .decl o xs b g) (ho' : P'.oracles = .decl o xs b' g)
    (hi : P'.init = ds ++ P.init) (hdg : ∀ x ∈ ds.map Prod.fst, P.guardOccurs x = false)
    (m : Mem S) (av : AvailMap) (a : I.Orc) (ĩ : List ℕ) (vs : List (Val S)) :
    P'.guardOk ρ m av a ĩ vs = P.guardOk ρ m av a ĩ vs := by
  unfold Pkg.guardOk
  rw [Pkg.guard?_initDecl_congr ρ hs ho ho', Pkg.argBinds_initDecl_congr ρ hs ho ho']
  split
  · rename_i ι g' hg
    have he : m.erase (P'.init.map Prod.fst) =
        (m.erase (P.init.map Prod.fst)).erase (ds.map Prod.fst) := by
      rw [Mem.erase_erase, hi]
      simp only [Mem.erase, List.map_append, List.mem_append]
      grind
    rw [he]
    have hev : ∀ c ∈ g',
        c.eval ((((m.erase (P.init.map Prod.fst)).erase (ds.map Prod.fst)).write ι.vals
          (P.argBinds ρ av a ĩ vs)).env ι) =
        c.eval (((m.erase (P.init.map Prod.fst)).write ι.vals (P.argBinds ρ av a ĩ vs)).env ι) := by
      intro c hc
      refine Exp.eval_congr (by simp [Mem.env]) (by simp [Mem.env, Mem.erase]) c fun x hx => ?_
      have hxd : x ∉ ds.map Prod.fst := fun hm => by
        have hx' := Pkg.occursList_of_guard? ρ x P av a ĩ ι g' hg (hdg x hm)
        rw [Exp.occursList_eq_any, List.any_eq_false] at hx'
        exact absurd hx (by simpa using hx' c hc)
      have harr := Mem.write_arr_congr_of_eq ((m.erase (P.init.map Prod.fst)).erase
        (ds.map Prod.fst)) (m.erase (P.init.map Prod.fst)) ι.vals (P.argBinds ρ av a ĩ vs) x
        (by simp [Mem.erase, hxd])
      simp only [Mem.env, harr, and_self]
    unfold Mem.guardHolds
    simp only [List.all_eq]
    exact decide_eq_decide.2 (forall₂_congr fun c hc => by rw [hev c hc])
  · rfl

end Inst

/-! ## The eagerization -/

/-- The eagerization to apply: the number of draws at the head of the body of the initial oracle
that move into the draws of the first activation. -/
structure EagerSpec where
  /-- The number of moved draws. -/
  head : ℕ

/-- The side conditions of moving the draws `ds` of the initial oracle with arguments `xs` of `P`
into its draws of the first activation: no moved variable is drawn at the first activation, is
an argument of the oracle, or occurs in a guard. -/
def eagerOk (ds xs : List (Var × S.Ty)) (P : Pkg S Imp I) : Bool :=
  (ds.map Prod.fst).all fun x =>
    !(P.init.map Prod.fst).contains x && !(xs.map Prod.fst).contains x && !P.guardOccurs x

/-- The meaning of `eagerOk`. -/
theorem eagerOk_spec {ds xs : List (Var × S.Ty)} {P : Pkg S Imp I} (h : eagerOk ds xs P = true) :
    (∀ x ∈ ds.map Prod.fst, x ∉ P.init.map Prod.fst) ∧
      (∀ x ∈ ds.map Prod.fst, x ∉ xs.map Prod.fst) ∧
      ∀ x ∈ ds.map Prod.fst, P.guardOccurs x = false := by
  simp [eagerOk] at h
  grind

/-- **The eagerization.** When the initial oracle set of `P` is one declaration whose body begins
with `σ.head` draws `ds`, and `eagerOk` holds, the package with `ds` drawn first at the first
activation and the rest of the body as the body of the initial oracle. -/
def eagerize (σ : EagerSpec) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  match P.oracles with
  | .decl o xs b g =>
    match b.headDraws σ.head with
    | some (ds, k) =>
      if eagerOk ds xs P then some { P with init := ds ++ P.init, oracles := .decl o xs k g }
      else none
    | none => none
  | _ => none

/-- The shape of an eagerization. -/
theorem eagerize_eq_some {σ : EagerSpec} {P P' : Pkg S Imp I} (h : eagerize σ P = some P') :
    ∃ o xs ds k g, P.oracles = .decl o xs (Body.prependDraws ds k) g ∧ eagerOk ds xs P = true ∧
      P' = { P with init := ds ++ P.init, oracles := .decl o xs k g } := by
  unfold eagerize at h
  split at h
  · rename_i o xs b g ho
    split at h
    · rename_i ds k hb
      split at h
      · rename_i hok
        cases h
        exact ⟨o, xs, ds, k, g, by rw [ho, Body.eq_prependDraws_of_headDraws _ b ds k hb], hok,
          rfl⟩
      · cases h
    · cases h
  · cases h

/-! ## Soundness -/

section Sound

variable (enc : ExportEnc S I)

/-- An unblocked call of the game of a package is at an unused instance that the package has. -/
theorem Pkg.game_unblocked {G : Game S I} {c : CvConf (G.game ρ enc)} {a : CvCall I}
    (hb : (G.game ρ enc).blocked c a = false) :
    c.used a.1 a.2.1 = false ∧ (G.inst? ρ c.st.1.avail a.1 (enc.idx a.1 a.2.1)).isSome = true := by
  simp only [CvGame.blocked, Bool.or_eq_false_iff, Bool.not_eq_false'] at hb
  exact ⟨hb.1.1.2, hb.1.2⟩

/-- A possible result of a run of a program followed by a returned function of its result is a
value of the function. -/
theorem mem_support_run_bind_ret {D R α β σ : Type} (O : σ → D → PMF (R × σ))
    (A : OracleAdv D R α) (F : α → β) (s : σ) {z : β × σ}
    (hz : z ∈ (OracleAdv.run O (A.bind fun r => .ret (F r)) s).support) : ∃ x, z.1 = F x := by
  rw [run_bind_ret, PMF.support_map] at hz
  obtain ⟨w, -, rfl⟩ := hz
  exact ⟨w.1, rfl⟩

/-- The states a call of an available instance of a package ends in are states after a call. -/
theorem Pkg.den_body_support (G : Game S I) (st : DenSt S) (o : I.Orc) (i : I.Idx o)
    (a : I.Arg o) (h : (G.inst? ρ st.avail o (enc.idx o i)).isSome = true)
    {y : ((G.den ρ enc).State × CvRet (I.Res o) × List I.Ev) × Unit}
    (hy : y ∈ (OracleAdv.run (noOracle Unit) ((G.den ρ enc).body st o i a) ()).support) :
    ∃ ι s? m, (y.1.1 : DenSt S) = st.after ι s? m := by
  obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 h
  have hb : (G.den ρ enc).body st o i a =
      (Prog.run (memH ρ) (G.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, [])).bind
        fun r => .ret (st.after ι r.1.2 r.2.1, r.1.1.map (enc.res o),
          r.2.2.map fun ev => enc.ev ev.1 ev.2) := by
    simp only [Pkg.den, hi]
  rw [hb] at hy
  obtain ⟨x, hx⟩ := mem_support_run_bind_ret _ _ _ _ hy
  exact ⟨ι, x.1.2, x.2.1, congrArg Prod.fst hx⟩

/-- A call keeps the availability of the initial oracle set. -/
theorem DenSt.after_avail_none (st : DenSt S) (ι : IdxEnv) (s? : Option Site) (m : Mem S)
    (pre : List ℕ) : (st.after ι s? m).avail none pre = st.avail none pre := by
  cases s? <;> simp [DenSt.after]

/-- Marking an instance used keeps the instances used before. -/
theorem used_update_of {used : (o : I.Orc) → I.Idx o → Bool} {o' : I.Orc} {i : I.Idx o'}
    {o : I.Orc} {j : I.Idx o} (h : used o j = true) :
    Function.update used o' (Function.update (used o') i true) o j = true := by
  by_cases ho : o = o'
  · subst ho
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Function.update_of_ne hj, h]
  · simp [Function.update_of_ne ho, h]

/-- **Soundness of the eagerization, at its shape.** The game whose initial oracle set is one
declaration with the draws `ds` at the head of its body realizes the game with `ds` drawn first
at the first activation, at distance `0`, when `eagerOk` holds and the encoding sends at most
one index of the initial oracle to the empty index list. -/
theorem Pkg.realizes_eager (G : Game S I) (o : I.Orc) (xs ds : List (Var × S.Ty))
    (k : Body S (ImpSig.empty S)) (g : List (Exp S))
    (hG : G.oracles = .decl o xs (Body.prependDraws ds k) g) (hok : eagerOk ds xs G = true)
    (henc : ∀ i i' : I.Idx o, enc.idx o i = [] → enc.idx o i' = [] → i = i') :
    Realizes (G.game ρ enc).sys
      (({ G with init := ds ++ G.init, oracles := .decl o xs k g } : Game S I).game ρ enc).sys
      fun _ _ => 0 := by
  obtain ⟨hdi, hdx, hdg⟩ := eagerOk_spec hok
  set G' : Game S I := { G with init := ds ++ G.init, oracles := .decl o xs k g } with hG'
  have hs : G'.sites = G.sites := rfl
  have ho' : G'.oracles = .decl o xs k g := rfl
  have hi : G'.init = ds ++ G.init := rfl
  refine CvGame.realizes_of_map_conf
    (fun c => c.st.1.avail none [] = some [] ∧ (∀ pre, pre ≠ [] → c.st.1.avail none pre = none) ∧
      (c.st.1.started = false → ∀ s pre, c.st.1.avail (some s) pre = none) ∧
      (c.st.1.started = true → ∃ i, enc.idx o i = [] ∧ c.used o i = true))
    id ?_ rfl ?_ ?_ ?_ ?_
  · refine ⟨rfl, fun pre hpre => ?_, fun _ s pre => rfl, fun h => ?_⟩
    · simp [CvGame.sys, Pkg.den, Pkg.initSt, hpre]
    · simp [CvGame.sys, Pkg.den, Pkg.initSt] at h
  · rintro ⟨⟨st, ⟨⟩⟩, used, log, stopped⟩ o' i ⟨h00, h0, -, -⟩
    change (G'.inst? ρ st.avail o' (enc.idx o' i)).isSome =
      (G.inst? ρ st.avail o' (enc.idx o' i)).isSome
    by_cases hc : o' = o ∧ enc.idx o' i = []
    · obtain ⟨rfl, hi0⟩ := hc
      rw [hi0, Pkg.inst?_initDecl ρ ho' _ h00, Pkg.inst?_initDecl ρ hG _ h00]
      rfl
    · rw [Pkg.inst?_initDecl_congr ρ hs hG ho' _ h0 o' _ hc]
  · rintro ⟨⟨st, ⟨⟩⟩, used, log, stopped⟩ ⟨o', i, a⟩ ⟨h00, h0, hns, hst⟩ hb r hr
    obtain ⟨hu, hav⟩ := Pkg.game_unblocked ρ enc hb
    rw [PMF.support_map] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    obtain ⟨ι, s?, m, hy1⟩ := Pkg.den_body_support ρ enc G st o' i a hav hy
    change (y.1.1 : DenSt S).avail none [] = some [] ∧
      (∀ pre, pre ≠ [] → (y.1.1 : DenSt S).avail none pre = none) ∧
      ((y.1.1 : DenSt S).started = false → ∀ s pre, (y.1.1 : DenSt S).avail (some s) pre = none) ∧
      ((y.1.1 : DenSt S).started = true → ∃ j, enc.idx o j = [] ∧
        Function.update used o' (Function.update (used o') i true) o j = true)
    rw [hy1]
    refine ⟨(DenSt.after_avail_none st ι s? m []).trans h00,
      fun pre hpre => (DenSt.after_avail_none st ι s? m pre).trans (h0 pre hpre),
      fun h => by simp [DenSt.after] at h, fun _ => ?_⟩
    cases hsb : st.started
    · by_cases hc : o' = o ∧ enc.idx o' i = []
      · obtain ⟨rfl, hi0⟩ := hc
        exact ⟨i, hi0, by simp⟩
      · have := Pkg.inst?_initDecl_none ρ hG st.avail h0 (hns hsb) o' _ hc
        simp [this] at hav
    · obtain ⟨j, hj, hj'⟩ := hst hsb
      exact ⟨j, hj, used_update_of hj'⟩
  · rintro ⟨⟨st, ⟨⟩⟩, used, log, stopped⟩ ⟨o', i, a⟩ ⟨h00, h0, hns, hst⟩ hb
    obtain ⟨hu, hav⟩ := Pkg.game_unblocked ρ enc hb
    suffices hrun : OracleAdv.run (noOracle Unit) ((G.den ρ enc).body st o' i a) () =
        OracleAdv.run (noOracle Unit) ((G'.den ρ enc).body st o' i a) () by
      change PMF.map _ (PMF.map _ (OracleAdv.run _ ((G.den ρ enc).body st o' i a) ())) =
        PMF.map _ (OracleAdv.run _ ((G'.den ρ enc).body st o' i a) ())
      exact (PMF.map_id _).trans (congrArg _ hrun)
    by_cases hc : o' = o ∧ enc.idx o' i = []
    · obtain ⟨rfl, hi0⟩ := hc
      have hs0 : st.started = false := by
        cases hsb : st.started
        · rfl
        · obtain ⟨j, hj, hj'⟩ := hst hsb
          have hij := henc i j hi0 hj
          subst hij
          simp_all
      have hiG := Pkg.inst?_initDecl ρ hG st.avail h00
      have hiG' := Pkg.inst?_initDecl ρ ho' st.avail h00
      simp only [Pkg.den, hi0, hiG, hiG', hs0]
      let F : Out S × HSt S → DenSt S × CvRet (I.Res o') × List I.Ev := fun r =>
        (st.after [] r.1.2 r.2.1, r.1.1.map (enc.res o'), r.2.2.map fun ev => enc.ev ev.1 ev.2)
      have e1 := run_bind_ret (noOracle Unit)
        (Prog.run (memH ρ) (G.callProg ρ false [] xs (enc.arg o' a) (Body.prependDraws ds k))
          (st.mem, [])) F ()
      have e2 := run_bind_ret (noOracle Unit)
        (Prog.run (memH ρ) (G'.callProg ρ false [] xs (enc.arg o' a) k) (st.mem, [])) F ()
      exact e1.trans ((congrArg (PMF.map _)
        (runL_callProg_eager ρ G o' ds xs k g (enc.arg o' a) st.mem hdi hdx)).trans e2.symm)
    · have hie := Pkg.inst?_initDecl_congr ρ hs hG ho' st.avail h0 o' (enc.idx o' i) hc
      cases hsb : st.started
      · have := Pkg.inst?_initDecl_none ρ hG st.avail h0 (hns hsb) o' _ hc
        simp [this] at hav
      · simp only [Pkg.den, hie, Pkg.callProg, hsb, ite_true]
  · rintro ⟨⟨st, ⟨⟩⟩, used, log, stopped⟩ o' i a -
    exact Pkg.guardOk_eager ρ ds hs hG ho' hi hdg st.mem st.avail o' (enc.idx o' i)
      (enc.arg o' a)

/-- **Soundness of the eagerization.** When `eagerize σ G = some G'` and the encoding sends at
most one index of each oracle to the empty index list, `G` realizes `G'` at distance `0`. -/
theorem eagerize_sound
    (henc : ∀ (o : I.Orc) (i i' : I.Idx o), enc.idx o i = [] → enc.idx o i' = [] → i = i')
    {σ : EagerSpec} {G G' : Game S I} (h : eagerize σ G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  obtain ⟨o, xs, ds, k, g, hG, hok, rfl⟩ := eagerize_eq_some h
  exact Pkg.realizes_eager ρ enc G o xs ds k g hG hok (henc o)

end Sound

end CatCrypt.GameLang

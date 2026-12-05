/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.LinkLaws
public import CatCryptCore.GameLang.Numbered
public import CatCryptCore.GameLang.Pass.Swap
public import CatCryptCore.GameLang.Pass.Inline

/-!
# Laws of the parallel composition of packages

`Pkg.par P₁ P₂` (`GameLang/Numbered.lean`) puts two packages over one interface side by side:
the draws, cells and sites of both, and the parallel composition of their initial oracle sets.
Its denotation sees a package only through the instances and guards of its oracle sets, its draws
and its cells (`Pkg.den_eq_of_inst?`), so the parallel composition is associative on the nose:
the two bracketings have equal denotations, and their systems over every keyed game are trace
equivalent (`Pkg.den_par_assoc`).

It is commutative up to trace equivalence for packages that share no oracle name, site, cell or
draw (`Pkg.ParDisjoint`, `Pkg.den_par_comm`): an instance is then found in one of the two packages
whatever their order, the initial values of the cells are found in one of them, and the draws of
the first activation are independent draws of distinct variables, whose order does not change the
distribution of the memory they write (`run_initFold_append_comm`). The systems are compared run
by run (`OProt.sys_traceEq_of_run`), since the programs of the first activation differ in the
order of their draws.

The link with a stateless import distributes over the parallel composition: inlining the import
into `P₁.par P₂` is inlining it into each (`inline_par`), so the protocol of `P₁.par P₂` linked
with the import is trace equivalent to the parallel composition of the two inlined packages
(`Pkg.den_interchange`).

## Main results

* `OProt.sys_traceEq_of_run` — protocols whose runs agree, against every oracle, up to a map of
  states have trace-equivalent systems over every keyed game.
* `Pkg.inst?_congr`, `Pkg.guard?_congr`, `Pkg.den_eq_of_inst?` — the denotation of a package as a
  function of the instances and guards of its oracle sets, its draws and its cells.
* `Pkg.den_par_assoc` — associativity of the parallel composition.
* `Pkg.ParDisjoint`, `run_initFold_append_comm`, `Pkg.den_par_comm` — commutativity for disjoint
  packages.
* `inline_par`, `Pkg.den_interchange` — the link with a stateless import and the parallel
  composition.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent.OProt

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.CryptoVerifLogic

variable {τ τ' E O Q A : Type}

/-- **Trace equivalence from runs.** If the map `f` sends the initial state of `P` to that of `P'`
and, against every oracle, the run of every step of `P'` at `f t` is the run of the step of `P` at
`t` with its state mapped by `f`, the systems of `P` and `P'` over every keyed game are trace
equivalent. -/
theorem sys_traceEq_of_run (P : OProt τ E O Q A) (P' : OProt τ' E O Q A) (f : τ → τ')
    (hinit : f P.init = P'.init)
    (hrun : ∀ {σ : Type} (orc : σ → Q → PMF (A × σ)) (t : τ) (e : E) (s : σ),
      OracleAdv.run orc (P'.step (f t) e) s =
        (OracleAdv.run orc (P.step t e) s).map fun x => ((f x.1.1, x.1.2), x.2))
    (K : KeyedGame Q A) : Sys.TraceEq (P.sys K) (P'.sys K) := by
  have hplug : ∀ {σ : Type} (orc : σ → Q → PMF (A × σ)) (t : τ) (s : σ) (e : E),
      SPComp.map (fun p => ((f p.1.1, p.1.2), p.2)) (P.plugStep orc (t, s) e) =
        P'.plugStep orc (f t, s) e := by
    intro σ orc t s e
    simp only [plugStep, hrun, SPComp.map, sampleFrom_ofPMF_eq_liftPMF, liftPMF_bind_pure,
      PMF.map_comp]
    rfl
  refine Sys.traceEq_iff_realizes_zero.mpr
    (realizes_zero_of_stepMap _ _ (fun x => (x.1, (f x.2.1, x.2.2))) ?_ ?_)
  · simp only [OProt.sys, OProt.keyed, KeyedSys.lazy, hinit]
  rintro ⟨_ | k, t, s⟩ e
  · have h := fun k => hplug (K.oracle k) t s e
    simp only [SPComp.map] at h
    simp only [OProt.sys, OProt.keyed, KeyedSys.lazy, KeyedSys.lazyStep, ↓reduceIte, SPComp.map,
      SPComp.bind_assoc, SPComp.pure_bind]
    simp only [← h, SPComp.bind_assoc, SPComp.pure_bind]
  · have h := hplug (K.oracle k) t s e
    simp only [SPComp.map] at h
    simp only [OProt.sys, OProt.keyed, KeyedSys.lazy, KeyedSys.lazyStep, SPComp.map,
      SPComp.bind_assoc, SPComp.pure_bind]
    simp only [← h, SPComp.bind_assoc, SPComp.pure_bind]

end CatCrypt.Crypto.UCTransparent.OProt

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## The denotation through instances and guards -/

/-- The site list of a package depends only on the names of its sites. -/
theorem Pkg.siteList_congr_fst {P P' : Pkg S Imp I}
    (hs : P.sites.map Prod.fst = P'.sites.map Prod.fst) : P.siteList = P'.siteList := by
  have h := congrArg (List.map some) hs
  simp only [List.map_map] at h
  simp only [Pkg.siteList, List.cons.injEq, true_and]
  exact h

/-- **The instances of a package** are determined by the names of its sites and the instances of
the oracle sets of its sites. -/
theorem Pkg.inst?_congr (ρ : ParamVal) {P P' : Pkg S Imp I}
    (hs : P.sites.map Prod.fst = P'.sites.map Prod.fst)
    (h : ∀ s ι o ĩ, ((P.oset? s).bind fun Q => Q.inst? ρ ι o ĩ) =
      ((P'.oset? s).bind fun Q => Q.inst? ρ ι o ĩ)) :
    P.inst? ρ = P'.inst? ρ := by
  funext av o ĩ
  unfold Pkg.inst?
  rw [Pkg.siteList_congr_fst hs]
  congr 1
  funext sp
  cases av sp.1 sp.2 with
  | none => rfl
  | some ι => exact h sp.1 ι o _

/-- **The guards of a package** are determined by the names of its sites and the guards of the
oracle sets of its sites. -/
theorem Pkg.guard?_congr (ρ : ParamVal) {P P' : Pkg S Imp I}
    (hs : P.sites.map Prod.fst = P'.sites.map Prod.fst)
    (h : ∀ s ι o ĩ, ((P.oset? s).bind fun Q => Q.guard? ρ ι o ĩ) =
      ((P'.oset? s).bind fun Q => Q.guard? ρ ι o ĩ)) :
    P.guard? ρ = P'.guard? ρ := by
  funext av o ĩ
  unfold Pkg.guard?
  rw [Pkg.siteList_congr_fst hs]
  congr 1
  funext sp
  cases av sp.1 sp.2 with
  | none => rfl
  | some ι => exact h sp.1 ι o _

/-- **The denotation through instances and guards.** Two packages with the same draws, the same
cells, and the same instances and guards have equal denotations. -/
theorem Pkg.den_eq_of_inst? (ρ : ParamVal) (enc : ExportEnc S I) {P P' : Pkg S Imp I}
    (hinit : P.init = P'.init) (hcells : P.cells = P'.cells) (hinst : P.inst? ρ = P'.inst? ρ)
    (hguard : P.guard? ρ = P'.guard? ρ) : P.den ρ enc = P'.den ρ enc := by
  unfold Pkg.den Pkg.guardOk Pkg.argBinds Pkg.callProg Pkg.initProg Pkg.initSt Pkg.initMem
  rw [hinit, hcells, hinst, hguard]

/-! ## Associativity -/

/-- **Associativity of the parallel composition.** The two bracketings of three packages in
parallel have trace-equivalent systems over every keyed game of their imports. -/
theorem Pkg.den_par_assoc (ρ : ParamVal) (enc : ExportEnc S I) (P₁ P₂ P₃ : Pkg S Imp I)
    (K : KeyedGame Imp.Q Imp.A) :
    Sys.TraceEq (((P₁.par P₂).par P₃).sysOver ρ enc K) ((P₁.par (P₂.par P₃)).sysOver ρ enc K) := by
  have hs : ((P₁.par P₂).par P₃).sites = (P₁.par (P₂.par P₃)).sites := by
    simp only [Pkg.par, List.append_assoc]
  have hos : ∀ s, ((P₁.par P₂).par P₃).oset? (some s) = (P₁.par (P₂.par P₃)).oset? (some s) :=
    fun s => by simp only [Pkg.oset?, hs]
  have hden : ((P₁.par P₂).par P₃).den ρ enc = (P₁.par (P₂.par P₃)).den ρ enc := by
    refine Pkg.den_eq_of_inst? ρ enc (by simp only [Pkg.par, List.append_assoc])
      (by simp only [Pkg.par, List.append_assoc]) ?_ ?_
    · refine Pkg.inst?_congr ρ (by rw [hs]) fun s ι o ĩ => ?_
      cases s with
      | none => simp only [Pkg.oset?, Pkg.par, Option.bind_some, OSet.inst?, Option.or_assoc]
      | some s => rw [hos]
    · refine Pkg.guard?_congr ρ (by rw [hs]) fun s ι o ĩ => ?_
      cases s with
      | none => simp only [Pkg.oset?, Pkg.par, Option.bind_some, OSet.guard?, Option.or_assoc]
      | some s => rw [hos]
  unfold Pkg.sysOver
  rw [hden]
  exact fun _ => rfl

/-! ## Commutativity for disjoint packages -/

/-- **Disjoint packages**: no oracle is declared in both, and no site, cell or draw of the first
activation belongs to both. -/
structure Pkg.ParDisjoint (P₁ P₂ : Pkg S Imp I) : Prop where
  /-- No oracle is declared in both. -/
  orc : ∀ o, o ∈ P₁.decls.map Prod.fst → o ∉ P₂.decls.map Prod.fst
  /-- No site belongs to both. -/
  site : ∀ s, s ∈ P₁.sites.map Prod.fst → s ∉ P₂.sites.map Prod.fst
  /-- No cell belongs to both. -/
  cell : ∀ c, c ∈ P₁.cells.map Prod.fst → c ∉ P₂.cells.map Prod.fst
  /-- No variable is drawn at the first activation of both. -/
  init : ∀ x, x ∈ P₁.init.map Prod.fst → x ∉ P₂.init.map Prod.fst

/-- Disjointness is symmetric. -/
theorem Pkg.ParDisjoint.symm {P₁ P₂ : Pkg S Imp I} (h : P₁.ParDisjoint P₂) : P₂.ParDisjoint P₁ :=
  ⟨fun o h₂ h₁ => h.orc o h₁ h₂, fun s h₂ h₁ => h.site s h₁ h₂, fun c h₂ h₁ => h.cell c h₁ h₂,
    fun x h₂ h₁ => h.init x h₁ h₂⟩

/-- An oracle set has no instance of an oracle it does not declare. -/
theorem OSet.inst?_eq_none (ρ : ParamVal) {o : I.Orc} : ∀ (Q : OSet S Imp I),
    o ∉ Q.decls.map Prod.fst → ∀ ι ĩ, Q.inst? ρ ι o ĩ = none
  | .nil, _, _, _ => rfl
  | .par Q₁ Q₂, h, ι, ĩ => by
    simp only [OSet.decls, List.map_append, List.mem_append, not_or] at h
    rw [OSet.inst?, OSet.inst?_eq_none ρ Q₁ h.1, OSet.inst?_eq_none ρ Q₂ h.2]
    rfl
  | .repl _ n Q, h, ι, v :: ĩ => by
    rw [OSet.inst?]
    split
    · exact OSet.inst?_eq_none ρ Q h _ _
    · rfl
  | .repl .., _, _, [] => rfl
  | .decl o' _ _ _, h, ι, ĩ => by
    simp only [OSet.decls, List.map_cons, List.map_nil, List.mem_singleton] at h
    simp only [OSet.inst?]
    exact ite_eq_right fun hh => h hh.1.symm

/-- An oracle set has no guard of an oracle it does not declare. -/
theorem OSet.guard?_eq_none (ρ : ParamVal) {o : I.Orc} (Q : OSet S Imp I)
    (h : o ∉ Q.decls.map Prod.fst) (ι : IdxEnv) (ĩ : List ℕ) : Q.guard? ρ ι o ĩ = none := by
  have := OSet.guard?_isSome ρ Q ι o ĩ
  rw [OSet.inst?_eq_none ρ Q h ι ĩ, Option.isSome_none, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none] at this
  exact this

/-- The declarations of the oracle set of a site of a package are declarations of the package. -/
theorem Pkg.decls_of_oset? {P : Pkg S Imp I} {s : Option Site} {Q : OSet S Imp I}
    (h : P.oset? s = some Q) : ∀ d ∈ Q.decls, d ∈ P.decls := by
  intro d hd
  cases s with
  | none =>
    simp only [Pkg.oset?, Option.some.injEq] at h
    subst h
    exact List.mem_append_left _ hd
  | some s =>
    simp only [Pkg.oset?, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_of_find?_eq_some he, hd⟩)

/-- A site that a package does not have has no oracle set. -/
theorem Pkg.oset?_eq_none {P : Pkg S Imp I} {s : Site} (h : s ∉ P.sites.map Prod.fst) :
    P.oset? (some s) = none := by
  simp only [Pkg.oset?, Option.map_eq_none_iff, List.find?_eq_none, beq_iff_eq]
  intro e he hes
  exact h (List.mem_map.mpr ⟨e, he, hes⟩)

/-- The oracle set of a site of two packages in parallel: that of the first package, else that of
the second. -/
theorem Pkg.oset?_par (P₁ P₂ : Pkg S Imp I) (s : Site) :
    (P₁.par P₂).oset? (some s) = (P₁.oset? (some s)).or (P₂.oset? (some s)) := by
  simp only [Pkg.oset?, Pkg.par, List.find?_append, Option.map_or]

section Lookup

variable {β : Type} (g : OSet S Imp I → IdxEnv → List ℕ → Option β)

/-- The lookup of a package: the first site and prefix of the indices whose oracle set is
available and answers `g`. -/
def Pkg.lookup (P : Pkg S Imp I) (av : AvailMap) (ĩ : List ℕ) : Option β :=
  (P.siteList.flatMap fun s => ĩ.inits.map fun pre => (s, pre)).findSome? fun sp =>
    (av sp.1 sp.2).bind fun ι => (P.oset? sp.1).bind fun Q => g Q ι (ĩ.drop sp.2.length)

/-- **The lookup of two disjoint packages in parallel does not depend on their order**, when `g`
of a parallel composition is that of its first set, else that of its second, and one of the two
packages has no oracle set answering `g`. -/
theorem Pkg.lookup_par_comm {P₁ P₂ : Pkg S Imp I}
    (hS : ∀ s, s ∈ P₁.sites.map Prod.fst → s ∉ P₂.sites.map Prod.fst)
    (hpar : ∀ Q₁ Q₂ ι r, g (.par Q₁ Q₂) ι r = (g Q₁ ι r).or (g Q₂ ι r))
    (hnone : (∀ s Q, P₁.oset? s = some Q → ∀ ι r, g Q ι r = none) ∨
      (∀ s Q, P₂.oset? s = some Q → ∀ ι r, g Q ι r = none))
    (av : AvailMap) (ĩ : List ℕ) :
    (P₁.par P₂).lookup g av ĩ = (P₂.par P₁).lookup g av ĩ := by
  -- the answer of one package at one site and prefix
  let F : Pkg S Imp I → Option Site × List ℕ → Option β := fun P sp =>
    (av sp.1 sp.2).bind fun ι => (P.oset? sp.1).bind fun Q => g Q ι (ĩ.drop sp.2.length)
  have hS' : ∀ s, s ∈ P₂.sites.map Prod.fst → s ∉ P₁.sites.map Prod.fst :=
    fun s h₂ h₁ => hS s h₁ h₂
  -- in parallel, a site answers by the package that has it
  have hF : ∀ (A B : Pkg S Imp I),
      (∀ s, s ∈ A.sites.map Prod.fst → s ∉ B.sites.map Prod.fst) →
      ∀ sp, F (A.par B) sp = (F A sp).or (F B sp) := by
    intro A B hAB ⟨s, pre⟩
    simp only [F]
    cases av s pre with
    | none => rfl
    | some ι =>
      simp only [Option.bind_some]
      cases s with
      | none => simp only [Pkg.oset?, Pkg.par, Option.bind_some, hpar]
      | some s =>
        rw [Pkg.oset?_par]
        by_cases hA : s ∈ A.sites.map Prod.fst
        · rw [Pkg.oset?_eq_none (hAB s hA)]
          cases A.oset? (some s) <;>
            simp only [Option.or_none, Option.bind_none, Option.bind_some]
        · rw [Pkg.oset?_eq_none hA]
          rfl
  -- the package without answers answers nothing
  have hzero : ∀ P : Pkg S Imp I, (∀ s Q, P.oset? s = some Q → ∀ ι r, g Q ι r = none) →
      ∀ sp, F P sp = none := by
    intro P hP ⟨s, pre⟩
    simp only [F]
    cases av s pre with
    | none => rfl
    | some ι =>
      simp only [Option.bind_some]
      cases hs : P.oset? s with
      | none => rfl
      | some Q => exact hP s Q hs ι _
  -- the sites of a package it does not have answer nothing
  have hout : ∀ (P : Pkg S Imp I) (l : List (Site × OSet S Imp I)),
      (∀ s, s ∈ l.map Prod.fst → s ∉ P.sites.map Prod.fst) →
      ((l.map fun e => some e.1).flatMap fun s => ĩ.inits.map fun pre => (s, pre)).findSome?
        (F P) = none := by
    intro P l hl
    rw [List.findSome?_eq_none_iff]
    intro sp hsp
    simp only [List.mem_flatMap, List.mem_map] at hsp
    obtain ⟨_, ⟨e, he, rfl⟩, pre, _, rfl⟩ := hsp
    simp only [F]
    cases av (some e.1) pre with
    | none => rfl
    | some ι =>
      simp only [Option.bind_some]
      rw [Pkg.oset?_eq_none (hl e.1 (List.mem_map.mpr ⟨e, he, rfl⟩))]
      rfl
  have hfun₁ := funext (hF P₁ P₂ hS)
  have hfun₂ := funext (hF P₂ P₁ hS')
  unfold Pkg.lookup
  change List.findSome? (F (P₁.par P₂)) _ = List.findSome? (F (P₂.par P₁)) _
  rw [hfun₁, hfun₂]
  simp only [Pkg.siteList, Pkg.par, List.map_append, List.flatMap_cons, List.flatMap_append,
    List.findSome?_append]
  rcases hnone with h₁ | h₂
  · have hz := hzero P₁ h₁
    simp only [hz, Option.none_or, Option.or_none]
    rw [hout P₂ P₁.sites fun s h => hS s h]
    simp only [Option.or_none, Option.none_or]
  · have hz := hzero P₂ h₂
    simp only [hz, Option.none_or, Option.or_none]
    rw [hout P₁ P₂.sites fun s h => hS' s h]
    simp only [Option.or_none, Option.none_or]

end Lookup

/-- The instances of two disjoint packages in parallel do not depend on their order. -/
theorem Pkg.inst?_par_comm (ρ : ParamVal) {P₁ P₂ : Pkg S Imp I} (h : P₁.ParDisjoint P₂) :
    (P₁.par P₂).inst? ρ = (P₂.par P₁).inst? ρ := by
  funext av o ĩ
  refine Pkg.lookup_par_comm (fun Q ι r => Q.inst? ρ ι o r) h.site (fun _ _ _ _ => rfl) ?_ av ĩ
  by_cases ho : o ∈ P₁.decls.map Prod.fst
  · refine Or.inr fun s Q hQ ι r => OSet.inst?_eq_none ρ Q (fun hm => h.orc o ho ?_) ι r
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨d, Pkg.decls_of_oset? hQ d hd, rfl⟩
  · refine Or.inl fun s Q hQ ι r => OSet.inst?_eq_none ρ Q (fun hm => ho ?_) ι r
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨d, Pkg.decls_of_oset? hQ d hd, rfl⟩

/-- The guards of two disjoint packages in parallel do not depend on their order. -/
theorem Pkg.guard?_par_comm (ρ : ParamVal) {P₁ P₂ : Pkg S Imp I} (h : P₁.ParDisjoint P₂) :
    (P₁.par P₂).guard? ρ = (P₂.par P₁).guard? ρ := by
  funext av o ĩ
  refine Pkg.lookup_par_comm (fun Q ι r => Q.guard? ρ ι o r) h.site (fun _ _ _ _ => rfl) ?_ av ĩ
  by_cases ho : o ∈ P₁.decls.map Prod.fst
  · refine Or.inr fun s Q hQ ι r => OSet.guard?_eq_none ρ Q (fun hm => h.orc o ho ?_) ι r
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨d, Pkg.decls_of_oset? hQ d hd, rfl⟩
  · refine Or.inl fun s Q hQ ι r => OSet.guard?_eq_none ρ Q (fun hm => ho ?_) ι r
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨d, Pkg.decls_of_oset? hQ d hd, rfl⟩

/-- The initial memory of two packages with disjoint cells in parallel does not depend on their
order. -/
theorem Pkg.initMem_par_comm {P₁ P₂ : Pkg S Imp I}
    (h : ∀ c, c ∈ P₁.cells.map Prod.fst → c ∉ P₂.cells.map Prod.fst) :
    (P₁.par P₂).initMem = (P₂.par P₁).initMem := by
  simp only [Pkg.initMem, Pkg.par, List.find?_append, Mem.mk.injEq, and_true, true_and]
  funext c
  cases h₁ : P₁.cells.find? (·.1 == c) with
  | none => simp
  | some e =>
    have hc : c ∈ P₁.cells.map Prod.fst := by
      have he := List.mem_of_find?_eq_some h₁
      have hec := List.find?_some h₁
      simp only [beq_iff_eq] at hec
      exact List.mem_map.mpr ⟨e, he, hec⟩
    have h₂ : P₂.cells.find? (·.1 == c) = none := by
      simp only [List.find?_eq_none, beq_iff_eq]
      exact fun e' he' hec => h c hc (List.mem_map.mpr ⟨e', he', hec⟩)
    simp [h₂]

/-! ### The draws of the first activation in another order -/

section Draws

variable {σ β : Type} (ρ : ParamVal) (orc : σ → Imp.Q → PMF (Imp.A × σ))
  (k : Unit × HSt S → OracleAdv Imp.Q Imp.A β) (s : σ)

/-- The run of the draws of the list `l` from the handler state `st`, followed by `k`. -/
noncomputable abbrev drawRun (l : List (Var × S.Ty)) (st : HSt S) : PMF (β × σ) :=
  OracleAdv.run orc ((Prog.run (memH ρ) (initFold l (.pure ()) : Prog S Imp Unit) st).bind k) s

/-- The run of a first draw: the draw, then the run of the others from the written memory. -/
theorem drawRun_cons (x : Var × S.Ty) (l : List (Var × S.Ty)) (st : HSt S) :
    drawRun ρ orc k s (x :: l) st = (S.dist x.2).bind fun v =>
      drawRun ρ orc k s l (st.1.write [] [(x.1, ⟨x.2, v⟩)], st.2) := by
  simp only [drawRun, initFold, List.foldr_cons, Prog.run, memH, OracleAdv.bind,
    OracleAdv.bind_ret, OracleAdv.run_rand]

/-- Two draws of distinct variables in the other order. -/
theorem drawRun_swap (x y : Var × S.Ty) (hxy : x.1 ≠ y.1) (l : List (Var × S.Ty)) (st : HSt S) :
    drawRun ρ orc k s (x :: y :: l) st = drawRun ρ orc k s (y :: x :: l) st := by
  simp only [drawRun_cons]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun w => congrArg _ (funext fun v => ?_))
  rw [Mem.write_swap _ _ hxy]

/-- A draw moved past draws of other variables. -/
theorem drawRun_insert (a : Var × S.Ty) (m₂ : List (Var × S.Ty)) :
    ∀ (m₁ : List (Var × S.Ty)), a.1 ∉ m₁.map Prod.fst → ∀ st : HSt S,
      drawRun ρ orc k s (a :: (m₁ ++ m₂)) st = drawRun ρ orc k s (m₁ ++ a :: m₂) st
  | [], _, _ => rfl
  | b :: m₁, h, st => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.cons_append, drawRun_swap ρ orc k s a b h.1, drawRun_cons, List.cons_append,
      drawRun_cons]
    exact congrArg _ (funext fun v => drawRun_insert a m₂ m₁ h.2 _)

/-- **The draws of two disjoint lists in either order** have the same run. -/
theorem run_initFold_append_comm (l₂ : List (Var × S.Ty)) :
    ∀ (l₁ : List (Var × S.Ty)), (∀ x, x ∈ l₁.map Prod.fst → x ∉ l₂.map Prod.fst) →
      ∀ st : HSt S, drawRun ρ orc k s (l₁ ++ l₂) st = drawRun ρ orc k s (l₂ ++ l₁) st
  | [], _, st => by rw [List.nil_append, List.append_nil]
  | a :: l₁, h, st => by
    rw [List.cons_append, drawRun_cons]
    have ih := fun st' => run_initFold_append_comm l₂ l₁
      (fun x hx => h x (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hx)) st'
    simp only [ih]
    rw [← drawRun_cons, drawRun_insert ρ orc k s a l₁ l₂ (h a.1 (by simp))]

end Draws

/-- Erasing the variables of a list depends only on its members. -/
theorem Mem.erase_append_comm (xs ys : List Var) (m : Mem S) :
    m.erase (xs ++ ys) = m.erase (ys ++ xs) := by
  simp only [Mem.erase, List.mem_append, or_comm]

/-- **Commutativity of the parallel composition.** Two disjoint packages in parallel, in either
order, have trace-equivalent systems over every keyed game of their imports. -/
theorem Pkg.den_par_comm (ρ : ParamVal) (enc : ExportEnc S I) {P₁ P₂ : Pkg S Imp I}
    (h : P₁.ParDisjoint P₂) (K : KeyedGame Imp.Q Imp.A) :
    Sys.TraceEq ((P₁.par P₂).sysOver ρ enc K) ((P₂.par P₁).sysOver ρ enc K) := by
  have hinst := Pkg.inst?_par_comm ρ h
  have hmem := Pkg.initMem_par_comm h.cell
  have hgOk : (P₁.par P₂).guardOk ρ = (P₂.par P₁).guardOk ρ := by
    funext m av o ĩ vs
    unfold Pkg.guardOk Pkg.argBinds
    rw [Pkg.guard?_par_comm ρ h, hinst]
    simp only [Pkg.par, List.map_append, Mem.erase_append_comm]
  unfold Pkg.sysOver
  refine OProt.sys_traceEq_of_run _ _ (fun c => ⟨c.st, c.used, c.log, c.stopped⟩) ?_ ?_ K
  · simp only [CvCtx.prot, CvCtx.skel, CvGame.sys, Pkg.den, Pkg.initSt, hmem]
  · intro σ orc c a s
    simp only [CvCtx.prot, CvCtx.skel, CvGame.blocked, Pkg.den, hinst, hgOk]
    split_ifs with hb
    · simp only [hb, ↓reduceIte, OracleAdv.run_ret, PMF.pure_map]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [GameLang.run_bind_ret, GameLang.run_bind_ret, PMF.map_comp]
      congr 1
      split
      · rfl
      · rw [GameLang.run_bind_ret, GameLang.run_bind_ret]
        congr 1
        simp only [Pkg.callProg, Prog.run_freeBind]
        split_ifs
        · rfl
        · simp only [Pkg.initProg, Pkg.par]
          exact (run_initFold_append_comm ρ orc _ s P₂.init P₁.init h.init _).symm

/-! ## The link with a stateless import and the parallel composition -/

section Interchange

variable {q : Imp.Op} (f : Side S Imp.Op)

/-- Inlining a stateless import into two packages in parallel is inlining it into each. -/
theorem inline_par {P₁ P₂ : Pkg S Imp I} {P₁' P₂' : Pkg S (Imp.erase q) I}
    (h₁ : inline q f P₁ = some P₁')
    (h₂ : inline q f P₂ = some P₂') : inline q f (P₁.par P₂) = some (P₁'.par P₂') := by
  unfold inline at h₁ h₂ ⊢
  split at h₁ <;> split at h₂ <;> simp only [reduceCtorEq, Option.some.injEq] at h₁ h₂
  rename_i hP₁ hP₂
  subst h₁ h₂
  have hok : (P₁.par P₂).inlineOk q f = true := by
    simp only [Pkg.inlineOk, Bool.and_eq_true, List.all_eq_true] at hP₁ hP₂ ⊢
    refine ⟨⟨hP₁.1.1, ?_⟩, ?_⟩
    · simp only [Pkg.par, OSet.inlineOk, hP₁.1.2, hP₂.1.2, Bool.and_self]
    · intro e he
      simp only [Pkg.par, List.mem_append] at he
      exact he.elim (hP₁.2 e) (hP₂.2 e)
  simp only [hok, ↓reduceIte, Option.some.injEq]
  simp only [Pkg.inline, Pkg.par, OSet.inline, List.map_append]

/-- **Interchange of the link with a stateless import and the parallel composition.** The
protocol of `P₁.par P₂` linked with the stateless import of the keyless side `f` is trace
equivalent, over every keyed game of the remaining imports, to the parallel composition of the two
packages with `f` inlined. -/
theorem Pkg.den_interchange (ρ : ParamVal) (enc : ExportEnc S I) (D : CallDec Imp q)
    {P₁ P₂ : Pkg S Imp I} {P₁' P₂' : Pkg S (Imp.erase q) I}
    (h₁ : GameLang.inline q f P₁ = some P₁') (h₂ : GameLang.inline q f P₂ = some P₂')
    (K : KeyedGame Imp.Q Imp.A) :
    Sys.TraceEq ((((P₁.par P₂).den ρ enc).prot.link (OProt.ofImpl (D.impl f))).sys K)
      ((P₁'.par P₂').sysOver ρ enc K) :=
  Sys.traceEq_iff_realizes_zero.mpr (inline_sound ρ enc D f (inline_par f h₁ h₂) K)

end Interchange

end CatCrypt.GameLang

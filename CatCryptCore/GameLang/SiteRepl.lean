/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Denotation

/-!
# Sites under replication

A `return` of an instance at the replication indices `ι` to the site `s` makes the oracle set `Q`
of `s` available at the index values `ι.vals` (`DenSt.after`). An oracle of `Q` declared under
further replications `foreach i₁ <= n₁ ... foreach iₖ <= nₖ` then has an instance at every index
list `ι.vals ++ [v₁, …, vₖ]` below the bounds, whose body runs at the index environment
`ι ++ [(i₁, v₁), …, (iₖ, vₖ)]`: the body of the site reads the indices of the instance that made
it available as the replication indices bound by `ι` (the `the_pk[i]` of HPKE's `Oadec[i, iad]`
after `Osetup[i]`).

This is the site discipline of the game language under replication, stated and proved here:

* the availability map of every state of the denotation records each oracle set at the index
  values of its environment (`AvailMap.Wf`, kept by `DenSt.after`);
* the instance of an oracle at index values `ĩ` runs at an environment extending the one at which
  its oracle set was made available, with index values `ĩ` (`Pkg.inst?_ext`, `Pkg.inst?_vals`);
* when an oracle is declared in the oracle set of one site only, at one depth (`Pkg.OrcAt`), its
  instance at `pre ++ ĩ'` is the instance of that oracle set at `ĩ'` from the environment at
  which it was made available at `pre` (`Pkg.inst?_site`): no other site and no other prefix of
  the index list takes it.

## Main results

* `OSet.orcDepths`, `OSet.inst?_ext`, `OSet.length_mem_orcDepths` — the depths of the declarations
  of an oracle, and the environment and depth of an instance of an oracle set.
* `AvailMap.Wf`, `AvailMap.wf_initSt`, `AvailMap.Wf.after` — the availability discipline.
* `Pkg.inst?_ext`, `Pkg.inst?_vals` — the environment of an instance of a package.
* `Pkg.OrcAt`, `Pkg.orcAtB`, `Pkg.orcAt_of_orcAtB`, `Pkg.inst?_site` — an oracle of one site and
  one depth, its check, and its instances.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Instances of oracle sets -/

/-- The depths, in replications, of the declarations of the oracle `o` in an oracle set. -/
def OSet.orcDepths (o : I.Orc) : OSet S Imp I → List ℕ
  | .nil => []
  | .par Q₁ Q₂ => Q₁.orcDepths o ++ Q₂.orcDepths o
  | .repl _ _ Q => (Q.orcDepths o).map (· + 1)
  | .decl o' _ _ _ => if o' = o then [0] else []

variable (ρ : ParamVal)

/-- **The environment of an instance of an oracle set** extends the environment `ι` outside it by
bindings whose index values are the remaining indices `ĩ`. -/
theorem OSet.inst?_ext : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ)
    {r : IdxEnv × List (Var × S.Ty) × Body S Imp}, Q.inst? ρ ι o ĩ = some r →
      ∃ ι₂ : IdxEnv, r.1 = ι ++ ι₂ ∧ ι₂.vals = ĩ
  | .nil, _, _, _, _, h => by cases h
  | .par Q₁ Q₂, ι, o, ĩ, r, h => by
    rw [OSet.inst?] at h
    cases h₁ : Q₁.inst? ρ ι o ĩ with
    | some r₁ =>
      rw [h₁, Option.some_or] at h
      cases h
      exact OSet.inst?_ext Q₁ ι o ĩ h₁
    | none =>
      rw [h₁, Option.none_or] at h
      exact OSet.inst?_ext Q₂ ι o ĩ h
  | .repl i n Q, ι, o, v :: ĩ, r, h => by
    rw [OSet.inst?] at h
    split_ifs at h
    obtain ⟨ι₂, h₁, h₂⟩ := OSet.inst?_ext Q (ι ++ [(i, v)]) o ĩ h
    exact ⟨(i, v) :: ι₂, by simp [h₁], by simp [IdxEnv.vals, ← h₂]⟩
  | .repl _ _ _, _, _, [], _, h => by cases h
  | .decl o' xs b g, ι, o, ĩ, r, h => by
    rw [OSet.inst?] at h
    split_ifs at h with hc
    cases h
    exact ⟨[], by simp, by simp [IdxEnv.vals, hc.2]⟩

/-- **An instance of an oracle set is at a depth of a declaration of its oracle.** -/
theorem OSet.length_mem_orcDepths : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ),
    (Q.inst? ρ ι o ĩ).isSome = true → ĩ.length ∈ Q.orcDepths o
  | .nil, _, _, _, h => by simp [OSet.inst?] at h
  | .par Q₁ Q₂, ι, o, ĩ, h => by
    rw [OSet.inst?, Option.isSome_or, Bool.or_eq_true] at h
    simp only [OSet.orcDepths, List.mem_append]
    rcases h with h | h
    · exact Or.inl (OSet.length_mem_orcDepths Q₁ ι o ĩ h)
    · exact Or.inr (OSet.length_mem_orcDepths Q₂ ι o ĩ h)
  | .repl i n Q, ι, o, v :: ĩ, h => by
    rw [OSet.inst?] at h
    split_ifs at h
    · simp only [OSet.orcDepths, List.length_cons, List.mem_map, Nat.add_right_cancel_iff,
        exists_eq_right]
      exact OSet.length_mem_orcDepths Q _ o ĩ h
    · simp at h
  | .repl _ _ _, _, _, [], h => by simp [OSet.inst?] at h
  | .decl o' xs b g, ι, o, ĩ, h => by
    rw [OSet.inst?] at h
    split_ifs at h with hc
    · simp [OSet.orcDepths, hc.1, hc.2]
    · simp at h

/-! ## The availability discipline -/

/-- **The availability discipline**: every oracle set is available at the index values of the
environment it was made available at. -/
def AvailMap.Wf (av : AvailMap) : Prop := ∀ s pre ι, av s pre = some ι → ι.vals = pre

/-- The initial state of the denotation keeps the availability discipline. -/
theorem AvailMap.wf_initSt (P : Pkg S Imp I) : AvailMap.Wf P.initSt.avail := by
  intro s pre ι h
  simp only [Pkg.initSt] at h
  split_ifs at h with hc
  cases h
  simp [IdxEnv.vals, hc.2]

/-- **A call keeps the availability discipline**: a `return` at the indices `ι` records its site at
`ι.vals`. -/
theorem AvailMap.Wf.after {st : DenSt S} (h : AvailMap.Wf st.avail) (ι : IdxEnv)
    (s? : Option Site) (m : Mem S) : AvailMap.Wf (st.after ι s? m).avail := by
  intro s pre ι' h'
  cases s? with
  | none => exact h s pre ι' h'
  | some s₀ =>
    simp only [DenSt.after] at h'
    by_cases hs : s = some s₀
    · subst hs
      simp only [Function.update_self] at h'
      by_cases hp : pre = ι.vals
      · subst hp
        simp only [Function.update_self, Option.some.injEq] at h'
        rw [h']
      · rw [Function.update_of_ne hp] at h'
        exact h _ pre ι' h'
    · rw [Function.update_of_ne hs] at h'
      exact h s pre ι' h'

/-! ## Instances of packages -/

/-- The candidates of `Pkg.inst?`: a site of the package and a prefix of the index list. -/
theorem Pkg.mem_instCands {P : Pkg S Imp I} {ĩ : List ℕ} {sp : Option Site × List ℕ} :
    sp ∈ P.siteList.flatMap (fun s => ĩ.inits.map fun pre => (s, pre)) ↔
      sp.1 ∈ P.siteList ∧ sp.2 <+: ĩ := by
  obtain ⟨s, pre⟩ := sp
  simp [List.mem_flatMap, List.mem_inits]

/-- **The environment of an instance of a package**: the instance of `o` at `ĩ` runs at an
environment extending the environment `ι` at which its oracle set was made available at a prefix
`pre` of `ĩ`, by bindings whose index values are the rest of `ĩ`. -/
theorem Pkg.inst?_ext (P : Pkg S Imp I) {av : AvailMap} (o : I.Orc)
    (ĩ : List ℕ) {r : IdxEnv × List (Var × S.Ty) × Body S Imp} (h : P.inst? ρ av o ĩ = some r) :
    ∃ s pre ι Q ι₂, av s pre = some ι ∧ P.oset? s = some Q ∧
      Q.inst? ρ ι o (ĩ.drop pre.length) = some r ∧ r.1 = ι ++ ι₂ ∧ pre ++ ι₂.vals = ĩ := by
  obtain ⟨sp, hsp, hf⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨hs, hpre⟩ := Pkg.mem_instCands.1 hsp
  obtain ⟨ι, hι, hf⟩ := Option.bind_eq_some_iff.1 hf
  obtain ⟨Q, hQ, hf⟩ := Option.bind_eq_some_iff.1 hf
  obtain ⟨ι₂, h₁, h₂⟩ := OSet.inst?_ext ρ Q ι o _ hf
  refine ⟨sp.1, sp.2, ι, Q, ι₂, hι, hQ, hf, h₁, ?_⟩
  rw [h₂]
  obtain ⟨t, rfl⟩ := hpre
  simp

/-- **The index values of an instance of a package** are its index list. -/
theorem Pkg.inst?_vals (P : Pkg S Imp I) {av : AvailMap} (hav : AvailMap.Wf av) (o : I.Orc)
    (ĩ : List ℕ) {r : IdxEnv × List (Var × S.Ty) × Body S Imp} (h : P.inst? ρ av o ĩ = some r) :
    r.1.vals = ĩ := by
  obtain ⟨s, pre, ι, Q, ι₂, hι, -, -, h₁, h₂⟩ := P.inst?_ext ρ o ĩ h
  rw [h₁, IdxEnv.vals, List.map_append, ← IdxEnv.vals, ← IdxEnv.vals, hav s pre ι hι, h₂]

/-- **An oracle of one site at one depth**: the oracle `o` is declared only in the oracle set of
the site `s`, and there only under `d` replications. -/
def Pkg.OrcAt (P : Pkg S Imp I) (o : I.Orc) (s : Site) (d : ℕ) : Prop :=
  ∀ s' ∈ P.siteList, ∀ Q', P.oset? s' = some Q' → ∀ k ∈ Q'.orcDepths o, s' = some s ∧ k = d

/-- **The check of an oracle of one site at one depth.** -/
def Pkg.orcAtB (P : Pkg S Imp I) (o : I.Orc) (s : Site) (d : ℕ) : Bool :=
  P.siteList.all fun s' => match P.oset? s' with
    | some Q' => (Q'.orcDepths o).all fun k => s' == some s && k == d
    | none => true

/-- Soundness of the check of an oracle of one site at one depth. -/
theorem Pkg.orcAt_of_orcAtB (P : Pkg S Imp I) (o : I.Orc) (s : Site) (d : ℕ)
    (h : P.orcAtB o s d = true) : P.OrcAt o s d := by
  intro s' hs' Q' hQ' k hk
  have h' := List.all_eq_true.1 h s' hs'
  rw [hQ'] at h'
  simpa using List.all_eq_true.1 h' k hk

/-- `List.findSome?` of a list whose values are `none` or `some r`, one of them `some r`. -/
theorem List.findSome?_eq_of_forall {α β : Type} {f : α → Option β} {r : β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = none ∨ f a = some r) → (∃ a ∈ l, f a = some r) →
      l.findSome? f = some r
  | [], _, ⟨_, ha, _⟩ => by cases ha
  | a :: l, h, ⟨b, hb, hfb⟩ => by
    rw [List.findSome?_cons]
    rcases h a (by simp) with ha | ha
    · rw [ha]
      rcases List.mem_cons.1 hb with rfl | hb
      · rw [ha] at hfb; cases hfb
      · exact List.findSome?_eq_of_forall (fun a' h' => h a' (by simp [h'])) ⟨b, hb, hfb⟩
    · rw [ha]

/-- **The instances of an oracle of a site under replication.** When `o` is an oracle of the site
`s` only, at the depth `ĩ'.length`, and the oracle set `Q` of `s` was made available at `pre` with
the environment `ι`, the instance of `o` at `pre ++ ĩ'` is the instance of `Q` at `ĩ'` from `ι`. -/
theorem Pkg.inst?_site (P : Pkg S Imp I) {av : AvailMap} {o : I.Orc} {s : Site} {Q : OSet S Imp I}
    {pre ĩ' : List ℕ} {ι : IdxEnv} {r : IdxEnv × List (Var × S.Ty) × Body S Imp}
    (hP : P.OrcAt o s ĩ'.length) (hQ : P.oset? (some s) = some Q) (hav : av (some s) pre = some ι)
    (hr : Q.inst? ρ ι o ĩ' = some r) : P.inst? ρ av o (pre ++ ĩ') = some r := by
  have hs : some s ∈ P.siteList := by
    simp only [Pkg.oset?, Option.map_eq_some_iff] at hQ
    obtain ⟨e, he, -⟩ := hQ
    have he' := List.find?_some he
    simp only [beq_iff_eq] at he'
    simp only [Pkg.siteList, List.mem_cons, reduceCtorEq, List.mem_map, Option.some.injEq,
      false_or]
    exact ⟨e, List.mem_of_find?_eq_some he, he'⟩
  unfold Pkg.inst?
  refine List.findSome?_eq_of_forall (fun sp hsp => ?_) ⟨(some s, pre), ?_, ?_⟩
  · obtain ⟨-, hpre⟩ := Pkg.mem_instCands.1 hsp
    cases hf : (av sp.1 sp.2).bind fun ι => (P.oset? sp.1).bind fun Q =>
        Q.inst? ρ ι o ((pre ++ ĩ').drop sp.2.length) with
    | none => exact Or.inl rfl
    | some r' =>
      right
      obtain ⟨ι', hι', hf⟩ := Option.bind_eq_some_iff.1 hf
      obtain ⟨Q', hQ', hf⟩ := Option.bind_eq_some_iff.1 hf
      obtain ⟨hs', hk⟩ := hP sp.1 (Pkg.mem_instCands.1 hsp).1 Q' hQ' _
        (OSet.length_mem_orcDepths ρ Q' ι' o _ (by rw [hf]; rfl))
      have hlen : sp.2.length = pre.length := by
        simp only [List.length_drop, List.length_append] at hk
        have := hpre.length_le
        simp only [List.length_append] at this
        omega
      have hpre' : sp.2 = pre :=
        (List.prefix_of_prefix_length_le hpre (List.prefix_append pre ĩ') hlen.le).eq_of_length hlen
      obtain ⟨s₁, p₁⟩ := sp
      simp only at hs' hpre' hι' hQ' hf
      subst hs' hpre'
      rw [hav, Option.some.injEq] at hι'
      rw [hQ, Option.some.injEq] at hQ'
      subst hι' hQ'
      rw [List.drop_left] at hf
      rw [hr] at hf
      exact hf.symm ▸ rfl
  · exact Pkg.mem_instCands.2 ⟨hs, List.prefix_append pre ĩ'⟩
  · simp only [hav, Option.bind_some, hQ, List.drop_left, hr]

end CatCrypt.GameLang

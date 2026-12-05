/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.ConfInv
public import CatCryptCore.GameLang.Pass.OverImportsConf

/-!
# Run-once instances over imports: an invariant of the seeds and memories

The system of a package over a keyed game of its imports (`Pkg.sysOver`) runs the activations
`Pkg.actDistK` over seeds `TreeSt`, which record the used instances, and memories.
`Pkg.realizes_sysOver_mapBody_conf` (core `Pass/OverImportsConf.lean`) takes an invariant of seeds
and memories kept by the activations of unused instances before an abort. `Pkg.SeedInv` is the
invariant `Pkg.ConfInv` of the configurations of a game (core `GameLang/ConfInv.lean`) stated at a
seed and a memory, for a package with imports. Its proofs are those of `Pkg.ConfInv`: the fields
are the same, and the frame and safety lemmas of a call (`Pkg.callProg_safe`,
`Prog.run_arr_region`, `Pkg.den_body_inv`) hold at every import signature.

## Main definitions

* `Pkg.SeedInv` — the invariant of the seeds and memories of a package with imports.

## Main results

* `Pkg.seedInv_init` — the initial seed and memory satisfy the invariant.
* `Pkg.actDistK_support_cases` — the outcomes of an activation at an unused instance.
* `Pkg.SeedInv.fresh_inst` — an unused instance found by `Pkg.inst?` has its arguments and
  definitions undefined at its index values.
* `Pkg.seedInv_step_and_le` — an activation keeps the invariant and extends the memory.
* `Pkg.denArrInv_step_over` — an activation keeps the facts over array reads of the sites.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

section SeedInv

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **The invariant of the seeds and memories of a package over its imports.** The fields of
`Pkg.ConfInv` at a seed `s` of the tree of the package and a memory `m`. -/
structure Pkg.SeedInv (P : Pkg S Imp I) (s : TreeSt I) (m : Mem S) : Prop where
  /-- The invariant of the states of the denotation. -/
  den : P.DenInv (s.denSt m)
  /-- Oracle sets are made available at indices with the values they are keyed by. -/
  vals : ∀ t π ι, s.avail t π = some ι → ι.vals = π
  /-- Before the first activation no array is defined. -/
  unstarted : s.started = false → ∀ y w, m.arr y w = none
  /-- A defined array cell is a draw, or was written by a used instance of a declaration defining
  it, at the index values of the instance. -/
  written : ∀ y w, (m.arr y w).isSome → y ∈ P.init.map Prod.fst ∨
    ∃ t d, (t, d) ∈ P.siteDecls ∧ y ∈ (declShape d).1 ∧
      ∃ i, enc.idx d.1 i = w ∧ s.used d.1 i = true ∧ availOn s.avail t w
  /-- An available site was made available by a used instance of a declaration returning to it,
  at the index values of the instance. -/
  siteParentUsed : ∀ t π, (s.avail (some t) π).isSome →
    ∃ u d, (u, d) ∈ P.siteDecls ∧ t ∈ d.2.2.retSites ∧
      ∃ i, enc.idx d.1 i = π ∧ s.used d.1 i = true ∧ availOn s.avail u π
  /-- Two sites with the same only parent are not both available at the same index values. -/
  oneRet : ∀ t t' π p, (s.avail (some t) π).isSome → (s.avail (some t') π).isSome →
    shapeParent P.shapes t = some p → shapeParent P.shapes t' = some p → t = t'

/-- The initial seed and memory satisfy the invariant. -/
theorem Pkg.seedInv_init (P : Pkg S Imp I) : P.SeedInv enc P.treeInit P.initMem where
  den := P.denInv_initSt
  vals t π ι h := by
    simp only [Pkg.treeInit, Pkg.initSt] at h
    split_ifs at h with hc
    cases h
    rw [hc.2]
    rfl
  unstarted _ y w := rfl
  written y w h := by simp [Pkg.initMem] at h
  siteParentUsed t π h := by simp [Pkg.treeInit, Pkg.initSt] at h
  oneRet t t' π p h := by simp [Pkg.treeInit, Pkg.initSt] at h

/-- **The outcomes of an activation at an unused instance before an abort**: the call is
refused, with the seed and the memory kept, or the call program of the instance returns, and the
seed and the memory are those after the call. -/
theorem Pkg.actDistK_support_cases (P : Pkg S Imp I) (K : KeyedGame Imp.Q Imp.A) (k : K.Key)
    (s : TreeSt I) (m : Mem S) (σ : K.State) (a : CvCall I)
    (hsu : (s.stopped || s.used a.1 a.2.1) = false)
    {z : (TreeSt I × Mem S × K.State) × CvOut I}
    (hz : z ∈ (P.actDistK ρ enc K k s m σ a).support) :
    (z.1.1 = s ∧ z.1.2.1 = m) ∨ ∃ ι xs b, ∃ (out : Out S) (s' : HSt S),
      P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b) ∧
      (Prog.run (memH ρ) (P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b) (m, [])).Returns
        (out, s') ∧
      z.1.1 = s.after a ι (out.1.map (enc.res a.1)) out.2 ∧ z.1.2.1 = s'.1 := by
  unfold Pkg.actDistK at hz
  simp only [hsu, Bool.false_eq_true, ↓reduceIte] at hz
  split at hz
  · rename_i ι xs b ιg g hi _
    split_ifs at hz with hok
    · rw [PMF.support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact Or.inr ⟨ι, xs, b, y.1.1, y.1.2, hi,
        OracleAdv.returns_of_mem_support_run _ _ _ _ hy, rfl, rfl⟩
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact Or.inl ⟨rfl, rfl⟩
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl ⟨rfl, rfl⟩

/-- The body of the denotation at the state of a seed and a memory returns the state after a
returning run of the call program of the instance `Pkg.inst?` finds. -/
theorem Pkg.den_body_returns_of_inst (P : Pkg S Imp I) (s : TreeSt I) (m : Mem S)
    (a : CvCall I) {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S Imp} {out : Out S}
    {s' : HSt S} (hi : P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b))
    (hx : (Prog.run (memH ρ) (P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b) (m, [])).Returns
      (out, s')) :
    ((P.den ρ enc).body (s.denSt m) a.1 a.2.1 a.2.2).Returns
      ((s.after a ι (out.1.map (enc.res a.1)) out.2).denSt s'.1, out.1.map (enc.res a.1),
        s'.2.map fun ev => enc.ev ev.1 ev.2) := by
  have he : (s.after a ι (out.1.map (enc.res a.1)) out.2).denSt s'.1 =
      (s.denSt m).after ι out.2 s'.1 := by
    rcases out.2 with _ | st <;> rfl
  rw [he]
  simp only [Pkg.den, TreeSt.denSt, hi]
  exact (OracleAdv.returns_bind_iff _ _ _).2 ⟨(out, s'), hx, (OracleAdv.returns_ret_iff _ _).2 rfl⟩

namespace Pkg.SeedInv

variable {ρ enc} {P : Pkg S Imp I} {s : TreeSt I} {m : Mem S}

/-- **The paths of available declarations.** Each step `(q, x)` of the path of a declaration
whose site is available at a prefix of `w` is a used instance of the declaration at `q`, at a
prefix of `w` at which the site `x` is available. -/
theorem chain (hc : P.SeedInv enc s m) :
    ∀ (n k : ℕ) (w : List ℕ) (a : Option Site × List Var × List Site),
      P.shapes[k]? = some a → availOn s.avail a.1 w →
      ∀ q x, (q, x) ∈ shapePath P.shapes n k →
      ∃ π, π <+: w ∧ (s.avail (some x) π).isSome ∧ shapeParent P.shapes x = some q ∧
        ∃ u d, P.siteDecls[q]? = some (u, d) ∧ ∃ i, enc.idx d.1 i = π ∧ s.used d.1 i = true
  | 0, _, _, _, _, _, _, _, h => by simp [shapePath] at h
  | n + 1, k, w, a, ha, hon, q, x, h => by
    simp only [shapePath, ha] at h
    rcases a with ⟨_ | t, vs, ts⟩
    · simp at h
    · simp only at h hon
      cases hp : shapeParent P.shapes t with
      | none => simp [hp] at h
      | some p =>
        simp only [hp, List.mem_cons, Prod.mk.injEq] at h
        obtain ⟨π, hπ, hav⟩ := hon
        obtain ⟨u, d, hd, ht, i, hi, hu, hon'⟩ := hc.siteParentUsed t π hav
        have hdp := Pkg.siteDecls_parent hp hd ht
        rcases h with ⟨rfl, rfl⟩ | h
        · exact ⟨π, hπ, hav, hp, u, d, hdp, i, hi, hu⟩
        · have hap : P.shapes[p]? = some (u, declShape d) := by
            rw [P.shapes_getElem?, hdp]; rfl
          obtain ⟨π', hπ', h1, h2, h3⟩ := chain hc n p π _ hap hon' q x h
          exact ⟨π', hπ'.trans hπ, h1, h2, h3⟩

/-- **Exclusive declarations are never available together**: two exclusive declarations are not
available at prefixes of the same index values. -/
theorem availExcl (hc : P.SeedInv enc s m) (hpf : enc.IdxPrefixFree) {k l : ℕ}
    (hkl : P.Excl k l) {w : List ℕ} {a b : Option Site × List Var × List Site}
    (ha : P.shapes[k]? = some a) (hb : P.shapes[l]? = some b)
    (hka : availOn s.avail a.1 w) (hlb : availOn s.avail b.1 w) : False := by
  obtain ⟨x, hx, y, hy, e1, e2⟩ := hkl
  obtain ⟨π, hπ, hav, hp, u, d, hd, i, hi, hu⟩ := hc.chain _ k w a ha hka x.1 x.2 hx
  obtain ⟨π', hπ', hav', hp', u', d', hd', i', hi', hu'⟩ := hc.chain _ l w b hb hlb y.1 y.2 hy
  rw [← e1, hd] at hd'
  cases hd'
  have hii : i = i' := hpf.eq_of_prefix (hi ▸ hπ) (hi' ▸ hπ')
  subst hii
  rw [hi] at hi'
  subst hi'
  exact e2 (hc.oneRet _ _ _ _ hav hav' hp (e1 ▸ hp'))

/-- **Fresh instances.** An unused instance of a declaration available at a prefix of its index
values has the arguments and definitions of the declaration undefined at them. -/
theorem fresh (hc : P.SeedInv enc s m) (hP : P.WF) (hpf : enc.IdxPrefixFree) {o : I.Orc}
    {i : I.Idx o} (hu : s.used o i = false) {t : Option Site} {xs : List (Var × S.Ty)}
    {b : Body S Imp} (hd : (t, (o, xs, b)) ∈ P.siteDecls)
    (hon : availOn s.avail t (enc.idx o i)) :
    ∀ y ∈ (declShape (o, xs, b)).1, m.arr y (enc.idx o i) = none := by
  intro y hy
  by_contra hne
  rcases hc.written y _ (Option.ne_none_iff_isSome.1 hne) with
    hi | ⟨s1, d1, hd1, hy1, i1, hi1, hu1, hon1⟩
  · refine hP.initApart (t, declShape (o, xs, b)) ?_ y hy hi
    rw [P.shapes_eq]
    exact List.mem_map_of_mem (f := fun a => (a.1, declShape a.2)) hd
  · by_cases heq : (s1, d1) = (t, (o, xs, b))
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have := hpf.inj hi1
      subst this
      rw [hu] at hu1
      cases hu1
    · obtain ⟨k, hk, ek⟩ := List.mem_iff_getElem.1 hd
      obtain ⟨k1, hk1, ek1⟩ := List.mem_iff_getElem.1 hd1
      have hne : k ≠ k1 := by
        rintro rfl
        exact heq (ek1.symm.trans ek)
      have gk : P.shapes[k]? = some (t, declShape (o, xs, b)) := by
        rw [P.shapes_getElem?, List.getElem?_eq_getElem hk, ek]; rfl
      have gk1 : P.shapes[k1]? = some (s1, declShape d1) := by
        rw [P.shapes_getElem?, List.getElem?_eq_getElem hk1, ek1]; rfl
      have z : ((t, declShape (o, xs, b)), k) ∈ P.shapes.zipIdx :=
        List.mem_zipIdx_iff_getElem?.2 gk
      have z1 : ((s1, declShape d1), k1) ∈ P.shapes.zipIdx := List.mem_zipIdx_iff_getElem?.2 gk1
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hc.availExcl hpf (hP.defsApart _ z _ z1 hlt ⟨y, hy, hy1⟩) gk gk1 hon hon1
      · exact hc.availExcl hpf (hP.defsApart _ z1 _ z hlt ⟨y, hy1, hy⟩) gk1 gk hon1 hon

end Pkg.SeedInv

/-- **Fresh instances, by `Pkg.inst?`.** At a seed and memory of the invariant, an unused
instance found by `Pkg.inst?` has its arguments and definitions undefined at its index values. -/
theorem Pkg.SeedInv.fresh_inst {P : Pkg S Imp I} {s : TreeSt I} {m : Mem S}
    (hc : P.SeedInv enc s m) (hP : P.WF) (hpf : enc.IdxPrefixFree) {o : I.Orc} {i : I.Idx o}
    (hu : s.used o i = false) {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S Imp}
    (h : P.inst? ρ s.avail o (enc.idx o i) = some (ι, xs, b)) :
    ∀ y ∈ xs.map Prod.fst ++ b.defs, m.arr y ι.vals = none := by
  obtain ⟨t, hd, hon, hι⟩ := Pkg.exists_site_of_inst? ρ hc.vals h
  rw [hι]
  exact hc.fresh hP hpf hu hd hon

/-- **An activation keeps the invariant and extends the memory.** Every outcome of an activation
at an unused instance before an abort, from a seed and memory of the invariant, satisfies the
invariant, with a memory extending the one before (`Mem.Le`). The proof of
`Pkg.confInv_step_and_le` over `Pkg.actDistK_support_cases`. -/
theorem Pkg.seedInv_step_and_le {P : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized)
    (henc : enc.ArgsSized P) (hpf : enc.IdxPrefixFree) (K : KeyedGame Imp.Q Imp.A) (k : K.Key)
    {s : TreeSt I} {m : Mem S} (σ : K.State) (a : CvCall I) (hc : P.SeedInv enc s m)
    (hsu : (s.stopped || s.used a.1 a.2.1) = false)
    {z : (TreeSt I × Mem S × K.State) × CvOut I}
    (hz : z ∈ (P.actDistK ρ enc K k s m σ a).support) :
    P.SeedInv enc z.1.1 z.1.2.1 ∧ Mem.Le m z.1.2.1 := by
  rcases P.actDistK_support_cases ρ enc K k s m σ a hsu hz with
    ⟨hs, hm⟩ | ⟨ι, xs, b, out, s', hinst, hx, hs, hm⟩
  · rw [hs, hm]
    exact ⟨hc, fun _ _ _ h => h⟩
  rw [hs, hm]
  have hu : s.used a.1 a.2.1 = false := (Bool.or_eq_false_iff.1 hsu).2
  have hden : P.DenInv ((s.after a ι (out.1.map (enc.res a.1)) out.2).denSt s'.1) :=
    Pkg.den_body_inv ρ hP hImp henc hc.den a.1 a.2.1 a.2.2 _
      (P.den_body_returns_of_inst ρ enc s m a hinst hx)
  obtain ⟨sd, hd, hon, hι⟩ := Pkg.exists_site_of_inst? ρ hc.vals hinst
  have hsafe := Pkg.callProg_safe ρ P s.started ι xs (enc.arg a.1 a.2.2) b (m, [])
  have hframe := Prog.run_arr_region ρ _ _ _ (Prog.Safe.mono (fun _ _ h => h)
    (fun _ _ _ => trivial) _ _ hsafe) hx
  have hrs := Prog.returns_of_safe _ _ hsafe hx
  have hfresh := hc.fresh hP hpf hu hd hon
  have hle : Mem.Le m s'.1 := by
    intro y w v hv
    rcases hframe y w with h | ⟨hy, rfl, hs⟩ | ⟨hy, rfl⟩
    · rw [h]
      exact hv
    · rw [hc.unstarted hs] at hv
      cases hv
    · rw [hι, hfresh y hy] at hv
      cases hv
  have hnew : ∀ t π ι', (s.after a ι (out.1.map (enc.res a.1)) out.2).avail t π = some ι' →
      s.avail t π = some ι' ∨
        (∃ u, out.2 = some u ∧ t = some u ∧ π = ι.vals ∧ ι' = ι) := by
    intro t π ι' h
    rcases ho : out.2 with _ | u
    · simp only [TreeSt.after, ho] at h
      exact Or.inl h
    · simp only [TreeSt.after, ho] at h
      by_cases h1 : t = some u
      · subst h1
        by_cases h2 : π = ι.vals
        · subst h2
          simp only [Function.update_self, Option.some.injEq] at h
          exact Or.inr ⟨u, rfl, rfl, rfl, h.symm⟩
        · simp only [Function.update_self, Function.update_of_ne h2] at h
          exact Or.inl h
      · simp only [Function.update_of_ne h1] at h
        exact Or.inl h
  have hmono : ∀ t π, (s.avail t π).isSome →
      ((s.after a ι (out.1.map (enc.res a.1)) out.2).avail t π).isSome := by
    intro t π h
    rcases ho : out.2 with _ | u
    · simpa [TreeSt.after, ho] using h
    · simp only [TreeSt.after]
      by_cases h1 : t = some u
      · subst h1
        by_cases h2 : π = ι.vals
        · subst h2
          simp
        · simpa [Function.update_of_ne h2] using h
      · simpa [Function.update_of_ne h1] using h
  have honmono : ∀ t w, availOn s.avail t w →
      availOn (s.after a ι (out.1.map (enc.res a.1)) out.2).avail t w := fun t w ⟨π, h1, h2⟩ =>
    ⟨π, h1, hmono t π h2⟩
  have husd : ∀ o' (i' : I.Idx o'), s.used o' i' = true →
      (s.after a ι (out.1.map (enc.res a.1)) out.2).used o' i' = true := by
    intro o' i' h
    simp only [TreeSt.after]
    by_cases ho : o' = a.1
    · subst ho
      by_cases hi : i' = a.2.1
      · subst hi
        simp
      · simp [Function.update_of_ne hi, h]
    · simp [Function.update_of_ne ho, h]
  have husd' : (s.after a ι (out.1.map (enc.res a.1)) out.2).used a.1 a.2.1 = true := by
    simp [TreeSt.after]
  have hnewOld : ∀ t t₂ p, out.2 = some t → (s.avail (some t₂) ι.vals).isSome →
      shapeParent P.shapes t = some p → shapeParent P.shapes t₂ = some p → False := by
    intro t t₂ p ho h2 hp hp2
    obtain ⟨s2, d2, hd2, ht2, i2, hi2, hu2, -⟩ := hc.siteParentUsed t₂ _ h2
    have e1 := Pkg.siteDecls_parent hp hd (hrs t ho)
    have e2 := Pkg.siteDecls_parent hp2 hd2 ht2
    rw [e1, Option.some.injEq] at e2
    cases e2
    have := hpf.inj (hi2.trans hι)
    subst this
    rw [hu] at hu2
    cases hu2
  refine ⟨⟨hden, ?_, ?_, ?_, ?_, ?_⟩, hle⟩
  · intro t π ι' h
    rcases hnew t π ι' h with h | ⟨u, -, -, rfl, rfl⟩
    · exact hc.vals t π ι' h
    · rfl
  · intro h
    simp [TreeSt.after] at h
  · intro y w h
    rcases hframe y w with e | ⟨hy, -, -⟩ | ⟨hy, rfl⟩
    · rw [e] at h
      rcases hc.written y w h with h' | ⟨s1, d1, hd1, hy1, i1, hi1, hu1, hon1⟩
      · exact Or.inl h'
      · exact Or.inr ⟨s1, d1, hd1, hy1, i1, hi1, husd _ _ hu1, honmono _ _ hon1⟩
    · exact Or.inl hy
    · exact Or.inr ⟨sd, (a.1, xs, b), hd, hy, a.2.1, hι.symm, husd', honmono _ _ (hι ▸ hon)⟩
  · intro t π h
    obtain ⟨ι', h'⟩ := Option.isSome_iff_exists.1 h
    rcases hnew _ π ι' h' with h'' | ⟨t', ho, e, rfl, -⟩
    · obtain ⟨s1, d1, hd1, ht1, i1, hi1, hu1, hon1⟩ := hc.siteParentUsed t π (by simp [h''])
      exact ⟨s1, d1, hd1, ht1, i1, hi1, husd _ _ hu1, honmono _ _ hon1⟩
    · cases e
      exact ⟨sd, (a.1, xs, b), hd, hrs t ho, a.2.1, hι.symm, husd', honmono _ _ (hι ▸ hon)⟩
  · intro t t' π p h h' hp hp'
    obtain ⟨ι1, e1⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨ι2, e2⟩ := Option.isSome_iff_exists.1 h'
    rcases hnew _ π ι1 e1 with o1 | ⟨u1, ho1, f1, hπ1, -⟩ <;>
      rcases hnew _ π ι2 e2 with o2 | ⟨u2, ho2, f2, hπ2, -⟩
    · exact hc.oneRet t t' π p (by simp [o1]) (by simp [o2]) hp hp'
    · cases f2
      exact (hnewOld t' t p ho2 (by simp [← hπ2, o1]) hp' hp).elim
    · cases f1
      exact (hnewOld t t' p ho1 (by simp [← hπ1, o2]) hp hp').elim
    · cases f1
      cases f2
      rw [ho1] at ho2
      cases ho2
      rfl

/-- **An activation keeps the facts over array reads of the available sites.**
`Pkg.den_body_arrInv` with the memory extension of `Pkg.seedInv_step_and_le`. -/
theorem Pkg.denArrInv_step_over {P : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized)
    (henc : enc.ArgsSized P) (hpf : enc.IdxPrefixFree) (K : KeyedGame Imp.Q Imp.A) (k : K.Key)
    {s : TreeSt I} {m : Mem S} (σ : K.State) (a : CvCall I) (hc : P.SeedInv enc s m)
    (hA : P.DenArrInv (s.denSt m)) (hsu : (s.stopped || s.used a.1 a.2.1) = false)
    {z : (TreeSt I × Mem S × K.State) × CvOut I}
    (hz : z ∈ (P.actDistK ρ enc K k s m σ a).support) :
    P.DenArrInv (z.1.1.denSt z.1.2.1) := by
  have hle := (Pkg.seedInv_step_and_le ρ enc hP hImp henc hpf K k σ a hc hsu hz).2
  rcases P.actDistK_support_cases ρ enc K k s m σ a hsu hz with
    ⟨hs, hm⟩ | ⟨ι, xs, b, out, s', hinst, hx, hs, hm⟩
  · rw [hs, hm]
    exact hA
  rw [hm] at hle
  rw [hs, hm]
  exact Pkg.den_body_arrInv ρ hP hImp henc hc.den hA a.1 a.2.1 a.2.2 _
    (P.den_body_returns_of_inst ρ enc s m a hinst hx) hle

end SeedInv

end CatCrypt.GameLang

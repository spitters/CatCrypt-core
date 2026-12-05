/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Exact

/-!
# Run-once instances: an invariant over the configurations of a game

The denotation of a package `Pkg.den` (core `GameLang/Denotation.lean`) does not record which
instances have run: an available instance stays available after its call. The system of a game
does (`CvConf.used`, `CvGame.blocked`), as CryptoVerif's semantics does. This module states an
invariant over the configurations of the system of a game, `Pkg.ConfInv`, and proves that every
unblocked call keeps it and extends the memory (`Pkg.confInv_step_and_le`), under an encoding
of indices in which no index list of an oracle is a prefix of another
(`ExportEnc.IdxPrefixFree`, injectivity with the prefix condition).

**The invariant.** Beside the invariant of the states of the denotation (`Pkg.DenInv`) it records:

* `vals` — an oracle set made available at the index values `π` was made available at
  indices whose values are `π`;
* `unstarted` — before the first activation no array is defined;
* `written` — every defined array cell is a draw or was written by a used instance of a
  declaration that defines it, at the index values of the instance, whose oracle set is
  available at a prefix of them;
* `siteParentUsed` — an available site was made available by a used instance of a declaration
  returning to it, at its index values;
* `oneRet` — two sites returned to by the only declaration returning to them are never both
  available at the same index values.

Consequences: an unused available instance has its arguments and definitions undefined at its
index values (`Pkg.ConfInv.fresh`), and two exclusive declarations (`Pkg.Excl`) are never
available at prefixes of the same index values (`Pkg.ConfInv.availExcl`). The proof of the
second follows the paths of the declarations upwards (`Pkg.ConfInv.chain`): each step is a used
instance of the parent at a prefix, and a fork of two paths at one body gives two used instances
of that body at comparable index lists, hence one instance, which returned to one site only.

**Prefix-free indices.** The two used instances of the body at the fork have index lists that are
prefixes of one list. Injectivity of `enc.idx o` identifies them only when the lists have the
same length, which holds for the instances of one declaration but needs the depth of a
declaration in its oracle set; prefix-freeness gives it directly. An encoding whose index lists
have a fixed length per oracle is prefix-free exactly when it is injective.

## Main results

* `Pkg.siteDecls` — the declarations of a package with their sites, in the order of
  `Pkg.shapes` (`Pkg.shapes_eq`).
* `ExportEnc.IdxPrefixFree` — no index list of an oracle is a prefix of another.
* `Pkg.ConfInv`, `Pkg.confInv_init` — the invariant and the initial configuration.
* `Pkg.ConfInv.fresh`, `Pkg.ConfInv.availExcl` — fresh unused instances, exclusive declarations
  never available together.
* `Body.lower_retSites`, `Pkg.callProg_safe` — a call writes the draws or the arguments and
  definitions of its declaration at its index values, and returns to a site of its body.
* `Pkg.confInv_step_and_le`, `Pkg.confInv_step` — every unblocked call keeps the invariant and
  extends the memory (`Mem.Le`).
* `Pkg.ConfInv.fresh_inst` — unused instances found by `Pkg.inst?` are fresh.
* `Pkg.confInv_step_le` — every unblocked call extends the memory.
* `Pkg.denArrInv_step` — every unblocked call keeps the facts over array reads of the available
  sites (`Pkg.DenArrInv`).
* `Pkg.denArrKept` — a well-formed game with sized arguments and prefix-free indices keeps the
  facts over array reads along its system (`Pkg.DenArrKept`, core `Pass/Exact.lean`), the
  hypothesis of the passes that read them.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Declarations with their sites -/

/-- The declarations of a package with the site whose oracle set declares them (`none` for the
initial oracle set), in the order of `Pkg.decls` and `Pkg.shapes`. -/
def Pkg.siteDecls (P : Pkg S Imp I) :
    List (Option Site × (I.Orc × List (Var × S.Ty) × Body S Imp)) :=
  P.oracles.decls.map (fun d => (none, d)) ++
    P.sites.flatMap fun e => e.2.decls.map fun d => (some e.1, d)

/-- The shapes of a package are the shapes of its declarations with their sites. -/
theorem Pkg.shapes_eq (P : Pkg S Imp I) :
    P.shapes = P.siteDecls.map fun a => (a.1, declShape a.2) := by
  simp [Pkg.shapes, Pkg.siteDecls, List.map_flatMap, Function.comp_def]

/-- A declaration of the oracle set of a site is a declaration of the package at that site. -/
theorem Pkg.mem_siteDecls {P : Pkg S Imp I} {s : Option Site} {Q : OSet S Imp I}
    (hQ : P.oset? s = some Q) {d : I.Orc × List (Var × S.Ty) × Body S Imp} (hd : d ∈ Q.decls) :
    (s, d) ∈ P.siteDecls := by
  rcases s with _ | n
  · simp only [Pkg.oset?, Option.some.injEq] at hQ
    subst hQ
    exact List.mem_append_left _ (List.mem_map_of_mem (f := fun d => (none, d)) hd)
  · simp only [Pkg.oset?, Option.map_eq_some_iff] at hQ
    obtain ⟨e, he, rfl⟩ := hQ
    have heq := List.find?_some he
    simp only [beq_iff_eq] at heq
    subst heq
    exact List.mem_append_right _ (List.mem_flatMap.2
      ⟨e, List.mem_of_find?_eq_some he, List.mem_map_of_mem (f := fun d => (some e.1, d)) hd⟩)

/-- The shape at a position of a package is the shape of its declaration there. -/
theorem Pkg.shapes_getElem? (P : Pkg S Imp I) (k : ℕ) :
    P.shapes[k]? = P.siteDecls[k]?.map fun a => (a.1, declShape a.2) := by
  rw [Pkg.shapes_eq, List.getElem?_map]

/-- The only declaration returning to a site is the declaration of every position returning to
it. -/
theorem shapeParent_eq {L : List (Option Site × List Var × List Site)} {t : Site} {p k : ℕ}
    {a : Option Site × List Var × List Site} (hp : shapeParent L t = some p) (ha : L[k]? = some a)
    (ht : t ∈ a.2.2) : k = p := by
  unfold shapeParent at hp
  have hmem : (a, k) ∈ L.zipIdx.filter (fun a => a.1.2.2.contains t) :=
    List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 ha, by simpa using ht⟩
  split at hp
  · rename_i x hx
    rw [hx] at hmem
    cases hp
    simp only [List.mem_singleton] at hmem
    rw [← hmem]
  · cases hp

/-- The declaration at the position of the only declaration returning to a site returns to it. -/
theorem shapeParent_spec {L : List (Option Site × List Var × List Site)} {t : Site} {p : ℕ}
    (hp : shapeParent L t = some p) : ∃ a, L[p]? = some a ∧ t ∈ a.2.2 := by
  unfold shapeParent at hp
  split at hp
  · rename_i x hx
    cases hp
    have hm : x ∈ L.zipIdx.filter (fun a => a.1.2.2.contains t) := by rw [hx]; simp
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hm
    exact ⟨x.1, List.mem_zipIdx_iff_getElem?.1 h1, by simpa using h2⟩
  · cases hp

/-- A declaration with its site returning to a site whose only parent is at position `p` is the
declaration at `p`. -/
theorem Pkg.siteDecls_parent {P : Pkg S Imp I} {t : Site} {p : ℕ}
    (hp : shapeParent P.shapes t = some p) {s : Option Site}
    {d : I.Orc × List (Var × S.Ty) × Body S Imp} (hd : (s, d) ∈ P.siteDecls)
    (ht : t ∈ d.2.2.retSites) : P.siteDecls[p]? = some (s, d) := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 hd
  have hk' : P.siteDecls[k]? = some (s, d) := by rw [List.getElem?_eq_getElem hk, e]
  have : k = p :=
    shapeParent_eq hp (by rw [P.shapes_getElem?, hk']; rfl) (by simpa [declShape] using ht)
  rw [← this, hk']

/-! ## Instances -/

/-- The instance of an oracle in an oracle set: a declaration of the set, at indices extending
the outer ones by the remaining index values. -/
theorem OSet.inst?_decl (ρ : ParamVal) : ∀ (Q : OSet S Imp I) (ιo : IdxEnv) (o : I.Orc)
    (ĩ : List ℕ) (ι : IdxEnv) (xs : List (Var × S.Ty)) (b : Body S Imp),
    Q.inst? ρ ιo o ĩ = some (ι, xs, b) →
    (o, xs, b) ∈ Q.decls ∧ ι.vals = ιo.vals ++ ĩ
  | .nil, _, _, _, _, _, _, h => by simp [OSet.inst?] at h
  | .par Q₁ Q₂, ιo, o, ĩ, ι, xs, b, h => by
    simp only [OSet.inst?] at h
    cases h₁ : Q₁.inst? ρ ιo o ĩ with
    | some v =>
      rw [h₁, Option.some_or] at h
      cases h
      obtain ⟨h1, h2⟩ := OSet.inst?_decl ρ Q₁ ιo o ĩ ι xs b h₁
      exact ⟨by simp [OSet.decls, h1], h2⟩
    | none =>
      rw [h₁, Option.none_or] at h
      obtain ⟨h1, h2⟩ := OSet.inst?_decl ρ Q₂ ιo o ĩ ι xs b h
      exact ⟨by simp [OSet.decls, h1], h2⟩
  | .repl i n Q, ιo, o, [], _, _, _, h => by simp [OSet.inst?] at h
  | .repl i n Q, ιo, o, v :: ĩ, ι, xs, b, h => by
    simp only [OSet.inst?] at h
    split_ifs at h
    obtain ⟨h1, h2⟩ := OSet.inst?_decl ρ Q (ιo ++ [(i, v)]) o ĩ ι xs b h
    exact ⟨by simpa [OSet.decls] using h1, by rw [h2]; simp [IdxEnv.vals]⟩
  | .decl o' xs' b' g, ιo, o, ĩ, ι, xs, b, h => by
    simp only [OSet.inst?] at h
    split_ifs at h with hc
    cases h
    obtain ⟨rfl, rfl⟩ := hc
    exact ⟨by simp [OSet.decls], by simp⟩

/-- The oracle set of the site `s` is available at a prefix of the index values `w`. -/
def availOn (av : AvailMap) (s : Option Site) (w : List ℕ) : Prop :=
  ∃ π, π <+: w ∧ (av s π).isSome

/-- An instance of a package: a declaration at a site available at a prefix of its index values
`ĩ`, at indices whose values are `ĩ` when the availability keeps the index values. -/
theorem Pkg.exists_site_of_inst? (ρ : ParamVal) {P : Pkg S Imp I} {av : AvailMap}
    (hv : ∀ s π ι, av s π = some ι → ι.vals = π) {o : I.Orc} {ĩ : List ℕ} {ι : IdxEnv}
    {xs : List (Var × S.Ty)} {b : Body S Imp} (h : P.inst? ρ av o ĩ = some (ι, xs, b)) :
    ∃ s, (s, (o, xs, b)) ∈ P.siteDecls ∧ availOn av s ĩ ∧ ι.vals = ĩ := by
  unfold Pkg.inst? at h
  obtain ⟨sp, hsp, hf⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hf
  obtain ⟨ι0, hav, Q, hQ, hinst⟩ := hf
  simp only [List.mem_flatMap, List.mem_map, List.mem_inits] at hsp
  obtain ⟨s, -, pre, hpre, rfl⟩ := hsp
  obtain ⟨h1, h2⟩ := OSet.inst?_decl ρ Q ι0 o _ ι xs b hinst
  refine ⟨s, Pkg.mem_siteDecls hQ h1, ⟨pre, hpre, by simp [hav]⟩, ?_⟩
  rw [h2, hv _ _ _ hav]
  obtain ⟨t, rfl⟩ := hpre
  simp

/-! ## Encodings of indices -/

/-- **Prefix-free indices**: an index list of an instance of an oracle is a prefix of another only
when the instances are the same. It implies injectivity of `enc.idx o`. -/
def ExportEnc.IdxPrefixFree (enc : ExportEnc S I) : Prop :=
  ∀ o i i', enc.idx o i <+: enc.idx o i' → i = i'

/-- Prefix-free indices are injective. -/
theorem ExportEnc.IdxPrefixFree.inj {enc : ExportEnc S I} (h : enc.IdxPrefixFree) {o : I.Orc}
    {i i' : I.Idx o} (e : enc.idx o i = enc.idx o i') : i = i' :=
  h o i i' (e ▸ List.prefix_refl _)

/-- Two instances of an oracle whose index lists are prefixes of one list are the same. -/
theorem ExportEnc.IdxPrefixFree.eq_of_prefix {enc : ExportEnc S I} (h : enc.IdxPrefixFree)
    {o : I.Orc} {i i' : I.Idx o} {w : List ℕ} (hi : enc.idx o i <+: w)
    (hi' : enc.idx o i' <+: w) :
    i = i' := by
  rcases le_total (enc.idx o i).length (enc.idx o i').length with hl | hl
  · exact h o i i' (List.prefix_of_prefix_length_le hi hi' hl)
  · exact (h o i' i (List.prefix_of_prefix_length_le hi' hi hl)).symm

/-! ## The invariant -/

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **The invariant of the configurations of the system of a game.** See the module docstring. -/
structure Pkg.ConfInv (G : Game S I) (c : CvConf (G.game ρ enc)) : Prop where
  /-- The invariant of the states of the denotation. -/
  den : G.DenInv c.st.1
  /-- Oracle sets are made available at indices with the values they are keyed by. -/
  vals : ∀ s π ι, c.st.1.avail s π = some ι → ι.vals = π
  /-- Before the first activation no array is defined. -/
  unstarted : c.st.1.started = false → ∀ y w, c.st.1.mem.arr y w = none
  /-- A defined array cell is a draw, or was written by a used instance of a declaration defining
  it, at the index values of the instance. -/
  written : ∀ y w, (c.st.1.mem.arr y w).isSome → y ∈ G.init.map Prod.fst ∨
    ∃ s d, (s, d) ∈ G.siteDecls ∧ y ∈ (declShape d).1 ∧
      ∃ i, enc.idx d.1 i = w ∧ c.used d.1 i = true ∧ availOn c.st.1.avail s w
  /-- An available site was made available by a used instance of a declaration returning to it,
  at the index values of the instance. -/
  siteParentUsed : ∀ t π, (c.st.1.avail (some t) π).isSome →
    ∃ s d, (s, d) ∈ G.siteDecls ∧ t ∈ d.2.2.retSites ∧
      ∃ i, enc.idx d.1 i = π ∧ c.used d.1 i = true ∧ availOn c.st.1.avail s π
  /-- Two sites with the same only parent are not both available at the same index values. -/
  oneRet : ∀ t t' π p, (c.st.1.avail (some t) π).isSome →
    (c.st.1.avail (some t') π).isSome →
    shapeParent G.shapes t = some p → shapeParent G.shapes t' = some p → t = t'

variable {ρ enc}

/-- The initial configuration satisfies the invariant. -/
theorem Pkg.confInv_init (G : Game S I) : G.ConfInv ρ enc (G.game ρ enc).sys.init where
  den := G.denInv_initSt
  vals s π ι h := by
    simp only [CvGame.sys, Pkg.den, Pkg.initSt] at h
    split_ifs at h with hc
    cases h
    rw [hc.2]
    rfl
  unstarted _ y w := rfl
  written y w h := by simp [CvGame.sys, Pkg.den, Pkg.initSt, Pkg.initMem] at h
  siteParentUsed t π h := by simp [CvGame.sys, Pkg.den, Pkg.initSt] at h
  oneRet t t' π p h := by simp [CvGame.sys, Pkg.den, Pkg.initSt] at h

namespace Pkg.ConfInv

variable {G : Game S I} {c : CvConf (G.game ρ enc)}

/-- **The paths of available declarations.** Each step `(q, x)` of the path of a declaration
whose site is available at a prefix of `w` is a used instance of the declaration at `q`, at a
prefix of `w` at which the site `x` is available. -/
theorem chain (hc : G.ConfInv ρ enc c) :
    ∀ (n k : ℕ) (w : List ℕ) (a : Option Site × List Var × List Site),
      G.shapes[k]? = some a → availOn c.st.1.avail a.1 w →
      ∀ q x, (q, x) ∈ shapePath G.shapes n k →
      ∃ π, π <+: w ∧ (c.st.1.avail (some x) π).isSome ∧ shapeParent G.shapes x = some q ∧
        ∃ s d, G.siteDecls[q]? = some (s, d) ∧ ∃ i, enc.idx d.1 i = π ∧ c.used d.1 i = true
  | 0, _, _, _, _, _, _, _, h => by simp [shapePath] at h
  | n + 1, k, w, a, ha, hon, q, x, h => by
    simp only [shapePath, ha] at h
    rcases a with ⟨_ | t, vs, ts⟩
    · simp at h
    · simp only at h hon
      cases hp : shapeParent G.shapes t with
      | none => simp [hp] at h
      | some p =>
        simp only [hp, List.mem_cons, Prod.mk.injEq] at h
        obtain ⟨π, hπ, hav⟩ := hon
        obtain ⟨s, d, hd, ht, i, hi, hu, hon'⟩ := hc.siteParentUsed t π hav
        have hdp := Pkg.siteDecls_parent hp hd ht
        rcases h with ⟨rfl, rfl⟩ | h
        · exact ⟨π, hπ, hav, hp, s, d, hdp, i, hi, hu⟩
        · have hap : G.shapes[p]? = some (s, declShape d) := by
            rw [G.shapes_getElem?, hdp]; rfl
          obtain ⟨π', hπ', h1, h2, h3⟩ := chain hc n p π _ hap hon' q x h
          exact ⟨π', hπ'.trans hπ, h1, h2, h3⟩

/-- **Exclusive declarations are never available together**: two exclusive declarations are not
available at prefixes of the same index values. -/
theorem availExcl (hc : G.ConfInv ρ enc c) (hpf : enc.IdxPrefixFree) {k l : ℕ}
    (hkl : G.Excl k l) {w : List ℕ} {a b : Option Site × List Var × List Site}
    (ha : G.shapes[k]? = some a) (hb : G.shapes[l]? = some b)
    (hka : availOn c.st.1.avail a.1 w) (hlb : availOn c.st.1.avail b.1 w) : False := by
  obtain ⟨x, hx, y, hy, e1, e2⟩ := hkl
  obtain ⟨π, hπ, hav, hp, s, d, hd, i, hi, hu⟩ := hc.chain _ k w a ha hka x.1 x.2 hx
  obtain ⟨π', hπ', hav', hp', s', d', hd', i', hi', hu'⟩ := hc.chain _ l w b hb hlb y.1 y.2 hy
  rw [← e1, hd] at hd'
  cases hd'
  have hii : i = i' := hpf.eq_of_prefix (hi ▸ hπ) (hi' ▸ hπ')
  subst hii
  rw [hi] at hi'
  subst hi'
  exact e2 (hc.oneRet _ _ _ _ hav hav' hp (e1 ▸ hp'))

/-- **Fresh instances.** An unused instance of a declaration available at a prefix of its index
values has the arguments and definitions of the declaration undefined at them. -/
theorem fresh (hc : G.ConfInv ρ enc c) (hP : G.WF) (hpf : enc.IdxPrefixFree) {o : I.Orc}
    {i : I.Idx o} (hu : c.used o i = false) {s : Option Site} {xs : List (Var × S.Ty)}
    {b : Body S (ImpSig.empty S)} (hd : (s, (o, xs, b)) ∈ G.siteDecls)
    (hon : availOn c.st.1.avail s (enc.idx o i)) :
    ∀ y ∈ (declShape (o, xs, b)).1, c.st.1.mem.arr y (enc.idx o i) = none := by
  intro y hy
  by_contra hne
  rcases hc.written y _ (Option.ne_none_iff_isSome.1 hne) with
    hi | ⟨s1, d1, hd1, hy1, i1, hi1, hu1, hon1⟩
  · refine hP.initApart (s, declShape (o, xs, b)) ?_ y hy hi
    rw [G.shapes_eq]
    exact List.mem_map_of_mem (f := fun a => (a.1, declShape a.2)) hd
  · by_cases heq : (s1, d1) = (s, (o, xs, b))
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
      have gk : G.shapes[k]? = some (s, declShape (o, xs, b)) := by
        rw [G.shapes_getElem?, List.getElem?_eq_getElem hk, ek]; rfl
      have gk1 : G.shapes[k1]? = some (s1, declShape d1) := by
        rw [G.shapes_getElem?, List.getElem?_eq_getElem hk1, ek1]; rfl
      have z : ((s, declShape (o, xs, b)), k) ∈ G.shapes.zipIdx :=
        List.mem_zipIdx_iff_getElem?.2 gk
      have z1 : ((s1, declShape d1), k1) ∈ G.shapes.zipIdx := List.mem_zipIdx_iff_getElem?.2 gk1
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hc.availExcl hpf (hP.defsApart _ z _ z1 hlt ⟨y, hy, hy1⟩) gk gk1 hon hon1
      · exact hc.availExcl hpf (hP.defsApart _ z1 _ z hlt ⟨y, hy1, hy⟩) gk1 gk hon1 hon

end Pkg.ConfInv

/-! ## Writes and returns of a call -/

/-- An effect writes arrays only at cells `x[ĩ]` of the region `R`. -/
def CvOp.WritesR (R : Var → List ℕ → Prop) : CvOp S Imp → Prop
  | .write w bs => ∀ b ∈ bs, R b.1 w
  | _ => True

/-- An effect of the memory handler writing only in the region `R` changes arrays only there. -/
theorem memH_arr_region (ρ : ParamVal) {op : CvOp S Imp} {s : HSt S} {r : op.Res × HSt S}
    (hr : (memH ρ op s).Returns r) {R : Var → List ℕ → Prop} (hw : op.WritesR R) :
    ∀ y w, r.2.1.arr y w = s.1.arr y w ∨ R y w := by
  intro y w
  cases op with
  | write ĩ bs =>
    rw [memH_write_eq ρ hr]
    by_cases h : y ∈ bs.map Prod.fst ∧ w = ĩ
    · obtain ⟨hy, rfl⟩ := h
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      exact Or.inr (hw b hb)
    · exact Or.inl (Mem.write_arr_of_not_mem _ _ _ _ _ (by tauto))
  | _ =>
    rw [memH_arr_eq_of_unit ρ (by intros; simp) hr]
    exact Or.inl rfl

/-- A run whose effects write only in the region `R` changes arrays only there. -/
theorem Prog.run_arr_region (ρ : ParamVal) {α : Type} (R : Var → List ℕ → Prop)
    (prog : Prog S Imp α) (s : HSt S)
    (hs : Prog.Safe (memH ρ) (fun op _ => op.WritesR R) (fun _ _ => True) prog s)
    {a : α} {s' : HSt S} (hr : (Prog.run (memH ρ) prog s).Returns (a, s')) :
    ∀ y w, s'.1.arr y w = s.1.arr y w ∨ R y w := by
  induction prog generalizing s with
  | pure x =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((OracleAdv.returns_ret_iff _ _).1 hr)
    exact fun _ _ => Or.inl rfl
  | liftBind op k ih =>
    obtain ⟨r, hr1, hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    intro y w
    rcases ih r.1 r.2 (hs.2 r hr1) hr2 y w with h | h
    · rw [h]
      exact memH_arr_region ρ hr1 hs.1 y w
    · exact Or.inr h

/-- Writes at fixed indices of a set of variables are writes in a region containing them. -/
theorem CvOp.writesR_of_writesIn {ĩ : List ℕ} {X : List Var} {R : Var → List ℕ → Prop}
    (hR : ∀ y ∈ X, R y ĩ) : ∀ op : CvOp S Imp, op.WritesIn ĩ X → op.WritesR R
  | .write _ _, ⟨rfl, h⟩ => fun b hb => hR _ (h b hb)
  | .sample _, _ | .read .., _ | .setCell .., _ | .event .., _ | .matchPat .., _ | .find .., _
  | .insert .., _ | .get .., _ | .call .., _ => trivial

/-- The draws of the variables `l` write them at the empty indices. -/
theorem initFold_writesR (ρ : ParamVal) (R : Var → List ℕ → Prop) :
    ∀ (l : List (Var × S.Ty)), (∀ y ∈ l, R y.1 []) → ∀ s : HSt S,
    Prog.Safe (memH (Imp := Imp) ρ) (fun op _ => op.WritesR R) (fun _ _ => True)
      (initFold l (.pure ())) s
  | [], _, _ => trivial
  | y :: l, hl, _ => ⟨trivial, fun _ _ => ⟨fun b hb => by
      simp only [List.mem_singleton] at hb
      subst hb
      exact hl y (by simp), fun _ _ =>
        initFold_writesR ρ R l (fun z hz => hl z (by simp [hz])) _⟩⟩

mutual

/-- **Returns of a body.** A run of a body ends at a `return` to one of the sites of its returns. -/
theorem Body.lower_retSites (ρ : ParamVal) (ι : IdxEnv) (T : List Site) : ∀ (b : Body S Imp),
    (∀ t ∈ b.retSites, t ∈ T) → ∀ s : HSt S,
    Prog.Safe (memH ρ) (fun _ _ => True) (fun (o : Out S) _ => ∀ t, o.2 = some t → t ∈ T)
      (b.lower ρ ι) s
  | .ret _ n, hT, _ => ⟨trivial, fun _ _ t ht => by
      cases ht
      exact hT _ (by simp [Body.retSites])⟩
  | .yield, _, _ => fun t ht => by cases ht
  | .abort _, _, _ => ⟨trivial, fun _ _ t ht => by cases ht⟩
  | .sample _ _ k, hT, _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      Body.lower_retSites ρ ι T k (fun y hy => hT y (by simp [Body.retSites, hy])) _⟩⟩
  | .assign _ _ k, hT, _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      Body.lower_retSites ρ ι T k (fun y hy => hT y (by simp [Body.retSites, hy])) _⟩⟩
  | .letPat _ _ k₁ k₂, hT, _ => by
    refine ⟨trivial, fun _ _ => ⟨trivial, fun r _ => ?_⟩⟩
    rcases r with ⟨_ | bs, s'⟩
    · exact Body.lower_retSites ρ ι T k₂ (fun y hy => hT y (by simp [Body.retSites, hy])) _
    · exact ⟨trivial, fun _ _ =>
        Body.lower_retSites ρ ι T k₁ (fun y hy => hT y (by simp [Body.retSites, hy])) _⟩
  | .setCell _ _ k, hT, _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      Body.lower_retSites ρ ι T k (fun y hy => hT y (by simp [Body.retSites, hy])) _⟩⟩
  | .ite _ k₁ k₂, hT, _ => by
    refine ⟨trivial, fun r _ => ?_⟩
    dsimp only
    split
    · exact Body.lower_retSites ρ ι T k₁ (fun y hy => hT y (by simp [Body.retSites, hy])) _
    · exact Body.lower_retSites ρ ι T k₂ (fun y hy => hT y (by simp [Body.retSites, hy])) _
  | .find bs k, hT, _ => by
    refine ⟨trivial, fun r _ => ?_⟩
    rcases r with ⟨_ | jv, s'⟩
    · exact Body.lower_retSites ρ ι T k (fun y hy => hT y (by simp [Body.retSites, hy])) _
    · exact ⟨trivial, fun _ _ => Branches.lowerAt_retSites ρ ι T bs
        (fun y hy => hT y (by simp [Body.retSites, hy])) jv.1 _⟩
  | .event _ _ k, hT, _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      Body.lower_retSites ρ ι T k (fun y hy => hT y (by simp [Body.retSites, hy])) _⟩⟩
  | .insert _ _ k, hT, _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      Body.lower_retSites ρ ι T k (fun y hy => hT y (by simp [Body.retSites, hy])) _⟩⟩
  | .get _ _ _ k₁ k₂, hT, _ => by
    refine ⟨trivial, fun r _ => ?_⟩
    rcases r with ⟨_ | bs, s'⟩
    · exact Body.lower_retSites ρ ι T k₂ (fun y hy => hT y (by simp [Body.retSites, hy])) _
    · exact ⟨trivial, fun _ _ =>
        Body.lower_retSites ρ ι T k₁ (fun y hy => hT y (by simp [Body.retSites, hy])) _⟩
  | .call _ _ _ k, hT, _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      Body.lower_retSites ρ ι T k (fun y hy => hT y (by simp [Body.retSites, hy])) _⟩⟩⟩
  | .hybrid _ _ b₁ b₀, hT, _ => by
    simp only [Body.lower]
    split
    · exact Body.lower_retSites ρ ι T b₁ (fun y hy => hT y (by simp [Body.retSites, hy])) _
    · exact Body.lower_retSites ρ ι T b₀ (fun y hy => hT y (by simp [Body.retSites, hy])) _

/-- The returns of the branches of a `find`. -/
theorem Branches.lowerAt_retSites (ρ : ParamVal) (ι : IdxEnv) (T : List Site) :
    ∀ (bs : Branches S Imp), (∀ t ∈ bs.retSites, t ∈ T) → ∀ (j : ℕ) (s : HSt S),
    Prog.Safe (memH ρ) (fun _ _ => True) (fun (o : Out S) _ => ∀ t, o.2 = some t → t ∈ T)
      (Branches.lowerAt ρ ι bs j) s
  | .nil, _, _, _ => fun t ht => by cases ht
  | .cons _ _ _ k _, hT, 0, s =>
    Body.lower_retSites ρ ι T k (fun y hy => hT y (by simp [Branches.retSites, hy])) s
  | .cons _ _ _ _ rest, hT, j + 1, s =>
    Branches.lowerAt_retSites ρ ι T rest (fun y hy => hT y (by simp [Branches.retSites, hy])) j s

end

/-- **The writes and the return of a call.** A call of an instance with indices `ι`, arguments
`xs` and body `b` writes the draws at the empty indices when they have not run, and otherwise
only the arguments and definitions of `b` at the index values of `ι`; it returns to a site of a
return of `b`. -/
theorem Pkg.callProg_safe (ρ : ParamVal) (P : Pkg S Imp I) (started : Bool) (ι : IdxEnv)
    (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S Imp) (s : HSt S) :
    Prog.Safe (memH ρ) (fun op _ => op.WritesR fun y w =>
        (y ∈ P.init.map Prod.fst ∧ w = [] ∧ started = false) ∨
          (y ∈ xs.map Prod.fst ++ b.defs ∧ w = ι.vals))
      (fun (o : Out S) _ => ∀ t, o.2 = some t → t ∈ b.retSites)
      (P.callProg ρ started ι xs vs b) s := by
  unfold Pkg.callProg
  refine Prog.Safe.bind _ _ _ (mid := fun _ _ => True) ?_ fun _ s' _ => ?_
  · cases started
    · exact initFold_writesR ρ _ P.init
        (fun y hy => Or.inl ⟨List.mem_map_of_mem hy, rfl, rfl⟩) s
    · trivial
  · refine ⟨fun bw hbw => Or.inr ⟨List.mem_append_left _ ?_, rfl⟩, fun _ _ => ?_⟩
    · exact (List.of_mem_zip hbw).1
    · refine Prog.Safe.mono (fun _ _ h => (CvOp.writesR_of_writesIn
        (fun y hy => Or.inr ⟨List.mem_append_right _ hy, rfl⟩) _ h.1)) (fun _ _ h => h.2) _ _
        (Prog.Safe.and _ _ (Body.lower_writes ρ ι b.defs b (fun _ h => h) _)
          (Body.lower_retSites ρ ι b.retSites b (fun _ h => h) _))

/-! ## Preservation -/

/-- **Every unblocked call keeps the invariant and extends the memory.** In a well-formed game
with arguments of sufficient length and prefix-free indices, every outcome of an unblocked call
from a configuration satisfying `Pkg.ConfInv` reaches a configuration satisfying it, with a
memory extending the one before (`Mem.Le`). -/
theorem Pkg.confInv_step_and_le {G : Game S I} (hP : G.WF) (henc : enc.ArgsSized G)
    (hpf : enc.IdxPrefixFree) {c : CvConf (G.game ρ enc)} (hc : G.ConfInv ρ enc c)
    (a : CvCall I) (hb : (G.game ρ enc).blocked c a = false)
    {r : (G.game ρ enc).State × CvRet (I.Res a.1) × List I.Ev}
    (hr : r ∈ ((OracleAdv.run (noOracle Unit) ((G.den ρ enc).body c.st.1 a.1 a.2.1 a.2.2)
      c.st.2).map fun x => ((x.1.1, x.2), x.1.2)).support) :
    G.ConfInv ρ enc ((G.game ρ enc).ans c a r).1 ∧
      Mem.Le c.st.1.mem ((G.game ρ enc).ans c a r).1.st.1.mem := by
  obtain ⟨o, i, x⟩ := a
  simp only [CvGame.blocked, Bool.or_eq_false_iff, Bool.not_eq_false'] at hb
  obtain ⟨⟨⟨-, hu⟩, hav⟩, -⟩ := hb
  have hav' : (G.inst? ρ c.st.1.avail o (enc.idx o i)).isSome = true := hav
  obtain ⟨⟨ι, xs, b⟩, hinst⟩ := Option.isSome_iff_exists.1 hav'
  rw [PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  have hret := OracleAdv.returns_of_mem_support_run _ _ _ y hy
  have hret' := hret
  simp only [Pkg.den, hinst] at hret'
  obtain ⟨⟨out, s'⟩, hx, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hret'
  have hy1 := (OracleAdv.returns_ret_iff _ _).1 hr'
  have hst : y.1.1 = c.st.1.after ι out.2 s'.1 := by rw [hy1]
  have hden : G.DenInv y.1.1 :=
    Pkg.den_body_inv ρ hP (fun q => q.elim) henc hc.den o i x y.1 hret
  rw [hst] at hden
  obtain ⟨sd, hd, hon, hι⟩ := Pkg.exists_site_of_inst? ρ hc.vals hinst
  have hsafe := Pkg.callProg_safe ρ G c.st.1.started ι xs (enc.arg o x) b (c.st.1.mem, [])
  have hframe := Prog.run_arr_region ρ _ _ _ (Prog.Safe.mono (fun _ _ h => h)
    (fun _ _ _ => trivial) _ _ hsafe) hx
  have hrs := Prog.returns_of_safe _ _ hsafe hx
  have hfresh := hc.fresh hP hpf hu hd hon
  have hle : Mem.Le c.st.1.mem s'.1 := by
    intro z w v hv
    rcases hframe z w with h | ⟨hz, rfl, hs⟩ | ⟨hz, rfl⟩
    · rw [h]
      exact hv
    · rw [hc.unstarted hs] at hv
      cases hv
    · rw [hι, hfresh z hz] at hv
      cases hv
  -- availability after the call
  have hnew : ∀ s π ι', (c.st.1.after ι out.2 s'.1).avail s π = some ι' →
      c.st.1.avail s π = some ι' ∨
        (∃ t, out.2 = some t ∧ s = some t ∧ π = ι.vals ∧ ι' = ι) := by
    intro s π ι' h
    rcases ho : out.2 with _ | t
    · simp only [DenSt.after, ho] at h
      exact Or.inl h
    · simp only [DenSt.after, ho] at h
      by_cases h1 : s = some t
      · subst h1
        by_cases h2 : π = ι.vals
        · subst h2
          simp only [Function.update_self, Option.some.injEq] at h
          exact Or.inr ⟨t, rfl, rfl, rfl, h.symm⟩
        · simp only [Function.update_self, Function.update_of_ne h2] at h
          exact Or.inl h
      · simp only [Function.update_of_ne h1] at h
        exact Or.inl h
  have hmono : ∀ s π, (c.st.1.avail s π).isSome →
      ((c.st.1.after ι out.2 s'.1).avail s π).isSome := by
    intro s π h
    rcases ho : out.2 with _ | t
    · simpa [DenSt.after, ho] using h
    · simp only [DenSt.after]
      by_cases h1 : s = some t
      · subst h1
        by_cases h2 : π = ι.vals
        · subst h2
          simp
        · simpa [Function.update_of_ne h2] using h
      · simpa [Function.update_of_ne h1] using h
  have honmono : ∀ s w, availOn c.st.1.avail s w →
      availOn (c.st.1.after ι out.2 s'.1).avail s w := fun s w ⟨π, h1, h2⟩ =>
    ⟨π, h1, hmono s π h2⟩
  have husd : ∀ o' (i' : I.Idx o'), c.used o' i' = true →
      Function.update c.used o (Function.update (c.used o) i true) o' i' = true := by
    intro o' i' h
    by_cases ho : o' = o
    · subst ho
      by_cases hi : i' = i
      · subst hi
        simp
      · simp [Function.update_of_ne hi, h]
    · simp [Function.update_of_ne ho, h]
  have husd' : Function.update c.used o (Function.update (c.used o) i true) o i = true := by simp
  have hnewOld : ∀ t t₂ p, out.2 = some t → (c.st.1.avail (some t₂) ι.vals).isSome →
      shapeParent G.shapes t = some p → shapeParent G.shapes t₂ = some p → False := by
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
  simp only [CvGame.ans, CvGame.next]
  rw [hst]
  refine ⟨⟨hden, ?_, ?_, ?_, ?_, ?_⟩, hle⟩
  · intro s π ι' h
    rcases hnew s π ι' h with h | ⟨t, -, -, rfl, rfl⟩
    · exact hc.vals s π ι' h
    · rfl
  · intro h
    simp [DenSt.after] at h
  · intro z w h
    rcases hframe z w with e | ⟨hz, -, -⟩ | ⟨hz, rfl⟩
    · change (s'.1.arr z w).isSome = true at h
      rw [e] at h
      rcases hc.written z w h with h' | ⟨s1, d1, hd1, hz1, i1, hi1, hu1, hon1⟩
      · exact Or.inl h'
      · exact Or.inr ⟨s1, d1, hd1, hz1, i1, hi1, husd _ _ hu1, honmono _ _ hon1⟩
    · exact Or.inl hz
    · exact Or.inr ⟨sd, (o, xs, b), hd, hz, i, hι.symm, husd', honmono _ _ (hι ▸ hon)⟩
  · intro t π h
    obtain ⟨ι', h'⟩ := Option.isSome_iff_exists.1 h
    rcases hnew _ π ι' h' with h'' | ⟨t', ho, e, rfl, -⟩
    · obtain ⟨s1, d1, hd1, ht1, i1, hi1, hu1, hon1⟩ := hc.siteParentUsed t π (by simp [h''])
      exact ⟨s1, d1, hd1, ht1, i1, hi1, husd _ _ hu1, honmono _ _ hon1⟩
    · cases e
      exact ⟨sd, (o, xs, b), hd, hrs t ho, i, hι.symm, husd', honmono _ _ (hι ▸ hon)⟩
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

/-- **Preservation of the invariant.** Every outcome of an unblocked call from a configuration
satisfying `Pkg.ConfInv` reaches a configuration satisfying it. The hypothesis on the outcome is
the support of the body of the game, as `CvGame.realizes_of_map_conf` hands it. -/
theorem Pkg.confInv_step {G : Game S I} (hP : G.WF) (henc : enc.ArgsSized G)
    (hpf : enc.IdxPrefixFree) {c : CvConf (G.game ρ enc)} (hc : G.ConfInv ρ enc c)
    (a : CvCall I) (hb : (G.game ρ enc).blocked c a = false)
    {r : (G.game ρ enc).State × CvRet (I.Res a.1) × List I.Ev}
    (hr : r ∈ ((OracleAdv.run (noOracle Unit) ((G.den ρ enc).body c.st.1 a.1 a.2.1 a.2.2)
      c.st.2).map fun x => ((x.1.1, x.2), x.1.2)).support) :
    G.ConfInv ρ enc ((G.game ρ enc).ans c a r).1 :=
  (Pkg.confInv_step_and_le hP henc hpf hc a hb hr).1

/-- **Fresh instances, by `Pkg.inst?`.** At a configuration satisfying the invariant, every
unused instance found by `Pkg.inst?` has the arguments and definitions of its declaration
undefined at its index values. Kept by every unblocked call through `Pkg.confInv_step`. -/
theorem Pkg.ConfInv.fresh_inst {G : Game S I} {c : CvConf (G.game ρ enc)}
    (hc : G.ConfInv ρ enc c) (hP : G.WF) (hpf : enc.IdxPrefixFree) {o : I.Orc} {i : I.Idx o}
    (hu : c.used o i = false) {ι : IdxEnv} {xs : List (Var × S.Ty)}
    {b : Body S (ImpSig.empty S)}
    (h : G.inst? ρ c.st.1.avail o (enc.idx o i) = some (ι, xs, b)) :
    ∀ y ∈ xs.map Prod.fst ++ b.defs, c.st.1.mem.arr y ι.vals = none := by
  obtain ⟨s, hd, hon, hι⟩ := Pkg.exists_site_of_inst? ρ hc.vals h
  rw [hι]
  exact hc.fresh hP hpf hu hd hon

/-- **Memory monotonicity along the system.** Every outcome of an unblocked call from a
configuration satisfying `Pkg.ConfInv` extends the memory: no defined array cell is redefined. -/
theorem Pkg.confInv_step_le {G : Game S I} (hP : G.WF) (henc : enc.ArgsSized G)
    (hpf : enc.IdxPrefixFree) {c : CvConf (G.game ρ enc)} (hc : G.ConfInv ρ enc c)
    (a : CvCall I) (hb : (G.game ρ enc).blocked c a = false)
    {r : (G.game ρ enc).State × CvRet (I.Res a.1) × List I.Ev}
    (hr : r ∈ ((OracleAdv.run (noOracle Unit) ((G.den ρ enc).body c.st.1 a.1 a.2.1 a.2.2)
      c.st.2).map fun x => ((x.1.1, x.2), x.1.2)).support) :
    Mem.Le c.st.1.mem ((G.game ρ enc).ans c a r).1.st.1.mem :=
  (Pkg.confInv_step_and_le hP henc hpf hc a hb hr).2

/-- **The facts over array reads are kept over configurations.** In a well-formed game with
arguments of sufficient length and prefix-free indices, every outcome of an unblocked call from a
configuration satisfying `Pkg.ConfInv` and `Pkg.DenArrInv` (core `WF.lean`) satisfies
`Pkg.DenArrInv`: the call extends the memory (`Pkg.confInv_step_le`), so the closed facts of the
sites available before it keep holding (`Pkg.den_body_arrInv`). -/
theorem Pkg.denArrInv_step {G : Game S I} (hP : G.WF) (henc : enc.ArgsSized G)
    (hpf : enc.IdxPrefixFree) {c : CvConf (G.game ρ enc)} (hc : G.ConfInv ρ enc c)
    (hA : G.DenArrInv c.st.1) (a : CvCall I) (hb : (G.game ρ enc).blocked c a = false)
    {r : (G.game ρ enc).State × CvRet (I.Res a.1) × List I.Ev}
    (hr : r ∈ ((OracleAdv.run (noOracle Unit) ((G.den ρ enc).body c.st.1 a.1 a.2.1 a.2.2)
      c.st.2).map fun x => ((x.1.1, x.2), x.1.2)).support) :
    G.DenArrInv ((G.game ρ enc).ans c a r).1.st.1 := by
  have hle := Pkg.confInv_step_le hP henc hpf hc a hb hr
  rw [PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  exact Pkg.den_body_arrInv ρ hP (fun q => q.elim) henc hc.den hA a.1 a.2.1 a.2.2 y.1
    (OracleAdv.returns_of_mem_support_run _ _ _ y hy) hle

/-- **The facts over array reads are kept along the system.** A well-formed game whose arguments
are sized and whose encoding has prefix-free index lists satisfies `Pkg.DenArrKept`, with the
invariant `Pkg.ConfInv` together with `Pkg.DenArrInv`. -/
theorem Pkg.denArrKept {G : Game S I} (hP : G.WF) (henc : enc.ArgsSized G)
    (hpf : enc.IdxPrefixFree) : G.DenArrKept ρ enc :=
  ⟨fun c => G.ConfInv ρ enc c ∧ G.DenArrInv c.st.1, ⟨G.confInv_init, G.denArrInv_initSt⟩,
    fun _ hc => hc.2, fun _ a hc hb _ hr =>
      ⟨Pkg.confInv_step hP henc hpf hc.1 a hb hr,
        Pkg.denArrInv_step hP henc hpf hc.1 hc.2 a hb hr⟩⟩

end CatCrypt.GameLang

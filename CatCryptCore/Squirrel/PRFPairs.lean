/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.PRFNames
public import CatCryptCore.Crypto.Constructions.NMACPRF

/-!
# Hashes at pair points and fresh keys

The protocols whose names of symbol `k` occur only in hashes `h₀(⟨u, n[y]⟩, k[i])` of pairs whose
second component is a name of symbol `n`, at points `(i, y)` of a finite set `S`, with `u` any
term, and the protocol `P.split d` in which each such hash is taken under the key `k[ρ (i, y)]`.
Several hashes may share a point, with different first components `u`.

In the random-function world of `prf_rule`, the hash of the query `(i, ⟨a, v⟩)` is the value of a
random function at that query. When no two points of `S` with the same key index and different
nonce indices have equal nonce values, the map `(i, ⟨a, n[y]⟩) ↦ (ρ (i, y), ⟨a, n[y]⟩)` is
injective on the queries of the protocol, for `ρ` injective on `S`, and it extends to an
injective map of all queries. Relabelling the table of the random function along that map
relates the two random-function worlds step by step. The bound is the PRF advantage on each side
plus the probability of a collision of nonce values.

## Main results

* `PairSpot` — the symbols `k` and `n`, the hash `h₀`, the new key index `ρ (i, y)` of a hash
  point and the finite set `S` of hash points.
* `STm.PairPos`, `SqProto.PairPos` — `k` occurs only in hashes `h₀(⟨u, n[y]⟩, k[i])` with
  `(i, y) ∈ S`.
* `STm.split`, `SqProto.split` — every such hash taken under `k[ρ (i, y)]`.
* `STm.sim_prfSim_split`, `SqProto.prog_prfSim_split` — the program of the PRF simulator of the
  split term asks the queries of the program of the PRF simulator of the term, renamed
  along any map that sends `(i, ⟨a, n[y]⟩)` to `(ρ (i, y), ⟨a, n[y]⟩)`.
* `run_rfOracle_mapQuery` — renaming the queries along an injective map relabels the table of
  the lazily sampled random function.
* `SqProto.view_hashToRF` — the random-function world of `prf_rule` is the mixture over the
  valuation of the systems `SqProto.rfKeyed` with that valuation; `SqProto.view_rfKeyed_split`
  — at a valuation and such an injective map, the systems of `P` and `P.split d` have equal views.
* `PairSpot.exists_relabel` — without a collision of nonce values, an injective map of the
  queries with the values above exists.
* `PairSpot.uniform_coll_le` — uniform nonce values collide with probability at most
  `collCard / |Val n|` (from `PMF.uniform_apply_eq_apply`).
* `STm.split_anyOf`, `STm.pairPos_anyOf` — the split and the condition on finite disjunctions.
* `SqProto.indist_hashToRF_split` — the random-function worlds of `P` and `P.split d` are at
  distance at most `collCard / |Val n|`.
* `prf_pairs` — `P` and `P.split d` are equivalent with bound the PRF advantages of `G` against
  `prfRed P d.k enc Z` and `prfRed (P.split d) d.k enc Z` plus `collCard / |Val n|`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.Constructions.NMACPRF (relabel rfOracle_relabel)
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-! ## Hashes at pair points -/

/-- The data of the rule: the key symbol `k`, the nonce symbol `n`, the hash `h₀`, the key index
`ρ (i, y)` of the hash point `(i, y)` after the split, and the finite set `S` of hash points. -/
structure PairSpot (N : NameSig) (F : FunSig N) where
  /-- The key symbol. -/
  k : N.Sym
  /-- The nonce symbol. -/
  n : N.Sym
  /-- The hash. -/
  h₀ : F.Hs
  /-- The key index of a hash point after the split. -/
  ρ : N.Idx k × N.Idx n → N.Idx k
  /-- The hash points. -/
  S : Finset (N.Idx k × N.Idx n)

/-- Renaming the queries of a composition renames the queries of both parts. -/
theorem mapQuery_bind {D D₀ R α β : Type} (c : D → D₀) (t : OracleAdv D R β)
    (f : β → OracleAdv D R α) :
    OracleAdv.mapQuery c (t.bind f) = (OracleAdv.mapQuery c t).bind fun x =>
      OracleAdv.mapQuery c (f x) := by
  induction t with
  | ret b => rfl
  | rand p k ih => simp only [OracleAdv.bind, OracleAdv.mapQuery, ih]
  | query q k ih => simp only [OracleAdv.bind, OracleAdv.mapQuery, ih]

namespace STm

variable {V : Type}

/-- The index `y` when the term is a pair whose second component is the name `n[y]`. -/
def nonceIdx (n : N.Sym) : STm N F V → Option (N.Idx n)
  | pair _ b => b.keyIdx n
  | _ => none

/-- A term with nonce index `y` is a pair with second component `n[y]`. -/
theorem eq_pair_of_nonceIdx {n : N.Sym} {t : STm N F V} {y : N.Idx n}
    (h : t.nonceIdx n = some y) : ∃ a, t = pair a (name n y) := by
  cases t <;> simp only [nonceIdx, reduceCtorEq] at h
  exact ⟨_, by rw [eq_name_of_keyIdx h]⟩

/-- Every hash `h(⟨u, n[y]⟩, k[i])` taken under the key `k[ρ (i, y)]`. -/
def split (d : PairSpot N F) : STm N F V → STm N F V
  | name s i => name s i
  | cst c => cst c
  | bool b => bool b
  | fn f t => fn f (t.split d)
  | hash h t u => hash h (t.split d) (match u.keyIdx d.k, t.nonceIdx d.n with
    | some i, some y => name d.k (d.ρ (i, y))
    | _, _ => u.split d)
  | pair t u => pair (t.split d) (u.split d)
  | fst t => fst (t.split d)
  | snd t => snd (t.split d)
  | ite c t e => ite (c.split d) (t.split d) (e.split d)
  | eq t u => eq (t.split d) (u.split d)
  | input => input
  | var x => var x

/-- The split keeps the name at the root of a term. -/
theorem keyIdx_split (d : PairSpot N F) (s : N.Sym) (t : STm N F V) :
    (t.split d).keyIdx s = t.keyIdx s := by
  cases t <;> rfl

variable [DecidableEq F.Hs]

/-- The symbol `k` occurs only in hashes `h₀(⟨u, n[y]⟩, k[i])` with `(i, y) ∈ S`. -/
def PairPos (d : PairSpot N F) : STm N F V → Bool
  | name s _ => !decide (s = d.k)
  | cst _ => true
  | bool _ => true
  | fn _ t => t.PairPos d
  | hash h t u => t.PairPos d && match u.keyIdx d.k with
    | some i => decide (h = d.h₀) && match t.nonceIdx d.n with
      | some y => decide ((i, y) ∈ d.S)
      | none => false
    | none => u.PairPos d
  | pair t u => t.PairPos d && u.PairPos d
  | fst t => t.PairPos d
  | snd t => t.PairPos d
  | ite c t e => c.PairPos d && t.PairPos d && e.PairPos d
  | eq t u => t.PairPos d && u.PairPos d
  | input => true
  | var _ => true

/-- A term with its key names at pair points has them in key position. -/
theorem keyPos_of_pairPos (d : PairSpot N F) (t : STm N F V) (ht : t.PairPos d = true) :
    t.KeyPos d.k d.h₀ = true := by
  induction t with
  | hash h t u iht ihu =>
    simp only [PairPos, Bool.and_eq_true] at ht
    rcases hu : u.keyIdx d.k with _ | i
    · rw [hu] at ht
      simp [KeyPos, hu, iht ht.1, ihu ht.2]
    · rw [hu] at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      simp [KeyPos, hu, iht ht.1, ht.2.1]
  | _ => simp_all [PairPos, KeyPos]

/-- The split of a term with its key names at pair points has them in key position. -/
theorem keyPos_split (d : PairSpot N F) (t : STm N F V) (ht : t.PairPos d = true) :
    (t.split d).KeyPos d.k d.h₀ = true := by
  induction t with
  | hash h t u iht ihu =>
    simp only [PairPos, Bool.and_eq_true] at ht
    rcases hu : u.keyIdx d.k with _ | i
    · rw [hu] at ht
      simp [split, KeyPos, hu, keyIdx_split, iht ht.1, ihu ht.2]
    · rw [hu] at ht
      rcases hy : t.nonceIdx d.n with _ | y
      · simp [hy] at ht
      · simp only [hy, Bool.and_eq_true, decide_eq_true_eq] at ht
        obtain rfl := eq_name_of_keyIdx hu
        simp [split, KeyPos, hy, keyIdx, iht ht.1, ht.2.1]
  | _ => simp_all [PairPos, KeyPos, split]

/-- **The program of the split term.** For a term with its key names at pair points, the
program of the PRF simulator term of the split term is the program of the PRF simulator term of
the term with its queries renamed along `φ`, for any `φ` that sends `(i, ⟨a, n[y]⟩)` to
`(ρ (i, y), ⟨a, n[y]⟩)` at the hash points. -/
theorem sim_prfSim_split (d : PairSpot N F) {R : Type} (enc : R → SqMsg F) (ν : NameVal N)
    (hist : SqHist F A) (inp : SqMsg F) (env : List (SqMsg F)) (φ : HQuery F d.k → HQuery F d.k)
    (hφ : ∀ p ∈ d.S, ∀ a : SqMsg F,
      φ (p.1, .pair a (.name d.n (ν d.n p.2))) = (d.ρ p, .pair a (.name d.n (ν d.n p.2))))
    (t : STm N F Empty) (ht : t.PairPos d = true) :
    ((t.split d).prfSim (A := A) d.k enc).sim ν hist inp env =
      OracleAdv.mapQuery φ ((t.prfSim (A := A) d.k enc).sim ν hist inp env) := by
  induction t with
  | hash h t u iht ihu =>
    simp only [PairPos, Bool.and_eq_true] at ht
    rcases hu : u.keyIdx d.k with _ | i
    · rw [hu] at ht
      simp [split, prfSim, DTm.sim, hu, keyIdx_split, iht ht.1, ihu ht.2, mapQuery_bind,
        OracleAdv.mapQuery]
    · rw [hu] at ht
      rcases hy : t.nonceIdx d.n with _ | y
      · simp [hy] at ht
      · simp only [hy, Bool.and_eq_true, decide_eq_true_eq] at ht
        obtain rfl := eq_name_of_keyIdx hu
        obtain ⟨a, rfl⟩ := eq_pair_of_nonceIdx hy
        have hs : (pair a (name d.n y)).split d = pair (a.split d) (name d.n y) := rfl
        rw [split, hy, hs]
        simp only [PairPos, Bool.and_eq_true] at ht
        have ha := iht (by simp [PairPos, ht.1.1, ht.1.2])
        rw [hs] at ha
        have hφ' : ∀ a : SqMsg F, φ (i, .pair a (.name d.n (ν d.n y))) =
            (d.ρ (i, y), .pair a (.name d.n (ν d.n y))) := hφ _ ht.2.2
        simp only [prfSim, keyIdx, dite_true, DTm.sim_call_prfIface, DTm.sim,
          OracleAdv.bind_assoc, OracleAdv.bind_ret, mapQuery_bind, OracleAdv.mapQuery, hφ']
        simp only [prfSim, DTm.sim, OracleAdv.bind_ret, mapQuery_bind,
          OracleAdv.mapQuery] at ha
        have hK : ∀ Z : OracleAdv (HQuery F d.k) R (SqMsg F),
            (Z.bind fun x => OracleAdv.query (d.ρ (i, y), .pair x (.name d.n (ν d.n y)))
              fun r => OracleAdv.ret (enc r)) =
            (Z.bind fun m => OracleAdv.ret (.pair m (.name d.n (ν d.n y)))).bind fun x =>
              OracleAdv.query (d.ρ (i, y), x) fun r => OracleAdv.ret (enc r) := fun Z => by
          rw [OracleAdv.bind_assoc]
          rfl
        rw [hK, hK, ha]
  | ite c t e ihc iht ihe =>
    simp only [PairPos, Bool.and_eq_true] at ht
    simp only [split, prfSim, DTm.sim, ihc ht.1.1, iht ht.1.2, ihe ht.2, mapQuery_bind,
      apply_ite]
  | var x => exact x.elim
  | _ => simp_all [split, prfSim, DTm.sim, PairPos, mapQuery_bind, OracleAdv.mapQuery]

end STm

/-- Running the query renaming of `B` along an injective `φ` against the lazily sampled random
function from the relabelled table is running `B` and relabelling the table. -/
theorem run_rfOracle_mapQuery {X R α : Type} [DecidableEq X] [Fintype R] [Nonempty R]
    {φ : X → X} (hφ : Function.Injective φ) (B : OracleAdv X R α) (t : List (X × R)) :
    OracleAdv.run rfOracle (OracleAdv.mapQuery φ B) (relabel φ t) =
      (OracleAdv.run rfOracle B t).map (Prod.map id (relabel φ)) := by
  rw [OracleAdv.run_mapQuery]
  exact (OracleAdv.run_map_state rfOracle (fun s d => rfOracle s (φ d)) (relabel φ)
    (fun s d => rfOracle_relabel hφ s d) B t).symm

namespace SqProto

/-- The protocol with every hash `h(⟨u, n[y]⟩, k[i])` taken under the key `k[ρ (i, y)]`. -/
def split (P : SqProto N F A) (d : PairSpot N F) : SqProto N F A where
  cond a i := (P.cond a i).split d
  out a i := (P.out a i).split d
  dep := P.dep

/-- The symbol `d.k` occurs in `P` only in hashes `h₀(⟨u, n[y]⟩, k[i])` with `(i, y) ∈ S`. -/
def PairPos [DecidableEq F.Hs] (P : SqProto N F A) (d : PairSpot N F) : Prop :=
  ∀ a i, (P.cond a i).PairPos d = true ∧ (P.out a i).PairPos d = true

variable [DecidableEq F.Hs]

/-- A protocol with its key names at pair points has them in key position. -/
theorem keyPos_of_pairPos (P : SqProto N F A) (d : PairSpot N F) (hP : P.PairPos d) :
    P.KeyPos d.k d.h₀ := fun a i =>
  ⟨STm.keyPos_of_pairPos d _ (hP a i).1, STm.keyPos_of_pairPos d _ (hP a i).2⟩

/-- The split of a protocol with its key names at pair points has them in key position. -/
theorem keyPos_split (P : SqProto N F A) (d : PairSpot N F) (hP : P.PairPos d) :
    (P.split d).KeyPos d.k d.h₀ := fun a i =>
  ⟨STm.keyPos_split d _ (hP a i).1, STm.keyPos_split d _ (hP a i).2⟩

/-- One activation of the PRF simulator of the split protocol asks the renamed queries. -/
theorem prog_prfSim_split (P : SqProto N F A) (d : PairSpot N F) (hP : P.PairPos d) {R : Type}
    (enc : R → SqMsg F) (ν : NameVal N) (φ : HQuery F d.k → HQuery F d.k)
    (hφ : ∀ p ∈ d.S, ∀ a : SqMsg F,
      φ (p.1, .pair a (.name d.n (ν d.n p.2))) = (d.ρ p, .pair a (.name d.n (ν d.n p.2))))
    (h : SqHist F A) (e : SqEv F A) :
    ((P.split d).prfSim d.k enc).prog ν h e =
      OracleAdv.mapQuery φ ((P.prfSim d.k enc).prog ν h e) := by
  have hc := STm.sim_prfSim_split d enc ν h e.inp [] φ hφ _ (hP e.act e.ix).1
  have ho := STm.sim_prfSim_split d enc ν h e.inp [] φ hφ _ (hP e.act e.ix).2
  have hen : ((P.split d).prfSim d.k enc).Enabled h e.act e.ix ↔
      (P.prfSim d.k enc).Enabled h e.act e.ix := Iff.rfl
  unfold SimProto.prog
  by_cases he : (P.prfSim d.k enc).Enabled h e.act e.ix
  · simp only [he, hen.2 he, ite_true]
    simp only [mapQuery_bind, apply_ite (OracleAdv.mapQuery φ), OracleAdv.mapQuery]
    simp only [SqProto.prfSim, split, hc, ho]
  · simp only [he, mt hen.1 he, ite_false, OracleAdv.mapQuery]

end SqProto

/-! ## The random-function world at a fixed valuation -/

namespace SqProto

variable {R : Type} [Fintype R] [Nonempty R]

open Classical in
/-- The oracle protocol over the lazily sampled random function, keyed by the valuation of the
names: the state is the history and the table of the random function. -/
noncomputable def rfKeyed (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F) :
    KeyedSys (NameVal N) (SqHist F A × List (HQuery F k × R)) (SqEv F A) (SqOut F) where
  init := ([], [])
  step ν s e := SPComp.bind (sampleFrom (ofPMF (OracleAdv.run rfOracle
    ((P.prfSim k enc).prog ν s.1 e) s.2))) fun x => SPComp.pure ((x.1.1, x.2), x.1.2)
  step₀ s _ := SPComp.pure (s, (false, .empty))
  uses _ _ := true

open Classical in
/-- **The random-function world as a mixture.** The view of `P.hashToRF k enc` is the mixture
over a uniform valuation `ν` of the views of `P.rfKeyed k enc` with the key `ν`. -/
theorem view_hashToRF (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F) {ζ : Type}
    (Z : Strat ζ (SqEv F A) (SqOut F)) :
    view (P.hashToRF k enc) Z =
      SPComp.bind (SPComp.sample (NameVal N)) fun ν => view ((P.rfKeyed k enc).withKey ν) Z := by
  have h1 : view (P.hashToRF k enc) Z =
      view (((P.toOProt k enc).keyed (rfKeyedGame (HQuery F k) R)).withKey ()) Z := by
    rw [hashToRF, OProt.sys, KeyedSys.view_lazy _ _ (fun _ _ _ h => by simp [OProt.keyed] at h),
      sampleFrom_ofPMF_pure, SPComp.pure_bind]
  rw [h1]
  refine (view_eq_of_stepMap ((P.rfKeyed k enc).lazy (PMF.uniformFintype (NameVal N)))
    (((P.toOProt k enc).keyed (rfKeyedGame (HQuery F k) R)).withKey ())
    (fun t => ((t.1, t.2.1), t.2.2)) rfl ?_ Z).symm.trans ?_
  swap
  · rw [KeyedSys.view_lazy _ _ (fun _ _ _ h => by simp [rfKeyed] at h), ofPMF_uniformFintype,
      sampleFrom_uniform]
  rintro ⟨_ | ν, h, t⟩ e
  · simp only [KeyedSys.lazy, KeyedSys.lazyStep, rfKeyed, ite_true, OProt.keyed,
      KeyedSys.withKey, OProt.plugStep, toOProt, SimProto.oprot, simOProt, nameDist,
      OracleAdv.run_rand, OracleAdv.run_bind, OracleAdv.run_ret]
    rw [sampleFrom_ofPMF_bind]
    simp [sampleFrom_ofPMF_bind, sampleFrom_ofPMF_pure, SPComp.map, SPComp.bind_assoc,
      SPComp.pure_bind]
  · simp only [KeyedSys.lazy, KeyedSys.lazyStep, rfKeyed, OProt.keyed, KeyedSys.withKey,
      OProt.plugStep, toOProt, SimProto.oprot, simOProt, OracleAdv.run_bind, OracleAdv.run_ret]
    simp [sampleFrom_ofPMF_bind, sampleFrom_ofPMF_pure, SPComp.map, SPComp.bind_assoc,
      SPComp.pure_bind]

open Classical in
/-- At a valuation `ν` and an injective `φ` with the values of `prog_prfSim_split`, the
random-function systems of `P` and `P.split d` have equal views: the table of the second is the
table of the
first relabelled along `φ`. -/
theorem view_rfKeyed_split [DecidableEq F.Hs] (P : SqProto N F A) (d : PairSpot N F)
    (hP : P.PairPos d) (enc : R → SqMsg F) (ν : NameVal N) (φ : HQuery F d.k → HQuery F d.k)
    (hφi : Function.Injective φ)
    (hφ : ∀ p ∈ d.S, ∀ a : SqMsg F,
      φ (p.1, .pair a (.name d.n (ν d.n p.2))) = (d.ρ p, .pair a (.name d.n (ν d.n p.2))))
    {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)) :
    view ((P.rfKeyed d.k enc).withKey ν) Z = view (((P.split d).rfKeyed d.k enc).withKey ν) Z := by
  refine view_eq_of_stepMap _ _ (fun s => (s.1, relabel φ s.2)) rfl ?_ Z
  rintro ⟨h, t⟩ e
  simp only [KeyedSys.withKey, rfKeyed, P.prog_prfSim_split d hP enc ν φ hφ,
    run_rfOracle_mapQuery hφi]
  rw [sampleFrom_ofPMF_map_bind]
  simp [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

end SqProto

/-! ## Collisions of nonce values -/

open Classical in
/-- Two values of a uniform function at different points are equal with probability `|W|⁻¹`. -/
theorem PMF.uniform_apply_eq_apply {Y W : Type} [Fintype Y] [DecidableEq Y] [Fintype W]
    [Nonempty W] {y y' : Y} (hy : y ≠ y') :
    (PMF.uniformFintype (Y → W)).toOuterMeasure {w | w y = w y'} =
      (Fintype.card W : ℝ≥0∞)⁻¹ := by
  have hs : PMF.uniformFintype (Y → W) = (PMF.uniformFintype (Y → W)).bind fun f =>
      (PMF.uniformFintype W).map fun a => Function.update f y a := by
    have h := PMF.uniform_bind_map_update (R := fun _ : Y => W) y fun _ f => f
    calc PMF.uniformFintype (Y → W)
        = (PMF.uniformFintype (Y → W)).map fun f => f := (PMF.map_id _).symm
      _ = _ := h.symm
      _ = _ := by
        simp only [← PMF.bind_pure_comp, Function.comp_def]
        exact PMF.bind_comm _ _ _
  have hf : ∀ f : Y → W, ((PMF.uniformFintype W).map fun a => Function.update f y a).toOuterMeasure
      {w | w y = w y'} = (Fintype.card W : ℝ≥0∞)⁻¹ := by
    intro f
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : (fun a => Function.update f y a) ⁻¹' {w | w y = w y'} = {f y'} := by
      ext a
      simp [Function.update_of_ne hy.symm]
    rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformFintype_apply]
  rw [hs, PMF.toOuterMeasure_bind_apply]
  simp only [hf, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

namespace PairSpot

variable (d : PairSpot N F)

/-- The ordered pairs of hash points with the same key index and different nonce indices. -/
def collPairs : Finset ((N.Idx d.k × N.Idx d.n) × (N.Idx d.k × N.Idx d.n)) :=
  (d.S ×ˢ d.S).filter fun pq => pq.1.1 = pq.2.1 ∧ pq.1.2 ≠ pq.2.2

/-- The number of ordered pairs of hash points with the same key index and different nonce
indices. -/
def collCard : ℕ := d.collPairs.card

/-- The nonce values `w` collide: two hash points with the same key index and different nonce
indices have equal nonce values. -/
def Coll (w : N.Idx d.n → N.Val d.n) : Prop := ∃ pq ∈ d.collPairs, w pq.1.2 = w pq.2.2

open Classical in
/-- **The union bound.** Uniform nonce values collide with probability at most
`collCard / |Val n|`. -/
theorem uniform_coll_le :
    (PMF.uniformFintype (N.Idx d.n → N.Val d.n)).toOuterMeasure {w | d.Coll w} ≤
      (d.collCard : ℝ≥0∞) * (Fintype.card (N.Val d.n) : ℝ≥0∞)⁻¹ := by
  have hsub : {w | d.Coll w} ⊆
      ⋃ pq ∈ d.collPairs, {w : N.Idx d.n → N.Val d.n | w pq.1.2 = w pq.2.2} := by
    rintro w ⟨pq, hpq, h⟩
    exact Set.mem_biUnion hpq h
  calc _ ≤ _ := MeasureTheory.measure_mono hsub
    _ ≤ ∑ pq ∈ d.collPairs, (PMF.uniformFintype (N.Idx d.n → N.Val d.n)).toOuterMeasure
          {w | w pq.1.2 = w pq.2.2} := MeasureTheory.measure_biUnion_finset_le _ _
    _ = ∑ _pq ∈ d.collPairs, (Fintype.card (N.Val d.n) : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun pq hpq =>
          PMF.uniform_apply_eq_apply (Finset.mem_filter.1 hpq).2.2
    _ = _ := by simp [collCard]

open Classical in
/-- **Relabelling the queries.** Without a collision of the nonce values `w`, an injective map
of the queries sends `(i, ⟨a, n[y]⟩)` to `(ρ (i, y), ⟨a, n[y]⟩)` at every hash point `(i, y)`,
for `ρ` injective on the hash points. -/
theorem exists_relabel (hρ : Set.InjOn d.ρ d.S) {w : N.Idx d.n → N.Val d.n} (hw : ¬ d.Coll w) :
    ∃ φ : HQuery F d.k → HQuery F d.k, Function.Injective φ ∧
      ∀ p ∈ d.S, ∀ a : SqMsg F,
        φ (p.1, .pair a (.name d.n (w p.2))) = (d.ρ p, .pair a (.name d.n (w p.2))) := by
  have hσ : ∀ v : N.Val d.n, ∃ σ : Equiv.Perm (N.Idx d.k),
      ∀ p ∈ d.S, w p.2 = v → σ p.1 = d.ρ p := by
    intro v
    let s : Finset (N.Idx d.k) := (d.S.filter fun p => w p.2 = v).image Prod.fst
    let g : N.Idx d.k → N.Idx d.k := fun i =>
      if h : ∃ y, (i, y) ∈ d.S ∧ w y = v then d.ρ (i, h.choose) else i
    have hg : ∀ p ∈ d.S, w p.2 = v → g p.1 = d.ρ p := by
      intro p hp hv
      have hx : ∃ y, (p.1, y) ∈ d.S ∧ w y = v := ⟨p.2, hp, hv⟩
      have hc := hx.choose_spec
      have hy : hx.choose = p.2 := by
        by_contra hne
        exact hw ⟨((p.1, hx.choose), p),
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hc.1, hp⟩, rfl, hne⟩, hc.2.trans hv.symm⟩
      simp only [g, hx, ↓reduceDIte, hy]
    have hinj : Set.InjOn g s := by
      intro i hi i' hi' hgi
      simp only [s, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter] at hi hi'
      obtain ⟨p, ⟨hp, hv⟩, rfl⟩ := hi
      obtain ⟨p', ⟨hp', hv'⟩, rfl⟩ := hi'
      rw [hg p hp hv, hg p' hp' hv'] at hgi
      rw [hρ hp hp' hgi]
    obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (t := Finset.univ) (by simp)
      (Finset.subset_univ _) hinj
    refine ⟨e.trans (Equiv.subtypeUnivEquiv Finset.mem_univ), fun p hp hv => ?_⟩
    have hps : p.1 ∈ s := Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hp, hv⟩, rfl⟩
    simp [he _ hps, hg p hp hv]
  choose σ hσ using hσ
  let π : SqMsg F → Equiv.Perm (N.Idx d.k) := fun m => match nameValOf d.n m.snd with
    | some v => σ v
    | none => 1
  refine ⟨fun q => (π q.2 q.1, q.2), ?_, fun p hp a => ?_⟩
  · rintro ⟨i, m⟩ ⟨i', m'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    simp [(π m).injective h1]
  · simp [π, Msg.snd, hσ _ p hp rfl]

end PairSpot

/-! ## Finite disjunctions -/

namespace STm

/-- The split commutes with finite disjunctions. -/
theorem split_anyOf {W α : Type} (d : PairSpot N F) (L : List α) (c : α → STm N F W) :
    (STm.anyOf L c).split d = STm.anyOf L fun a => (c a).split d := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [STm.anyOf, List.foldr_cons] at ih ⊢
    simp [split, ih]

/-- A finite disjunction of terms with their keys at pair points has its keys at pair
points. -/
theorem pairPos_anyOf [DecidableEq F.Hs] {W α : Type} (d : PairSpot N F) (L : List α)
    (c : α → STm N F W) (hc : ∀ a ∈ L, (c a).PairPos d = true) :
    (STm.anyOf L c).PairPos d = true := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [STm.anyOf, List.foldr_cons] at ih ⊢
    simp only [PairPos, Bool.and_eq_true]
    grind

end STm

/-! ## The rule -/

namespace SqProto

open Classical in
/-- **The random-function worlds of `P` and of its split.** For `ρ` injective on the hash points,
the random-function worlds of `P` and `P.split d` are at distance at most `collCard / |Val n|`,
the bound on the probability of a collision of nonce values. -/
theorem indist_hashToRF_split [DecidableEq F.Hs] {R : Type} [Fintype R] [Nonempty R]
    (P : SqProto N F A) (d : PairSpot N F) (hP : P.PairPos d) (hρ : Set.InjOn d.ρ d.S)
    (enc : R → SqMsg F) :
    Indist (P.hashToRF d.k enc) ((P.split d).hashToRF d.k enc) fun _ _ =>
      (d.collCard : ℝ≥0∞) * (Fintype.card (N.Val d.n) : ℝ≥0∞)⁻¹ := by
  intro ζ Z
  have h0 : PMF.uniformFintype (NameVal N) =
      (PMF.uniformFintype (N.Idx d.n → N.Val d.n)).bind fun w =>
        (PMF.uniformFintype (NameVal N)).map fun ν => Function.update ν d.n w := by
    conv_lhs => rw [← PMF.map_id (PMF.uniformFintype (NameVal N)),
      NameSpot.uniform_map_eq_bind_update d.n id]
    rfl
  rw [Env.gap, view_hashToRF, view_hashToRF, SPComp.bind_assoc, SPComp.bind_assoc,
    ← sampleFrom_uniform, ← ofPMF_uniformFintype, h0, sampleFrom_ofPMF_bind, SPComp.bind_assoc,
    SPComp.bind_assoc]
  refine (absDiff_prTrue_bind_le_bind _ _ _ (fun w => SPComp.pure (decide (d.Coll w))) Z.heap
    fun w h => ?_).trans ?_
  · by_cases hw : d.Coll w
    · simp only [hw, decide_true, prTrue_pure, ite_true]
      exact max_le (tsub_le_self.trans (prTrue_le_one _ _))
        (tsub_le_self.trans (prTrue_le_one _ _))
    · obtain ⟨φ, hφi, hφ⟩ := d.exists_relabel hρ hw
      have hv : ∀ ν : NameVal N,
          view ((P.rfKeyed d.k enc).withKey (Function.update ν d.n w)) Z.input =
            view (((P.split d).rfKeyed d.k enc).withKey (Function.update ν d.n w)) Z.input :=
        fun ν => P.view_rfKeyed_split d hP enc _ φ hφi (by simpa using hφ) Z.input
      rw [sampleFrom_ofPMF_map_bind, sampleFrom_ofPMF_map_bind]
      simp only [hv, absDiff_self]
      exact bot_le
  · refine le_trans (le_of_eq ?_) d.uniform_coll_le
    rw [prTrue_bind_sampleFrom, PMF.toOuterMeasure_apply]
    refine tsum_congr fun w => ?_
    by_cases hw : d.Coll w <;> simp [prTrue_pure, ofPMF_apply_some, hw, Set.indicator]

end SqProto

open Classical in
/-- **Hashes at pair points under fresh keys.** If the key symbol `d.k` occurs in `P` only in
hashes `h₀(⟨u, n[y]⟩, k[i])` at the hash points `(i, y) ∈ d.S`, with
`h₀(m, k[κ i]) = enc (G κ (i, m))`, and `ρ` is injective on the hash points, then `P` and the
protocol `P.split d`, in which each such hash is taken under the key `k[ρ (i, y)]`, are
equivalent with bound, at the environment `Z`, the PRF advantages of `G` against
`prfRed P d.k enc Z` and against `prfRed (P.split d) d.k enc Z` plus `collCard / |Val n|`, the
bound on the probability that two hash points with the same key index and different nonce
indices have equal nonce values. -/
theorem prf_pairs [DecidableEq F.Hs] {R : Type} [Fintype R] [Nonempty R] (P : SqProto N F A)
    (d : PairSpot N F) (hP : P.PairPos d) (hρ : Set.InjOn d.ρ d.S) (enc : R → SqMsg F)
    (G : (N.Idx d.k → N.Val d.k) → HQuery F d.k → R)
    (hG : ∀ κ i m, F.hash d.h₀ m (.name d.k (κ i)) = enc (G κ (i, m))) :
    Indist P.sys (P.split d).sys fun _ Z =>
      PRF_q_Advantage G (prfRed P d.k enc Z) +
        (d.collCard : ℝ≥0∞) * (Fintype.card (N.Val d.n) : ℝ≥0∞)⁻¹ +
        PRF_q_Advantage G (prfRed (P.split d) d.k enc Z) :=
  prf_rule_both P (P.split d) d.k d.h₀ (P.keyPos_of_pairPos d hP) (P.keyPos_split d hP) enc G
    hG _ (P.indist_hashToRF_split d hP hρ enc)

end CatCrypt.Crypto.SquirrelLogic

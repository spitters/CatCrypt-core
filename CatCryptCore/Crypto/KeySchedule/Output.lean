/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.Node
public import CatCryptCore.Crypto.OracleFlagCount
public import CatCryptCore.ForMathlib.PMFMapBool

/-!
# The output node of the key-schedule game: pattern `F` at the output names

The step from pattern `D` to pattern `F` at the output names of a key-derivation graph, after
every derived name is idealised (Brzuska, Delignat-Lavaud, Egger, Fournet, Kohbrok, Kohlweiss,
IACR ePrint 2021/467, "BDEFKK", Lemma D.7, second term, and Lemma E.9, Inequality (13)). The two
games differ when a log of an output name holds two keys with one value of which one is honest.
Two honest keys are two samples; an honest and a dishonest key are a sample and a derivation
under a dishonest parent key, that is, a pre-image of a sample under the derivation function.

The bound is the advantage of an explicit finder in the pre-image game of the derivation
functions at sampled targets (`preAdv`), and a collision term of the sampler.

## Main definitions

* `tgtOracle`, `preAdv` — the pre-image game at sampled targets.
* `feed` — an adversary against an oracle that draws one sample per query, as an adversary of
  the target oracle.
* `tgtOr`, `outFeedO` — the oracle of the modular game of no name at a sample of the honest keys
  of the output names.
* `OHon`, `ODis` — the invariants of the runs: a logged honest key of an output name is a
  sample, and a logged dishonest key of an output name is the derivation of a key in a table.
* `outPres`, `outPreRed` — the inputs of the pairs found in a state, and the pre-image finder of
  the output node.

## Main results

* `run_map_le_flagWhen` — the probability of an event of the final state is at most the
  probability of the flag of the calls that make it true.
* `modG_oracle_eq_feed` — a query of the modular game samples from `u` at most once.
* `odis_run`, `outHD_feed_support` — the invariants hold at the end of every run, and a pair of
  an honest and a dishonest key with one value is a pre-image of a target.
* `out_step_le_bad`, `outHH_le`, `outHD_le_pre` — the bad event of the step, its two honest
  keys and its honest and dishonest key.
* `out_node_le` — the output node.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Crypto.OracleAdv (AllQ)

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.Assumptions (HashScheme)
open CatCrypt.Crypto.CryptoVerifLogic (collProb map_apply_le_collProb)
open CatCrypt.Crypto.TLS.KeySchedule (Pat patAct map_le_map_fun map_le_map_of)
open scoped ENNReal

/-! ## The pre-image game at sampled targets -/

section Pre

variable {X Y V S D R α Z' : Type}

/-- **The target oracle**: each query samples a target from `u` and records it. -/
noncomputable def tgtOracle (u : PMF Y) : List Y → Unit → PMF (Y × List Y) :=
  fun l _ => u.map fun v => (v, v :: l)

/-- **The pre-image advantage at sampled targets**: the probability that the adversary, which
obtains targets sampled from `u` one per query, outputs an input whose value under `f` is one
of its targets. -/
noncomputable def preAdv [DecidableEq Y] (u : PMF Y) (f : X → Y) (A : OracleAdv Unit Y X) :
    ℝ≥0∞ :=
  ((OracleAdv.run (tgtOracle u) A []).map fun z => decide (f z.1 ∈ z.2)) true

/-- **An adversary against a family of oracles indexed by a sample, as an adversary of the
target oracle**: at each query it asks for a target `v`, samples the answer of the oracle `O v`
and continues; it returns the output with the final state. -/
def feed (O : V → S → D → PMF (R × S)) : OracleAdv D R α → S → OracleAdv Unit V (α × S)
  | .ret a, s => .ret (a, s)
  | .rand p k, s => .rand p fun b => feed O (k b) s
  | .query d k, s => .query () fun v => .rand (O v s d) fun z => feed O (k z.1) z.2

/-- **The run of `feed O X` against the target oracle** is the run of `X` against the oracle
that samples `v` from `u`, answers by `O v` and records `v`. -/
theorem run_feed (u : PMF V) (O : V → S → D → PMF (R × S)) (X : OracleAdv D R α) (s : S)
    (l : List V) :
    (OracleAdv.run (tgtOracle u) (feed O X s) l).map (fun z => (z.1.1, (z.1.2, z.2))) =
      OracleAdv.run (fun (sl : S × List V) d =>
        u.bind fun v => (O v sl.1 d).map fun z => (z.1, (z.2, v :: sl.2))) X (s, l) := by
  induction X generalizing s l with
  | ret a => simp [feed, PMF.pure_map]
  | rand p k ih => simp only [feed, OracleAdv.run_rand, PMF.map_bind, ih]
  | query d k ih =>
    simp only [feed, OracleAdv.run_query, OracleAdv.run_rand, tgtOracle, PMF.bind_map,
      PMF.map_bind, PMF.bind_bind, Function.comp_def, ih]

/-- The run of `feed O X` against the target oracle forgets the recorded targets: it is the run
of `X` against the oracle that samples `v` from `u` and answers by `O v`. -/
theorem run_feed_proj (u : PMF V) (O : V → S → D → PMF (R × S)) (X : OracleAdv D R α) (s : S)
    (l : List V) :
    (OracleAdv.run (tgtOracle u) (feed O X s) l).map (fun z => (z.1.1, z.1.2)) =
      OracleAdv.run (fun s d => u.bind fun v => O v s d) X s := by
  induction X generalizing s l with
  | ret a => simp [feed, PMF.pure_map]
  | rand p k ih => simp only [feed, OracleAdv.run_rand, PMF.map_bind, ih]
  | query d k ih =>
    simp only [feed, OracleAdv.run_query, OracleAdv.run_rand, tgtOracle, PMF.bind_map,
      PMF.map_bind, PMF.bind_bind, Function.comp_def, ih]

/-- An invariant of the state and the recorded targets that each call of the oracle at a target
keeps holds at the end of every run of `feed O X` against the target oracle. -/
theorem run_feed_inv (u : PMF V) (O : V → S → D → PMF (R × S)) (Inv : S → List V → Prop)
    (hO : ∀ v s l d, Inv s l → ∀ x ∈ (O v s d).support, Inv x.2 (v :: l))
    (X : OracleAdv D R α) (s : S) (l : List V) (h : Inv s l) :
    ∀ z ∈ (OracleAdv.run (tgtOracle u) (feed O X s) l).support, Inv z.1.2 z.2 := by
  induction X generalizing s l with
  | ret a =>
    intro z hz
    simp only [feed, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact h
  | rand p k ih =>
    intro z hz
    simp only [feed, OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨b, -, hb⟩ := hz
    exact ih b s l h z hb
  | query d k ih =>
    intro z hz
    simp only [feed, OracleAdv.run_query, OracleAdv.run_rand, tgtOracle,
      PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hz
    obtain ⟨x, ⟨v, -, rfl⟩, y, hy, hz⟩ := hz
    exact ih y.1 y.2 (v :: l) (hO v s l d h y hy) z hz

/-- The probability of `true` under a map of a mixture is at most a bound of every component. -/
theorem bind_map_true_le {K : Type} (p : PMF K) (Q : K → PMF Z') (F : Z' → Bool) (c : ℝ≥0∞)
    (h : ∀ k, ((Q k).map F) true ≤ c) : ((p.bind Q).map F) true ≤ c := by
  rw [PMF.map_bind, PMF.bind_apply]
  calc ∑' k, p k * ((Q k).map F) true ≤ ∑' k, p k * c :=
        tsum_le_tsum fun k => by gcongr; exact h k
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The probability of an event under a map is at most that of a set containing its
preimage. -/
theorem toOuterMeasure_map_le (p : PMF Y) (F : Y → Z') (E : Set Z') (T : Set Y)
    (h : ∀ a, F a ∈ E → a ∈ T) : (p.map F).toOuterMeasure E ≤ p.toOuterMeasure T := by
  rw [PMF.toOuterMeasure_map_apply]
  exact PMF.toOuterMeasure_mono _ fun a ha => h a ha.1

/-- A list of values has probability at most its length times the collision probability. -/
theorem toOuterMeasure_mem_list_le (u : PMF Y) (L : List Y) :
    u.toOuterMeasure {x | x ∈ L} ≤ L.length * collProb u id := by
  induction L with
  | nil => simp
  | cons b L ih =>
    have hsub : {x | x ∈ b :: L} ⊆ {b} ∪ {x | x ∈ L} := by
      intro x hx
      simpa using hx
    refine (MeasureTheory.measure_mono hsub).trans
      ((MeasureTheory.measure_union_le _ _).trans ?_)
    have hb : u.toOuterMeasure {b} ≤ collProb u id := by
      rw [PMF.toOuterMeasure_apply_singleton]
      simpa [PMF.map_id] using map_apply_le_collProb u id b
    calc _ ≤ collProb u id + L.length * collProb u id := add_le_add hb ih
      _ = _ := by simp only [List.length_cons]; push_cast; ring

end Pre

/-! ## The flag of a final-state event -/

section Flag

variable {D R α σ : Type}

/-- **The probability of an event of the final state is at most the probability of the flag**
that marks the calls which make the event true from a state where it is false, for a run started
in a state without the event. -/
theorem run_map_le_flagWhen (O : σ → D → PMF (R × σ)) (P : σ → Bool) (A : OracleAdv D R α)
    (s : σ) (hs : P s = false) :
    ((OracleAdv.run O A s).map fun y => P y.2) true ≤
      (OracleAdv.run (OracleAdv.flagWhen (fun t _ x => P t = false ∧ P x.2 = true) O) A
        (s, false)).toOuterMeasure {y | y.2.2 = true} := by
  rw [← OracleAdv.run_flagWhen_map (fun t _ x => P t = false ∧ P x.2 = true) O A s false,
    PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hinv := OracleAdv.run_support_inv
    (OracleAdv.flagWhen (fun t _ x => P t = false ∧ P x.2 = true) O)
    (fun t : σ × Bool => P t.1 = true → t.2 = true) (fun t d x ht hx => by
      simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
      obtain ⟨x₀, -, rfl⟩ := hx
      intro hP
      dsimp only at hP ⊢
      rcases Bool.eq_false_or_eq_true (P t.1) with h1 | h1
      · simp [ht h1]
      · simp [h1, hP]) A (s, false) (by simp [hs])
  refine PMF.toOuterMeasure_mono _ ?_
  rintro y ⟨hy, hsup⟩
  simp only [Set.mem_preimage, Function.comp_apply, Prod.map, Set.mem_singleton_iff] at hy
  exact hinv y hsup hy

end Flag

variable {N L SH SQ SA W A Hs Sec : Type}

/-! ## Two keys with one value in a log -/

section Dup

variable [DecidableEq Sec]

/-- A log holds two entries with one value of which one is honest. -/
def dupH : List (GH N SH A × Sec × Bool) → Bool
  | [] => false
  | e :: l => (l.any fun e' => (e.2.2 || e'.2.2) && decide (e'.2.1 = e.2.1)) || dupH l

/-- A log holds two honest entries with one value. -/
def dupHH : List (GH N SH A × Sec × Bool) → Bool
  | [] => false
  | e :: l => (l.any fun e' => (e.2.2 && e'.2.2) && decide (e'.2.1 = e.2.1)) || dupHH l

/-- A log holds an honest and a dishonest entry with one value. -/
def dupHD : List (GH N SH A × Sec × Bool) → Bool
  | [] => false
  | e :: l => (l.any fun e' => (e.2.2 != e'.2.2) && decide (e'.2.1 = e.2.1)) || dupHD l

/-- Two entries with one value of which one is honest are two honest entries, or an honest and
a dishonest entry. -/
theorem dupH_split (l : List (GH N SH A × Sec × Bool)) (h : dupH l = true) :
    dupHH l = true ∨ dupHD l = true := by
  induction l with
  | nil => simp [dupH] at h
  | cons e l ih => grind [dupH, dupHH, dupHD, List.any_eq_true]

/-- An entry appended to a log adds a pair with one value of which one is honest exactly when
the log holds an entry with its value of which it or the entry is honest. -/
theorem dupH_append (l : List (GH N SH A × Sec × Bool)) (e : GH N SH A × Sec × Bool) :
    dupH (l ++ [e]) =
      (dupH l || l.any fun e' => (e.2.2 || e'.2.2) && decide (e'.2.1 = e.2.1)) := by
  induction l with
  | nil => simp [dupH]
  | cons a l ih =>
    simp only [List.cons_append, dupH, ih, List.any_append, List.any_cons, List.any_nil]
    grind

/-- An entry appended to a log adds two honest entries with one value exactly when it is honest
and the log holds an honest entry with its value. -/
theorem dupHH_append (l : List (GH N SH A × Sec × Bool)) (e : GH N SH A × Sec × Bool) :
    dupHH (l ++ [e]) =
      (dupHH l || (e.2.2 && l.any fun e' => e'.2.2 && decide (e'.2.1 = e.2.1))) := by
  induction l with
  | nil => simp [dupHH]
  | cons a l ih =>
    simp only [List.cons_append, dupHH, ih, List.any_append, List.any_cons, List.any_nil]
    grind

/-- A log with an honest and a dishonest entry with one value holds such a pair. -/
theorem dupHD_spec (l : List (GH N SH A × Sec × Bool)) (h : dupHD l = true) :
    ∃ e ∈ l, ∃ e' ∈ l, e.2.2 = false ∧ e'.2.2 = true ∧ e'.2.1 = e.2.1 := by
  induction l with
  | nil => simp [dupHD] at h
  | cons a l ih =>
    simp only [dupHD, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at h
    rcases h with ⟨e', he', hne, hv⟩ | h
    · cases ha : a.2.2
      · refine ⟨a, List.mem_cons_self, e', List.mem_cons_of_mem _ he', ha, ?_, hv⟩
        cases he : e'.2.2 <;> simp_all
      · refine ⟨e', List.mem_cons_of_mem _ he', a, List.mem_cons_self, ?_, ha, hv.symm⟩
        cases he : e'.2.2 <;> simp_all
    · obtain ⟨e, he, e', he', h1, h2, h3⟩ := ih h
      exact ⟨e, List.mem_cons_of_mem _ he, e', List.mem_cons_of_mem _ he', h1, h2, h3⟩

end Dup

variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec]

/-! ## Steps of a key package at patterns `D` and `F` -/

section KeyStep

omit [DecidableEq N] [DecidableEq SH] [DecidableEq A] in
/-- A logged key with the value `k` has the honesty that `logHonP` reports. -/
theorem logHonP_some (l : List (GH N SH A × Sec × Bool)) (k : Sec) (hon' : Bool)
    (h : logHonP l k = some hon') : ∃ e ∈ l, e.2.1 = k ∧ e.2.2 = hon' := by
  unfold logHonP at h
  split_ifs at h with h1 h2
  · obtain ⟨e, he, hk⟩ := List.any_eq_true.1 h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hk
    cases h
    exact ⟨e, he, hk.1, hk.2⟩
  · obtain ⟨e, he, hk⟩ := List.any_eq_true.1 h2
    simp only [decide_eq_true_eq] at hk
    cases h
    refine ⟨e, he, hk, ?_⟩
    cases hh : e.2.2
    · exact absurd (List.any_eq_true.2 ⟨e, he, by simp [hk, hh]⟩) h1
    · rfl

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] in
/-- **Patterns `D` and `F` register alike** unless the registration at `D` logs two keys with
one value of which one is honest. -/
theorem regK_D_F (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (hon : Bool) (k : Sec) :
    regK (SA := SA) .D σ h hon k = regK .F σ h hon k ∨
      dupH (regK (SA := SA) .D σ h hon k).2.log = true := by
  unfold regK
  rcases hl : logHonP σ.log k with _ | hon'
  · exact Or.inl rfl
  · obtain ⟨e, he, hk, hh⟩ := logHonP_some σ.log k hon' hl
    cases hon <;> cases hon'
    · exact Or.inl rfl
    · refine Or.inr ?_
      simp only [patAct, Bool.not_true, Bool.not_false, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]
      rw [dupH_append]
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨e, he, by simp [hh], hk⟩
    · refine Or.inr ?_
      simp only [patAct, Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte]
      rw [dupH_append]
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨e, he, by simp, hk⟩
    · refine Or.inr ?_
      simp only [patAct, Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      rw [dupH_append]
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨e, he, by simp, hk⟩

/-- **A step at pattern `D` gives at most the mass of the step at pattern `F`** to every
outcome whose log holds no two keys with one value of which one is honest. -/
theorem keyStep_D_le_F (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (y : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec) (hy : dupH y.2.log = false) :
    keyStep u f dom ideal evl .D σ q y ≤ keyStep u f dom ideal evl .F σ q y := by
  cases q with
  | set h hon k =>
    simp only [keyStep]
    rcases ht : σ.tab h with _ | x
    · exact map_le_map_fun _ _ _ (fun y => dupH y.2.log = false) (fun x hx =>
        ((regK_D_F (SA := SA) σ h hon x).resolve_right (by simp [hx])).symm) y hy
    · exact le_rfl
  | _ => exact le_rfl

/-- The lazily keyed step of a key package is its step. -/
theorem lazyStep_keyPkg (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (z : Option (GH N SH A × Sec)) (ideal evl : Bool) (p : Pat)
    (s : Option Unit × KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec) :
    lazyStep (keyPkg (SQ := SQ) (SA := SA) u f dom z ideal evl p) s q =
      (keyStep u f dom ideal evl p s.2 q).map fun r => (r.1, (some (), r.2)) := by
  obtain ⟨o, σ⟩ := s
  cases o <;> simp [lazyStep, keyPkg, PMF.pure_bind]

/-- **A step of a key package samples from `u` at most once.** -/
theorem keyStep_eq_bind (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec) :
    keyStep (SA := SA) u f dom ideal evl p σ q =
      u.bind fun v => keyStep (PMF.pure v) f dom ideal evl p σ q := by
  cases q with
  | set h hon k =>
    rcases ht : σ.tab h with _ | x
    · cases hb : ideal && hon
      · simp [keyStep, ht, hb]
      · simp only [keyStep, ht, hb, ↓reduceIte, PMF.pure_map]
        exact (PMF.bind_pure_comp _ _).symm
    · simp [keyStep, ht]
  | eval h x =>
    rcases ht : σ.tab h with _ | y
    · simp [keyStep, ht]
    · by_cases hd : dom x = true
      · cases he : evl && y.2
        · simp [keyStep, ht, hd, he]
        · rcases hr : σ.rf (h, x) with _ | v
          · simp only [keyStep, ht, hd, he, hr, ↓reduceIte, PMF.pure_map]
            exact (PMF.bind_pure_comp _ _).symm
          · simp [keyStep, ht, hd, he, hr]
      · simp [keyStep, ht, hd]
  | get h =>
    rcases ht : σ.tab h with _ | y <;> simp [keyStep, ht]
  | has h =>
    rcases ht : σ.tab h with _ | y <;> simp [keyStep, ht]
  | _ => simp [keyStep]

/-- **Two honest keys with one value after a step with sampled honest keys** have probability at
most the length of the log times the collision probability of the sampler. -/
theorem keyStep_dupHH_le (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal : Bool) (hid : ideal = true) (evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec)
    (q : CQ N L SH SQ W A Hs Sec) (hσ : dupHH σ.log = false) :
    (keyStep (SA := SA) u f dom ideal evl p σ q).toOuterMeasure {z | dupHH z.2.log = true} ≤
      σ.log.length * collProb u id := by
  subst hid
  by_cases hq : ∃ h k, q = .set h true k ∧ σ.tab h = none
  · obtain ⟨h, k, rfl, ht⟩ := hq
    simp only [keyStep, ht, Bool.and_self, ↓reduceIte, PMF.toOuterMeasure_map_apply]
    refine (PMF.toOuterMeasure_mono _ ?_).trans
      ((toOuterMeasure_mem_list_le u (σ.log.map fun e => e.2.1)).trans (by simp))
    rintro k' ⟨hk', -⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hk'
    rcases regK_log (SA := SA) p σ h true k' with e | e <;> rw [e] at hk'
    · simp [hσ] at hk'
    · rw [dupHH_append, hσ] at hk'
      simp only [Bool.false_or, Bool.true_and, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hk'
      obtain ⟨e', he', -, hv⟩ := hk'
      exact List.mem_map.2 ⟨e', he', hv⟩
  · rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 ?_]
    · exact zero_le
    rw [Set.disjoint_left]
    intro z hz hd
    simp only [Set.mem_ofPred_eq] at hd
    rcases keyStep_log u f dom true evl p σ q z hz with e | ⟨h, hon, k, k', rfl, ht, -, e⟩
    · rw [e, hσ] at hd
      exact Bool.false_ne_true hd
    · cases hon
      · rw [e, dupHH_append, hσ] at hd
        simp at hd
      · exact hq ⟨h, k, rfl, ht⟩

end KeyStep

variable [Fintype N]

/-! ## The bad events of the output node -/

/-- An output name logs two keys with one value of which one is honest. -/
noncomputable def outBad (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (st : isumState (comp I g)) : Bool :=
  decide (∃ n, I.G.out n = true ∧ dupH (kpOf I g st n).log = true)

/-- An output name logs two honest keys with one value. -/
noncomputable def outHH (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (st : isumState (comp I g)) : Bool :=
  decide (∃ n, I.G.out n = true ∧ dupHH (kpOf I g st n).log = true)

/-- An output name logs an honest and a dishonest key with one value. -/
noncomputable def outHD (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (st : isumState (comp I g)) : Bool :=
  decide (∃ n, I.G.out n = true ∧ dupHD (kpOf I g st n).log = true)

/-- The bad event of the output node is one of its two cases. -/
theorem outBad_split (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (st : isumState (comp I g)) (h : outBad I g st = true) :
    outHH I g st = true ∨ outHD I g st = true := by
  simp only [outBad, outHH, outHD, decide_eq_true_eq] at h ⊢
  obtain ⟨n, hn, hd⟩ := h
  rcases dupH_split _ hd with h | h
  · exact Or.inl ⟨n, hn, h⟩
  · exact Or.inr ⟨n, hn, h⟩

/-- The key package of `m` after an update of its component. -/
theorem kpOf_upd_self (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (st : isumState (comp I g)) (m : N)
    (c : Option (comp I g (.key m)).Key × (comp I g (.key m)).State) :
    kpOf I g (Function.update st (.key m) c) m = c.2 := by
  simp only [kpOf, Function.update_self]
  rfl

/-- The key package of `m` after an update of another component. -/
theorem kpOf_upd_ne (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (st : isumState (comp I g)) (j : Ix N) (m : N) (hj : j ≠ .key m)
    (c : Option (comp I g j).Key × (comp I g j).State) :
    kpOf I g (Function.update st j c) m = kpOf I g st m := by
  simp only [kpOf, Function.update_of_ne (Ne.symm hj)]
  rfl

/-- The lazily keyed step of a key package at a state of the component of `n`. -/
theorem lazyStep_comp_key (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (n : N)
    (u' : PMF Sec) (p : Pat)
    (s : Option (comp I g (.key n)).Key × (comp I g (.key n)).State)
    (q : CQ N L SH SQ W A Hs Sec) :
    lazyStep (keyPkg (SQ := SQ) (SA := SA) u' (I.f n) (I.G.dom n) (I.zeroOf n) (g.I n) (g.E n) p)
        s q =
      (keyStep u' (I.f n) (I.G.dom n) (g.I n) (g.E n) p s.2 q).map
        fun r => (r.1, (some (), r.2)) :=
  lazyStep_keyPkg u' _ _ _ _ _ p s q

/-- **The step to pattern `F` at the output names** is at most the probability that an output
name logs two keys with one value of which one is honest, in the game at pattern `D` (BDEFKK
Lemma D.7: the games are identical until the abort of pattern `F`). -/
theorem out_step_le_bad (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (hP : ∀ n, I.G.out n = true → g.P n = .D)
    (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    KeyedGame.advantage (modG I g noN) (modG I (g.pat I.G.out .F) noN) X ≤
      (((modG I g noN).keyDist.bind fun k =>
        OracleAdv.run ((modG I g noN).oracle k) X (modG I g noN).init).map
          fun y => outBad I g y.2.2.2) true := by
  have e₂ : modG I (g.pat I.G.out .F) noN = (latch (KeyedGame.isum fun i =>
      reOracle (comp I g i) (patOr I g I.G.out .F i)) endA deadA).over (layer I noN) := by
    unfold modG hub
    rw [← comp_pat]
  rw [e₂]
  have hdead : ∀ (k : (modG I g noN).Key) b st d z,
      z ∈ ((modG I g noN).oracle k ((), (some b, st)) d).support →
        z.2 = ((), (some b, st)) := by
    intro k b st d z hz
    have e := modK_oracle_some I (comp I g) k b st d
    have hz' : z ∈ (((latch (KeyedGame.isum (comp I g)) endA deadA).over
        (layer I noN)).oracle k ((), (some b, st)) d).support := hz
    rw [e] at hz'
    have hz'' := (PMF.mem_support_pure_iff _ _).1 hz'
    subst hz''
    rfl
  refine advantage_over_latch_isum_reOracle_le (comp I g) (patOr I g I.G.out .F) endA deadA
    (layer I noN) X (fun s => outBad I g s.2.2) ?_ ?_
  · intro k s d hs z hz
    obtain ⟨⟨⟩, lt, st⟩ := s
    cases lt with
    | some b =>
      rw [hdead k b st d z hz]
      exact hs
    | none =>
      obtain ⟨j, q⟩ := d
      simp only [outBad, decide_eq_true_eq] at hs ⊢
      obtain ⟨n, hn, hd⟩ := hs
      refine ⟨n, hn, ?_⟩
      rcases modG_noN_kpOf I g k st j q z hz n with ⟨-, h⟩ | ⟨-, y, hy, h⟩
      · rw [h]
        exact hd
      · rw [h]
        rcases keyStep_log _ _ _ _ _ _ _ q y hy with h' | ⟨h0, hon, k0, k', -, -, -, h'⟩
        · rw [h']
          exact hd
        · rw [h', dupH_append, hd, Bool.true_or]
  · intro k s d z hs hz
    obtain ⟨⟨⟩, lt, st⟩ := s
    cases lt with
    | some b =>
      exact le_of_eq (congrArg (· z) ((modK_oracle_some I (comp I g) k b st d).trans
        (modK_oracle_some I (fun i => reOracle (comp I g i) (patOr I g I.G.out .F i))
          k b st d).symm))
    | none =>
      obtain ⟨j, q⟩ := d
      rw [modK_oracle_none I (comp I g) k st j q]
      refine le_of_le_of_eq ?_ (congrArg (· z) (modK_oracle_none I
        (fun i => reOracle (comp I g i) (patOr I g I.G.out .F i)) k st j q).symm)
      refine map_le_map_of _ _ _ (fun x => outBad I g x.2.2.2 = false) (fun r hr => ?_) z hz
      cases j with
      | hash => exact le_rfl
      | src n => exact le_rfl
      | key n =>
        by_cases hn : I.G.out n = true
        · change lazyStep (keyPkg (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (I.zeroOf n)
              (g.I n) (g.E n) (g.P n)) (st (.key n)) q r ≤
            lazyStep (keyPkg (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (I.zeroOf n)
              (g.I n) (g.E n) (if I.G.out n then .F else g.P n)) (st (.key n)) q r
          rw [lazyStep_comp_key, lazyStep_comp_key, hP n hn]
          simp only [hn, ↓reduceIte]
          refine map_le_map_of _ _ _ (fun r => dupH r.2.2.log = false) (fun y hy => ?_) r ?_
          · exact keyStep_D_le_F _ _ _ _ _ _ q y hy
          · simp only [outBad, decide_eq_false_iff_not, not_exists, not_and] at hr
            have := hr n hn
            rw [kpOf_upd_self] at this
            simpa using this
        · rw [Bool.not_eq_true] at hn
          change lazyStep (keyPkg (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (I.zeroOf n)
              (g.I n) (g.E n) (g.P n)) (st (.key n)) q r ≤
            lazyStep (keyPkg (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (I.zeroOf n)
              (g.I n) (g.E n) (if I.G.out n then .F else g.P n)) (st (.key n)) q r
          rw [lazyStep_comp_key, lazyStep_comp_key]
          simp only [hn, Bool.false_eq_true, ↓reduceIte]
          exact le_rfl

/-! ## Two honest keys of an output name -/

/-- The number of logged keys of the output names. -/
noncomputable def outCnt (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (st : isumState (comp I g)) : ℕ :=
  ∑ n, if I.G.out n then (kpOf I g st n).log.length else 0

/-- A step of the modular game of no name logs at most one key of an output name. -/
theorem outCnt_step (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (k : (modG I g noN).Key)
    (s : (modG I g noN).State) (d : HQ N L SH SQ W A Hs Sec)
    (x : HA N SH SA A Hs Sec × (modG I g noN).State)
    (hx : x ∈ ((modG I g noN).oracle k s d).support) :
    outCnt I g x.2.2.2 ≤ outCnt I g s.2.2 + 1 := by
  obtain ⟨⟨⟩, lt, st⟩ := s
  cases lt with
  | some b =>
    have e := modK_oracle_some I (comp I g) k b st d
    have hx' : x ∈ (((latch (KeyedGame.isum (comp I g)) endA deadA).over
        (layer I noN)).oracle k ((), (some b, st)) d).support := hx
    rw [e] at hx'
    have hx'' := (PMF.mem_support_pure_iff _ _).1 hx'
    subst hx''
    exact Nat.le_succ _
  | none =>
    obtain ⟨j, q⟩ := d
    have hterm : ∀ n, (if I.G.out n then (kpOf I g x.2.2.2 n).log.length else 0) ≤
        (if I.G.out n then (kpOf I g st n).log.length else 0) +
          (if j = .key n then 1 else 0) := by
      intro n
      rcases modG_noN_kpOf I g k st j q x hx n with ⟨hj, h⟩ | ⟨hj, y, hy, h⟩
      · simp [h, hj]
      · rw [h]
        have hl : y.2.log.length ≤ (kpOf I g st n).log.length + 1 := by
          rcases keyStep_log _ _ _ _ _ _ _ q y hy with h' | ⟨_, _, _, _, _, _, _, h'⟩ <;>
            simp [h']
        subst hj
        simp only [eq_self, ↓reduceIte]
        split_ifs <;> omega
    calc outCnt I g x.2.2.2
        ≤ ∑ n, ((if I.G.out n then (kpOf I g st n).log.length else 0) +
            (if j = .key n then 1 else 0)) := Finset.sum_le_sum fun n _ => hterm n
      _ = outCnt I g st + ∑ n, (if j = .key n then 1 else 0) := by
          rw [Finset.sum_add_distrib]
          rfl
      _ ≤ outCnt I g st + 1 := by
          gcongr
          rcases j with _ | m | m <;> simp

/-- **A step of the modular game of no name makes two honest keys of an output name with one
value** with probability at most the number of logged keys of the output names times the
collision probability of the sampler, when the honest keys of the output names are sampled. -/
theorem outHH_step_le (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (hI : ∀ n, I.G.out n = true → g.I n = true) (k : (modG I g noN).Key)
    (s : (modG I g noN).State) (d : HQ N L SH SQ W A Hs Sec) :
    ((modG I g noN).oracle k s d).toOuterMeasure
        {x | outHH I g s.2.2 = false ∧ outHH I g x.2.2.2 = true} ≤
      outCnt I g s.2.2 * collProb I.u id := by
  obtain ⟨⟨⟩, lt, st⟩ := s
  have hzero : (∀ x ∈ ((modG I g noN).oracle k ((), (lt, st)) d).support,
      outHH I g st = false → outHH I g x.2.2.2 = false) →
      ((modG I g noN).oracle k ((), (lt, st)) d).toOuterMeasure
        {x | outHH I g st = false ∧ outHH I g x.2.2.2 = true} = 0 := by
    intro h
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    rintro x hx ⟨h1, h2⟩
    rw [h x hx h1] at h2
    exact Bool.false_ne_true h2
  cases lt with
  | some b =>
    rw [hzero fun x hx hs => ?_]
    · exact zero_le
    have e := modK_oracle_some I (comp I g) k b st d
    have hx' : x ∈ (((latch (KeyedGame.isum (comp I g)) endA deadA).over
        (layer I noN)).oracle k ((), (some b, st)) d).support := hx
    rw [e] at hx'
    have hx'' := (PMF.mem_support_pure_iff _ _).1 hx'
    subst hx''
    exact hs
  | none =>
    obtain ⟨j, q⟩ := d
    by_cases hj : ∃ m, j = .key m ∧ I.G.out m = true
    · obtain ⟨m, rfl, hm⟩ := hj
      cases hs : outHH I g st
      · erw [modK_oracle_none I (comp I g) k st (.key m) q]
        change (PMF.map _ (lazyStep (keyPkg (SQ := SQ) (SA := SA) I.u (I.f m) (I.G.dom m)
          (I.zeroOf m) (g.I m) (g.E m) (g.P m)) (st (.key m)) q)).toOuterMeasure _ ≤ _
        rw [lazyStep_comp_key]
        have hσ : dupHH (kpOf I g st m).log = false := by
          simp only [outHH, decide_eq_false_iff_not, not_exists, not_and] at hs
          simpa using hs m hm
        refine (toOuterMeasure_map_le _ _ _ {r | dupHH r.2.2.log = true} ?_).trans
          ((toOuterMeasure_map_le _
            (fun (r : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec) => (r.1, (some (), r.2)))
            _ {z | dupHH z.2.log = true} fun z hz => hz).trans
          ((keyStep_dupHH_le I.u (I.f m) (I.G.dom m) (g.I m) (hI m hm) (g.E m) (g.P m)
            (kpOf I g st m) q hσ).trans ?_))
        · rintro z ⟨-, hz⟩
          simp only [outHH, decide_eq_true_eq] at hz
          obtain ⟨n, hn, hd⟩ := hz
          by_cases hnm : n = m
          · subst hnm
            rw [kpOf_upd_self] at hd
            exact hd
          · rw [kpOf_upd_ne I g st _ n (fun e => hnm (Ix.key.inj e).symm)] at hd
            simp only [outHH, decide_eq_false_iff_not, not_exists, not_and] at hs
            exact absurd hd (by simpa using hs n hn)
        · gcongr
          exact_mod_cast Finset.single_le_sum (f := fun n =>
            if I.G.out n then (kpOf I g st n).log.length else 0) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ m) |>.trans_eq' (by simp [hm])
      · simp
    · rw [hzero fun x hx hs => ?_]
      · exact zero_le
      simp only [outHH, decide_eq_false_iff_not, not_exists, not_and] at hs ⊢
      intro n hn
      rcases modG_noN_kpOf I g k st j q x hx n with ⟨-, h⟩ | ⟨rfl, -, -, -⟩
      · rw [h]
        exact hs n hn
      · exact (hj ⟨n, rfl, hn⟩).elim

/-- **Two honest keys of an output name have one value** with probability at most
`q² · collProb u id` when honest keys of the output names are sampled and no output name has a
constant handle (the birthday bound of BDEFKK, proof overview, step 6). -/
theorem outHH_le (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (hI : ∀ n, I.G.out n = true → g.I n = true)
    (hz : ∀ n, I.G.out n = true → I.G.zeroH n = false) (q : ℕ)
    (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool)
    (hq : X.IsQueryBound q) :
    (((modG I g noN).keyDist.bind fun k =>
        OracleAdv.run ((modG I g noN).oracle k) X (modG I g noN).init).map
          fun y => outHH I g y.2.2.2) true ≤ (q : ℝ≥0∞) ^ 2 * collProb I.u id := by
  have hlog : ∀ n, I.G.out n = true → (kpOf I g (modG I g noN).init.2.2 n).log = [] := by
    intro n hn
    change (kpInit (L := L) (W := W) (Hs := Hs) (I.zeroOf n)).log = []
    simp [KDInst.zeroOf, hz n hn, kpInit]
  have h0 : outCnt I g (modG I g noN).init.2.2 = 0 :=
    Finset.sum_eq_zero fun n _ => by split_ifs with hn <;> simp [hlog n, hn]
  have hinit : outHH I g (modG I g noN).init.2.2 = false := by
    simp only [outHH, decide_eq_false_iff_not, not_exists, not_and]
    intro n hn
    simp [hlog n hn, dupHH]
  refine bind_map_true_le _ _ _ _ fun k => ?_
  refine (run_map_le_flagWhen ((modG I g noN).oracle k) (fun s => outHH I g s.2.2) X
    (modG I g noN).init hinit).trans ?_
  refine (OracleAdv.run_flagWhen_le_sum_of_inv ((modG I g noN).oracle k)
    (fun t _ x => outHH I g t.2.2 = false ∧ outHH I g x.2.2.2 = true) (fun _ => True)
    (fun s => outCnt I g s.2.2) 1
    (fun m => (m : ℝ≥0∞) * collProb I.u id) (fun a b h => by dsimp only; gcongr)
    (fun s d _ x hx => ⟨trivial, outCnt_step I g k s d x hx⟩)
    (fun s d _ => outHH_step_le I g hI k s d) X q hq _ trivial).trans ?_
  calc ∑ i ∈ Finset.range q,
        ((outCnt I g (modG I g noN).init.2.2 + i * 1 : ℕ) : ℝ≥0∞) * collProb I.u id
      ≤ ∑ _i ∈ Finset.range q, (q : ℝ≥0∞) * collProb I.u id :=
        Finset.sum_le_sum fun i hi => by
          have := Finset.mem_range.mp hi
          gcongr
          exact_mod_cast (by omega : outCnt I g (modG I g noN).init.2.2 + i * 1 ≤ q)
    _ = (q : ℝ≥0∞) ^ 2 * collProb I.u id := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-! ## The modular game as a mixture over the sample of a query -/

/-- The oracles of the components at the sample `v`: the key package of an output name takes
`v` in place of a sample. -/
noncomputable def tgtOr (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (v : Sec) :
    (i : Ix N) → (comp I g i).Key → (comp I g i).State → CQ N L SH SQ W A Hs Sec →
      PMF (CA N SH SA A Hs Sec × (comp I g i).State)
  | .hash => (comp I g .hash).oracle
  | .key n => (keyPkg (SQ := SQ) (SA := SA) (if I.G.out n then PMF.pure v else I.u) (I.f n)
      (I.G.dom n) (I.zeroOf n) (g.I n) (g.E n) (g.P n)).oracle
  | .src n => (comp I g (.src n)).oracle

/-- The oracle of the modular game of no name at the sample `v`. -/
noncomputable def outFeedO (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (k : (modG I g noN).Key) (v : Sec) :
    (modG I g noN).State → HQ N L SH SQ W A Hs Sec →
      PMF (HA N SH SA A Hs Sec × (modG I g noN).State) :=
  ((latch (KeyedGame.isum fun i => reOracle (comp I g i) (tgtOr I g v i)) endA deadA).over
    (layer I noN)).oracle k

omit [Fintype N] in
/-- A map of the step of a key package is the mixture over the sample of the maps of the steps
at the sample. -/
theorem keyStep_map_bind {Z : Type} (u : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (ideal evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec)
    (q : CQ N L SH SQ W A Hs Sec) (F : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec → Z) :
    (u.bind fun v => (keyStep (SA := SA) (PMF.pure v) f dom ideal evl p σ q).map F) =
      (keyStep u f dom ideal evl p σ q).map F := by
  rw [keyStep_eq_bind (SA := SA) u f dom ideal evl p σ q, PMF.map_bind]

/-- The lazily keyed step of the key package of `n` at the sample `v`. -/
theorem lazyStep_tgt_key (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (n : N) (v : Sec)
    (s : Option (comp I g (.key n)).Key × (comp I g (.key n)).State)
    (q : CQ N L SH SQ W A Hs Sec) :
    lazyStep (reOracle (comp I g (.key n)) (tgtOr I g v (.key n))) s q =
      (keyStep (SQ := SQ) (SA := SA) (if I.G.out n then PMF.pure v else I.u) (I.f n)
        (I.G.dom n) (g.I n) (g.E n) (g.P n) s.2 q).map fun r => (r.1, (some (), r.2)) :=
  lazyStep_keyPkg (SQ := SQ) (SA := SA) (if I.G.out n then PMF.pure v else I.u) (I.f n)
    (I.G.dom n) (I.zeroOf n) (g.I n) (g.E n) (g.P n) s q

omit [Fintype N] in
/-- **A step of a key package at sampled honest keys logs a honest key of the sample or of the
log**: when honest keys are sampled and the sampler is the point mass at `v`. -/
theorem keyStep_log_pure (v : Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hz : z ∈ (keyStep (SA := SA) (PMF.pure v) f dom true evl p σ q).support) :
    ∀ e ∈ z.2.log, e.2.2 = true → e ∈ σ.log ∨ e.2.1 = v := by
  by_cases hq : ∃ h hon k, q = .set h hon k ∧ σ.tab h = none
  · obtain ⟨h, hon, k, rfl, ht⟩ := hq
    simp only [keyStep, ht, Bool.true_and, PMF.support_map, Set.mem_image] at hz
    obtain ⟨k', hk', rfl⟩ := hz
    intro e he hh
    rcases regK_log (SA := SA) p σ h hon k' with e' | e'
    · rw [e'] at he
      exact Or.inl he
    · rw [e', List.mem_append] at he
      rcases he with he | he
      · exact Or.inl he
      · rw [List.mem_singleton] at he
        subst he
        simp only at hh
        subst hh
        simp only [↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hk'
        exact Or.inr hk'
  · rcases keyStep_log (SA := SA) _ _ _ _ _ _ _ q z hz with hl | ⟨h, hon, k, k', rfl, ht, -, -⟩
    · intro e he _
      rw [hl] at he
      exact Or.inl he
    · exact absurd ⟨h, hon, k, rfl, ht⟩ hq

/-- **A query of the modular game of no name** samples `v` and answers at the sample `v`: a
query samples from `u` at most once. -/
theorem modG_oracle_eq_feed (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (k : (modG I g noN).Key) (s : (modG I g noN).State) (d : HQ N L SH SQ W A Hs Sec) :
    (modG I g noN).oracle k s d = I.u.bind fun v => outFeedO I g k v s d := by
  obtain ⟨⟨⟩, lt, st⟩ := s
  cases lt with
  | some b =>
    have e1 := modK_oracle_some I (comp I g) k b st d
    have e2 := fun v => modK_oracle_some I (fun i => reOracle (comp I g i) (tgtOr I g v i)) k b
      st d
    unfold modG hub
    rw [e1]
    exact (PMF.bind_const _ _).symm.trans (congrArg _ (funext fun v => (e2 v).symm))
  | none =>
    obtain ⟨j, q⟩ := d
    have e1 := modK_oracle_none I (comp I g) k st j q
    have e2 := fun v => modK_oracle_none I (fun i => reOracle (comp I g i) (tgtOr I g v i)) k st
      j q
    unfold modG hub
    refine e1.trans (Eq.trans ?_ (congrArg I.u.bind (funext fun v => (e2 v).symm)))
    cases j with
    | hash => exact (PMF.bind_const _ _).symm
    | src n => exact (PMF.bind_const _ _).symm
    | key n =>
      have eL : lazyStep (comp I g (.key n)) (st (.key n)) q =
          (keyStep (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (g.I n) (g.E n) (g.P n)
            (st (.key n)).2 q).map fun r => (r.1, (some (), r.2)) :=
        lazyStep_comp_key I g n I.u (g.P n) (st (.key n)) q
      by_cases hn : I.G.out n = true
      · simp only [lazyStep_tgt_key, hn, ↓reduceIte]
        rw [eL]
        refine (PMF.map_comp _ _ _).trans (Eq.trans ?_
          (congrArg I.u.bind (funext fun v => (PMF.map_comp _ _ _).symm)))
        exact (keyStep_map_bind (SQ := SQ) I.u (I.f n) (I.G.dom n) (g.I n) (g.E n) (g.P n)
          (st (.key n)).2 q _).symm
      · simp only [Bool.not_eq_true] at hn
        simp only [lazyStep_tgt_key, hn, Bool.false_eq_true, ↓reduceIte]
        rw [eL]
        exact (PMF.bind_const _ _).symm

/-! ## The honest keys of the output names are samples -/

/-- Every logged honest key of an output name is one of the values of `l`. -/
def OHon (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (l : List Sec)
    (st : isumState (comp I g)) : Prop :=
  ∀ n, I.G.out n = true → ∀ e ∈ (kpOf I g st n).log, e.2.2 = true → e.2.1 ∈ l

/-- **A step of the modular game of no name at the sample `v`** keeps that every logged honest
key of an output name is a sample, when honest keys of the output names are sampled. -/
theorem ohon_step (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (hI : ∀ n, I.G.out n = true → g.I n = true) (k : (modG I g noN).Key) (v : Sec)
    (s : (modG I g noN).State) (d : HQ N L SH SQ W A Hs Sec) (l : List Sec)
    (hs : OHon I g l s.2.2) (x : HA N SH SA A Hs Sec × (modG I g noN).State)
    (hx : x ∈ (outFeedO I g k v s d).support) : OHon I g (v :: l) x.2.2.2 := by
  obtain ⟨⟨⟩, lt, st⟩ := s
  cases lt with
  | some b =>
    have e := modK_oracle_some I (fun i => reOracle (comp I g i) (tgtOr I g v i)) k b st d
    have hx' : x ∈ (((latch (KeyedGame.isum fun i => reOracle (comp I g i) (tgtOr I g v i))
        endA deadA).over (layer I noN)).oracle k ((), (some b, st)) d).support := hx
    rw [e] at hx'
    have hx'' := (PMF.mem_support_pure_iff _ _).1 hx'
    subst hx''
    intro n hn e' he hh
    exact List.mem_cons_of_mem _ (hs n hn e' he hh)
  | none =>
    obtain ⟨j, q⟩ := d
    have e := modK_oracle_none I (fun i => reOracle (comp I g i) (tgtOr I g v i)) k st j q
    have hx' : x ∈ (((latch (KeyedGame.isum fun i => reOracle (comp I g i) (tgtOr I g v i))
        endA deadA).over (layer I noN)).oracle k ((), (none, st)) ⟨j, q⟩).support := hx
    rw [e] at hx'
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx'
    intro n hn e' he hh
    by_cases hj : j = .key n
    · subst hj
      rw [lazyStep_tgt_key] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      rw [kpOf_upd_self] at he
      simp only [hn, ↓reduceIte, hI n hn] at hy
      rcases keyStep_log_pure v _ _ _ _ _ q y hy e' he hh with h1 | h1
      · exact List.mem_cons_of_mem _ (hs n hn e' h1 hh)
      · rw [h1]
        exact List.mem_cons_self
    · rw [kpOf_upd_ne I g st j n hj] at he
      exact List.mem_cons_of_mem _ (hs n hn e' he hh)

/-! ## The dishonest keys of the output names carry their derivations -/

/-- The key and the input of the derivation of an expand handle, read from the key table of
its parent. -/
def xpdInp (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (st : isumState (comp I g)) :
    GH N SH A → Option (Sec × DIn L W Hs)
  | .xpd n h a =>
    match I.G.kind n, I.G.lab n with
    | .xpd _, some l => ((kpOf I g st h.name).tab h).map fun y => (y.1, .xpd l (I.th a))
    | .mac _, _ => ((kpOf I g st h.name).tab h).map fun y => (y.1, .mac (I.th a))
    | _, _ => none
  | _ => none

/-- The key tables of the packages grow from `st` to `st'`. -/
def Grow (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (st st' : isumState (comp I g)) :
    Prop :=
  ∀ m h y, (kpOf I g st m).tab h = some y → (kpOf I g st' m).tab h = some y

theorem Grow.refl (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (st : isumState (comp I g)) :
    Grow I g st st := fun _ _ _ e => e

theorem Grow.trans {I : KDInst N L SH SQ SA W A Hs Sec} {g : Cfg N}
    {st st' st'' : isumState (comp I g)} (h₁ : Grow I g st st') (h₂ : Grow I g st' st'') :
    Grow I g st st'' := fun m h y e => h₂ m h y (h₁ m h y e)

/-- A derivation read from the tables is kept when the tables grow. -/
theorem xpdInp_grow (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    {st st' : isumState (comp I g)} (hG : Grow I g st st') (e : GH N SH A) (y : Sec × DIn L W Hs)
    (h : xpdInp I g st e = some y) : xpdInp I g st' e = some y := by
  cases e with
  | xpd n hp a =>
    have hT : ∀ z, (kpOf I g st hp.name).tab hp = some z → (kpOf I g st' hp.name).tab hp = some z :=
      fun z => hG _ _ _
    simp only [xpdInp] at h ⊢
    generalize (kpOf I g st' hp.name).tab hp = T' at hT ⊢
    generalize (kpOf I g st hp.name).tab hp = T at hT h
    rcases T with _ | z
    · split at h <;> simp at h
    · have hz := hT z rfl
      subst hz
      exact h
  | _ => simp [xpdInp] at h

/-- **Every logged dishonest key of an output name is the derivation of a key in a table**: the
handle is an expanded handle whose parent key and input derive it. -/
def ODis (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (st : isumState (comp I g)) : Prop :=
  ∀ n, I.G.out n = true → ∀ e ∈ (kpOf I g st n).log, e.2.2 = false →
    ∃ k0 x, xpdInp I g st e.1 = some (k0, x) ∧ I.G.inK n x = true ∧ I.fC n k0 x = e.2.1

/-- A query that registers a dishonest key at an output name carries its derivation. -/
def SafeD (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (st : isumState (comp I g))
    (d : HQ N L SH SQ W A Hs Sec) : Prop :=
  ∀ n h v, d = ⟨.key n, .set h false v⟩ → I.G.out n = true →
    ∃ k0 x, xpdInp I g st h = some (k0, x) ∧ I.G.inK n x = true ∧ I.fC n k0 x = v

/-- The facts that an answer gives about the state after it: a dishonest key answering an
evaluation is the function at a dishonest key of the table, and a digest is the hash of the
argument. -/
def AnsD (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (d : HQ N L SH SQ W A Hs Sec)
    (a : HA N SH SA A Hs Sec) (st : isumState (comp I g)) : Prop :=
  (∀ m h xx v, d = ⟨.key m, .eval h xx⟩ → a.2 = .key v false →
    ∃ k0, (kpOf I g st m).tab h = some (k0, false) ∧ v = I.f m k0 xx) ∧
  (∀ b dd, d = ⟨.hash, .hash b⟩ → a.2 = .dig dd → dd = I.th b)

omit [Fintype N] in
/-- The answer of an evaluation that is a dishonest key is the function at a dishonest key of
the table. -/
theorem keyStep_eval_dis (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (p : Pat) (σ : KPSt N L SH W A Hs Sec) (h : GH N SH A) (x : DIn L W Hs)
    (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hz : z ∈ (keyStep (SQ := SQ) u f dom ideal evl p σ (.eval h x)).support) (v : Sec)
    (hv : z.1 = .key v false) : ∃ k0, σ.tab h = some (k0, false) ∧ v = f k0 x := by
  simp only [keyStep] at hz
  split at hz
  · simp_all
  · rename_i y hy
    split_ifs at hz with h1 h2
    · split at hz
      · simp_all
      · obtain ⟨v', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
        simp at hv
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp only [CA.key.injEq] at hv
      exact ⟨y.1, by rw [hy, ← hv.2], hv.1.symm⟩
    · simp_all

/-- A step of the modular game of no name before the end: the step of the component asked. -/
theorem modG_noN_none (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (k : (modG I g noN).Key) (st : isumState (comp I g)) (j : Ix N)
    (q : CQ N L SH SQ W A Hs Sec) (x : HA N SH SA A Hs Sec × (modG I g noN).State)
    (hx : x ∈ ((modG I g noN).oracle k ((), (none, st)) ⟨j, q⟩).support) :
    ∃ r ∈ (lazyStep (comp I g j) (st j) q).support,
      x = (⟨j, r.1⟩, ((), (endA (⟨j, r.1⟩ : HA N SH SA A Hs Sec), Function.update st j r.2))) := by
  have e := modK_oracle_none I (comp I g) k st j q
  unfold modG hub at hx
  rw [e] at hx
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  exact ⟨r, hr, rfl⟩

/-- The answer of a lazily keyed step is an answer of the oracle at some key. -/
theorem lazyStep_support_ans {Q₀ A₀ : Type} (G : KeyedGame Q₀ A₀)
    (s : Option G.Key × G.State) (q : Q₀) (r : A₀ × (Option G.Key × G.State))
    (hr : r ∈ (lazyStep G s q).support) :
    ∃ k, ∃ r0 ∈ (G.oracle k s.2 q).support, r.1 = r0.1 := by
  unfold lazyStep at hr
  obtain ⟨k, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  obtain ⟨r0, hr0, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact ⟨k, r0, hr0, rfl⟩

/-- The answer of the hash package is a digest of the argument, or an abort. -/
theorem lazyStep_hash_ans (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (s : Option (comp I g .hash).Key × (comp I g .hash).State) (b : A)
    (r : CA N SH SA A Hs Sec × (Option (comp I g .hash).Key × (comp I g .hash).State))
    (hr : r ∈ (lazyStep (comp I g .hash) s (.hash b)).support) (dd : Hs)
    (h : r.1 = .dig dd) : dd = I.th b := by
  obtain ⟨k0, r0, hr0, h1⟩ := lazyStep_support_ans (comp I g .hash) s (.hash b) r hr
  simp only [comp, hashPkg] at hr0
  split_ifs at hr0 <;> simp only [PMF.support_pure] at hr0 <;>
    subst hr0 <;> simp_all

/-- **A step of the modular game of no name** at a query that carries its derivations keeps that
every logged dishonest key of an output name carries its derivation, grows the tables, and its
answer gives `AnsD`. -/
theorem odis_step (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (k : (modG I g noN).Key)
    (s : (modG I g noN).State) (hs : ODis I g s.2.2) (d : HQ N L SH SQ W A Hs Sec)
    (hd : SafeD I g s.2.2 d) (x : HA N SH SA A Hs Sec × (modG I g noN).State)
    (hx : x ∈ ((modG I g noN).oracle k s d).support) :
    ODis I g x.2.2.2 ∧ Grow I g s.2.2 x.2.2.2 ∧ AnsD I g d x.1 x.2.2.2 := by
  obtain ⟨⟨⟩, lt, st⟩ := s
  cases lt with
  | some b =>
    have e := modK_oracle_some I (comp I g) k b st d
    have hx' : x ∈ (((latch (KeyedGame.isum (comp I g)) endA deadA).over
        (layer I noN)).oracle k ((), (some b, st)) d).support := hx
    rw [e] at hx'
    have hx'' := (PMF.mem_support_pure_iff _ _).1 hx'
    subst hx''
    refine ⟨hs, Grow.refl I g st, ?_, ?_⟩ <;> intros <;> (cases b <;> simp_all [deadA])
  | none =>
    obtain ⟨j, q⟩ := d
    obtain ⟨r, hr, rfl⟩ := modG_noN_none I g k st j q x hx
    have hkp : ∀ n, (j ≠ .key n ∧ kpOf I g (Function.update st j r.2) n = kpOf I g st n) ∨
        (j = .key n ∧ ∃ y ∈ (keyStep (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (g.I n)
          (g.E n) (g.P n) (kpOf I g st n) q).support, r.1 = y.1 ∧
          kpOf I g (Function.update st j r.2) n = y.2) := by
      intro n
      by_cases hj : j = .key n
      · subst hj
        right
        refine ⟨rfl, ?_⟩
        have eL : lazyStep (comp I g (.key n)) (st (.key n)) q =
            (keyStep (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (g.I n) (g.E n) (g.P n)
              (st (.key n)).2 q).map fun r => (r.1, (some (), r.2)) :=
          lazyStep_comp_key I g n I.u (g.P n) (st (.key n)) q
        rw [eL] at hr
        obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        exact ⟨y, hy, rfl, kpOf_upd_self I g st n _⟩
      · exact Or.inl ⟨hj, kpOf_upd_ne I g st j n hj r.2⟩
    have hG : Grow I g st (Function.update st j r.2) := by
      intro m h y ht
      rcases hkp m with ⟨-, e⟩ | ⟨-, y', hy', -, e⟩
      · rw [e]
        exact ht
      · rw [e]
        exact keyStep_tab_mono _ _ _ _ _ _ _ _ y' hy' h y ht
    refine ⟨?_, hG, ?_, ?_⟩
    · have key : ∀ n, I.G.out n = true → ∀ e' ∈ (kpOf I g st n).log, e'.2.2 = false →
          ∃ k0 xx, xpdInp I g (Function.update st j r.2) e'.1 = some (k0, xx) ∧
            I.G.inK n xx = true ∧ I.fC n k0 xx = e'.2.1 := fun n hn e' he' hh => by
        obtain ⟨k0, xx, h1, h2, h3⟩ := hs n hn e' he' hh
        exact ⟨k0, xx, xpdInp_grow I g hG _ _ h1, h2, h3⟩
      intro n hn e he hd'
      rcases hkp n with ⟨-, ee⟩ | ⟨hj, y', hy', -, ee⟩
      · rw [ee] at he
        exact key n hn e he hd'
      · rw [ee] at he
        subst hj
        rcases keyStep_log (SA := SA) _ _ _ _ _ _ _ q y' hy' with
          hl | ⟨h0, hon, k0, k', rfl, -, hk, hl⟩
        · rw [hl] at he
          exact key n hn e he hd'
        · rw [hl, List.mem_append] at he
          rcases he with he | he
          · exact key n hn e he hd'
          · rw [List.mem_singleton] at he
            subst he
            simp only at hd'
            subst hd'
            have hk' : k' = k0 := hk (by simp)
            subst hk'
            obtain ⟨k1, xx, h1, h2, h3⟩ := hd n h0 k' rfl hn
            exact ⟨k1, xx, xpdInp_grow I g hG _ _ h1, h2, h3⟩
    · intro m h xx v e hv
      cases e
      rcases hkp m with ⟨hne, -⟩ | ⟨-, y', hy', hr1, -⟩
      · exact absurd rfl hne
      · obtain ⟨k0, h1, h2⟩ := keyStep_eval_dis _ _ _ _ _ _ _ _ _ y' hy' v
          (by rw [← hr1]; exact hv)
        exact ⟨k0, hG m h _ h1, h2⟩
    · intro b' dd e hv
      cases e
      exact lazyStep_hash_ans I g (st .hash) b' r hr dd hv

/-- A program keeps that every logged dishonest key of an output name carries its derivation, and
grows the tables, in its runs against the modular game of no name. -/
def ODGood (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (k : (modG I g noN).Key)
    (s : (modG I g noN).State) (P : Pg N L SH SQ SA W A Hs Sec) : Prop :=
  ODis I g s.2.2 → ∀ x ∈ (OracleAdv.run ((modG I g noN).oracle k) P s).support,
    ODis I g x.2.2.2 ∧ Grow I g s.2.2 x.2.2.2

section DGood

variable (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (k : (modG I g noN).Key)

/-- A program without queries keeps the invariant. -/
theorem dgood_ret (s : (modG I g noN).State) (a : Unit × HA N SH SA A Hs Sec) :
    ODGood I g k s (.ret a) := by
  intro hI x hx
  simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨hI, Grow.refl I g _⟩

/-- A query that carries its derivation, followed by continuations that keep the invariant,
keeps it. -/
theorem dgood_query (s : (modG I g noN).State) (d : HQ N L SH SQ W A Hs Sec)
    (kont : HA N SH SA A Hs Sec → Pg N L SH SQ SA W A Hs Sec) (hd : SafeD I g s.2.2 d)
    (hk : ∀ y ∈ ((modG I g noN).oracle k s d).support, Grow I g s.2.2 y.2.2.2 →
      AnsD I g d y.1 y.2.2.2 → ODGood I g k y.2 (kont y.1)) :
    ODGood I g k s (.query d kont) := by
  intro hI x hx
  simp only [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx
  obtain ⟨y, hy, hx⟩ := hx
  obtain ⟨h1, h2, h3⟩ := odis_step I g k s hI d hd y hy
  obtain ⟨h4, h5⟩ := hk y hy h2 h3 h1 x hx
  exact ⟨h4, h2.trans h5⟩

/-- A forwarded query that carries its derivation keeps the invariant. -/
theorem dgood_fwd (s : (modG I g noN).State) (q : HQ N L SH SQ W A Hs Sec)
    (hq : SafeD I g s.2.2 q) : ODGood I g k s (fwd q) :=
  dgood_query I g k s _ _ hq fun _ _ _ _ => dgood_ret I g k _ _

/-- A presence test keeps the invariant when its continuation does. -/
theorem dgood_hasK (s : (modG I g noN).State) (h : GH N SH A)
    (kont : Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ y : (modG I g noN).State, Grow I g s.2.2 y.2.2 → ODGood I g k y kont) :
    ODGood I g k s (hasK h kont) := by
  refine dgood_query I g k s _ _ (fun _ _ _ e _ => by cases e) fun y _ hG _ => ?_
  split
  · exact hk y.2 hG
  · exact dgood_ret I g k _ _

/-- A hash keeps the invariant when its continuation does at the digest of the argument. -/
theorem dgood_digK (s : (modG I g noN).State) (a : A) (kont : Hs → Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ y : (modG I g noN).State, Grow I g s.2.2 y.2.2 → ODGood I g k y (kont (I.th a))) :
    ODGood I g k s (digK a kont) := by
  refine dgood_query I g k s _ _ (fun _ _ _ e _ => by cases e) fun y _ hG hF => ?_
  split
  · rename_i dd hv
    obtain rfl := hF.2 a dd rfl hv
    exact hk y.2 hG
  · exact dgood_ret I g k _ _

/-- An evaluation keeps the invariant when its continuation does at a derived key: a dishonest
key is the derivation function at a dishonest key of the table. -/
theorem dgood_evalK (s : (modG I g noN).State) (h : GH N SH A) (xx : DIn L W Hs)
    (kont : Sec → Bool → Pg N L SH SQ SA W A Hs Sec)
    (hk : ∀ (y : (modG I g noN).State) v hon, Grow I g s.2.2 y.2.2 →
      (hon = false → ∃ k0, (kpOf I g y.2.2 h.name).tab h = some (k0, false) ∧
        v = I.f h.name k0 xx) → ODGood I g k y (kont v hon)) :
    ODGood I g k s (evalK h xx kont) := by
  refine dgood_query I g k s _ _ (fun _ _ _ e _ => by cases e) fun y _ hG hF => ?_
  split
  · rename_i v hon hv
    refine hk y.2 v hon hG fun hh => ?_
    subst hh
    exact hF.1 _ h xx v rfl hv
  · exact dgood_ret I g k _ _

/-- **The expand step of an output name keeps the invariant**: the key of a dishonest registration
is the derivation function at a dishonest key of the parent, at the label and the digest. -/
theorem dgood_doXpd_out (n : N) (s : (modG I g noN).State) (h : GH N SH A) (a : A) :
    ODGood I g k s (doXpd I n h a) := by
  unfold doXpd
  split
  · rename_i p hkind
    split_ifs with hc
    · refine dgood_hasK I g k s h _ fun y1 _ => ?_
      refine dgood_digK I g k y1 a _ fun y2 _ => ?_
      split
      · rename_i l hl
        refine dgood_evalK I g k y2 h _ _ fun y3 v hon _ hAns => ?_
        refine dgood_fwd I g k y3 _ ?_
        intro n' h' v' e hout
        cases e
        obtain ⟨k0, ht, hv⟩ := hAns rfl
        have hnm : (GH.xpd n h a).name = n := rfl
        refine ⟨k0, .xpd l (I.th a), ?_, ?_, ?_⟩
        · simp [xpdInp, hkind, hl, ht]
        · simp [KDGraph.inK, hkind, hl, hnm]
        · simp [KDInst.fC, KDGraph.keyName, hkind, hv, hc.1, hnm]
      · exact dgood_ret I g k _ _
    · exact dgood_ret I g k _ _
  · rename_i p hkind
    split_ifs with hc
    · refine dgood_hasK I g k s h _ fun y1 _ => ?_
      refine dgood_digK I g k y1 a _ fun y2 _ => ?_
      refine dgood_evalK I g k y2 h _ _ fun y3 v hon _ hAns => ?_
      refine dgood_fwd I g k y3 _ ?_
      intro n' h' v' e hout
      cases e
      obtain ⟨k0, ht, hv⟩ := hAns rfl
      have hnm : (GH.xpd n h a).name = n := rfl
      refine ⟨k0, .mac (I.th a), ?_, ?_, ?_⟩
      · simp [xpdInp, hkind, ht]
      · simp [KDGraph.inK, hkind, hnm]
      · simp [KDInst.fC, KDGraph.keyName, hkind, hv, hc.1, hnm]
    · exact dgood_ret I g k _ _
  · exact dgood_ret I g k _ _

/-- A program all of whose queries the layer of the output names forwards keeps the invariant,
when the output names are derived. -/
theorem dgood_of_fwds (hD : ∀ n, I.G.out n = true → I.G.derived n = true)
    (s : (modG I g noN).State) (P : Pg N L SH SQ SA W A Hs Sec) (hP : Fwds I I.G.out P) :
    ODGood I g k s P := by
  induction P generalizing s with
  | ret a => exact dgood_ret I g k s a
  | rand p kk ih =>
    intro hI x hx
    simp only [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hx
    obtain ⟨b, -, hb⟩ := hx
    exact ih b s (hP b) hI x hb
  | query d kk ih =>
    obtain ⟨hq, hk⟩ := hP
    refine dgood_query I g k s d kk ?_ fun y _ _ _ => ih y.1 y.2 (hk y.1)
    intro n h v e hout
    subst e
    simp [layer, hout, hD n hout, refuse, fwd] at hq

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The expanded output names are derived, and have a parent. -/
theorem out_kind (hO : ∀ n, I.G.out n = true → I.G.isXpd n = true) (n : N)
    (hn : I.G.out n = true) :
    (∃ p, I.G.kind n = .xpd p) ∨ ∃ p, I.G.kind n = .mac p := by
  have := hO n hn
  unfold KDGraph.isXpd at this
  rcases hk : I.G.kind n <;> simp_all

/-- **A step of the layer of every name at a forwarded query keeps the invariant.** -/
theorem dgood_layer (hO : ∀ n, I.G.out n = true → I.G.isXpd n = true)
    (s : (modG I g noN).State) (q : HQ N L SH SQ W A Hs Sec) (hq : OutQ I q) :
    ODGood I g k s ((layer I fun n => !noN n).step () q) := by
  have hD : ∀ n, I.G.out n = true → I.G.derived n = true := by
    intro n hn
    rcases out_kind I hO n hn with ⟨p, hk⟩ | ⟨p, hk⟩ <;> simp [KDGraph.derived, hk]
  rcases q with ⟨_ | n | n, c⟩ <;> cases c <;> simp only [OutQ] at hq
  · obtain ⟨⟨i, rfl⟩, hb⟩ := hq
    have hn : I.G.out n = false := by
      cases ho : I.G.out n
      · rfl
      · rcases out_kind I hO n ho with ⟨p, hk⟩ | ⟨p, hk⟩ <;> simp_all
    have hd : I.G.derived n = false := by simp [KDGraph.derived, hb]
    simp only [layer, noN, Bool.not_false, hd, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine dgood_fwd I g k s _ fun n' h' v' e hout => ?_
    cases e
    simp_all
  · exact dgood_fwd I g k s _ fun _ _ _ e _ => by cases e
  · rename_i h₁ h₂
    simp only [layer, noN, Bool.not_false, ↓reduceIte]
    by_cases hn : I.G.out n = true
    · have : doXtr I n h₁ h₂ = (refuse : Pg N L SH SQ SA W A Hs Sec) := by
        rcases out_kind I hO n hn with ⟨p, hk⟩ | ⟨p, hk⟩ <;> simp [doXtr, hk]
      rw [this]
      exact dgood_ret I g k s _
    · simp only [Bool.not_eq_true] at hn
      exact dgood_of_fwds I g k hD s _ (fwds_doXtr I I.G.out n h₁ h₂ hn)
  · rename_i h a
    simp only [layer, noN, Bool.not_false, ↓reduceIte]
    by_cases hn : I.G.out n = true
    · exact dgood_doXpd_out I g k n s h a
    · simp only [Bool.not_eq_true] at hn
      exact dgood_of_fwds I g k hD s _ (fwds_doXpd I I.G.out n h a hn)
  · exact dgood_fwd I g k s _ fun _ _ _ e _ => by cases e

end DGood

/-- The initial state has no logged key at an output name without a constant handle. -/
theorem odis_init (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (hz : ∀ n, I.G.out n = true → I.G.zeroH n = false) : ODis I g (modG I g noN).init.2.2 := by
  intro n hn e he
  change e ∈ (kpInit (L := L) (W := W) (Hs := Hs) (I.zeroOf n)).log at he
  simp [KDInst.zeroOf, hz n hn, kpInit] at he

/-- **Every run of the hop reduction** against the modular game of no name ends in a state where
every logged dishonest key of an output name carries its derivation. -/
theorem odis_run (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (hO : ∀ n, I.G.out n = true → I.G.isXpd n = true)
    (hz : ∀ n, I.G.out n = true → I.G.zeroH n = false)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool)
    (k : (modG I g noN).Key) :
    ∀ x ∈ (OracleAdv.run ((modG I g noN).oracle k) (hopRed I noN B)
      (modG I g noN).init).support, ODis I g x.2.2.2 := by
  unfold hopRed
  refine AllQ.run_simRed_inv (layer I fun n => !noN n) ((modG I g noN).oracle k)
    (fun s => ODis I g s.2.2) (OutQ I) ?_ _ (allQ_outL I B) _ (odis_init I g hz)
  intro t q u hq hu x hx
  obtain ⟨⟩ := t
  unfold OProt.impl at hx
  rw [OracleAdv.run_bind] at hx
  simp only [PMF.mem_support_bind_iff, OracleAdv.run_ret, PMF.support_pure,
    Set.mem_singleton_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact (dgood_layer I g k hO u q hq hu y hy).1

/-! ## The pre-image finder -/

/-- The inputs of the logged dishonest keys of the output names whose value is the value of a
logged honest key of the same name. -/
noncomputable def outPres (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (st : isumState (comp I g)) : List (CollIn I T) :=
  (Finset.univ : Finset N).toList.flatMap fun n =>
    (kpOf I g st n).log.filterMap fun e =>
      if !e.2.2 && I.G.out n &&
          (kpOf I g st n).log.any (fun e' => e'.2.2 && decide (e'.2.1 = e.2.1)) then
        (xpdInp I g st e.1).bind fun y =>
          if h : T n = true ∧ I.G.inK n y.2 = true then some ⟨(n, y.1, y.2), h⟩ else none
      else none

/-- **The pre-image finder of the output node**: it runs `X` against the modular game of no
name at `g` with the honest keys of the output names taken from the target oracle, and outputs
the input of a logged dishonest key of an output name whose value is the value of a logged
honest key of that name, or `d0`. -/
noncomputable def outPreRed (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (d0 : CollIn I T)
    (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    OracleAdv Unit Sec (CollIn I T) :=
  .rand (modG I g noN).keyDist fun k =>
    (feed (outFeedO I g k) X (modG I g noN).init).bind fun z =>
      .ret ((outPres I g T z.2.2.2).headD d0)

/-- An element of `outPres` is the input of a logged dishonest key of an output name whose value
is the value of a logged honest key of that name. -/
theorem mem_outPres (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (st : isumState (comp I g)) (c : CollIn I T) (hc : c ∈ outPres I g T st) :
    ∃ n, I.G.out n = true ∧ ∃ e ∈ (kpOf I g st n).log, e.2.2 = false ∧
      (∃ e' ∈ (kpOf I g st n).log, e'.2.2 = true ∧ e'.2.1 = e.2.1) ∧
      ∃ k0 x, xpdInp I g st e.1 = some (k0, x) ∧ c.1 = (n, k0, x) := by
  unfold outPres at hc
  obtain ⟨n, -, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨e, he, hc⟩ := List.mem_filterMap.1 hc
  split_ifs at hc with hcond
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨hh, ho⟩, e', he', hh', hv⟩ := hcond
    rcases hxp : xpdInp I g st e.1 with _ | ⟨k0, x⟩
    · simp [hxp] at hc
    · simp only [hxp, Option.bind_some] at hc
      split_ifs at hc with hTn
      · simp only [Option.some.injEq] at hc
        exact ⟨n, ho, e, he, hh, ⟨e', he', hh', hv⟩, k0, x, hxp, by rw [← hc]⟩

/-- The converse of `mem_outPres`. -/
theorem exists_mem_outPres (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (st : isumState (comp I g)) (n : N) (hout : I.G.out n = true) (hTn : T n = true)
    (e e' : GH N SH A × Sec × Bool) (he : e ∈ (kpOf I g st n).log)
    (he' : e' ∈ (kpOf I g st n).log) (hd : e.2.2 = false) (hh : e'.2.2 = true)
    (hv : e'.2.1 = e.2.1) (k0 : Sec) (x : DIn L W Hs) (hxp : xpdInp I g st e.1 = some (k0, x))
    (hin : I.G.inK n x = true) : ∃ c ∈ outPres I g T st, c.1 = (n, k0, x) := by
  refine ⟨⟨(n, k0, x), hTn, hin⟩, ?_, rfl⟩
  unfold outPres
  refine List.mem_flatMap.2 ⟨n, Finset.mem_toList.2 (Finset.mem_univ n),
    List.mem_filterMap.2 ⟨e, he, ?_⟩⟩
  have hcond : (!e.2.2 && I.G.out n &&
      (kpOf I g st n).log.any (fun e'' => e''.2.2 && decide (e''.2.1 = e.2.1))) = true := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq]
    exact ⟨⟨hd, hout⟩, e', he', hh, hv⟩
  simp only [hcond, ↓reduceIte, hxp, Option.bind_some]
  simp [hTn, hin]

variable [Fintype Sec] [Nonempty Sec]

/-- **The bad pair at an output name is found**: at every end of a run of the finder's feed
against the target oracle at which an honest and a dishonest key of an output name have one
value, the input chosen by the finder maps to a recorded target. -/
theorem outHD_feed_support (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (d0 : CollIn I T) (hO : ∀ n, I.G.out n = true → I.G.isXpd n = true)
    (hOT : ∀ n, I.G.out n = true → T n = true)
    (hI : ∀ n, I.G.out n = true → g.I n = true)
    (hz : ∀ n, I.G.out n = true → I.G.zeroH n = false)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool)
    (k : (modG I g noN).Key)
    (z : (Bool × (modG I g noN).State) × List Sec)
    (hzs : z ∈ (OracleAdv.run (tgtOracle I.u)
      (feed (outFeedO I g k) (hopRed I noN B) (modG I g noN).init) []).support)
    (hbad : outHD I g z.1.2.2.2 = true) :
    ((collScheme I T).hash () ((outPres I g T z.1.2.2.2).headD d0)) ∈ z.2 := by
  have hO' : (modG I g noN).oracle k = fun s d => I.u.bind fun v => outFeedO I g k v s d :=
    funext fun s => funext fun d => modG_oracle_eq_feed I g k s d
  have hs : (z.1.1, z.1.2) ∈ (OracleAdv.run ((modG I g noN).oracle k) (hopRed I noN B)
      (modG I g noN).init).support := by
    rw [hO', ← run_feed_proj I.u (outFeedO I g k) (hopRed I noN B) (modG I g noN).init [],
      PMF.support_map]
    exact ⟨z, hzs, rfl⟩
  have hDis := odis_run I g hO hz B k _ hs
  have hhon0 : OHon I g ([] : List Sec) (modG I g noN).init.2.2 := by
    intro n hn e he
    have := odis_init I g hz
    change e ∈ (kpInit (L := L) (W := W) (Hs := Hs) (I.zeroOf n)).log at he
    simp [KDInst.zeroOf, hz n hn, kpInit] at he
  have hH := run_feed_inv I.u (outFeedO I g k) (fun s l => OHon I g l s.2.2)
    (fun v s l d h x hx => ohon_step I g hI k v s d l h x hx) (hopRed I noN B)
    (modG I g noN).init [] hhon0 z hzs
  simp only [outHD, decide_eq_true_eq] at hbad
  obtain ⟨n, hn, hd⟩ := hbad
  obtain ⟨e, he, e', he', hd1, hh1, hv1⟩ := dupHD_spec _ hd
  obtain ⟨k0, xx, hxp, hin, -⟩ := hDis n hn e he hd1
  obtain ⟨c, hc, -⟩ := exists_mem_outPres I g T _ n hn (hOT n hn) e e' he he' hd1 hh1 hv1 k0 xx
    hxp hin
  have hmem : (outPres I g T z.1.2.2.2).headD d0 ∈ outPres I g T z.1.2.2.2 := by
    cases hl : outPres I g T z.1.2.2.2 with
    | nil =>
      rw [hl] at hc
      simp at hc
    | cons a t => simp
  obtain ⟨n', hn', e1, he1, hd2, ⟨e2, he2, hh2, hv2⟩, k1, x1, hxp1, hc1⟩ :=
    mem_outPres I g T _ _ hmem
  obtain ⟨k2, x2, hxp2, -, hfC2⟩ := hDis n' hn' e1 he1 hd2
  rw [hxp1, Option.some.injEq, Prod.mk.injEq] at hxp2
  obtain ⟨rfl, rfl⟩ := hxp2
  have hmz := hH n' hn' e2 he2 hh2
  change I.fC _ _ _ ∈ z.2
  rw [hc1]
  change I.fC n' k1 x1 ∈ z.2
  rw [hfC2, ← hv2]
  exact hmz

/-- **An honest and a dishonest key of an output name with one value are a pre-image of a
target** found by `outPreRed`, when the output names are expanded names without a constant
handle and their honest keys are sampled. -/
theorem outHD_le_pre (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (d0 : CollIn I T)
    (hO : ∀ n, I.G.out n = true → I.G.isXpd n = true)
    (hOT : ∀ n, I.G.out n = true → T n = true)
    (hI : ∀ n, I.G.out n = true → g.I n = true)
    (hz : ∀ n, I.G.out n = true → I.G.zeroH n = false)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    (((modG I g noN).keyDist.bind fun k =>
        OracleAdv.run ((modG I g noN).oracle k) (hopRed I noN B) (modG I g noN).init).map
          fun y => outHD I g y.2.2.2) true ≤
      preAdv I.u ((collScheme I T).hash ()) (outPreRed I g T d0 (hopRed I noN B)) := by
  rw [PMF.map_bind, PMF.bind_apply]
  unfold preAdv outPreRed
  rw [OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply]
  refine tsum_le_tsum fun k => ?_
  refine mul_le_mul_right ?_ _
  have hO' : (modG I g noN).oracle k = fun s d => I.u.bind fun v => outFeedO I g k v s d :=
    funext fun s => funext fun d => modG_oracle_eq_feed I g k s d
  rw [hO', ← run_feed_proj I.u (outFeedO I g k) (hopRed I noN B) (modG I g noN).init [],
    PMF.map_comp, OracleAdv.run_bind, PMF.map_bind]
  simp only [OracleAdv.run_ret, PMF.pure_map]
  refine le_of_le_of_eq (map_true_le_of_support _ _ (fun z => decide
    (((collScheme I T).hash ()) ((outPres I g T z.1.2.2.2).headD d0) ∈ z.2)) ?_) ?_
  · intro z hz' hb
    exact decide_eq_true (outHD_feed_support I g T d0 hO hOT hI hz B k z hz' hb)
  · rw [← PMF.bind_pure_comp]
    rfl

/-- **The output node** (BDEFKK Lemma D.7, second term, with Lemma E.9, Inequality (13)): the
step from pattern `D` to pattern `F` at the output names is bounded by the pre-image advantage
of the derivation functions of the names of `T` at sampled targets, at the finder `outPreRed`,
and `q² · collProb u id`. The output names are expanded names of `T` without a constant
handle, their pattern is `D` and their honest keys are sampled. -/
theorem out_node_le (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (T : N → Bool)
    (d0 : CollIn I T)
    (hO : ∀ n, I.G.out n = true → I.G.isXpd n = true)
    (hOT : ∀ n, I.G.out n = true → T n = true)
    (hP : ∀ n, I.G.out n = true → g.P n = .D)
    (hI : ∀ n, I.G.out n = true → g.I n = true)
    (hz : ∀ n, I.G.out n = true → I.G.zeroH n = false) (q : ℕ)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool)
    (hq : (hopRed I noN B).IsQueryBound q) :
    KeyedGame.advantage (modG I g noN) (modG I (g.pat I.G.out .F) noN) (hopRed I noN B) ≤
      preAdv I.u ((collScheme I T).hash ()) (outPreRed I g T d0 (hopRed I noN B)) +
        (q : ℝ≥0∞) ^ 2 * collProb I.u id := by
  refine (out_step_le_bad I g hP (hopRed I noN B)).trans ?_
  refine (PMF.map_apply_true_le_add _ _ (fun y => outHD I g y.2.2.2)
    (fun y => outHH I g y.2.2.2) fun y _ hy => (outBad_split I g _ hy).symm).trans ?_
  exact add_le_add (outHD_le_pre I g T d0 hO hOT hI hz B) (outHH_le I g hI hz q _ hq)

end CatCrypt.Crypto.KeySchedule

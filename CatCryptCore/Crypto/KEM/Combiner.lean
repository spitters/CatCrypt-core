/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.HPKE.AuthDHKEM

/-!
# The hybrid KEM combiner is IND-CCA secure if either component is

`combine S₁ S₂ kdf` runs two KEMs in the random-oracle model with a shared random oracle on
`D₁ ⊕ D₂` (domain separation), and derives the key `kdf (k₁, k₂) (c₁, c₂)` from both keys
and both encapsulations; decapsulation of `(c₁, c₂)` decapsulates both components and
applies `kdf`, and rejects when either component rejects. This is the split-key
pseudorandom combiner of Giacon–Heuer–Poettering (PKC 2018) in the random-oracle model.

## Main definitions

* `combine` — the combiner
* `leftReduction`, `rightReduction` — IND-CCA adversaries against the first and the second
  component, each running the combiner adversary once
* `prfLeftReduction`, `prfRightReduction` — PRF distinguishers against `kdf` keyed by the
  first and by the second key (`prfLeft kdf`, `prfRight kdf`)
* `leftAdvBound`, `rightAdvBound` — the two bounds

## Main results

* `combine_indcca_left` — for every IND-CCA adversary `B` against the combiner,
  `romINDCCAAdvantage (combine S₁ S₂ kdf) B ≤ romINDCCAAdvantage S₁ (leftReduction B true) +
    PRF_q_Advantage (prfLeft kdf) (prfLeftReduction B true) +
    PRF_q_Advantage (prfLeft kdf) (prfLeftReduction B false) +
    romINDCCAAdvantage S₁ (leftReduction B false)`,
  for a first component correct for every random-oracle function and any second component.
* `combine_indcca_right` — the same with the second component, for any first component.
* `combine_indcca` — the minimum of the two bounds.
* `combine_correct` — the combiner of two KEMs correct for every random-oracle function is
  correct for every random-oracle function.
* `run_simulate_tabProg`, `run_rfOracle_eq_eager`, `uniform_bind_eval_fresh` — lazy and
  eager sampling of part of a random oracle and of a random function, and evaluation of a
  uniform function at a point the continuation does not read.

## Proof outline

For the first component and challenge bit `b`, with all random oracles sampled eagerly:

1. By correctness, decapsulation of the challenge first component returns its key, so the
   combiner's game is the real-key game of `S₁` against `leftReduction B b`
   (`romINDCCAGame_combine_eq`, `romINDCCAGame_leftReduction_true`).
2. The random-key game of `S₁` against `leftReduction B b` is the real game of the PRF
   `prfLeft kdf` against `prfLeftReduction B b` (`romINDCCAGame_leftReduction_false`,
   `realGame_prfLeftReduction`).
3. Against a random function `P`, the challenge key `P (k₂*, c*)` is independent of every
   answer of the decapsulation oracle, which reads `P` only at points `(k₂, c)` with
   `c ≠ c*`; the random-function games for both bits agree (`rf_hybGame_eq`).

The second component follows by exchanging the components (`romINDCCAGame_combine_swap`).

## References

* F. Giacon, F. Heuer, B. Poettering, *KEM Combiners*, PKC 2018, ePrint 2018/024.
* D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*, TCC 2017.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KEM.Combiner

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.KEM.Games
open CatCrypt.Crypto.PKE.FOTransformT (keyedRO extDist extDist_map_pair extDist_empty complete
  run_roOracle_map_fst_eq)
open CatCrypt.Crypto.HPKE.BaseCCA (roProg ROMCorrect isQueryBoundBy_zero isQueryBound_roProg advantage_symm)
open scoped ENNReal

/-! ## Relabelled queries -/

section MapQA

variable {D D' R R' α : Type}

/-- The oracle program `W` with each query `d` asked as `g d` and each answer `r'` read as
`h r'`. -/
def mapQA (g : D → D') (h : R' → R) : OracleAdv D R α → OracleAdv D' R' α
  | .ret a => .ret a
  | .rand p k => .rand p fun b => mapQA g h (k b)
  | .query d k => .query (g d) fun r => mapQA g h (k (h r))

theorem run_mapQA {S : Type} (O : S → D' → PMF (R' × S)) (g : D → D') (h : R' → R)
    (W : OracleAdv D R α) (s : S) :
    OracleAdv.run O (mapQA g h W) s =
      OracleAdv.run (fun s d => (O s (g d)).map (Prod.map h id)) W s := by
  induction W generalizing s with
  | ret a => rfl
  | rand p k ih => simp only [mapQA, OracleAdv.run_rand, ih]
  | query d k ih =>
    simp only [mapQA, OracleAdv.run_query, ih, PMF.bind_map]
    rfl

theorem isQueryBoundBy_mapQA (c : D' → ℕ) (g : D → D') (h : R' → R) {W : OracleAdv D R α}
    {n : ℕ} (hW : W.IsQueryBoundBy (c ∘ g) n) : (mapQA g h W).IsQueryBoundBy c n := by
  induction W generalizing n with
  | ret a => trivial
  | rand p k ih => exact fun b => ih b (hW b)
  | query d k ih => exact ⟨hW.1, fun r => ih (h r) (hW.2 (h r))⟩

theorem isQueryBoundBy_mapQA_zero (c : D' → ℕ) (g : D → D') (h : R' → R)
    (hc : ∀ d, c (g d) = 0) (W : OracleAdv D R α) : (mapQA g h W).IsQueryBoundBy c 0 := by
  refine isQueryBoundBy_mapQA c g h ?_
  have : c ∘ g = fun _ => 0 := funext hc
  rw [this]
  exact isQueryBoundBy_zero W

/-- A program against `keyedRO f` with its queries relabelled by `g` runs against
`keyedRO (f ∘ g)`. -/
theorem run_keyedRO_mapQA {H : Type} (f : D' → H) (g : D → D') (W : OracleAdv D H α) :
    OracleAdv.run (keyedRO f) (mapQA g id W) () = OracleAdv.run (keyedRO (f ∘ g)) W () := by
  rw [run_mapQA]
  congr 1
  funext s d
  simp [keyedRO, PMF.pure_map]

end MapQA

/-! ## Simulating part of the random oracle from a table -/

section Table

variable {Dt Q R H σ α : Type} [DecidableEq Dt] [Fintype Dt] [Fintype H] [Nonempty H]

variable (Q R) in
/-- The program answering a query on `Dt ⊕ Q` on the table `T`: a query `inl d` is
answered by the lazily sampled random oracle on `T`, and a query `inr q` is forwarded. -/
noncomputable def tabProg (T : Dt → Option H) : Dt ⊕ Q → OracleAdv Q R ((H ⊕ R) × (Dt → Option H))
  | .inl d => (roProg H T d).bind fun r => .ret (.inl r.1, r.2)
  | .inr q => .query q fun r => .ret (.inr r, T)

/-- The oracle answering `inl d` with `g d` and `inr q` with `O`. -/
noncomputable def mixOracle (g : Dt → H) (O : σ → Q → PMF (R × σ)) (s : σ) :
    Dt ⊕ Q → PMF ((H ⊕ R) × σ)
  | .inl d => PMF.pure (.inl (g d), s)
  | .inr q => (O s q).map fun x => (.inr x.1, x.2)

omit [Fintype Dt] in
theorem tabProg_cost (c : Q → ℕ) (T : Dt → Option H) (x : Dt ⊕ Q) :
    (tabProg Q R T x).IsQueryBoundBy c (Sum.elim (fun _ => 0) c x) := by
  cases x with
  | inl d =>
    simp only [tabProg, roProg]
    split
    · trivial
    · exact fun _ => trivial
  | inr q => exact ⟨le_rfl, fun _ => trivial⟩

/-- **Simulation of part of the random oracle.** A run of the simulation by `tabProg` from
the table `T` against the oracle `O` has the output distribution of a run of `W` against
`mixOracle g O` for `g` drawn uniformly among the functions agreeing with `T`. -/
theorem run_simulate_tabProg (O : σ → Q → PMF (R × σ)) (W : OracleAdv (Dt ⊕ Q) (H ⊕ R) α)
    (T : Dt → Option H) (s : σ) :
    (OracleAdv.run O (OracleAdv.simulate (tabProg Q R) W T) s).map (fun x => x.1.1) =
      (extDist T).bind fun g => (OracleAdv.run (mixOracle g O) W s).map Prod.fst := by
  induction W generalizing T s with
  | ret a => simp [OracleAdv.simulate, PMF.pure_map]
  | rand p k ih =>
    simp only [OracleAdv.simulate, OracleAdv.run_rand, PMF.map_bind, ih]
    exact PMF.bind_comm _ _ _
  | query x k ih =>
    cases x with
    | inl d =>
      simp only [OracleAdv.simulate, OracleAdv.run_query, mixOracle, PMF.pure_bind]
      cases hT : T d with
      | some h =>
        simp only [tabProg, roProg, hT, OracleAdv.bind_ret, ih]
        simp only [extDist, PMF.bind_map, Function.comp_def, complete, hT, Option.getD_some]
      | none =>
        simp only [tabProg, roProg, hT, OracleAdv.run_bind, OracleAdv.run_rand, OracleAdv.run_ret,
          PMF.pure_bind, PMF.bind_bind, PMF.map_bind, ih]
        have hp := extDist_map_pair T d hT
        calc _ = (PMF.uniformFintype H).bind fun r =>
              ((extDist (Function.update T d (some r))).map fun f => (r, f)).bind fun p =>
                (OracleAdv.run (mixOracle p.2 O) (k (.inl p.1)) s).map Prod.fst := by
              simp only [PMF.bind_map, Function.comp_def]
          _ = ((extDist T).map fun f => (f d, f)).bind fun p =>
                (OracleAdv.run (mixOracle p.2 O) (k (.inl p.1)) s).map Prod.fst := by
              rw [hp, PMF.bind_bind]
          _ = _ := by simp only [PMF.bind_map, Function.comp_def]
    | inr q =>
      simp only [OracleAdv.simulate, tabProg, OracleAdv.bind, OracleAdv.run_query,
        PMF.map_bind, ih, mixOracle, PMF.bind_map,
        Function.comp_def]
      exact PMF.bind_comm _ _ _

end Table

/-! ## The IND-CCA game with an eagerly sampled random oracle -/

section Eager

variable {PK SK K C D H : Type} [DecidableEq D] [Fintype H] [Nonempty H] [DecidableEq C]

/-- The distribution of encapsulation to `pk` against the random-oracle function `f`. -/
noncomputable def encD (S : ROMScheme PK SK K C D H) (f : D → H) (pk : PK) : PMF (K × C) :=
  (OracleAdv.run (keyedRO f) (S.encaps pk) ()).map Prod.fst

/-- The distribution of decapsulation of `c` with `sk` against the random-oracle function
`f`. -/
noncomputable def decD (S : ROMScheme PK SK K C D H) (f : D → H) (sk : SK) (c : C) :
    PMF (Option K) :=
  (OracleAdv.run (keyedRO f) (S.decaps sk c) ()).map Prod.fst

/-- The oracle of the IND-CCA game for the random-oracle function `f`, the decapsulation
distributions `dec` and the challenge `c*`: `inl d` is answered with `f d`, `inr c*` with
`none`, and `inr c` otherwise from `dec c`. -/
noncomputable def ccaO {K : Type} (f : D → H) (dec : C → PMF (Option K)) (cstar : C) (_ : Unit) :
    D ⊕ C → PMF ((H ⊕ Option K) × Unit)
  | .inl d => PMF.pure (.inl (f d), ())
  | .inr c => if c = cstar then PMF.pure (.inr none, ()) else (dec c).map fun o => (.inr o, ())

omit [DecidableEq D] [Fintype H] [Nonempty H] in
/-- Answering `ccaProg` against the random-oracle function `f` is the oracle `ccaO`. -/
theorem run_ccaProg_keyedRO (S : ROMScheme PK SK K C D H) (f : D → H) (sk : SK) (cstar : C) :
    (fun u x => OracleAdv.run (keyedRO f) (HPKE.BaseCCA.ccaProg S sk cstar x) u) =
      ccaO f (decD S f sk) cstar := by
  funext u x
  cases x with
  | inl d => simp [HPKE.BaseCCA.ccaProg, ccaO, keyedRO]
  | inr c =>
    simp only [HPKE.BaseCCA.ccaProg, ccaO]
    split_ifs
    · simp
    · simp only [OracleAdv.run_bind, OracleAdv.run_ret, decD, PMF.map_comp]
      rfl

/-- The IND-CCA experiment in the random-oracle model with the oracle sampled eagerly, in
terms of `encD`, `decD` and `ccaO`. -/
theorem romINDCCAGame_eq_ccaO [Fintype D] [Fintype K] [Nonempty K] (S : ROMScheme PK SK K C D H)
    {qH qD : ℕ} (B : ROMINDCCAAdversary PK K C D H qH qD) (b : Bool) :
    romINDCCAGame S B b = S.keygen.bind fun kp =>
      (PMF.uniformFintype (D → H)).bind fun f => (encD S f kp.1).bind fun e =>
        (PMF.uniformFintype K).bind fun k₁ =>
          (OracleAdv.run (ccaO f (decD S f kp.2) e.2) (B.run kp.1 e.2 (if b then e.1 else k₁))
            ()).map Prod.fst := by
  rw [HPKE.AuthDHKEM.romINDCCAGame_eq_eager]
  refine congrArg _ (funext fun kp => congrArg _ (funext fun f => ?_))
  simp only [HPKE.AuthDHKEM.ccaProgram, OracleAdv.run_bind, OracleAdv.run_rand, PMF.map_bind,
    encD, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun e => congrArg _ (funext fun k₁ => ?_))
  rw [OracleAdv.run_subst, run_ccaProg_keyedRO]

omit [DecidableEq D] [Fintype H] [Nonempty H] in
theorem run_keyedRO_eq_map {α : Type} (f : D → H) (W : OracleAdv D H α) :
    OracleAdv.run (keyedRO f) W () = ((OracleAdv.run (keyedRO f) W ()).map Prod.fst).map
      fun a => (a, ()) := by
  rw [PMF.map_comp]
  conv_lhs => rw [← PMF.map_id (OracleAdv.run (keyedRO f) W ())]
  rfl

omit [DecidableEq D] [Fintype H] [Nonempty H] [DecidableEq C] in
/-- Correctness for every random-oracle function in terms of `encD` and `decD`. -/
theorem romCorrect_iff (S : ROMScheme PK SK K C D H) :
    ROMCorrect S ↔ ∀ kp ∈ S.keygen.support, ∀ f : D → H, ∀ e ∈ (encD S f kp.1).support,
      decD S f kp.2 e.2 = PMF.pure (some e.1) := by
  constructor
  · intro h kp hkp f e he
    obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
    exact h kp hkp f x hx
  · intro h kp hkp f e he
    exact h kp hkp f e.1 ((PMF.mem_support_map_iff _ _ _).mpr ⟨e, he, rfl⟩)

end Eager

/-! ## The combiner -/

section Scheme

variable {PK₁ SK₁ K₁ C₁ D₁ PK₂ SK₂ K₂ C₂ D₂ H Kc : Type}

/-- The combined key of the component decapsulation results `o₁`, `o₂` for the encapsulation
`c`: `kdf (k₁, k₂) c` when both components return a key, and `none` otherwise. -/
def combKey (kdf : K₁ × K₂ → C₁ × C₂ → Kc) (o₁ : Option K₁) (o₂ : Option K₂) (c : C₁ × C₂) :
    Option Kc :=
  o₁.bind fun k₁ => o₂.map fun k₂ => kdf (k₁, k₂) c

/-- **The KEM combiner.** Key generation runs both key generations; encapsulation runs both
encapsulations, with the random-oracle queries of the first on `inl` and of the second on
`inr`, and returns `kdf (k₁, k₂) (c₁, c₂)`; decapsulation runs both decapsulations and
returns `combKey kdf o₁ o₂ (c₁, c₂)`. -/
noncomputable def combine (S₁ : ROMScheme PK₁ SK₁ K₁ C₁ D₁ H) (S₂ : ROMScheme PK₂ SK₂ K₂ C₂ D₂ H)
    (kdf : K₁ × K₂ → C₁ × C₂ → Kc) :
    ROMScheme (PK₁ × PK₂) (SK₁ × SK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H where
  keygen := S₁.keygen.bind fun a => S₂.keygen.map fun b => ((a.1, b.1), (a.2, b.2))
  encaps pk := (mapQA Sum.inl id (S₁.encaps pk.1)).bind fun e₁ =>
    (mapQA Sum.inr id (S₂.encaps pk.2)).bind fun e₂ =>
      .ret (kdf (e₁.1, e₂.1) (e₁.2, e₂.2), (e₁.2, e₂.2))
  decaps sk c := (mapQA Sum.inl id (S₁.decaps sk.1 c.1)).bind fun o₁ =>
    (mapQA Sum.inr id (S₂.decaps sk.2 c.2)).bind fun o₂ => .ret (combKey kdf o₁ o₂ c)

theorem encD_combine (S₁ : ROMScheme PK₁ SK₁ K₁ C₁ D₁ H) (S₂ : ROMScheme PK₂ SK₂ K₂ C₂ D₂ H)
    (kdf : K₁ × K₂ → C₁ × C₂ → Kc) (f : D₁ ⊕ D₂ → H) (pk : PK₁ × PK₂) :
    encD (combine S₁ S₂ kdf) f pk = (encD S₁ (f ∘ Sum.inl) pk.1).bind fun e₁ =>
      (encD S₂ (f ∘ Sum.inr) pk.2).map fun e₂ =>
        (kdf (e₁.1, e₂.1) (e₁.2, e₂.2), (e₁.2, e₂.2)) := by
  simp only [encD, combine, OracleAdv.run_bind, run_keyedRO_mapQA, OracleAdv.run_ret,
    PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map]
  refine congrArg _ (funext fun e₁ => ?_)
  obtain ⟨e₁, ⟨⟩⟩ := e₁
  rw [run_keyedRO_mapQA, PMF.map_comp]
  rfl

theorem decD_combine (S₁ : ROMScheme PK₁ SK₁ K₁ C₁ D₁ H) (S₂ : ROMScheme PK₂ SK₂ K₂ C₂ D₂ H)
    (kdf : K₁ × K₂ → C₁ × C₂ → Kc) (f : D₁ ⊕ D₂ → H) (sk : SK₁ × SK₂) (c : C₁ × C₂) :
    decD (combine S₁ S₂ kdf) f sk c = (decD S₁ (f ∘ Sum.inl) sk.1 c.1).bind fun o₁ =>
      (decD S₂ (f ∘ Sum.inr) sk.2 c.2).map fun o₂ => combKey kdf o₁ o₂ c := by
  simp only [decD, combine, OracleAdv.run_bind, run_keyedRO_mapQA, OracleAdv.run_ret,
    PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map]
  refine congrArg _ (funext fun o₁ => ?_)
  obtain ⟨o₁, ⟨⟩⟩ := o₁
  rw [run_keyedRO_mapQA, PMF.map_comp]
  rfl

/-- **Correctness of the combiner.** If both components are correct for every random-oracle
function, so is the combiner. -/
theorem combine_correct (S₁ : ROMScheme PK₁ SK₁ K₁ C₁ D₁ H) (S₂ : ROMScheme PK₂ SK₂ K₂ C₂ D₂ H)
    (kdf : K₁ × K₂ → C₁ × C₂ → Kc) (h₁ : ROMCorrect S₁) (h₂ : ROMCorrect S₂) :
    ROMCorrect (combine S₁ S₂ kdf) := by
  rw [romCorrect_iff] at h₁ h₂ ⊢
  intro kp hkp f e he
  simp only [combine, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hkp
  obtain ⟨a, ha, b, hb, rfl⟩ := hkp
  rw [encD_combine] at he
  simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at he
  obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := he
  rw [decD_combine]
  simp only [h₁ a ha _ e₁ he₁, h₂ b hb _ e₂ he₂, PMF.pure_bind, PMF.pure_map, combKey,
    Option.bind_some, Option.map_some]

end Scheme

/-! ## The reductions for a secure first component -/

section Left

variable {PK₁ SK₁ K₁ C₁ D₁ PK₂ SK₂ K₂ C₂ D₂ H Kc : Type} [DecidableEq D₁] [DecidableEq D₂]
  [Fintype H] [Nonempty H] [DecidableEq C₁] [DecidableEq C₂]
  (S₁ : ROMScheme PK₁ SK₁ K₁ C₁ D₁ H) (S₂ : ROMScheme PK₂ SK₂ K₂ C₂ D₂ H)
  (kdf : K₁ × K₂ → C₁ × C₂ → Kc)

/-- `kdf` as a function keyed by the first key, on the second key and the encapsulation. -/
def prfLeft (kdf : K₁ × K₂ → C₁ × C₂ → Kc) (k₁ : K₁) (x : K₂ × (C₁ × C₂)) : Kc :=
  kdf (k₁, x.1) x.2

/-- The random-oracle answer read from an answer of the reduction's oracle. -/
noncomputable def ansH {R : Type} : H ⊕ R → H := Sum.elim id fun _ => Classical.arbitrary H

/-- The answer of the right summand read from an answer of the reduction's oracle. -/
noncomputable def ansR {R : Type} [Nonempty R] : H ⊕ R → R :=
  Sum.elim (fun _ => Classical.arbitrary R) id

/-- The decapsulation answer read from an answer of the first-component oracle. -/
def ansDec {K : Type} : H ⊕ Option K → Option K := Sum.elim (fun _ => none) id

/-- The oracle of the hybrid experiments for the random-oracle function `f`, the component
decapsulation distributions `dec₁`, `dec₂`, the function `P` and the challenge `c*`: a
random-oracle query is answered by `f`; the challenge by `none`; a query `(c₁*, c₂)` with the
challenge first component by `P (k₂, (c₁*, c₂))` on the second-component key `k₂`; and any
other query by `combKey kdf` of both decapsulations. -/
noncomputable def hybO (f : D₁ ⊕ D₂ → H) (dec₁ : C₁ → PMF (Option K₁))
    (dec₂ : C₂ → PMF (Option K₂)) (P : K₂ × (C₁ × C₂) → Kc) (cstar : C₁ × C₂) (_ : Unit) :
    (D₁ ⊕ D₂) ⊕ (C₁ × C₂) → PMF ((H ⊕ Option Kc) × Unit)
  | .inl d => PMF.pure (.inl (f d), ())
  | .inr c => if c = cstar then PMF.pure (.inr none, ()) else
      if c.1 = cstar.1 then (dec₂ c.2).map fun o₂ => (.inr (o₂.map fun k₂ => P (k₂, c)), ())
      else (dec₁ c.1).bind fun o₁ => (dec₂ c.2).map fun o₂ => (.inr (combKey kdf o₁ o₂ c), ())

/-- The hybrid experiment for fixed key pairs, random-oracle function `f`, challenge first
component `c₁`, second-component encapsulation `e₂`, function `P` and independent key `u`: `B`
receives `P (k₂, c*)` when `b = true` and `u` when `b = false`, and runs against `hybO`. -/
noncomputable def hybRun {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) (b : Bool)
    (kp₁ : PK₁ × SK₁) (kp₂ : PK₂ × SK₂) (f : D₁ ⊕ D₂ → H) (c₁ : C₁) (e₂ : K₂ × C₂)
    (P : K₂ × (C₁ × C₂) → Kc) (u : Kc) : PMF Bool :=
  (OracleAdv.run (hybO kdf f (decD S₁ (f ∘ Sum.inl) kp₁.2) (decD S₂ (f ∘ Sum.inr) kp₂.2) P
      (c₁, e₂.2))
    (B.run (kp₁.1, kp₂.1) (c₁, e₂.2) (if b then P (e₂.1, (c₁, e₂.2)) else u)) ()).map Prod.fst

variable [Fintype Kc] [Nonempty Kc]

/-- The program of `leftReduction` answering one query of `B`, for the second secret key
`sk₂`, the challenge `c*` and the key `k`: a random-oracle query on `inl` is forwarded to the
random oracle of the first component, one on `inr` to the table; a decapsulation query with
the challenge first component decapsulates the second component against the table and applies
`kdf` with `k`; any other decapsulation query forwards the first component to the
decapsulation oracle and decapsulates the second against the table. -/
noncomputable def leftProg (sk₂ : SK₂) (cstar : C₁ × C₂) (k : K₁) :
    (D₁ ⊕ D₂) ⊕ (C₁ × C₂) →
      OracleAdv (D₂ ⊕ (D₁ ⊕ C₁)) (H ⊕ (H ⊕ Option K₁)) (H ⊕ Option Kc)
  | .inl (.inl d₁) => .query (.inr (.inl d₁)) fun a => .ret (.inl (ansH (ansR a)))
  | .inl (.inr d₂) => .query (.inl d₂) fun a => .ret (.inl (ansH a))
  | .inr c => if c = cstar then .ret (.inr none) else
      if c.1 = cstar.1 then
        (mapQA Sum.inl ansH (S₂.decaps sk₂ c.2)).bind fun o₂ =>
          .ret (.inr (o₂.map fun k₂ => kdf (k, k₂) c))
      else .query (.inr (.inr c.1)) fun a =>
        (mapQA Sum.inl ansH (S₂.decaps sk₂ c.2)).bind fun o₂ =>
          .ret (.inr (combKey kdf (ansDec (ansR a)) o₂ c))

/-- The body of `leftReduction` before the table simulation: encapsulate the second component
against the table, and run `B` once with `leftProg`. -/
noncomputable def leftBody {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) (b : Bool)
    (kp₂ : PK₂ × SK₂) (pk₁ : PK₁) (c₁ : C₁) (k : K₁) (u : Kc) :
    OracleAdv (D₂ ⊕ (D₁ ⊕ C₁)) (H ⊕ (H ⊕ Option K₁)) Bool :=
  (mapQA Sum.inl ansH (S₂.encaps kp₂.1)).bind fun e₂ =>
    OracleAdv.subst (leftProg S₂ kdf kp₂.2 (c₁, e₂.2) k)
      (B.run (pk₁, kp₂.1) (c₁, e₂.2) (if b then kdf (k, e₂.1) (c₁, e₂.2) else u))

omit [DecidableEq D₁] [DecidableEq D₂] [Fintype H] [Fintype Kc] [Nonempty Kc] in
theorem leftProg_cost (x y : ℕ) (sk₂ : SK₂) (cstar : C₁ × C₂) (k : K₁)
    (q : (D₁ ⊕ D₂) ⊕ (C₁ × C₂)) :
    (leftProg (H := H) (Kc := Kc) S₂ kdf sk₂ cstar k q).IsQueryBoundBy
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => x) fun _ => y))
      (Sum.elim (fun _ => x) (fun _ => y) q) := by
  rcases q with (d₁ | d₂) | c
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · simp only [leftProg, Sum.elim_inr]
    split_ifs
    · trivial
    · refine OracleAdv.IsQueryBoundBy.mono (a := 0 + 0) ?_ (Nat.zero_le _)
      exact OracleAdv.isQueryBoundBy_bind
        (isQueryBoundBy_mapQA_zero _ Sum.inl ansH (fun _ => rfl) _) fun _ => trivial
    · refine ⟨le_rfl, fun a => ?_⟩
      refine OracleAdv.IsQueryBoundBy.mono (a := 0 + 0) ?_ (Nat.zero_le _)
      exact OracleAdv.isQueryBoundBy_bind
        (isQueryBoundBy_mapQA_zero _ Sum.inl ansH (fun _ => rfl) _) fun _ => trivial

omit [DecidableEq D₁] [DecidableEq D₂] [Fintype H] [Fintype Kc] [Nonempty Kc] in
theorem leftBody_cost (x y n : ℕ) {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) (b : Bool)
    (kp₂ : PK₂ × SK₂) (pk₁ : PK₁) (c₁ : C₁) (k : K₁) (u : Kc)
    (hB : ∀ pk c k', (B.run pk c k').IsQueryBoundBy (Sum.elim (fun _ => x) fun _ => y) n) :
    (leftBody S₂ kdf B b kp₂ pk₁ c₁ k u).IsQueryBoundBy
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => x) fun _ => y)) n := by
  have h := OracleAdv.isQueryBoundBy_bind (a := 0)
    (c := Sum.elim (fun _ => 0) (Sum.elim (fun _ => x) fun _ => y))
    (isQueryBoundBy_mapQA_zero _ Sum.inl ansH (fun _ => rfl) (S₂.encaps kp₂.1))
    (f := fun e₂ => OracleAdv.subst (leftProg S₂ kdf kp₂.2 (c₁, e₂.2) k)
      (B.run (pk₁, kp₂.1) (c₁, e₂.2) (if b then kdf (k, e₂.1) (c₁, e₂.2) else u))) (b := n)
    fun e₂ => OracleAdv.isQueryBoundBy_subst _ _ (leftProg_cost S₂ kdf x y kp₂.2 (c₁, e₂.2) k)
      (hB _ _ _)
  simpa [leftBody] using h

/-- **The IND-CCA adversary against the first component.** On `(pk₁, c₁*, k)` it generates
a second key pair, samples an independent combined key `u`, and runs `B` once on
`((pk₁, pk₂), (c₁*, c₂*), key)` with `key = kdf (k, k₂*) (c₁*, c₂*)` when `b = true` and
`key = u` when `b = false`, where `(k₂*, c₂*)` is a second-component encapsulation. It answers
the random-oracle queries of the second component from a lazily sampled table, forwards the
others, and forwards one decapsulation query per decapsulation query of `B` whose first
component differs from `c₁*`. -/
noncomputable def leftReduction {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) (b : Bool) :
    ROMINDCCAAdversary PK₁ K₁ C₁ D₁ H qH qD where
  run pk₁ c₁ k := .rand S₂.keygen fun kp₂ => .rand (PMF.uniformFintype Kc) fun u =>
    (OracleAdv.simulate (tabProg (D₁ ⊕ C₁) (H ⊕ Option K₁)) (leftBody S₂ kdf B b kp₂ pk₁ c₁ k u)
      emptyTable).bind fun y => .ret y.1
  isQueryBoundH pk₁ c₁ k kp₂ u := by
    simpa using OracleAdv.isQueryBoundBy_bind (b := 0)
      (OracleAdv.isQueryBoundBy_simulate _ _ _ (tabProg_cost _)
        (leftBody_cost S₂ kdf 1 0 qH B b kp₂ pk₁ c₁ k u B.isQueryBoundH) emptyTable)
      (f := fun y => .ret y.1) fun _ => trivial
  isQueryBoundD pk₁ c₁ k kp₂ u := by
    simpa using OracleAdv.isQueryBoundBy_bind (b := 0)
      (OracleAdv.isQueryBoundBy_simulate _ _ _ (tabProg_cost _)
        (leftBody_cost S₂ kdf 0 1 qD B b kp₂ pk₁ c₁ k u B.isQueryBoundD) emptyTable)
      (f := fun y => .ret y.1) fun _ => trivial

/-- The program of `prfLeftReduction` answering one query of `B`, for the secret keys `sk₁`,
`sk₂` and the challenge `c*`: a random-oracle query is forwarded to the table; a
decapsulation query with the challenge first component decapsulates the second component
against the table and, on a key `k₂`, queries the PRF oracle at `(k₂, c)`; any other
decapsulation query decapsulates both components against the table and applies `kdf`. -/
noncomputable def prfProg (sk₁ : SK₁) (sk₂ : SK₂) (cstar : C₁ × C₂) :
    (D₁ ⊕ D₂) ⊕ (C₁ × C₂) →
      OracleAdv ((D₁ ⊕ D₂) ⊕ (K₂ × (C₁ × C₂))) (H ⊕ Kc) (H ⊕ Option Kc)
  | .inl d => .query (.inl d) fun a => .ret (.inl (ansH a))
  | .inr c => if c = cstar then .ret (.inr none) else
      if c.1 = cstar.1 then
        (mapQA (Sum.inl ∘ Sum.inr) ansH (S₂.decaps sk₂ c.2)).bind fun o₂ =>
          match o₂ with
          | none => .ret (.inr none)
          | some k₂ => .query (.inr (k₂, c)) fun a => .ret (.inr (some (ansR a)))
      else
        (mapQA (Sum.inl ∘ Sum.inl) ansH (S₁.decaps sk₁ c.1)).bind fun o₁ =>
          (mapQA (Sum.inl ∘ Sum.inr) ansH (S₂.decaps sk₂ c.2)).bind fun o₂ =>
            .ret (.inr (combKey kdf o₁ o₂ c))

/-- The body of `prfLeftReduction` before the table simulation: encapsulate both components
against the table, obtain the key from the PRF oracle at `(k₂*, c*)` when `b = true` or take
`u` when `b = false`, and run `B` once with `prfProg`. -/
noncomputable def prfBody {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) (b : Bool)
    (kp₁ : PK₁ × SK₁) (kp₂ : PK₂ × SK₂) (u : Kc) :
    OracleAdv ((D₁ ⊕ D₂) ⊕ (K₂ × (C₁ × C₂))) (H ⊕ Kc) Bool :=
  (mapQA (Sum.inl ∘ Sum.inl) ansH (S₁.encaps kp₁.1)).bind fun e₁ =>
    (mapQA (Sum.inl ∘ Sum.inr) ansH (S₂.encaps kp₂.1)).bind fun e₂ =>
      OracleAdv.bind (if b then OracleAdv.query (Sum.inr (e₂.1, (e₁.2, e₂.2)))
          (fun a => OracleAdv.ret (ansR a)) else OracleAdv.ret u)
        fun key =>
          OracleAdv.subst (prfProg S₁ S₂ kdf kp₁.2 kp₂.2 (e₁.2, e₂.2))
            (B.run (kp₁.1, kp₂.1) (e₁.2, e₂.2) key)

/-- **The PRF distinguisher for the key-derivation function keyed by the first key.** It
generates both key pairs, samples an independent combined key `u`, encapsulates both
components against a lazily sampled random-oracle table, and runs `B` once on the challenge
with the key read from its oracle at `(k₂*, c*)` (`b = true`) or `u` (`b = false`). It
answers decapsulation queries with both secret keys, querying its oracle at `(k₂, c)` for
each decapsulation query `c` with the challenge first component and second-component key
`k₂`. -/
noncomputable def prfLeftReduction {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) (b : Bool) :
    OracleAdv (K₂ × (C₁ × C₂)) Kc Bool :=
  .rand S₁.keygen fun kp₁ => .rand S₂.keygen fun kp₂ => .rand (PMF.uniformFintype Kc) fun u =>
    (OracleAdv.simulate (tabProg (K₂ × (C₁ × C₂)) Kc) (prfBody S₁ S₂ kdf B b kp₁ kp₂ u)
      emptyTable).bind fun y => .ret y.1

/-! ### The reductions with eagerly sampled oracles -/

omit [DecidableEq D₁] [DecidableEq D₂] [DecidableEq C₁] [DecidableEq C₂] [Fintype Kc]
  [Nonempty Kc] [Fintype H] in
theorem run_mixOracle_mapQA {Dt Q R D α : Type} [Nonempty R] (g : Dt → H)
    (O : Unit → Q → PMF (R × Unit)) (j : D → Dt) (W : OracleAdv D H α) :
    OracleAdv.run (mixOracle g O) (mapQA (fun d => Sum.inl (j d)) ansH W) () =
      OracleAdv.run (keyedRO (g ∘ j)) W () := by
  rw [run_mapQA]
  congr 1
  funext s d
  cases s
  simp [mixOracle, keyedRO, ansH, PMF.pure_map]

omit [DecidableEq D₁] [DecidableEq D₂] [Fintype H] [Fintype Kc] [Nonempty Kc] in
/-- Answering `leftProg` against the mixed oracle of `g` and the IND-CCA oracle of the first
component is the hybrid oracle `hybO` with `prfLeft kdf k`. -/
theorem run_leftProg_mixOracle (f₁ : D₁ → H) (dec₁ : C₁ → PMF (Option K₁)) (g : D₂ → H)
    (sk₂ : SK₂) (cstar : C₁ × C₂) (k : K₁) :
    (fun s q => OracleAdv.run (mixOracle g (ccaO f₁ dec₁ cstar.1))
        (leftProg S₂ kdf sk₂ cstar k q) s) =
      hybO kdf (Sum.elim f₁ g) dec₁ (decD S₂ g sk₂) (prfLeft kdf k) cstar := by
  funext s q
  cases s
  rcases q with (d₁ | d₂) | c
  · simp [leftProg, hybO, mixOracle, ccaO, ansH, ansR]
  · simp [leftProg, hybO, mixOracle, ansH]
  · simp only [leftProg, hybO]
    split_ifs with h₁ h₂
    · simp
    · have := run_mixOracle_mapQA g (ccaO f₁ dec₁ cstar.1) id (S₂.decaps sk₂ c.2)
      simp only [OracleAdv.run_bind, OracleAdv.run_ret, decD, PMF.map_comp, Function.comp_def]
      rw [show mapQA Sum.inl ansH (S₂.decaps sk₂ c.2) =
        mapQA (fun d => Sum.inl (id d)) ansH (S₂.decaps sk₂ c.2) from rfl, this]
      rfl
    · have := run_mixOracle_mapQA g (ccaO f₁ dec₁ cstar.1) id (S₂.decaps sk₂ c.2)
      simp only [OracleAdv.run_query, mixOracle, ccaO, h₂, ite_false, PMF.bind_map, Function.comp_def, OracleAdv.run_bind, OracleAdv.run_ret,
        ansR, ansDec, Sum.elim_inr, id]
      refine congrArg _ (funext fun o₁ => ?_)
      rw [show mapQA Sum.inl ansH (S₂.decaps sk₂ c.2) =
        mapQA (fun d => Sum.inl (id d)) ansH (S₂.decaps sk₂ c.2) from rfl, this]
      simp only [decD, PMF.map_comp]
      rfl

omit [DecidableEq C₂] [Fintype Kc] [Nonempty Kc] in
theorem run_map_fst_bind_ret {Q R S α β : Type} (O : S → Q → PMF (R × S)) (W : OracleAdv Q R (α × β))
    (s : S) :
    (OracleAdv.run O (W.bind fun y => .ret y.1) s).map Prod.fst =
      (OracleAdv.run O W s).map fun x => x.1.1 := by
  rw [OracleAdv.run_bind, PMF.map_bind]
  simp only [OracleAdv.run_ret, PMF.pure_map]
  rw [PMF.map, PMF.bind]
  rfl

omit [DecidableEq D₁] in
/-- The run of `leftReduction B b` in the IND-CCA game of the first component with the
random-oracle function `f₁`, the secret key `sk₁`, the challenge `c₁` and the key `k`: the
second key pair, the key `u`, the second random-oracle function `g` and the second
encapsulation are sampled, and `B` runs in `hybRun` with the function `prfLeft kdf k`. -/
theorem run_leftReduction [Fintype D₂] (f₁ : D₁ → H) (sk₁ : SK₁) (pk₁ : PK₁) (c₁ : C₁) (k : K₁)
    {qH qD : ℕ} (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) (b : Bool) :
    (OracleAdv.run (ccaO f₁ (decD S₁ f₁ sk₁) c₁) ((leftReduction S₂ kdf B b).run pk₁ c₁ k)
        ()).map Prod.fst =
      S₂.keygen.bind fun kp₂ => (PMF.uniformFintype Kc).bind fun u =>
        (PMF.uniformFintype (D₂ → H)).bind fun g => (encD S₂ g kp₂.1).bind fun e₂ =>
          hybRun S₁ S₂ kdf B b (pk₁, sk₁) kp₂ (Sum.elim f₁ g) c₁ e₂ (prfLeft kdf k) u := by
  simp only [leftReduction, OracleAdv.run_rand, PMF.map_bind]
  refine congrArg _ (funext fun kp₂ => congrArg _ (funext fun u => ?_))
  rw [run_map_fst_bind_ret, run_simulate_tabProg, extDist_empty]
  refine congrArg _ (funext fun g => ?_)
  simp only [leftBody, OracleAdv.run_bind]
  rw [show mapQA Sum.inl ansH (S₂.encaps kp₂.1) =
    mapQA (fun d => Sum.inl (id d)) ansH (S₂.encaps kp₂.1) from rfl, run_mixOracle_mapQA,
    run_keyedRO_eq_map, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun e₂ => ?_)
  have hU := run_leftProg_mixOracle S₂ kdf f₁ (decD S₁ f₁ sk₁) g kp₂.2 (c₁, e₂.2) k
  simp only [Function.comp_def]
  rw [OracleAdv.run_subst, hU]
  rfl

omit [DecidableEq D₁] [DecidableEq D₂] [Fintype H] [Fintype Kc] in
/-- Answering `prfProg` against the mixed oracle of `f` and the function `P` is the hybrid
oracle `hybO` with `P`. -/
theorem run_prfProg_mixOracle (f : D₁ ⊕ D₂ → H) (P : K₂ × (C₁ × C₂) → Kc) (sk₁ : SK₁)
    (sk₂ : SK₂) (cstar : C₁ × C₂) :
    (fun s q => OracleAdv.run (mixOracle f (keyedRO P)) (prfProg S₁ S₂ kdf sk₁ sk₂ cstar q) s) =
      hybO kdf f (decD S₁ (f ∘ Sum.inl) sk₁) (decD S₂ (f ∘ Sum.inr) sk₂) P cstar := by
  funext s q
  cases s
  rcases q with d | c
  · simp [prfProg, hybO, mixOracle, ansH]
  · simp only [prfProg, hybO]
    have h₁ := run_mixOracle_mapQA f (keyedRO P) Sum.inl (S₁.decaps sk₁ c.1)
    have h₂ := run_mixOracle_mapQA f (keyedRO P) Sum.inr (S₂.decaps sk₂ c.2)
    split_ifs with hc hc₁
    · simp
    · rw [show mapQA (Sum.inl ∘ Sum.inr) ansH (S₂.decaps sk₂ c.2) =
        mapQA (fun d => Sum.inl (Sum.inr d)) ansH (S₂.decaps sk₂ c.2) from rfl,
        OracleAdv.run_bind, h₂, run_keyedRO_eq_map, PMF.bind_map]
      simp only [decD, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
      refine congrArg _ (funext fun x => ?_)
      rcases x with ⟨_ | k₂, ⟨⟩⟩ <;> simp [keyedRO, mixOracle, ansR]
    · rw [show mapQA (Sum.inl ∘ Sum.inr) ansH (S₂.decaps sk₂ c.2) =
        mapQA (fun d => Sum.inl (Sum.inr d)) ansH (S₂.decaps sk₂ c.2) from rfl,
        show mapQA (Sum.inl ∘ Sum.inl) ansH (S₁.decaps sk₁ c.1) =
        mapQA (fun d => Sum.inl (Sum.inl d)) ansH (S₁.decaps sk₁ c.1) from rfl,
        OracleAdv.run_bind, h₁, run_keyedRO_eq_map, PMF.bind_map]
      simp only [decD, Function.comp_def]
      refine congrArg _ (funext fun o₁ => ?_)
      rw [OracleAdv.run_bind, h₂, run_keyedRO_eq_map, PMF.bind_map]
      rfl

/-- The run of `prfLeftReduction B b` against the function `P`: the key pairs, the key `u`,
the random-oracle function `f` and both encapsulations are sampled, and `B` runs in `hybRun`
with `P`. -/
theorem run_prfLeftReduction [Fintype D₁] [Fintype D₂] (P : K₂ × (C₁ × C₂) → Kc) {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) (b : Bool) :
    (OracleAdv.run (keyedRO P) (prfLeftReduction S₁ S₂ kdf B b) ()).map Prod.fst =
      S₁.keygen.bind fun kp₁ => S₂.keygen.bind fun kp₂ => (PMF.uniformFintype Kc).bind fun u =>
        (PMF.uniformFintype (D₁ ⊕ D₂ → H)).bind fun f =>
          (encD S₁ (f ∘ Sum.inl) kp₁.1).bind fun e₁ => (encD S₂ (f ∘ Sum.inr) kp₂.1).bind fun e₂ =>
            hybRun S₁ S₂ kdf B b kp₁ kp₂ f e₁.2 e₂ P u := by
  simp only [prfLeftReduction, OracleAdv.run_rand, PMF.map_bind]
  refine congrArg _ (funext fun kp₁ => congrArg _ (funext fun kp₂ =>
    congrArg _ (funext fun u => ?_)))
  rw [run_map_fst_bind_ret, run_simulate_tabProg, extDist_empty]
  refine congrArg _ (funext fun f => ?_)
  simp only [prfBody, OracleAdv.run_bind]
  rw [show mapQA (Sum.inl ∘ Sum.inl) ansH (S₁.encaps kp₁.1) =
    mapQA (fun d => Sum.inl (Sum.inl d)) ansH (S₁.encaps kp₁.1) from rfl, run_mixOracle_mapQA,
    run_keyedRO_eq_map, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun e₁ => ?_)
  simp only [Function.comp_def]
  rw [run_mixOracle_mapQA, run_keyedRO_eq_map, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun e₂ => ?_)
  have hU := run_prfProg_mixOracle S₁ S₂ kdf f P kp₁.2 kp₂.2 (e₁.2, e₂.2)
  cases b
  · simp only [Function.comp_def, OracleAdv.run_ret, Bool.false_eq_true, ite_false, PMF.pure_bind]
    rw [OracleAdv.run_subst, hU]
    rfl
  · simp only [Function.comp_def, OracleAdv.run_ret, ite_true, OracleAdv.run_query, mixOracle,
      keyedRO, PMF.pure_map, PMF.pure_bind, ansR, Sum.elim_inr, id]
    rw [OracleAdv.run_subst, hU]
    rfl

/-! ### The hybrid games -/

/-- The hybrid game with the function `Psel k₁` for the first-component key `k₁` of the
challenge: key pairs, independent key, random-oracle function and both encapsulations are
sampled, and `B` runs in `hybRun`. -/
noncomputable def hybGame [Fintype D₁] [Fintype D₂] {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) (b : Bool)
    (Psel : K₁ → K₂ × (C₁ × C₂) → Kc) : PMF Bool :=
  S₁.keygen.bind fun kp₁ => S₂.keygen.bind fun kp₂ => (PMF.uniformFintype Kc).bind fun u =>
    (PMF.uniformFintype (D₁ ⊕ D₂ → H)).bind fun f =>
      (encD S₁ (f ∘ Sum.inl) kp₁.1).bind fun e₁ => (encD S₂ (f ∘ Sum.inr) kp₂.1).bind fun e₂ =>
        hybRun S₁ S₂ kdf B b kp₁ kp₂ f e₁.2 e₂ (Psel e₁.1) u

omit [DecidableEq D₁] [DecidableEq D₂] [Fintype H] [Nonempty H] [Fintype Kc] [Nonempty Kc] in
/-- With decapsulation of the first-component challenge returning its key, the oracle of the
combiner's IND-CCA game is `hybO` with `prfLeft kdf k₁`. -/
theorem ccaO_combine_eq (f : D₁ ⊕ D₂ → H) (sk : SK₁ × SK₂) (e₁ : K₁ × C₁) (c₂ : C₂)
    (hdec : decD S₁ (f ∘ Sum.inl) sk.1 e₁.2 = PMF.pure (some e₁.1)) :
    ccaO f (decD (combine S₁ S₂ kdf) f sk) (e₁.2, c₂) =
      hybO kdf f (decD S₁ (f ∘ Sum.inl) sk.1) (decD S₂ (f ∘ Sum.inr) sk.2) (prfLeft kdf e₁.1)
        (e₁.2, c₂) := by
  funext s q
  rcases q with d | c
  · rfl
  · simp only [ccaO, hybO, decD_combine]
    split_ifs with h₁ h₂
    · rfl
    · rw [h₂, hdec, PMF.pure_bind, PMF.map_comp]
      rfl
    · rw [PMF.map_bind]
      simp only [PMF.map_comp]
      rfl

/-- **The combiner's IND-CCA game is a hybrid game**, for a first component correct for
every random-oracle function. -/
theorem romINDCCAGame_combine_eq [Fintype D₁] [Fintype D₂] (hcorr : ROMCorrect S₁) {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) (b : Bool) :
    romINDCCAGame (combine S₁ S₂ kdf) B b = hybGame S₁ S₂ kdf B b (prfLeft kdf) := by
  rw [romCorrect_iff] at hcorr
  have hkg : (combine S₁ S₂ kdf).keygen =
      S₁.keygen.bind fun a => S₂.keygen.map fun b => ((a.1, b.1), (a.2, b.2)) := rfl
  rw [romINDCCAGame_eq_ccaO, hkg]
  simp only [hybGame, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_support _ _ _ fun kp₁ hkp₁ => congrArg _ (funext fun kp₂ => ?_)
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg _ (funext fun f => ?_)
  rw [encD_combine]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  conv_rhs => rw [PMF.bind_comm]
  refine PMF.bind_congr_support _ _ _ fun e₁ he₁ => ?_
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg _ (funext fun e₂ => congrArg _ (funext fun u => ?_))
  have h := ccaO_combine_eq S₁ S₂ kdf f (kp₁.2, kp₂.2) e₁ e₂.2 (hcorr kp₁ hkp₁ _ e₁ he₁)
  simp only [Function.comp_def] at h
  simp only [hybRun, Function.comp_def]
  rw [h]
  rfl

omit [DecidableEq D₁] [DecidableEq D₂] [DecidableEq C₁] [DecidableEq C₂] [Nonempty Kc]
  [Fintype Kc] in
/-- A uniform function on `D₁ ⊕ D₂` is `Sum.elim` of independent uniform functions. -/
theorem uniform_sum_arrow [Fintype D₁] [Fintype D₂] [DecidableEq D₁] [DecidableEq D₂] :
    PMF.uniformFintype (D₁ ⊕ D₂ → H) = (PMF.uniformFintype (D₁ → H)).bind fun f₁ =>
      (PMF.uniformFintype (D₂ → H)).map fun g => Sum.elim f₁ g := by
  rw [← PMF.uniformFintype_map_equiv
      (Equiv.sumArrowEquivProdArrow D₁ D₂ H).symm,
    PMF.uniform_prod_eq_bind, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  rfl

omit [DecidableEq C₁] [DecidableEq C₂] in
/-- The sampling order of `hybGame` with the random-oracle function split into its two
components, and the second key pair, the independent key and the second function sampled
after the first encapsulation. -/
theorem bind_hyb_split [Fintype D₁] [Fintype D₂] {β : Type}
    (Ψ : PK₁ × SK₁ → PK₂ × SK₂ → Kc → (D₁ ⊕ D₂ → H) → K₁ × C₁ → K₂ × C₂ → PMF β) :
    (S₁.keygen.bind fun kp₁ => S₂.keygen.bind fun kp₂ => (PMF.uniformFintype Kc).bind fun u =>
      (PMF.uniformFintype (D₁ ⊕ D₂ → H)).bind fun f =>
        (encD S₁ (f ∘ Sum.inl) kp₁.1).bind fun e₁ => (encD S₂ (f ∘ Sum.inr) kp₂.1).bind fun e₂ =>
          Ψ kp₁ kp₂ u f e₁ e₂) =
      S₁.keygen.bind fun kp₁ => (PMF.uniformFintype (D₁ → H)).bind fun f₁ =>
        (encD S₁ f₁ kp₁.1).bind fun e₁ => S₂.keygen.bind fun kp₂ =>
          (PMF.uniformFintype Kc).bind fun u => (PMF.uniformFintype (D₂ → H)).bind fun g =>
            (encD S₂ g kp₂.1).bind fun e₂ => Ψ kp₁ kp₂ u (Sum.elim f₁ g) e₁ e₂ := by
  rw [uniform_sum_arrow]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  refine congrArg _ (funext fun kp₁ => ?_)
  symm
  conv_lhs =>
    arg 2; ext f₁
    rw [PMF.bind_comm]
    arg 2; ext kp₂
    rw [PMF.bind_comm]
    arg 2; ext u
    rw [PMF.bind_comm]
  conv_lhs =>
    rw [PMF.bind_comm]
    arg 2; ext kp₂
    rw [PMF.bind_comm]

/-- **The real-key game against `leftReduction` is the hybrid game with the challenge key.** -/
theorem romINDCCAGame_leftReduction_true [Fintype D₁] [Fintype D₂] [Fintype K₁] [Nonempty K₁]
    {qH qD : ℕ} (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) (b : Bool) :
    romINDCCAGame S₁ (leftReduction S₂ kdf B b) true = hybGame S₁ S₂ kdf B b (prfLeft kdf) := by
  rw [romINDCCAGame_eq_ccaO]
  simp only [ite_true, run_leftReduction, PMF.bind_const]
  unfold hybGame
  rw [bind_hyb_split]

/-- **The random-key game against `leftReduction` is the hybrid game with an independent
uniform key for `prfLeft kdf`.** -/
theorem romINDCCAGame_leftReduction_false [Fintype D₁] [Fintype D₂] [Fintype K₁] [Nonempty K₁]
    {qH qD : ℕ} (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) (b : Bool) :
    romINDCCAGame S₁ (leftReduction S₂ kdf B b) false =
      (PMF.uniformFintype K₁).bind fun k => hybGame S₁ S₂ kdf B b fun _ => prfLeft kdf k := by
  rw [romINDCCAGame_eq_ccaO]
  simp only [Bool.false_eq_true, ite_false, run_leftReduction, hybGame, bind_hyb_split]
  conv_rhs =>
    rw [PMF.bind_comm]
    arg 2; ext kp₁
    rw [PMF.bind_comm]
    arg 2; ext f₁
    rw [PMF.bind_comm]

omit [DecidableEq D₁] [DecidableEq D₂] [Fintype H] [Nonempty H] [Fintype Kc] [Nonempty Kc] in
/-- `hybO` does not read its function at the point `(k₂*, c*)` of the challenge. -/
theorem hybO_update (f : D₁ ⊕ D₂ → H) (dec₁ : C₁ → PMF (Option K₁))
    (dec₂ : C₂ → PMF (Option K₂)) (P : K₂ × (C₁ × C₂) → Kc) (cstar : C₁ × C₂) (k₂ : K₂)
    (w : Kc) [DecidableEq K₂] :
    hybO kdf f dec₁ dec₂ (Function.update P (k₂, cstar) w) cstar =
      hybO kdf f dec₁ dec₂ P cstar := by
  funext s q
  rcases q with d | c
  · rfl
  · simp only [hybO]
    split_ifs with h₁ h₂
    · rfl
    · have : ∀ k, (k, c) ≠ (k₂, cstar) := fun k h => h₁ (Prod.mk.inj h).2
      simp only [Function.update_of_ne (this _)]
    · rfl

end Left

/-! ## Random functions -/

section RandomFunction

variable {X R α : Type} [DecidableEq X] [Fintype X] [Fintype R] [Nonempty R]

/-- **Lazy and eager random functions.** A run against the lazily sampled random function
`rfOracle` from the empty table has the output distribution of a run against a uniform
function. -/
theorem run_rfOracle_eq_eager (A : OracleAdv X R α) :
    (OracleAdv.run rfOracle A []).map Prod.fst =
      (PMF.uniformFintype (X → R)).bind fun f => (OracleAdv.run (keyedRO f) A ()).map Prod.fst := by
  have hO : ∀ (t : List (X × R)) (d : X),
      (rfOracle t d).map (Prod.map id fun t => fun d => t.lookup d) =
        roOracle (fun d => t.lookup d) d := by
    intro t d
    unfold rfOracle roOracle
    cases h : t.lookup d with
    | some r => simp [h, PMF.pure_map]
    | none =>
      simp only [h, PMF.map_comp, Function.comp_def, Prod.map]
      congr 1
      funext r
      congr 1
      funext d'
      by_cases hd : d' = d
      · subst hd; simp
      · simp [Function.update_of_ne hd, List.lookup, beq_false_of_ne hd]
  have h := OracleAdv.run_map_state rfOracle roOracle (fun t d => t.lookup d) hO A []
  have hempty : (fun d => ([] : List (X × R)).lookup d) = emptyTable := by
    funext d; simp [emptyTable]
  rw [← extDist_empty, ← run_roOracle_map_fst_eq, ← hempty, ← h, PMF.map_comp]
  rfl

omit [DecidableEq X] in
/-- **Evaluation at a point not read by the continuation.** If `Φ v P` does not depend on
the value of `P` at `x`, evaluating a uniform function at `x` is sampling an independent
uniform value. -/
theorem uniform_bind_eval_fresh [DecidableEq X] {β : Type} (x : X) (Φ : R → (X → R) → PMF β)
    (hΦ : ∀ v P w, Φ v (Function.update P x w) = Φ v P) :
    ((PMF.uniformFintype (X → R)).bind fun P => Φ (P x) P) =
      (PMF.uniformFintype R).bind fun v => (PMF.uniformFintype (X → R)).bind fun P => Φ v P := by
  have hp := extDist_map_pair (emptyTable : X → Option R) x rfl
  rw [extDist_empty] at hp
  have h1 : ((PMF.uniformFintype (X → R)).bind fun P => Φ (P x) P) =
      ((PMF.uniformFintype (X → R)).map fun P => (P x, P)).bind fun p => Φ p.1 p.2 := by
    rw [PMF.bind_map]; rfl
  rw [h1, hp, PMF.bind_bind]
  refine congrArg _ (funext fun v => ?_)
  simp only [PMF.bind_map, extDist, Function.comp_def]
  refine congrArg _ (funext fun g => ?_)
  have hc : complete (Function.update emptyTable x (some v)) g = Function.update g x v := by
    funext m
    by_cases hm : m = x
    · subst hm; simp [complete]
    · simp [complete, Function.update_of_ne hm, emptyTable]
  simp only [hc, hΦ]

end RandomFunction

/-! ## IND-CCA security from the first component -/

section LeftMain

variable {PK₁ SK₁ K₁ C₁ D₁ PK₂ SK₂ K₂ C₂ D₂ H Kc : Type} [DecidableEq D₁] [DecidableEq D₂]
  [Fintype D₁] [Fintype D₂] [Fintype H] [Nonempty H] [DecidableEq C₁] [DecidableEq C₂]
  [Fintype Kc] [Nonempty Kc] [Fintype K₁] [Nonempty K₁]
  (S₁ : ROMScheme PK₁ SK₁ K₁ C₁ D₁ H) (S₂ : ROMScheme PK₂ SK₂ K₂ C₂ D₂ H)
  (kdf : K₁ × K₂ → C₁ × C₂ → Kc)

theorem realGame_prfLeftReduction [DecidableEq K₂] [DecidableEq Kc] {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) (b : Bool) :
    realGame (prfLeft kdf) (prfLeftReduction S₁ S₂ kdf B b) =
      liftPMF ((PMF.uniformFintype K₁).bind fun k =>
        hybGame S₁ S₂ kdf B b fun _ => prfLeft kdf k) :=
  congrArg liftPMF (congrArg _ (funext fun k => run_prfLeftReduction S₁ S₂ kdf (prfLeft kdf k) B b))

omit [Fintype K₁] [Nonempty K₁] in
theorem rfGame_prfLeftReduction [DecidableEq K₂] [DecidableEq Kc] [Fintype K₂] [Fintype C₁]
    [Fintype C₂] {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) (b : Bool) :
    rfGame (prfLeftReduction S₁ S₂ kdf B b) =
      liftPMF ((PMF.uniformFintype (K₂ × (C₁ × C₂) → Kc)).bind fun P =>
        hybGame S₁ S₂ kdf B b fun _ => P) := by
  unfold rfGame
  rw [run_rfOracle_eq_eager]
  simp only [run_prfLeftReduction]
  rfl

omit [Fintype K₁] [Nonempty K₁] in
/-- **The random-function hybrid games agree for both challenge bits**: the key
`P (k₂*, c*)` is a uniform value independent of the answers of `hybO`. -/
theorem rf_hybGame_eq [DecidableEq K₂] [Fintype K₂] [Fintype C₁] [Fintype C₂] {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) :
    ((PMF.uniformFintype (K₂ × (C₁ × C₂) → Kc)).bind fun P =>
        hybGame S₁ S₂ kdf B true fun _ => P) =
      (PMF.uniformFintype (K₂ × (C₁ × C₂) → Kc)).bind fun P =>
        hybGame S₁ S₂ kdf B false fun _ => P := by
  have hre : ∀ b : Bool, ((PMF.uniformFintype (K₂ × (C₁ × C₂) → Kc)).bind fun P =>
      hybGame S₁ S₂ kdf B b fun _ => P) =
      S₁.keygen.bind fun kp₁ => S₂.keygen.bind fun kp₂ =>
        (PMF.uniformFintype (D₁ ⊕ D₂ → H)).bind fun f =>
          (encD S₁ (f ∘ Sum.inl) kp₁.1).bind fun e₁ => (encD S₂ (f ∘ Sum.inr) kp₂.1).bind fun e₂ =>
            (PMF.uniformFintype Kc).bind fun u =>
              (PMF.uniformFintype (K₂ × (C₁ × C₂) → Kc)).bind fun P =>
                hybRun S₁ S₂ kdf B b kp₁ kp₂ f e₁.2 e₂ P u := by
    intro b
    unfold hybGame
    conv_lhs =>
      rw [PMF.bind_comm]
      arg 2; ext kp₁
      rw [PMF.bind_comm]
      arg 2; ext kp₂
      rw [PMF.bind_comm]
      arg 2; ext u
      rw [PMF.bind_comm]
      arg 2; ext f
      rw [PMF.bind_comm]
      arg 2; ext e₁
      rw [PMF.bind_comm]
    conv_lhs =>
      arg 2; ext kp₁
      arg 2; ext kp₂
      rw [PMF.bind_comm]
      arg 2; ext f
      rw [PMF.bind_comm]
      arg 2; ext e₁
      rw [PMF.bind_comm]
  rw [hre true, hre false]
  refine congrArg _ (funext fun kp₁ => congrArg _ (funext fun kp₂ => congrArg _ (funext fun f =>
    congrArg _ (funext fun e₁ => congrArg _ (funext fun e₂ => ?_)))))
  simp only [hybRun, ite_true, Bool.false_eq_true, ite_false, PMF.bind_const]
  rw [uniform_bind_eval_fresh (e₂.1, (e₁.2, e₂.2))
    (fun v P => (OracleAdv.run (hybO kdf f (decD S₁ (f ∘ Sum.inl) kp₁.2)
      (decD S₂ (f ∘ Sum.inr) kp₂.2) P (e₁.2, e₂.2)) (B.run (kp₁.1, kp₂.1) (e₁.2, e₂.2) v)
        ()).map Prod.fst)]
  intro v P w
  simp only [hybO_update]

/-- **The combiner is IND-CCA secure if its first component is** (Giacon–Heuer–Poettering,
split-key PRF combiner, in the random-oracle model). For KEMs `S₁`, `S₂` sharing a random
oracle by domain separation, with `S₁` correct for every random-oracle function, every
key-derivation function `kdf` and every IND-CCA adversary `B` against `combine S₁ S₂ kdf`,

`romINDCCAAdvantage (combine S₁ S₂ kdf) B ≤
  romINDCCAAdvantage S₁ (leftReduction S₂ kdf B true) +
  PRF_q_Advantage (prfLeft kdf) (prfLeftReduction S₁ S₂ kdf B true) +
  PRF_q_Advantage (prfLeft kdf) (prfLeftReduction S₁ S₂ kdf B false) +
  romINDCCAAdvantage S₁ (leftReduction S₂ kdf B false)`.

Each reduction runs `B` once. `leftReduction` asks at most as many random-oracle and
decapsulation queries as `B`; `prfLeftReduction` evaluates `kdf` keyed by the first
component's key once per decapsulation query of `B` with the challenge first component, and
once for the challenge key when `b = true`. The second component is arbitrary: the bound
holds when it is insecure. -/
theorem combine_indcca_left [DecidableEq K₂] [DecidableEq Kc] [Fintype K₂] [Fintype C₁]
    [Fintype C₂] (hcorr : ROMCorrect S₁) {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) :
    romINDCCAAdvantage (combine S₁ S₂ kdf) B ≤
      romINDCCAAdvantage S₁ (leftReduction S₂ kdf B true) +
        PRF_q_Advantage (prfLeft kdf) (prfLeftReduction S₁ S₂ kdf B true) +
        PRF_q_Advantage (prfLeft kdf) (prfLeftReduction S₁ S₂ kdf B false) +
        romINDCCAAdvantage S₁ (leftReduction S₂ kdf B false) := by
  have hG : ∀ b, romINDCCAGame (combine S₁ S₂ kdf) B b =
      romINDCCAGame S₁ (leftReduction S₂ kdf B b) true := fun b => by
    grind [romINDCCAGame_combine_eq, romINDCCAGame_leftReduction_true]
  have hR : ∀ b, liftPMF (romINDCCAGame S₁ (leftReduction S₂ kdf B b) false) =
      realGame (prfLeft kdf) (prfLeftReduction S₁ S₂ kdf B b) := fun b => by
    rw [romINDCCAGame_leftReduction_false, realGame_prfLeftReduction]
  have hF : rfGame (prfLeftReduction S₁ S₂ kdf B true) =
      rfGame (prfLeftReduction S₁ S₂ kdf B false) := by
    rw [rfGame_prfLeftReduction, rfGame_prfLeftReduction, rf_hybGame_eq]
  unfold romINDCCAAdvantage PRF_q_Advantage
  rw [hG true, hG false]
  calc Advantage (liftPMF (romINDCCAGame S₁ (leftReduction S₂ kdf B true) true))
        (liftPMF (romINDCCAGame S₁ (leftReduction S₂ kdf B false) true))
      ≤ Advantage (liftPMF (romINDCCAGame S₁ (leftReduction S₂ kdf B true) true))
          (liftPMF (romINDCCAGame S₁ (leftReduction S₂ kdf B true) false)) +
        Advantage (liftPMF (romINDCCAGame S₁ (leftReduction S₂ kdf B true) false))
          (rfGame (prfLeftReduction S₁ S₂ kdf B true)) +
        Advantage (rfGame (prfLeftReduction S₁ S₂ kdf B true))
          (liftPMF (romINDCCAGame S₁ (leftReduction S₂ kdf B false) false)) +
        Advantage (liftPMF (romINDCCAGame S₁ (leftReduction S₂ kdf B false) false))
          (liftPMF (romINDCCAGame S₁ (leftReduction S₂ kdf B false) true)) := by
        refine (advantage_triangle _
          (liftPMF (romINDCCAGame S₁ (leftReduction S₂ kdf B false) false)) _).trans
          (add_le_add ?_ le_rfl)
        refine (advantage_triangle _ (rfGame (prfLeftReduction S₁ S₂ kdf B true)) _).trans
          (add_le_add ?_ le_rfl)
        exact advantage_triangle _ _ _
    _ = _ := by
        simp_all [rfGame]

end LeftMain

/-! ## Swapping the components -/

section Swap

variable {PK₁ SK₁ K₁ C₁ D₁ PK₂ SK₂ K₂ C₂ D₂ H Kc : Type} [DecidableEq D₁] [DecidableEq D₂]
  [Fintype H] [Nonempty H] [DecidableEq C₁] [DecidableEq C₂]
  (S₁ : ROMScheme PK₁ SK₁ K₁ C₁ D₁ H) (S₂ : ROMScheme PK₂ SK₂ K₂ C₂ D₂ H)
  (kdf : K₁ × K₂ → C₁ × C₂ → Kc)

/-- `kdf` with the components swapped. -/
def swapKdf (kdf : K₁ × K₂ → C₁ × C₂ → Kc) (k : K₂ × K₁) (c : C₂ × C₁) : Kc :=
  kdf k.swap c.swap

/-- The queries of an adversary against `combine S₁ S₂ kdf` as queries against
`combine S₂ S₁ (swapKdf kdf)`. -/
def swapQuery : (D₁ ⊕ D₂) ⊕ (C₁ × C₂) → (D₂ ⊕ D₁) ⊕ (C₂ × C₁) :=
  Sum.map Sum.swap Prod.swap

/-- The IND-CCA adversary against `combine S₂ S₁ (swapKdf kdf)` that runs `B` on the swapped
public key and challenge and swaps its queries. -/
def swapAdv {qH qD : ℕ} (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) :
    ROMINDCCAAdversary (PK₂ × PK₁) Kc (C₂ × C₁) (D₂ ⊕ D₁) H qH qD where
  run pk c k := mapQA swapQuery id (B.run pk.swap c.swap k)
  isQueryBoundH pk c k := isQueryBoundBy_mapQA _ _ _ (by
    have : (Sum.elim (fun _ => 1) fun _ => 0 : (D₂ ⊕ D₁) ⊕ (C₂ × C₁) → ℕ) ∘ swapQuery =
        Sum.elim (fun _ => 1) fun _ => 0 := by
      funext x; rcases x with _ | _ <;> rfl
    rw [this]; exact B.isQueryBoundH _ _ _)
  isQueryBoundD pk c k := isQueryBoundBy_mapQA _ _ _ (by
    have : (Sum.elim (fun _ => 0) fun _ => 1 : (D₂ ⊕ D₁) ⊕ (C₂ × C₁) → ℕ) ∘ swapQuery =
        Sum.elim (fun _ => 0) fun _ => 1 := by
      funext x; rcases x with _ | _ <;> rfl
    rw [this]; exact B.isQueryBoundD _ _ _)

omit [DecidableEq D₁] [DecidableEq D₂] [Fintype H] [Nonempty H] in
theorem ccaO_combine_swap (f : D₁ ⊕ D₂ → H) (sk : SK₁ × SK₂) (cstar : C₁ × C₂) :
    (fun s d => (ccaO (f ∘ Sum.swap) (decD (combine S₂ S₁ (swapKdf kdf)) (f ∘ Sum.swap) sk.swap)
        cstar.swap s (swapQuery d)).map (Prod.map id id)) =
      ccaO f (decD (combine S₁ S₂ kdf) f sk) cstar := by
  funext s q
  rw [Prod.map_id, PMF.map_id]
  rcases q with d | c
  · rcases d with _ | _ <;> rfl
  · simp only [swapQuery, Sum.map_inr, ccaO, Prod.swap_inj]
    split_ifs
    · rfl
    · rw [decD_combine, decD_combine]
      simp only [Function.comp_def, Sum.swap_inl, Sum.swap_inr, Prod.fst_swap, Prod.snd_swap,
        PMF.map]
      rw [PMF.bind_comm]
      congr 1
      refine congrArg _ (funext fun o₁ => congrArg _ (funext fun o₂ => ?_))
      rcases o₁ with _ | _ <;> rcases o₂ with _ | _ <;> rfl

/-- **Swapping the components does not change the IND-CCA game.** -/
theorem romINDCCAGame_combine_swap [Fintype D₁] [Fintype D₂] [Fintype Kc] [Nonempty Kc]
    {qH qD : ℕ} (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) (b : Bool) :
    romINDCCAGame (combine S₂ S₁ (swapKdf kdf)) (swapAdv B) b =
      romINDCCAGame (combine S₁ S₂ kdf) B b := by
  have hkg₁ : (combine S₁ S₂ kdf).keygen =
      S₁.keygen.bind fun a => S₂.keygen.map fun b => ((a.1, b.1), (a.2, b.2)) := rfl
  have hkg₂ : (combine S₂ S₁ (swapKdf kdf)).keygen =
      S₂.keygen.bind fun a => S₁.keygen.map fun b => ((a.1, b.1), (a.2, b.2)) := rfl
  have hf : PMF.uniformFintype (D₂ ⊕ D₁ → H) =
      (PMF.uniformFintype (D₁ ⊕ D₂ → H)).map fun f => f ∘ Sum.swap :=
    (PMF.uniformFintype_map_equiv
      ((Equiv.sumComm D₁ D₂).arrowCongr (Equiv.refl H))).symm
  rw [romINDCCAGame_eq_ccaO, romINDCCAGame_eq_ccaO, hkg₁, hkg₂, hf]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun kp₁ => congrArg _ (funext fun kp₂ => congrArg _ (funext fun f => ?_)))
  rw [encD_combine, encD_combine]
  simp only [PMF.bind_bind, Function.comp_def, PMF.map]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun e₁ => congrArg _ (funext fun e₂ => ?_))
  simp only [PMF.pure_bind]
  refine congrArg _ (funext fun u => ?_)
  simp only [swapAdv, run_mapQA]
  have h := ccaO_combine_swap S₁ S₂ kdf f (kp₁.2, kp₂.2) (e₁.2, e₂.2)
  simp only [Function.comp_def, Prod.swap_prod_mk] at h
  rw [h]
  rfl

end Swap

/-! ## IND-CCA security from the second component -/

section Right

variable {PK₁ SK₁ K₁ C₁ D₁ PK₂ SK₂ K₂ C₂ D₂ H Kc : Type} [DecidableEq D₁] [DecidableEq D₂]
  [Fintype D₁] [Fintype D₂] [Fintype H] [Nonempty H] [DecidableEq C₁] [DecidableEq C₂]
  [Fintype Kc] [Nonempty Kc]
  (S₁ : ROMScheme PK₁ SK₁ K₁ C₁ D₁ H) (S₂ : ROMScheme PK₂ SK₂ K₂ C₂ D₂ H)
  (kdf : K₁ × K₂ → C₁ × C₂ → Kc)

/-- `kdf` as a function keyed by the second key, on the first key and the swapped
encapsulation. -/
def prfRight (kdf : K₁ × K₂ → C₁ × C₂ → Kc) : K₂ → K₁ × (C₂ × C₁) → Kc :=
  prfLeft (swapKdf kdf)

/-- **The IND-CCA adversary against the second component**: `leftReduction` for the swapped
combiner, run on `B` with swapped queries. It runs `B` once. -/
noncomputable def rightReduction {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) (b : Bool) :
    ROMINDCCAAdversary PK₂ K₂ C₂ D₂ H qH qD :=
  leftReduction S₁ (swapKdf kdf) (swapAdv B) b

/-- **The PRF distinguisher for the key-derivation function keyed by the second key**:
`prfLeftReduction` for the swapped combiner, run on `B` with swapped queries. It runs `B`
once. -/
noncomputable def prfRightReduction {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) (b : Bool) :
    OracleAdv (K₁ × (C₂ × C₁)) Kc Bool :=
  prfLeftReduction S₂ S₁ (swapKdf kdf) (swapAdv B) b

/-- **The combiner is IND-CCA secure if its second component is.** For KEMs `S₁`, `S₂`
sharing a random oracle by domain separation, with `S₂` correct for every random-oracle
function, every key-derivation function `kdf` and every IND-CCA adversary `B` against
`combine S₁ S₂ kdf`,

`romINDCCAAdvantage (combine S₁ S₂ kdf) B ≤
  romINDCCAAdvantage S₂ (rightReduction S₁ kdf B true) +
  PRF_q_Advantage (prfRight kdf) (prfRightReduction S₁ S₂ kdf B true) +
  PRF_q_Advantage (prfRight kdf) (prfRightReduction S₁ S₂ kdf B false) +
  romINDCCAAdvantage S₂ (rightReduction S₁ kdf B false)`.

The first component is arbitrary: the bound holds when it is insecure. -/
theorem combine_indcca_right [Fintype K₂] [Nonempty K₂] [DecidableEq K₁] [DecidableEq Kc]
    [Fintype K₁] [Fintype C₁] [Fintype C₂] (hcorr : ROMCorrect S₂) {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) :
    romINDCCAAdvantage (combine S₁ S₂ kdf) B ≤
      romINDCCAAdvantage S₂ (rightReduction S₁ kdf B true) +
        PRF_q_Advantage (prfRight kdf) (prfRightReduction S₁ S₂ kdf B true) +
        PRF_q_Advantage (prfRight kdf) (prfRightReduction S₁ S₂ kdf B false) +
        romINDCCAAdvantage S₂ (rightReduction S₁ kdf B false) := by
  have h : romINDCCAAdvantage (combine S₁ S₂ kdf) B =
      romINDCCAAdvantage (combine S₂ S₁ (swapKdf kdf)) (swapAdv B) := by
    unfold romINDCCAAdvantage
    simp_all [romINDCCAGame_combine_swap]
  rw [h]
  exact combine_indcca_left S₂ S₁ (swapKdf kdf) hcorr (swapAdv B)

end Right

/-! ## The two bounds -/

section Bounds

variable {PK₁ SK₁ K₁ C₁ D₁ PK₂ SK₂ K₂ C₂ D₂ H Kc : Type} [DecidableEq D₁] [DecidableEq D₂]
  [Fintype D₁] [Fintype D₂] [Fintype H] [Nonempty H] [DecidableEq C₁] [DecidableEq C₂]
  [Fintype Kc] [Nonempty Kc] [DecidableEq Kc] [Fintype K₁] [Nonempty K₁] [DecidableEq K₁]
  [Fintype K₂] [Nonempty K₂] [DecidableEq K₂] [Fintype C₁] [Fintype C₂]
  (S₁ : ROMScheme PK₁ SK₁ K₁ C₁ D₁ H) (S₂ : ROMScheme PK₂ SK₂ K₂ C₂ D₂ H)
  (kdf : K₁ × K₂ → C₁ × C₂ → Kc)

/-- The bound of `combine_indcca_left`: the IND-CCA advantages of `leftReduction B b` against
the first component and the PRF advantages of `prfLeftReduction B b` against `prfLeft kdf`,
for both bits. -/
noncomputable def leftAdvBound {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) : ℝ≥0∞ :=
  romINDCCAAdvantage S₁ (leftReduction S₂ kdf B true) +
    PRF_q_Advantage (prfLeft kdf) (prfLeftReduction S₁ S₂ kdf B true) +
    PRF_q_Advantage (prfLeft kdf) (prfLeftReduction S₁ S₂ kdf B false) +
    romINDCCAAdvantage S₁ (leftReduction S₂ kdf B false)

/-- The bound of `combine_indcca_right`: the IND-CCA advantages of `rightReduction B b`
against the second component and the PRF advantages of `prfRightReduction B b` against
`prfRight kdf`, for both bits. -/
noncomputable def rightAdvBound {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) : ℝ≥0∞ :=
  romINDCCAAdvantage S₂ (rightReduction S₁ kdf B true) +
    PRF_q_Advantage (prfRight kdf) (prfRightReduction S₁ S₂ kdf B true) +
    PRF_q_Advantage (prfRight kdf) (prfRightReduction S₁ S₂ kdf B false) +
    romINDCCAAdvantage S₂ (rightReduction S₁ kdf B false)

/-- **The combiner is IND-CCA secure if either component is.** For KEMs correct for every
random-oracle function, the IND-CCA advantage of every adversary against the combiner is at
most the minimum of `leftAdvBound` (reductions to the first component and to `kdf` keyed by
the first key) and `rightAdvBound` (reductions to the second component and to `kdf` keyed by
the second key). -/
theorem combine_indcca (h₁ : ROMCorrect S₁) (h₂ : ROMCorrect S₂) {qH qD : ℕ}
    (B : ROMINDCCAAdversary (PK₁ × PK₂) Kc (C₁ × C₂) (D₁ ⊕ D₂) H qH qD) :
    romINDCCAAdvantage (combine S₁ S₂ kdf) B ≤
      min (leftAdvBound S₁ S₂ kdf B) (rightAdvBound S₁ S₂ kdf B) :=
  le_min (combine_indcca_left S₁ S₂ kdf h₁ B) (combine_indcca_right S₁ S₂ kdf h₂ B)

end Bounds

end CatCrypt.Crypto.KEM.Combiner

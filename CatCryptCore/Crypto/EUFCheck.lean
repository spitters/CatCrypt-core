/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.RFCheck
public import CatCryptCore.Crypto.KeyedGames.PRF
public import CatCryptCore.Crypto.SecurityDefs

/-!
# The flag of a hash with checks, and its bounds

A run against a hash with checks (`RFCheck.Query`: reveals and checks) keeps a record
`EUFCheck.Rec` of the revealed points and a flag that some check succeeded at a point not
revealed before it. The oracle `EUFCheck.realOracle` answers the queries from a keyed function
and keeps this record as its state. The probability of the flag is bounded in two ways.

* Guessing form: the reduction `EUFCheck.guessRed` guesses the index of the first successful
  check among the `n` checks of the run, answers the earlier checks at points not revealed
  by `none`, and outputs the guessed check as a forgery against the tagging oracle.
* PRF form: the reduction `EUFCheck.prfAdv` simulates the checks by queries to the keyed
  function and outputs the flag; against the random function the flag has probability at most
  `n / |R|` (`RFCheck.run_bad_le`).

## Main results

* `EUFCheck.flag_le_guessRed` — the flag has probability at most `n` times the EUF-CMA forgery
  probability of `guessRed` against the tagging oracle, for an adversary with `n` checks.
* `EUFCheck.flag_le_prf` — the flag has probability at most the PRF advantage of `prfAdv` plus
  `n / |R|`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.PRPPRF CatCrypt.NonUniform
open CatCrypt.Crypto.SecurityDefs
open scoped ENNReal

namespace EUFCheck

open RFCheck (Query cost)

variable {D R M α : Type}

/-- The record of a run against a hash with checks: the revealed points, and the flag that some
check succeeded at a point not revealed before it. -/
abbrev Rec (D : Type) := List D × Bool

variable [DecidableEq D]

/-- The record after a reveal of `d`. -/
def Rec.reveal (d : D) (s : Rec D) : Rec D := (d :: s.1, s.2)

/-- The record after a check at `d` of success `b`: the flag is set when the check succeeds at a
point not revealed. -/
def Rec.check (d : D) (b : Bool) (s : Rec D) : Rec D := (s.1, s.2 || (decide (d ∉ s.1) && b))

/-- The record of a run that starts at the record `s`. -/
noncomputable def track : OracleAdv (Query D M) (Option R) α → Rec D →
    OracleAdv (Query D M) (Option R) (α × Rec D)
  | .ret a, s => .ret (a, s)
  | .rand p c, s => .rand p fun b => track (c b) s
  | .query (.inl d) c, s => .query (.inl d) fun o => track (c o) (s.reveal d)
  | .query (.inr q) c, s => .query (.inr q) fun o => track (c o) (s.check q.1 o.isSome)

variable [DecidableEq M]

/-- **The keyed function `f` with checks.** A reveal `inl d` returns `f d`; a check `inr (d, g)`
returns `f d` when `enc (f d) = g` and nothing otherwise. The state is the record of the run. -/
noncomputable def realOracle (f : D → R) (enc : R → M) (s : Rec D) :
    Query D M → PMF (Option R × Rec D)
  | .inl d => PMF.pure (some (f d), s.reveal d)
  | .inr q => PMF.pure (if enc (f q.1) = q.2 then some (f q.1) else none,
      s.check q.1 (decide (enc (f q.1) = q.2)))

/-- The adversary against the hash with checks run against the hash alone: a check `(d, g)`
asks `d` and compares the encoding of the answer with `g`. -/
noncomputable def checkSim (enc : R → M) : OracleAdv (Query D M) (Option R) α → OracleAdv D R α
  | .ret a => .ret a
  | .rand p c => .rand p fun b => checkSim enc (c b)
  | .query (.inl d) c => .query d fun r => checkSim enc (c (some r))
  | .query (.inr q) c =>
    .query q.1 fun r => checkSim enc (c (if enc r = q.2 then some r else none))

open Classical in
/-- A value of encoding `g`, or `r₀` when there is none. -/
noncomputable def decode (enc : R → M) (r₀ : R) (g : M) : R :=
  if h : ∃ r, enc r = g then h.choose else r₀

/-- **The guessing simulation** against a tagging oracle, with target `j`: reveals are tagging
queries; a check at a revealed point is answered from a tagging query, a check at a point not
revealed is answered `none`; the check of index `j` is output as the forgery `(d, dec g)`. -/
noncomputable def gsim (enc : R → M) (dec : M → R) (x₀ : D × R) :
    OracleAdv (Query D M) (Option R) α → List D → ℕ → OracleAdv D R (D × R)
  | .ret _, _, _ => .ret x₀
  | .rand p c, rev, j => .rand p fun b => gsim enc dec x₀ (c b) rev j
  | .query (.inl d) c, rev, j => .query d fun r => gsim enc dec x₀ (c (some r)) (d :: rev) j
  | .query (.inr q) _, _, 0 => .ret (q.1, dec q.2)
  | .query (.inr q) c, rev, j + 1 =>
    if q.1 ∈ rev then
      .query q.1 fun r => gsim enc dec x₀ (c (if enc r = q.2 then some r else none)) rev j
    else gsim enc dec x₀ (c none) rev j

/-- **The EUF-CMA reduction of the guessing form**: the guessing simulation of `B` with a
uniform target among `n` checks. -/
noncomputable def guessRed (enc : R → M) (x₀ : D × R) (B : OracleAdv (Query D M) (Option R) α) :
    ℕ → OracleAdv D R (D × R)
  | 0 => .ret x₀
  | n + 1 => .rand (PMF.uniformFintype (Fin (n + 1))) fun j =>
      gsim enc (decode enc x₀.2) x₀ B [] j

/-- The run against the keyed function with checks keeps its record in the state. -/
theorem run_realOracle_track (f : D → R) (enc : R → M) :
    ∀ (B : OracleAdv (Query D M) (Option R) α) (s : Rec D),
      OracleAdv.run (realOracle f enc) (track B s) s =
        (OracleAdv.run (realOracle f enc) B s).map fun x => ((x.1, x.2), x.2) := by
  intro B
  induction B with
  | ret a => intro s; simp [track, PMF.pure_map]
  | rand p c ih => intro s; simp [track, PMF.map_bind, ih]
  | query q c ih =>
    intro s
    rcases q with d | q
    · simp [track, realOracle, ih]
    · simp only [track, OracleAdv.run_query, realOracle, PMF.pure_bind]
      grind

/-- The check simulation against the keyed function `f` returns what the adversary returns
against `f` with checks. -/
theorem run_checkSim (f : D → R) (enc : R → M) :
    ∀ (B : OracleAdv (Query D M) (Option R) α) (s : Rec D),
      (OracleAdv.run (fun (_ : Unit) d => PMF.pure (f d, ())) (checkSim enc B) ()).map
          Prod.fst = (OracleAdv.run (realOracle f enc) B s).map Prod.fst := by
  intro B
  induction B with
  | ret a => intro s; simp [checkSim, PMF.pure_map]
  | rand p c ih =>
    intro s
    simp only [checkSim, OracleAdv.run_rand, PMF.map_bind]
    congr 1
    funext a
    exact ih a s
  | query q c ih =>
    intro s
    rcases q with d | q
    · simpa [checkSim, realOracle] using ih _ _
    · simpa [checkSim, realOracle] using ih _ _

omit [DecidableEq M] in
/-- Tracking keeps the query costs. -/
theorem isQueryBoundBy_track :
    ∀ (B : OracleAdv (Query D M) (Option R) α) (s : Rec D) (n : ℕ),
      B.IsQueryBoundBy cost n → (track B s).IsQueryBoundBy cost n := by
  intro B
  induction B with
  | ret a => intro s n _; trivial
  | rand p c ih => intro s n hB b; exact ih b s n (hB b)
  | query q c ih =>
    intro s n hB
    rcases q with d | q
    · exact ⟨hB.1, fun o => ih o _ _ (hB.2 o)⟩
    · exact ⟨hB.1, fun o => ih o _ _ (hB.2 o)⟩

/-! ## The guessing form -/

/-- **Guessing the first successful check.** Against the keyed function `f` with checks, from
a record with the revealed points `rev` and the flag unset, an adversary with at most `n` checks
sets the flag with probability at most the sum over the targets `j < n` of the probability that
the guessing simulation forges against the tagging oracle of `f` whose log has the points of
`rev`, for an injective encoding. -/
theorem run_flag_le_sum_gsim [DecidableEq R] (f : D → R) (enc : R → M)
    (henc : Function.Injective enc) (x₀ : D × R) :
    ∀ (B : OracleAdv (Query D M) (Option R) α) (n : ℕ), B.IsQueryBoundBy cost n →
      ∀ (rev log : List D), (∀ x, x ∈ log ↔ x ∈ rev) →
        ((OracleAdv.run (realOracle f enc) B (rev, false)).map fun x => x.2.2) true ≤
          ∑ j ∈ Finset.range n, ((OracleAdv.run (fun log m => PMF.pure (f m, m :: log))
            (gsim enc (decode enc x₀.2) x₀ B rev j) log).map fun r =>
              decide (r.1.2 = f r.1.1) && decide (r.1.1 ∉ r.2)) true := by
  intro B
  induction B with
  | ret a => intro n _ rev log _; simp [PMF.pure_map]
  | rand p c ih =>
    intro n hB rev log hl
    rw [OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply]
    refine (tsum_le_tsum fun b => mul_le_mul_right (ih b n (hB b) rev log hl) _).trans
      (le_of_eq ?_)
    simp_rw [Finset.mul_sum]
    rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [gsim, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply]
  | query q c ih =>
    intro n hB rev log hl
    rcases q with d | ⟨d, g⟩
    · simp only [OracleAdv.run_query, realOracle, PMF.pure_bind, gsim]
      exact ih _ n (by simpa [cost] using hB.2 (some (f d))) (d :: rev) (d :: log)
        (by simp [hl])
    · obtain ⟨h1, h2⟩ := hB
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp [cost] at h1; omega⟩
      have h2' : ∀ o, (c o).IsQueryBoundBy cost n' := fun o => by simpa [cost] using h2 o
      rw [Finset.sum_range_succ']
      simp only [OracleAdv.run_query, realOracle, PMF.pure_bind]
      by_cases hf : d ∉ rev ∧ enc (f d) = g
      · refine (PMF.coe_le_one _ _).trans (le_of_eq ?_) |>.trans le_add_self
        have hdec : decode enc x₀.2 g = f d := by
          have hex : ∃ r, enc r = g := ⟨f d, hf.2⟩
          simp only [decode, hex, dite_true]
          exact henc (hex.choose_spec.trans hf.2.symm)
        have hlog : d ∉ log := fun h => hf.1 ((hl d).mp h)
        simp only [gsim, OracleAdv.run_ret, PMF.pure_map, hdec]
        simp [-PMF.map_apply, hlog]
      · refine le_trans ?_ le_self_add
        have hs : Rec.check d (decide (enc (f d) = g)) (rev, false) = (rev, false) := by
          simp only [Rec.check, Prod.mk.injEq, true_and]
          grind
        rw [hs]
        by_cases hd : d ∈ rev
        · refine (ih _ n' (h2' _) rev (d :: log) (by grind)).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [gsim, hd]
        · have ha : enc (f d) ≠ g := fun h => hf ⟨hd, h⟩
          refine (ih _ n' (h2' _) rev log hl).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [gsim, hd, ha]

/-- **The guessing bound.** Over a uniform key of the keyed function `F`, an adversary with at
most `n` checks sets the flag against `F κ` with checks with probability at most `n` times the
forgery probability of `guessRed` against the tagging oracle of `F`. -/
theorem flag_le_guessRed [DecidableEq R] {K : Type} [Fintype K] [Nonempty K] (F : K → D → R)
    (enc : R → M) (henc : Function.Injective enc) (x₀ : D × R)
    (B : OracleAdv (Query D M) (Option R) α) (n : ℕ) (hB : B.IsQueryBoundBy cost n) :
    ((PMF.uniformFintype K).bind fun κ =>
        (OracleAdv.run (realOracle (F κ) enc) B ([], false)).map fun x => x.2.2) true ≤
      n * ((PMF.uniformFintype K).bind fun κ =>
        (OracleAdv.run (fun log m => PMF.pure (F κ m, m :: log)) (guessRed enc x₀ B n) []).map
          fun r => decide (r.1.2 = F κ r.1.1) && decide (r.1.1 ∉ r.2)) true := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun κ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  refine (run_flag_le_sum_gsim (F κ) enc henc x₀ B n hB [] [] (fun _ => Iff.rfl)).trans ?_
  rcases n with _ | n
  · simp
  · simp only [guessRed, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply,
      PMF.uniformFintype_apply, Fintype.card_fin, tsum_fintype, ← Finset.mul_sum]
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul,
      Finset.sum_range (fun j => _)]

/-! ## The PRF form -/

/-- **The PRF reduction of the PRF form**: the check simulation of `B` with its record, which
outputs the flag. -/
noncomputable def prfAdv (enc : R → M) (B : OracleAdv (Query D M) (Option R) α) :
    OracleAdv D R Bool :=
  (checkSim enc (track B ([], false))).bind fun x => .ret x.2.2

/-- Against the keyed function `f`, `prfAdv` outputs the flag of the run with checks. -/
theorem run_prfAdv (f : D → R) (enc : R → M) (B : OracleAdv (Query D M) (Option R) α) :
    (OracleAdv.run (fun (_ : Unit) d => PMF.pure (f d, ())) (prfAdv enc B) ()).map Prod.fst =
      (OracleAdv.run (realOracle f enc) B ([], false)).map fun x => x.2.2 := by
  have e1 : (OracleAdv.run (fun (_ : Unit) d => PMF.pure (f d, ())) (prfAdv enc B) ()).map
      Prod.fst = ((OracleAdv.run (fun (_ : Unit) d => PMF.pure (f d, ()))
        (checkSim enc (track B ([], false))) ()).map Prod.fst).map fun x => x.2.2 := by
    simp only [prfAdv, OracleAdv.run_bind, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map,
      PMF.map_comp]
    rw [← PMF.bind_pure_comp]
    rfl
  rw [e1, run_checkSim f enc _ ([], false), run_realOracle_track, PMF.map_comp, PMF.map_comp]
  rfl

variable [Fintype R] [Nonempty R]

/-- The random function keeps the value it answers. -/
theorem lookup_self_of_mem_support_rfOracle {t : List (D × R)} {d : D} {x : R × List (D × R)}
    (hx : x ∈ (rfOracle t d).support) : x.2.lookup d = some x.1 := by
  rcases hl : t.lookup d with _ | r
  · rw [RFCheck.rfOracle_of_none hl, PMF.support_map] at hx
    obtain ⟨r, -, rfl⟩ := hx
    simp
  · rw [RFCheck.rfOracle_of_some hl, PMF.mem_support_pure_iff] at hx
    subst hx
    exact hl

/-- The check simulation of an adversary against the random function with checks is its
projection to the random function. -/
theorem proj_checkSim (enc : R → M) :
    ∀ B : OracleAdv (Query D M) (Option R) α, RFCheck.Proj enc B (checkSim enc B) := by
  intro B
  induction B with
  | ret a => exact RFCheck.Proj.ret enc a
  | rand p c ih => exact RFCheck.Proj.rand enc p ih
  | query q c ih =>
    intro s
    rcases q with d | q
    · simp only [checkSim, OracleAdv.run_query, RFCheck.oracle, PMF.bind_map, PMF.map_bind,
        Function.comp_def]
      congr 1
      funext x
      exact ih _ _
    · simp only [checkSim, OracleAdv.run_query, RFCheck.oracle, PMF.bind_map, PMF.map_bind,
        Function.comp_def]
      congr 1
      funext x
      exact ih _ _

/-- Against the random function with checks, the flag of the record started at the revealed
points of the state is set only in a bad state. -/
theorem bad_of_mem_support_track (enc : R → M) :
    ∀ (B : OracleAdv (Query D M) (Option R) α) (s : RFCheck.State D R M) (r : Rec D),
      r.1 = s.rev → (r.2 = true → RFCheck.bad enc s = true) →
      ∀ x ∈ (OracleAdv.run (RFCheck.oracle enc) (track B r) s).support,
        x.1.2.2 = true → RFCheck.bad enc x.2 = true := by
  intro B
  induction B with
  | ret a =>
    intro s r _ hr x hx hf
    simp only [track, OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx
    subst hx
    exact hr hf
  | rand p c ih =>
    intro s r h1 hr x hx hf
    simp only [track, OracleAdv.run_rand, PMF.mem_support_bind_iff] at hx
    obtain ⟨b, -, hb⟩ := hx
    exact ih b s r h1 hr x hb hf
  | query q c ih =>
    intro s r h1 hr x hx hf
    rcases q with d | ⟨d, g⟩
    · simp only [track, OracleAdv.run_query, PMF.mem_support_bind_iff] at hx
      obtain ⟨y, hy, hx⟩ := hx
      refine ih _ y.2 (r.reveal d) ?_
        (fun h => RFCheck.bad_of_mem_support_oracle enc hy (hr h)) x hx hf
      have hy' := hy
      simp only [RFCheck.oracle, PMF.support_map, Set.mem_image] at hy'
      obtain ⟨z, -, rfl⟩ := hy'
      simp [Rec.reveal, h1]
    · simp only [track, OracleAdv.run_query, PMF.mem_support_bind_iff] at hx
      obtain ⟨y, hy, hx⟩ := hx
      have hy' := hy
      simp only [RFCheck.oracle, PMF.support_map, Set.mem_image] at hy'
      obtain ⟨z, hz, rfl⟩ := hy'
      refine ih _ _ _ (by simp [Rec.check, h1]) (fun h => ?_) x hx hf
      simp only [Rec.check, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨hd, hs⟩
      · exact RFCheck.bad_of_mem_support_oracle enc hy (hr h)
      · rw [h1] at hd
        have he : enc z.1 = g := by
          by_contra hne
          simp [hne] at hs
        simp only [hd, ite_false]
        rw [RFCheck.bad_cons_guess, lookup_self_of_mem_support_rfOracle hz]
        simp [he]

/-- **The PRF bound.** Over a uniform key of the keyed function `F`, an adversary with at most
`n` checks sets the flag against `F κ` with checks with probability at most the PRF advantage
of `prfAdv` against `F` plus `n / |R|`, for an injective encoding. -/
theorem flag_le_prf {K : Type} [Fintype K] [Nonempty K] (F : K → D → R) (enc : R → M)
    (henc : Function.Injective enc) (B : OracleAdv (Query D M) (Option R) α) (n : ℕ)
    (hB : B.IsQueryBoundBy cost n) :
    ((PMF.uniformFintype K).bind fun κ =>
        (OracleAdv.run (realOracle (F κ) enc) B ([], false)).map fun x => x.2.2) true ≤
      PRF_q_Advantage F (prfAdv enc B) + n * (Fintype.card R : ℝ≥0∞)⁻¹ := by
  have hreal : ((PMF.uniformFintype K).bind fun κ =>
        (OracleAdv.run (realOracle (F κ) enc) B ([], false)).map fun x => x.2.2) true =
      KeyedGame.accept (prfKeyedGame F) (prfAdv enc B) := by
    simp only [KeyedGame.accept, prfKeyedGame]
    congr 2
    funext κ
    exact (run_prfAdv (F κ) enc B).symm
  have hrf : KeyedGame.accept (rfKeyedGame D R) (prfAdv enc B) ≤
      n * (Fintype.card R : ℝ≥0∞)⁻¹ := by
    have hp := congrArg (PMF.map fun x : ((α × Rec D) × List (D × R)) => x.1.2.2)
      (proj_checkSim enc (track B ([], false)) RFCheck.State.init)
    rw [PMF.map_comp] at hp
    simp only [RFCheck.State.init] at hp
    have hrun : (OracleAdv.run rfOracle (prfAdv enc B) []).map Prod.fst =
        (OracleAdv.run rfOracle (checkSim enc (track B ([], false))) []).map
          fun x => x.1.2.2 := by
      simp only [prfAdv, OracleAdv.run_bind, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map]
      rw [← PMF.bind_pure_comp]
      rfl
    simp only [KeyedGame.accept, rfKeyedGame, PMF.pure_bind, hrun]
    rw [← hp]
    refine (RFCheck.map_apply_true _ _).le.trans ?_
    refine le_trans ?_ (RFCheck.run_bad_le enc henc (track B ([], false)) n
      (isQueryBoundBy_track B ([], false) n hB))
    rw [RFCheck.map_apply_true]
    exact PMF.toOuterMeasure_mono _ fun x hx =>
      bad_of_mem_support_track enc B RFCheck.State.init ([], false) rfl (by simp) x hx.2 hx.1
  have hadv := advantage_prfKeyedGame F (prfAdv enc B)
  rw [hreal, ← hadv]
  calc KeyedGame.accept (prfKeyedGame F) (prfAdv enc B)
      ≤ KeyedGame.accept (rfKeyedGame D R) (prfAdv enc B) +
          KeyedGame.advantage (prfKeyedGame F) (rfKeyedGame D R) (prfAdv enc B) :=
        le_add_of_absDiff_le le_rfl
    _ ≤ n * (Fintype.card R : ℝ≥0∞)⁻¹ +
          KeyedGame.advantage (prfKeyedGame F) (rfKeyedGame D R) (prfAdv enc B) := by gcongr
    _ = _ := add_comm _ _

/-- One event of a run with checks: a reveal `inl d` or a check `inr (d, b)` of success `b`. -/
def Rec.apply : D ⊕ (D × Bool) → Rec D → Rec D
  | .inl d, s => s.reveal d
  | .inr q, s => s.check q.1 q.2

/-- The record after the events `L`, the oldest first. -/
def Rec.foldLog (L : List (D ⊕ (D × Bool))) (s : Rec D) : Rec D :=
  L.foldl (fun s e => Rec.apply e s) s

/-- The record after the events `L ++ L'`. -/
theorem Rec.foldLog_append (L L' : List (D ⊕ (D × Bool))) (s : Rec D) :
    Rec.foldLog (L ++ L') s = Rec.foldLog L' (Rec.foldLog L s) := by
  simp [Rec.foldLog, List.foldl_append]

/-- The revealed points after the events do not depend on the flag, and the flag after them is
the flag before or the flag they set from an unset flag. -/
theorem Rec.foldLog_split :
    ∀ (L : List (D ⊕ (D × Bool))) (r : List D) (b : Bool),
      Rec.foldLog L (r, b) =
        ((Rec.foldLog L (r, false)).1, b || (Rec.foldLog L (r, false)).2) := by
  intro L
  induction L with
  | nil => intro r b; simp [Rec.foldLog]
  | cons e L ih =>
    intro r b
    rcases e with d | ⟨d, c⟩
    · simp only [Rec.foldLog, List.foldl_cons, Rec.apply, Rec.reveal] at ih ⊢
      exact ih _ _
    · simp only [Rec.foldLog, List.foldl_cons, Rec.apply, Rec.check] at ih ⊢
      rw [ih, ih (r := r) (b := false || (decide (d ∉ r) && c))]
      simp [Bool.or_assoc]

end EUFCheck

end CatCrypt.Crypto.SquirrelLogic

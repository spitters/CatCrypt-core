/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquareKSRM
public import CatCryptCore.Crypto.AKE.TLSSquareKSColl
public import CatCryptCore.Crypto.AKE.TLSSquareKSHit

/-!
# The coupling of the split handshake and the simulated world

The remainder `splitGapKS A π Z` of the vertical edge is the distance, in the game
`ksCopy π = gksSplit (tlsInst π) appKeyNames`, of the reduction of `Z` through the split
handshake and through the simulated world. This file reduces its bound by `tlsCollBound2`, for the
salted Diffie-Hellman source `sodhOf G π0`, to one per-step coupling.

* `couples_of_forall_snd`, `couples_toOuterMeasure_le`, `couples_toOuterMeasure_le'`: the
  independent coupling for a relation that every point of the second support satisfies, and the
  mass of an event of one marginal against the masses of two events of the other.
* `flagWhen_keep`, `run_couples_flag`, `absDiff_run_le_flag`: **identical until bad over two
  state spaces.** Two oracles whose steps are coupled, from related states with the flag of the
  second unset, for equal answers and related states or a set flag, have runs whose output
  probabilities differ by at most the probability that the run of the second oracle sets the flag.
  `OracleAdv.abs_run_sub_le_of_agree_off` is the case of one state space and equal steps.
* `bind_eq_of_const`, `split_over_oracle`, `accept_split_hsKS`, `accept_copy_simWorld`,
  `map_fst_true_eq`: the two acceptance probabilities of `splitGapKS` as runs of `OstOver` over
  `ksCopy π` from `(kInit, (ksCopy π).init)` and of `simOrc` from `simInitW`.
* `simWorldNext`, `simWorldP_eq_bind_kf`: a step of the simulated world is the average over the key
  `kf` of the functionality, drawn before the decision of the simulator; the first half of the
  exchange of draws below.
* `couples_map_right`, `coupleStep_of`: the obligation against the unflagged `simOrc`, with the
  collisions of `CollKS2` in place of the flag.
* `UsesOnce`, `run_usesOnce_true`, `run_early`, `simOracle_early_off`, `simOracle_early_on`:
  **early sampling of one coordinate.** A program that asks at most one query using a coordinate
  has, against an oracle, the distribution of the average of its runs against the oracle with the
  coordinate fixed, when the fixed oracle agrees off the coordinate and averages to the oracle on
  it; both hypotheses pass through a protocol whose programs use the coordinate once.
* `splitStep_set_patch`, `isumOracle_patch`, `ovI`, `ovTop`, `ovTop_none`, `ovTop_off`,
  `ovTop_on`: the oracle of `ksCopy π` with the table values of some application names fixed: a
  registration of a key of such a name writes the fixed value at a new honest handle in place of
  its draw. Fixing the value of `m` changes only the extract and expand steps of `m`, and the
  `π.u`-average over the fixed value is the oracle with `m` free.
* `UsesOnceH`, `usesOnceH_hsSecrets`, `usesOnceH_appKeys`, `usesOnceH_hsStep`: an activation of the
  handshake asks the extract and expand steps of each application name at most once.
* `run_ksCopy_early`, `ostOver_ksCopy_early`: **the table values of the application names drawn
  first.** With `π.u` uniform, a step of `OstOver` over `ksCopy π` is the average over a uniform
  key `w` of the step against `ovTop π (pOf w)`.
* `runKS_early`, `simCoreKSW`, `simCoreKS_early`: the same for the copy of the simulator: its
  start is the average over a uniform key `w` of its start with the table values of the copy fixed
  to `w`.
* `run_ovTop_same`: against one patched oracle from one game state, two steps of the handshake from
  handshake states equal up to the stored keys couple (`hsStep_run_rel` at equal oracles).
* `ostOver_inl`, `simOrc_inl`, `couples_step_inl`: an honest event asks no query on either side;
  the two steps are point masses.
* `couples_step_of_kf`, `couples_step_of_copy`: at one step, the uniform key of the table values of
  the left run is paired with the key of the functionality (for a step that completes a
  non-exposed session at new handles) or with the uniform key of the table values of the copy (for a
  step that completes an exposed session); couplings for every fixed key give a coupling of the
  steps.
* `CoupleStep`, `splitGapKS_le_of_coupleStep`: for every relation `Rel` of the joint state of
  the split handshake and the state of the simulated world that holds initially and is kept by a
  coupling of one step of `OstOver` and one step of `simOrc` flagged by `CollKS2`, the bound
  `splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds` holds. The cost is
  `run_simOrc_collKS2_le`, with the query bound `OProt.isQueryBound_oracle_reduction`.

* `ARel`, `run_arel`, `simOracle_arel`: **relational runs over two oracles.** Two programs
  related query by query (answers related by `Rq`, results by `Rout`) run against two oracles
  whose steps are coupled on the guarded queries give coupled runs; the relation lifts through a
  protocol layer.
* `KPRel`, `TRI`, `ovI_rel`, `TRT`, `ovTop_rel`: two states of the copy equal except at the
  honest table values of the four application packages, and the coupling of the patched oracles
  `ovTop π p` and `ovTop π p'` from such states at queries that evaluate no application name.
* `run_ovTop_rel`, `hsStep_relE`, `run_ovTop_relE`: an activation from two handshake states equal
  up to statuses and stored keys, run against the two patched oracles from `TRT`-related states,
  gives the same relations at the results and `OutEq` at the outputs.
* `KRel`, `kRel_init`, `coupleStep_inl`, `splitGapKS_le_of_adv`: a relation for `CoupleStep`
  (no stored output, equal erased handshake states, keys of the handshake equal to the keys of the
  functionality, `TRT`, `World`, `SrcNodup`, `KeyTab4` on both sides), its initial case and
  its honest events.
* `keyTab4_kAdv`, `keyTab4_ostOver`, `KCore`, `kRel_of_core`, `coupleStep_of_core`: `World`,
  `SrcNodup` and `KeyTab4` at the next states follow from the supports and the absence of
  `CollKS2`; a step needs only the clauses of `KCore`.
* `simOrc_rest`, `coupleStep_rest`, `simOrc_srvRecv`, `coupleStep_srvRecv`, `simOrc_corrupt`,
  `coupleStep_corrupt`: the couplings at every adversary event that completes no session, both
  sides against the oracle with no fixed value.
* `splitGapKS_le_of_two`: the bound `splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc
  Z.input.rounds` from the couplings under `KRel` at `cliRecv` and `srvFin` alone;
  `splitGapKS_le_of_two_inv`: the same with an additional invariant `J` of the joint states,
  kept by the other events whenever `KCore` holds after the step.
* `kAdv_relE`, `run_ovTop_kAdvE`, `simWorldNext_simDeliver`, `couple_deliver_core`,
  `simCoreKS_deliv`, `simCoreKSW_deliv`, `couples_deliv_kf`, `couples_deliv_copy`: at `cliRecv`
  and `srvFin`, under either pairing of the table draws, the two steps couple for equal outputs,
  no stored output, equal erased handshake states and `TRT` (`DelivRel`), and a residual
  established at every pair of related outcomes of the runs (`delivNext`).
* `splitGapKS_le_of_deliv`: the bound from `hu`, the invariant `J` and two pointwise facts at
  the completing events on the supports of the runs (exposed session: same fixed table values on
  both sides; otherwise: left table values and the key of the functionality equal): `CollKS2`, or
  equal keys and `J` at the next states.

* `TLog`, `run_tlog`: every handshake-secret table entry at a server key-exchange source that
  carries the flag `false` (a dishonest entry) has its representative in the log of the
  Diffie-Hellman oracle; `DhDisj`, `collKS2_step_dhDisj`: no logged Diffie-Hellman query names a
  generated public share; `hs_flag_of_gen`: under both, the entry at a generated share has flag
  `true`.
* `JEph`, `JSrv`, `jEphSrv_frame`, `jEphSrv_deliv`: every ephemeral share of the handshake state
  is generated, and every open server session either reads an honest table entry or is exposed;
  `JLog`, `jLog_frame`: every signed transcript carries a generated server share.
* `splitGapKS_le_of_tlog`: the bound with the server obligation reduced to generated client
  shares; `splitGapKS_le_of_cli`: the server obligation discharged by `JEph` and `JSrv`, a client
  obligation left; `splitGapKS_le_of_share`: the client obligation reduced to a generated accepted
  server share; `splitGapKS_le_of_log`: that share obtained from `JLog` and injectivity of the
  transcript encodings, the invariant `J` left as a parameter.
* `splitGapKS_le_tls`: under injectivity of the transcript encodings and uniform table values,
  `splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds` for every environment `Z`,
  with no further hypothesis.
* `tlsKS_realizesSim_sodh`, `tlsKS_realizesSim_sodh_pre`: the composite of the square over the
  Diffie-Hellman key schedule at `tlsKSVertBound2` and at `tlsKSVertBoundPre`, with the bound of
  the split gap discharged by `splitGapKS_le_tls`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSSquareKSVert

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.AKE.X3DHSquare (FEv FOut)
open CatCrypt.Crypto.TLS.KeySchedule (Par KSName)
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.TLSSquareKS
open CatCrypt.Crypto.AKE.TLSSquareKSSigned
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Messaging.SignalStackUC (fwdOut)
open CatCrypt.XDijkstra (Couples IsCoupling Couples_pure Couples_bind Couples_same Couples_indep)
open scoped ENNReal

/-! ## Identical until bad over two state spaces -/

section CoupleFlag

/-- **The independent coupling** of two distributions for a relation that holds of every point of
the support of the second, whatever the first point. -/
theorem couples_of_forall_snd {X Y : Type} (μ : PMF X) (ν : PMF Y) (Q : X → Y → Prop)
    (h : ∀ y ∈ ν.support, ∀ x, Q x y) : Couples μ ν Q := by
  obtain ⟨κ, hκ⟩ := Couples_indep μ ν
  refine ⟨κ, hκ.marg_fst, hκ.marg_snd, fun p hp => h p.2 ?_ p.1⟩
  rw [← hκ.marg_snd, PMF.mem_support_map_iff]
  exact ⟨p, hp, rfl⟩

/-- Under a coupling, the mass of an event `E` of the first distribution is at most the masses
of two events `B` and `C` of the second, when every related point of `E` has a partner in
`B` or in `C`. -/
theorem couples_toOuterMeasure_le {X Y : Type} {μ : PMF X} {ν : PMF Y} {Q : X → Y → Prop}
    (h : Couples μ ν Q) (E : Set X) (B C : Set Y)
    (hQ : ∀ x y, Q x y → x ∈ E → y ∈ B ∨ y ∈ C) :
    μ.toOuterMeasure E ≤ ν.toOuterMeasure B + ν.toOuterMeasure C := by
  obtain ⟨κ, hκ⟩ := h
  rw [← hκ.marg_fst, ← hκ.marg_snd]
  simp only [PMF.toOuterMeasure_map_apply]
  calc κ.toOuterMeasure (Prod.fst ⁻¹' E)
      ≤ κ.toOuterMeasure (Prod.snd ⁻¹' B ∪ Prod.snd ⁻¹' C) :=
        PMF.toOuterMeasure_mono _ fun p hp => hQ p.1 p.2 (hκ.supp p hp.2) hp.1
    _ ≤ κ.toOuterMeasure (Prod.snd ⁻¹' B) + κ.toOuterMeasure (Prod.snd ⁻¹' C) :=
        MeasureTheory.measure_union_le _ _

/-- The same with the roles of the marginals exchanged. -/
theorem couples_toOuterMeasure_le' {X Y : Type} {μ : PMF X} {ν : PMF Y} {Q : X → Y → Prop}
    (h : Couples μ ν Q) (E : Set X) (B C : Set Y)
    (hQ : ∀ x y, Q x y → y ∈ B → x ∈ E ∨ y ∈ C) :
    ν.toOuterMeasure B ≤ μ.toOuterMeasure E + ν.toOuterMeasure C := by
  obtain ⟨κ, hκ⟩ := h
  rw [← hκ.marg_fst, ← hκ.marg_snd]
  simp only [PMF.toOuterMeasure_map_apply]
  calc κ.toOuterMeasure (Prod.snd ⁻¹' B)
      ≤ κ.toOuterMeasure (Prod.fst ⁻¹' E ∪ Prod.snd ⁻¹' C) :=
        PMF.toOuterMeasure_mono _ fun p hp => hQ p.1 p.2 (hκ.supp p hp.2) hp.1
    _ ≤ κ.toOuterMeasure (Prod.fst ⁻¹' E) + κ.toOuterMeasure (Prod.snd ⁻¹' C) :=
        MeasureTheory.measure_union_le _ _

/-- A coupling of `μ` and `ν` gives a coupling of `μ` and an image of `ν`, for a relation that the
map carries the first relation to. -/
theorem couples_map_right {X Y Y' : Type} {μ : PMF X} {ν : PMF Y} {Q : X → Y → Prop}
    (h : Couples μ ν Q) (f : Y → Y') (Q' : X → Y' → Prop) (hf : ∀ x y, Q x y → Q' x (f y)) :
    Couples μ (ν.map f) Q' := by
  have h' := Couples_bind h (f := PMF.pure) (g := PMF.pure ∘ f) (S := Q')
    fun x y hxy => Couples_pure (hf x y hxy)
  rwa [PMF.bind_pure, PMF.bind_pure_comp] at h'

/-- A step of a flagged oracle from a state with the flag set keeps the flag set. -/
theorem flagWhen_keep {D R σ : Type} (bad : σ → D → R × σ → Prop)
    [∀ s d x, Decidable (bad s d x)] (O : σ → D → PMF (R × σ)) :
    ∀ s d, ∀ x ∈ (OracleAdv.flagWhen bad O (s, true) d).support, x.2.2 = true := by
  intro s d x hx
  simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
  obtain ⟨y, -, rfl⟩ := hx
  simp

variable {D R α S₁ S₂ : Type}

/-- **The run rule with couplings until a flag.** Per-step couplings of `O₁` and `O₂` from
related states with the flag of `O₂` unset, for a set flag or equal answers, an unset flag and
related states, give a coupling of the runs of every adversary for the same relation, when a
step of `O₂` from a state with the flag set keeps it set. -/
theorem run_couples_flag (Rel : S₁ → S₂ → Prop) (O₁ : S₁ → D → PMF (R × S₁))
    (O₂ : S₂ × Bool → D → PMF (R × (S₂ × Bool)))
    (hkeep : ∀ s d, ∀ x ∈ (O₂ (s, true) d).support, x.2.2 = true)
    (h : ∀ s₁ s₂ d, Rel s₁ s₂ → Couples (O₁ s₁ d) (O₂ (s₂, false) d)
      (fun x y => y.2.2 = true ∨ (x.1 = y.1 ∧ y.2.2 = false ∧ Rel x.2 y.2.1)))
    (B : OracleAdv D R α) (s₁ : S₁) (s₂ : S₂ × Bool)
    (hs : s₂.2 = true ∨ (s₂.2 = false ∧ Rel s₁ s₂.1)) :
    Couples (OracleAdv.run O₁ B s₁) (OracleAdv.run O₂ B s₂)
      (fun x y => y.2.2 = true ∨ (x.1 = y.1 ∧ y.2.2 = false ∧ Rel x.2 y.2.1)) := by
  have hflag : ∀ (C : OracleAdv D R α) (t : S₂ × Bool), t.2 = true →
      ∀ y ∈ (OracleAdv.run O₂ C t).support, y.2.2 = true := by
    intro C t ht
    refine OracleAdv.run_support_inv O₂ (fun u => u.2 = true) ?_ C t ht
    rintro ⟨u, b⟩ d x hu hx
    simp only at hu
    subst hu
    exact hkeep u d x hx
  induction B generalizing s₁ s₂ with
  | ret a =>
    rcases hs with hs | ⟨hs, hR⟩
    · exact couples_of_forall_snd _ _ _ fun y hy _ => Or.inl (hflag _ s₂ hs y hy)
    · exact Couples_pure (Or.inr ⟨rfl, hs, hR⟩)
  | rand p k ih =>
    refine Couples_bind (Couples_same p) fun b b' hb => ?_
    obtain rfl : b = b' := hb
    exact ih b s₁ s₂ hs
  | query d k ih =>
    rcases hs with hs | ⟨hs, hR⟩
    · exact couples_of_forall_snd _ _ _ fun y hy _ => Or.inl (hflag _ s₂ hs y hy)
    · obtain ⟨t, b⟩ := s₂
      simp only at hs
      subst hs
      refine Couples_bind (h s₁ t d hR) fun x y hxy => ?_
      rcases hxy with hf | ⟨he, hf, hR'⟩
      · exact couples_of_forall_snd _ _ _ fun z hz _ => Or.inl (hflag _ y.2 hf z hz)
      · rw [← he]
        exact ih x.1 x.2 y.2 (Or.inr ⟨hf, hR'⟩)

/-- **Identical until bad over two state spaces.** Under the per-step couplings of
`run_couples_flag`, the output probabilities of an event in the runs of `O₁` and of `O₂` differ
by at most the probability that the run of `O₂` sets the flag. -/
theorem absDiff_run_le_flag (Rel : S₁ → S₂ → Prop) (O₁ : S₁ → D → PMF (R × S₁))
    (O₂ : S₂ × Bool → D → PMF (R × (S₂ × Bool)))
    (hkeep : ∀ s d, ∀ x ∈ (O₂ (s, true) d).support, x.2.2 = true)
    (h : ∀ s₁ s₂ d, Rel s₁ s₂ → Couples (O₁ s₁ d) (O₂ (s₂, false) d)
      (fun x y => y.2.2 = true ∨ (x.1 = y.1 ∧ y.2.2 = false ∧ Rel x.2 y.2.1)))
    (B : OracleAdv D R α) (s₁ : S₁) (s₂ : S₂) (hR : Rel s₁ s₂) (E : Set α) :
    absDiff ((OracleAdv.run O₁ B s₁).toOuterMeasure {x | x.1 ∈ E})
        ((OracleAdv.run O₂ B (s₂, false)).toOuterMeasure {x | x.1 ∈ E}) ≤
      (OracleAdv.run O₂ B (s₂, false)).toOuterMeasure {y | y.2.2 = true} := by
  have hc := run_couples_flag Rel O₁ O₂ hkeep h B s₁ (s₂, false) (Or.inr ⟨rfl, hR⟩)
  unfold absDiff
  refine sup_le ?_ ?_
  · rw [tsub_le_iff_left]
    refine couples_toOuterMeasure_le hc _ _ _ fun x y hxy hx => ?_
    rcases hxy with hf | ⟨he, -, -⟩
    · exact Or.inr hf
    · left
      change y.1 ∈ E
      rw [← he]
      exact hx
  · rw [tsub_le_iff_left]
    refine couples_toOuterMeasure_le' hc _ _ _ fun x y hxy hy => ?_
    rcases hxy with hf | ⟨he, -, -⟩
    · exact Or.inr hf
    · left
      change x.1 ∈ E
      rw [he]
      exact hy

end CoupleFlag

/-! ## The two acceptance probabilities as runs -/

section Runs

/-- A bind whose continuation does not depend on the sample is the continuation at any point. -/
theorem bind_eq_of_const {K β : Type} (p : PMF K) (f : K → PMF β) (k0 : K)
    (hf : ∀ k, f k = f k0) : p.bind f = f k0 := by
  rw [show f = fun _ => f k0 from funext hf, PMF.bind_const]

/-- The probability of `true` under the first marginal as the mass of the event. -/
theorem map_fst_true_eq {X : Type} (p : PMF (Bool × X)) :
    (p.map Prod.fst) true = p.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [Fintype Sec] [Nonempty Sec] in
/-- **The oracle of the split game through the filtered handshake** is `OstOver` at the split
game. -/
theorem split_over_oracle (k : (ksCopy π).Key) (σ : KRSt W Tr VK SK Sec × (ksCopy π).State)
    (e : TOEv W Tr Sig Sec) :
    ((ksCopy π).over (hsKS (Hs := Hs) A π.F.a0 true)).oracle k σ e =
      OstOver A π.F.a0 (ksCopy π) true k σ e := by
  simp only [KeyedGame.over, OracleAdv.simOracle, OProt.impl, hsKS, HProg.oprot, OstOver,
    OracleAdv.run_bind, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map]
  rfl

omit [Fintype Sec] [Nonempty Sec] in
/-- **The left acceptance probability of `splitGapKS`** is the probability of `true` in the run
of `OstOver` at the split game from the initial joint state. -/
theorem accept_split_hsKS {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    (gksSplit (tlsInst π) appKeyNames).accept ((hsKS (Hs := Hs) A π.F.a0 true).reduction Z) =
      ((OracleAdv.run (OstOver A π.F.a0 (ksCopy π) true ()) (OProt.oracle.reduction Z)
        (kInit, (ksCopy π).init)).map Prod.fst) true := by
  rw [← simRed_oracle_reduction (hsKS (Hs := Hs) A π.F.a0 true) Z, ← KeyedGame.accept_over]
  have e : ∀ k, ((ksCopy π).over (hsKS (Hs := Hs) A π.F.a0 true)).oracle k =
      OstOver A π.F.a0 (ksCopy π) true k :=
    fun k => funext fun σ => funext fun e => split_over_oracle A π k σ e
  unfold KeyedGame.accept
  simp only [e]
  exact congrArg (fun q : PMF Bool => q true) (bind_eq_of_const _ _ () (fun _ => rfl))

/-- **The right acceptance probability of `splitGapKS`** is the probability of `true` in the run
of `simOrc` from the initial state of the simulated world. -/
theorem accept_copy_simWorld {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    (ksCopy π).accept
        ((simWorldProt (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) A π.F.a0).reduction Z) =
      ((OracleAdv.run (simOrc A π) (OProt.oracle.reduction Z) (simInitW A π)).map Prod.fst)
        true := by
  rw [← simRed_oracle_reduction
      (simWorldProt (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) A π.F.a0) Z,
    ← KeyedGame.accept_over, ← accept_simGameKS_over, accept_simGameKS_lazy]

end Runs

/-! ## The key of the functionality drawn first -/

section KfFront

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The continuation of a step of the simulated world after the decision `r` of the simulator,
with the key `kf` of the functionality given. -/
def simWorldNext (kf : TKey Sec) (t : KSimSt π VK SK Sig × St (TKey Sec))
    (r : KSimSt π VK SK Sig × (FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec)) :
    (KSimSt π VK SK Sig × St (TKey Sec)) × TOOut W VK SK Sig Sec :=
  match r.2 with
  | .inl g => ((simResetKS π r.1, (fStepDI srvImp t.2 g kf).1),
      fwdOut .ack r.1.2.2 (fStepDI srvImp t.2 g kf).2)
  | .inr o => ((r.1, t.2), .inr o)

/-- **The key of the functionality drawn first**: a step of the simulated world is the average
over the key `kf` of the decision of the simulator followed by the step of the functionality
at `kf`. -/
theorem simWorldP_eq_bind_kf (t : KSimSt π VK SK Sig × St (TKey Sec)) (e : TOEv W Tr Sig Sec) :
    simWorldP A π t e = (PMF.uniformFintype (TKey Sec)).bind fun kf =>
      (simCoreKS A π t.1 e).map (simWorldNext π kf t) := by
  unfold simWorldP
  calc _ = (simCoreKS A π t.1 e).bind (fun r => (PMF.uniformFintype (TKey Sec)).bind
          fun kf => PMF.pure (simWorldNext π kf t r)) := by
        refine congrArg (fun f => (simCoreKS A π t.1 e).bind f) (funext fun r => ?_)
        rcases hr : r.2 with g | o
        · simp only [simWorldNext, hr]
          rw [← PMF.bind_pure_comp]
          rfl
        · simp only [simWorldNext, hr, PMF.bind_const]
    _ = _ := by
        rw [PMF.bind_comm]
        rfl

end KfFront

/-! ## The honest events -/

section Honest

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [DecidableEq W] [DecidableEq Hs] [Fintype Sec] [Nonempty Sec] in
/-- **An honest event in the split handshake** asks no query: it is the step `kHon` of the
handshake state, with the game state unchanged. -/
theorem ostOver_inl (a0 : Tr) (G : KeyedGame (KQ W Tr Hs Sec) (KA W Tr Hs Sec)) (f : Bool)
    (key : G.Key) (σ : KRSt W Tr VK SK Sec × G.State) (h : HEv) :
    OstOver (Sig := Sig) A a0 G f key σ (.inl h) =
      PMF.pure (.inl (kHon σ.1 h).1, ((kHon σ.1 h).2, σ.2)) := by
  simp [OstOver, hsStep, HProg.toAdv, PMF.pure_map]

/-- **An honest event in the simulated world** is the step `kHon` of the copy of the simulator
and the honest step of the functionality, answered by the functionality. -/
theorem simOrc_inl (t : KSimSt π VK SK Sig × St (TKey Sec)) (h : HEv) :
    simOrc A π t (.inl h) = PMF.pure (.inl (honStep t.2 h).2,
      ((((kHon t.1.1 h).2, t.1.2.1, none) : KSimSt π VK SK Sig), (honStep t.2 h).1)) := by
  rw [simOrc, simWorldP_eq_bind_kf]
  simp [simCoreKS, simWorldNext, fStepDI, fwdOut, simResetKS, PMF.pure_map]

end Honest

/-! ## The table values of the application names drawn first -/

section Early

variable {Q R β S V : Type}

/-- **A program uses a coordinate at most once**: along every path, at most one query `q` with
`ν q` is asked; the flag records whether one has been asked. -/
def UsesOnce (ν : Q → Bool) : Bool → OracleAdv Q R β → Prop
  | _, .ret _ => True
  | b, .rand _ k => ∀ x, UsesOnce ν b (k x)
  | b, .query q k => (ν q = true → b = false) ∧ ∀ a, UsesOnce ν (b || ν q) (k a)

/-- After the use of the coordinate, the run against a patched oracle is the run against the
oracle: the patched oracle differs only at the queries that use the coordinate. -/
theorem run_usesOnce_true (O : S → Q → PMF (R × S)) (Ov : V → S → Q → PMF (R × S))
    (ν : Q → Bool) (hoff : ∀ v s q, ν q = false → Ov v s q = O s q)
    (P : OracleAdv Q R β) (hP : UsesOnce ν true P) (v : V) (s : S) :
    OracleAdv.run (Ov v) P s = OracleAdv.run O P s := by
  induction P generalizing s with
  | ret a => rfl
  | rand p k ih =>
    simp only [OracleAdv.run_rand]
    exact congrArg _ (funext fun x => ih x (hP x) s)
  | query q k ih =>
    have hν : ν q = false := by
      cases h : ν q
      · rfl
      · exact absurd (hP.1 h) (by simp)
    simp only [OracleAdv.run_query, hoff v s q hν]
    refine congrArg _ (funext fun x => ih x.1 ?_ x.2)
    simpa [hν] using hP.2 x.1

/-- **Early sampling of a coordinate.** Let `Ov v` be the oracle `O` with the coordinate
fixed to `v`: equal to `O` at the queries that do not use it, and averaging to `O` under
`u` at those that do. The run of a program that uses the coordinate at most once is the
`u`-average of its runs against `Ov v`. -/
theorem run_early (u : PMF V) (O : S → Q → PMF (R × S)) (Ov : V → S → Q → PMF (R × S))
    (ν : Q → Bool) (hoff : ∀ v s q, ν q = false → Ov v s q = O s q)
    (hon : ∀ s q, ν q = true → u.bind (fun v => Ov v s q) = O s q)
    (P : OracleAdv Q R β) (hP : UsesOnce ν false P) (s : S) :
    OracleAdv.run O P s = u.bind fun v => OracleAdv.run (Ov v) P s := by
  induction P generalizing s with
  | ret a => simp only [OracleAdv.run_ret, PMF.bind_const]
  | rand p k ih =>
    simp only [OracleAdv.run_rand]
    rw [PMF.bind_comm u p]
    exact congrArg _ (funext fun x => ih x (hP x) s)
  | query q k ih =>
    simp only [OracleAdv.run_query]
    cases hν : ν q
    · simp only [hoff _ s q hν]
      rw [PMF.bind_comm u (O s q)]
      refine congrArg _ (funext fun x => ih x.1 ?_ x.2)
      simpa [hν] using hP.2 x.1
    · have e : ∀ v, ((Ov v s q).bind fun x => OracleAdv.run (Ov v) (k x.1) x.2) =
          (Ov v s q).bind fun x => OracleAdv.run O (k x.1) x.2 := fun v =>
        congrArg _ (funext fun x =>
          run_usesOnce_true O Ov ν hoff (k x.1) (by simpa [hν] using hP.2 x.1) v x.2)
      simp only [e]
      rw [← PMF.bind_bind, hon s q hν]

end Early

section EarlyLift

variable {Q R β V : Type}

/-- A program followed by a return keeps the use of the coordinate. -/
theorem usesOnce_bind_ret {α : Type} (ν : Q → Bool) (P : OracleAdv Q R α) (f : α → β)
    (b : Bool) (h : UsesOnce ν b P) : UsesOnce ν b (P.bind fun x => .ret (f x)) := by
  induction P generalizing b with
  | ret a => trivial
  | rand p k ih => exact fun x => ih x b (h x)
  | query q k ih => exact ⟨h.1, fun a => ih a _ (h.2 a)⟩

variable {Q' R' Su U : Type}

/-- The patched oracle under a protocol agrees with the oracle at the queries whose programs do
not use the coordinate. -/
theorem simOracle_early_off (impl : Su → Q → OracleAdv Q' R' (R × Su))
    (O : U → Q' → PMF (R' × U)) (Ov : V → U → Q' → PMF (R' × U)) (ν : Q' → Bool)
    (hoff : ∀ v s q, ν q = false → Ov v s q = O s q) (ν' : Q → Bool)
    (himpl : ∀ s q, UsesOnce ν (!ν' q) (impl s q)) :
    ∀ v s q, ν' q = false →
      OracleAdv.simOracle impl (Ov v) s q = OracleAdv.simOracle impl O s q := by
  intro v s q hq
  unfold OracleAdv.simOracle
  rw [run_usesOnce_true O Ov ν hoff (impl s.1 q) (by simpa [hq] using himpl s.1 q) v s.2]

/-- The patched oracle under a protocol averages to the oracle at the queries whose programs use
the coordinate once. -/
theorem simOracle_early_on (u : PMF V) (impl : Su → Q → OracleAdv Q' R' (R × Su))
    (O : U → Q' → PMF (R' × U)) (Ov : V → U → Q' → PMF (R' × U)) (ν : Q' → Bool)
    (hoff : ∀ v s q, ν q = false → Ov v s q = O s q)
    (hon : ∀ s q, ν q = true → u.bind (fun v => Ov v s q) = O s q) (ν' : Q → Bool)
    (himpl : ∀ s q, UsesOnce ν (!ν' q) (impl s q)) :
    ∀ s q, ν' q = true →
      u.bind (fun v => OracleAdv.simOracle impl (Ov v) s q) = OracleAdv.simOracle impl O s q := by
  intro s q hq
  unfold OracleAdv.simOracle
  rw [run_early u O Ov ν hoff hon (impl s.1 q) (by simpa [hq] using himpl s.1 q) s.2,
    PMF.map_bind]

end EarlyLift

section Patch

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- A second replacement of the honest key at a handle overrides the first. -/
theorem reTab_reTab (h : GH N SH A) (v v' : Sec) (σ : KPSt N L SH W A Hs Sec) :
    reTab h v (reTab h v' σ) = reTab h v σ := by
  unfold reTab
  congr 1
  funext g
  by_cases hg : g = h
  · subst hg
    simp only [Function.update_self, Option.map_map]
    congr 1
    funext x
    rcases x with ⟨y, _ | _⟩ <;> simp
  · simp [Function.update_of_ne hg]

/-- **The table draw of a registration in the split key package, drawn again afterwards**: a
registration followed by a fresh draw from `u₂` written at the handle, when it was new, has
the distribution of the registration. -/
theorem splitStep_set_patch (u₁ u₂ : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (pat : CatCrypt.Crypto.TLS.KeySchedule.Pat)
    (σ : KPSt N L SH W A Hs Sec)
    (h : GH N SH A) (hon : Bool) (k : Sec) :
    splitStep (SQ := SQ) (SA := SA) u₁ u₂ f dom evl pat σ (.set h hon k) =
      (splitStep (SQ := SQ) (SA := SA) u₁ u₂ f dom evl pat σ (.set h hon k)).bind fun x =>
        u₂.map fun v => (x.1, if (σ.tab h).isNone then reTab h v x.2 else x.2) := by
  have hP : ∀ (v v' : Sec) (t : KPSt N L SH W A Hs Sec),
      (if (σ.tab h).isNone then reTab h v (if (σ.tab h).isNone then reTab h v' t else t) else
        (if (σ.tab h).isNone then reTab h v' t else t)) =
      (if (σ.tab h).isNone then reTab h v t else t) := by
    intro v v' t
    split_ifs <;> simp [reTab_reTab]
  simp only [splitStep, PMF.bind_bind, PMF.bind_map, Function.comp_def, hP]
  rw [PMF.bind_const]
  exact bind_map_comm _ _ _

end Patch

section IsumPatch

variable {V : Type}

/-- **A draw after the step of one component of an indexed sum**: when the step of the
component `i` at `q` is unchanged by a fresh draw from `u` written into its state by `P`,
the step of the indexed sum at `⟨i, q⟩` is unchanged by the same draw written into the state of
`i`. -/
theorem isumOracle_patch {ι : Type} [DecidableEq ι] {Q A : ι → Type}
    (K : (i : ι) → KeyedGame (Q i) (A i)) (s : isumState K) (i : ι) (q : Q i) (u : PMF V)
    (P : V → (K i).State → (K i).State)
    (hK : ∀ k, (K i).oracle k (s i).2 q =
      ((K i).oracle k (s i).2 q).bind fun x => u.map fun v => (x.1, P v x.2)) :
    isumOracle K s ⟨i, q⟩ = (isumOracle K s ⟨i, q⟩).bind fun x =>
      u.map fun v => (x.1, Function.update x.2 i ((x.2 i).1, P v (x.2 i).2)) := by
  unfold isumOracle lazyStep
  simp only [PMF.map_bind, PMF.bind_bind]
  refine congrArg _ (funext fun k => ?_)
  conv_lhs => rw [hK k]
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
    Function.update_self, Function.update_idem]

end IsumPatch

section TLSPatch

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The components of the split key-schedule game `ksCopy π`. -/
noncomputable abbrev KCmp : Ix KSName → KeyedGame (CQ KSName String (ℕ × W) Unit W Tr Hs Sec)
    (CA KSName (ℕ × W) W Tr Hs Sec) :=
  compF (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)

/-- The queries of the indexed sum that register a key of the name `m`. -/
def nuI (m : KSName) : KQ W Tr Hs Sec → Bool
  | ⟨.key m', .set _ _ _⟩ => decide (m' = m)
  | _ => false

/-- **The indexed sum of `ksCopy π` with fixed table values**: at a name `m` with
`p m = some v`, a registration writes `v` as the table value of a new honest handle in place of
its draw; the other queries are those of the indexed sum. -/
noncomputable def ovI (p : KSName → Option Sec) (s : isumState (KCmp π)) :
    KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × isumState (KCmp π))
  | ⟨.key m, .set h hon k⟩ =>
    match p m with
    | some v => (isumOracle (KCmp π) s ⟨.key m, .set h hon k⟩).map fun x =>
        (x.1, Function.update x.2 (.key m) ((x.2 (.key m)).1,
          if ((s (.key m)).2.tab h).isNone then reTab h v (x.2 (.key m)).2 else (x.2 (.key m)).2))
    | none => isumOracle (KCmp π) s ⟨.key m, .set h hon k⟩
  | d => isumOracle (KCmp π) s d

/-- With no fixed value the oracle is that of the indexed sum. -/
theorem ovI_none : ovI π (fun _ => none) = isumOracle (KCmp π) := by
  funext s d
  rcases d with ⟨i, q⟩
  rcases i with _ | n | n <;> cases q <;> rfl

/-- Fixing the value of `m` changes no query that does not register a key of `m`. -/
theorem ovI_off (p : KSName → Option Sec) (m : KSName) (v : Sec) (s : isumState (KCmp π))
    (d : KQ W Tr Hs Sec) (hd : nuI m d = false) :
    ovI π (Function.update p m (some v)) s d = ovI π p s d := by
  rcases d with ⟨i, q⟩
  rcases i with _ | n | n <;> cases q <;> try rfl
  have hn : n ≠ m := by simpa [nuI] using hd
  simp only [ovI, Function.update_of_ne hn]

/-- **The value of `m` drawn first**: at a registration of a key of an application name `m`,
the oracle with the value of `m` fixed to a draw from `π.u` is the oracle with `m` free. -/
theorem ovI_on (p : KSName → Option Sec) (m : KSName) (hp : p m = none) (hm : m ∈ appKeyNames)
    (s : isumState (KCmp π)) (d : KQ W Tr Hs Sec) (hd : nuI m d = true) :
    π.u.bind (fun v => ovI π (Function.update p m (some v)) s d) = ovI π p s d := by
  rcases d with ⟨i, q⟩
  rcases i with _ | n | n <;> cases q <;>
    simp only [nuI, decide_eq_true_eq, Bool.false_eq_true] at hd
  subst hd
  rename_i h hon k
  simp only [ovI, Function.update_self, hp]
  rw [bind_map_comm]
  have hsp : inList appKeyNames n = true := by simpa [inList] using hm
  refine (isumOracle_patch (KCmp π) s (.key n) (.set h hon k) π.u
    (fun v σ => if ((s (.key n)).2.tab h).isNone then reTab h v σ else σ) fun _ => ?_).symm
  simp only [KCmp, compF, kpF, hsp, ite_true]
  exact splitStep_set_patch _ _ _ _ _ _ _ _ _ _

end TLSPatch

section LayerUse

variable {Q R β : Type}

/-- A query off the coordinate keeps the flag. -/
theorem usesOnce_query_off (ν : Q → Bool) (b : Bool) (q : Q) (k : R → OracleAdv Q R β)
    (hq : ν q = false) (hk : ∀ a, UsesOnce ν b (k a)) : UsesOnce ν b (.query q k) :=
  ⟨fun h => absurd (hq.symm.trans h) (by simp), fun a => by simpa [hq] using hk a⟩

/-- A query on the coordinate, from the unset flag, sets it. -/
theorem usesOnce_query_on (ν : Q → Bool) (q : Q) (k : R → OracleAdv Q R β) (hq : ν q = true)
    (hk : ∀ a, UsesOnce ν true (k a)) : UsesOnce ν false (.query q k) :=
  ⟨fun _ => rfl, fun a => by simpa [hq] using hk a⟩

/-- A program that uses the coordinate at most once from the set flag does from the unset one. -/
theorem UsesOnce.of_true {ν : Q → Bool} {P : OracleAdv Q R β} (h : UsesOnce ν true P) :
    UsesOnce ν false P := by
  induction P with
  | ret a => trivial
  | rand p k ih => exact fun x => ih x (h x)
  | query q k ih =>
    refine ⟨fun _ => rfl, fun a => ?_⟩
    have hq : ν q = false := by
      cases e : ν q
      · rfl
      · exact absurd (h.1 e) (by simp)
    simpa [hq] using ih a (by simpa [hq] using h.2 a)

/-- **The latch forwards a query or answers without one.** -/
theorem usesOnce_latch {w : R → Option Bool} {dead : Bool → R} (ν : Q → Bool)
    (u : Option Bool) (q : Q) :
    UsesOnce ν (!ν q) ((CatCrypt.GameLang.latchProt w dead).impl u q) := by
  rcases u with _ | b
  · refine ⟨fun h => by simp [h], fun a => trivial⟩
  · trivial

end LayerUse

section LayerTLS

variable {W Tr Hs Sec : Type}

/-- The queries of the key-schedule game whose layer program may register a key of `m`: the
extract and expand steps of `m`. -/
def nuL (m : KSName) : KQ W Tr Hs Sec → Bool
  | ⟨.key n, .xtr _ _⟩ => decide (n = m)
  | ⟨.key n, .xpd _ _⟩ => decide (n = m)
  | _ => false

/-- A registration of a key of `n`, answered and returned. -/
theorem usesOnce_set (m n : KSName) (h : KHd W Tr) (hon : Bool) (v : Sec) :
    UsesOnce (nuI m) (!decide (n = m))
      (.query (⟨Ix.key n, CQ.set h hon v⟩ : KQ W Tr Hs Sec) fun a =>
        (.ret ((), a) : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) (Unit × KA W Tr Hs Sec))) := by
  refine ⟨fun hq => ?_, fun _ => trivial⟩
  have hnm : n = m := of_decide_eq_true hq
  simp [hnm]

/-- **The expand step of `n` registers a key of `n` only.** -/
theorem usesOnce_doXpd (I : KDInst KSName String (ℕ × W) Unit W W Tr Hs Sec) (m n : KSName)
    (h : KHd W Tr) (a : Tr) : UsesOnce (nuI m) (!decide (n = m)) (doXpd I n h a) := by
  simp only [doXpd, hasK, digK, evalK, setK, fwd, refuse]
  repeat' (first
    | trivial
    | exact usesOnce_set m n _ _ _
    | (refine usesOnce_query_off _ _ _ _ rfl fun _ => ?_)
    | split)

/-- **The extract step of `n` registers a key of `n` only.** -/
theorem usesOnce_doXtr [DecidableEq W] [DecidableEq Tr]
    (I : KDInst KSName String (ℕ × W) Unit W W Tr Hs Sec) (m n : KSName)
    (h₁ h₂ : KHd W Tr) : UsesOnce (nuI m) (!decide (n = m)) (doXtr I n h₁ h₂) := by
  simp only [doXtr, getK, evalK, setK, fwd, refuse]
  repeat' (first
    | trivial
    | exact usesOnce_set m n _ _ _
    | (refine usesOnce_query_off _ _ _ _ rfl fun _ => ?_)
    | split)

/-- **The layer registers a key of `m` only at the extract and expand steps of `m`**, when
`m` is derived (a direct registration of `m` is refused). -/
theorem usesOnce_layer [DecidableEq W] [DecidableEq Tr]
    (I : KDInst KSName String (ℕ × W) Unit W W Tr Hs Sec) (m : KSName)
    (hder : I.G.derived m = true) (u : Unit) (q : KQ W Tr Hs Sec) :
    UsesOnce (nuI m) (!nuL m q) ((layer I allN).impl u q) := by
  refine usesOnce_bind_ret _ _ _ _ ?_
  rcases q with ⟨i, cq⟩
  rcases i with _ | n | n <;> cases cq <;>
    simp only [layer, allN, Bool.true_and, ite_true, nuL, fwd, refuse] <;>
    try first
    | exact usesOnce_doXtr I m n _ _
    | exact usesOnce_doXpd I m n _ _
    | exact usesOnce_query_off _ _ _ _ rfl fun _ => trivial
  by_cases hn : n = m
  · subst hn
    simp only [hder, ite_true]
    trivial
  · split_ifs
    · trivial
    · exact usesOnce_query_off _ _ _ _ (by simp [nuI, hn]) fun _ => trivial

/-- **The adversary's interface forwards a query or refuses it.** -/
theorem usesOnce_outL
    (I : KDInst KSName String (ℕ × W) Unit W W Tr Hs Sec) (m : KSName) (u : Unit)
    (q : KQ W Tr Hs Sec) : UsesOnce (nuL m) (!nuL m q) ((outL I).impl u q) := by
  refine usesOnce_bind_ret _ _ _ _ ?_
  simp only [outL, fwd, refuse]
  split <;> (try split_ifs) <;> first | trivial | exact ⟨fun h => by simp [h], fun _ => trivial⟩

end LayerTLS

section TopPatch

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The oracle of `ksCopy π` with fixed table values** at the names `m` with
`p m = some v`: the patched indexed sum under the latch, the layer and the adversary's
interface. -/
noncomputable def ovTop (p : KSName → Option Sec) :
    (ksCopy π).State → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × (ksCopy π).State) :=
  OracleAdv.simOracle (outL (tlsInst π)).impl (OracleAdv.simOracle (layer (tlsInst π) allN).impl
    (OracleAdv.simOracle (CatCrypt.GameLang.latchProt endA deadA).impl (ovI π p)))

/-- With no fixed value it is the oracle of `ksCopy π`. -/
theorem ovTop_none : ovTop π (fun _ => none) = (ksCopy π).oracle () := by
  rw [ovTop, ovI_none]
  rfl

variable (p : KSName → Option Sec) (m : KSName)

/-- Fixing the value of `m` changes no query other than the extract and expand steps of `m`. -/
theorem ovTop_off (hder : (tlsInst π).G.derived m = true) (v : Sec) (s : (ksCopy π).State)
    (q : KQ W Tr Hs Sec) (hq : nuL m q = false) :
    ovTop π (Function.update p m (some v)) s q = ovTop π p s q := by
  have h0 := fun v s d hd => ovI_off π p m v s d hd
  have h1 := simOracle_early_off (CatCrypt.GameLang.latchProt endA deadA).impl (ovI π p)
    (fun v => ovI π (Function.update p m (some v))) (nuI m) h0 (nuI m)
    (fun u q => usesOnce_latch (nuI m) u q)
  have h2 := simOracle_early_off (layer (tlsInst π) allN).impl _ _ (nuI m) h1 (nuL m)
    (fun u q => usesOnce_layer (tlsInst π) m hder u q)
  exact simOracle_early_off (outL (tlsInst π)).impl _ _ (nuL m) h2 (nuL m)
    (fun u q => usesOnce_outL (tlsInst π) m u q) v s q hq

/-- **The table value of `m` drawn at the start**: at the extract and expand steps of an
application name `m`, the `π.u`-average of the oracle with the value of `m` fixed is the oracle
with `m` free. -/
theorem ovTop_on (hp : p m = none) (hm : m ∈ appKeyNames)
    (hder : (tlsInst π).G.derived m = true) (s : (ksCopy π).State) (q : KQ W Tr Hs Sec)
    (hq : nuL m q = true) :
    π.u.bind (fun v => ovTop π (Function.update p m (some v)) s q) = ovTop π p s q := by
  have h0 := fun v s d hd => ovI_off π p m v s d hd
  have h0' := fun s d hd => ovI_on π p m hp hm s d hd
  have h1 := simOracle_early_off (CatCrypt.GameLang.latchProt endA deadA).impl (ovI π p)
    (fun v => ovI π (Function.update p m (some v))) (nuI m) h0 (nuI m)
    (fun u q => usesOnce_latch (nuI m) u q)
  have h1' := simOracle_early_on π.u (CatCrypt.GameLang.latchProt endA deadA).impl (ovI π p)
    (fun v => ovI π (Function.update p m (some v))) (nuI m) h0 h0' (nuI m)
    (fun u q => usesOnce_latch (nuI m) u q)
  have h2 := simOracle_early_off (layer (tlsInst π) allN).impl _ _ (nuI m) h1 (nuL m)
    (fun u q => usesOnce_layer (tlsInst π) m hder u q)
  have h2' := simOracle_early_on π.u (layer (tlsInst π) allN).impl _ _ (nuI m) h1 h1' (nuL m)
    (fun u q => usesOnce_layer (tlsInst π) m hder u q)
  exact simOracle_early_on π.u (outL (tlsInst π)).impl _ _ (nuL m) h2 h2' (nuL m)
    (fun u q => usesOnce_outL (tlsInst π) m u q) s q hq

end TopPatch

section ProgUse

variable {W Tr Hs VK SK Sig Sec α β : Type} (A : KSAlg W Tr VK SK Sig Sec)

/-- **An activation program uses a coordinate at most once**, read on the oracle program
`P.toAdv A`. -/
def UsesOnceH (ν : KQ W Tr Hs Sec → Bool) : Bool → HProg W Tr Hs VK SK Sig Sec α → Prop
  | _, .ret _ => True
  | b, .ask q k => (ν q = true → b = false) ∧ ∀ a, UsesOnceH ν (b || ν q) (k a)
  | b, .keygen _ k => ∀ l, UsesOnceH ν b (k l)
  | b, .sign _ _ _ k => ∀ s, UsesOnceH ν b (k s)
  | b, .fin _ key _ t k => UsesOnceH ν b (k (A.fin key t))

theorem usesOnce_toAdv (ν : KQ W Tr Hs Sec → Bool) (b : Bool)
    (P : HProg W Tr Hs VK SK Sig Sec α) (h : UsesOnceH A ν b P) : UsesOnce ν b (P.toAdv A) := by
  induction P generalizing b with
  | ret a => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a _ (h.2 a)⟩
  | keygen pid k ih => exact fun l => ih l b (h l)
  | sign pid sk t k ih => exact fun s => ih s b (h s)
  | fin hd key hon t k ih => exact ih _ b h

theorem usesOnceH_bind_ret (ν : KQ W Tr Hs Sec → Bool) (b : Bool)
    (P : HProg W Tr Hs VK SK Sig Sec α) (f : α → β) (h : UsesOnceH A ν b P) :
    UsesOnceH A ν b (P.bind fun x => .ret (f x)) := by
  induction P generalizing b with
  | ret a => trivial
  | ask q k ih => exact ⟨h.1, fun a => ih a _ (h.2 a)⟩
  | keygen pid k ih => exact fun l => ih l b (h l)
  | sign pid sk t k ih => exact fun s => ih s b (h s)
  | fin hd key hon t k ih => exact ih _ b h

end ProgUse

section HsUse

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq Tr] [DecidableEq Sec]
  (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

omit [DecidableEq Tr] [DecidableEq Sec] in
/-- A program that uses no application name from the set flag uses none from the unset one. -/
theorem UsesOnceH.of_true {α : Type} {ν : KQ W Tr Hs Sec → Bool}
    {P : HProg W Tr Hs VK SK Sig Sec α} (h : UsesOnceH A ν true P) : UsesOnceH A ν false P := by
  induction P with
  | ret a => trivial
  | ask q k ih =>
    refine ⟨fun _ => rfl, fun a => ?_⟩
    have hq : ν q = false := by
      cases e : ν q
      · rfl
      · exact absurd (h.1 e) (by simp)
    simpa [hq] using ih a (by simpa [hq] using h.2 a)
  | keygen pid k ih => exact fun l => ih l (h l)
  | sign pid sk t k ih => exact fun s => ih s (h s)
  | fin hd key hon t k ih => exact ih _ h

omit [DecidableEq Tr] [DecidableEq Sec] in
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **The derivation of the handshake secrets uses no application name.** -/
theorem usesOnceH_hsSecrets {α : Type} (m : KSName) (hm : m ∈ appKeyNames) (b : Bool)
    (sh : ℕ × W) (t1 : Tr) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α) (hf : UsesOnceH A (nuL m) b fail)
    (hk : ∀ x, UsesOnceH A (nuL m) b (k x)) :
    UsesOnceH A (nuL m) b (hsSecrets a0 sh t1 fail k) := by
  simp only [appKeyNames, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;>
  · simp only [hsSecrets, askHdl, askKey]
    repeat' (first
      | trivial
      | exact hk _
      | (refine ⟨fun h => ?_, fun _ => ?_⟩)
      | (simp only [nuL, reduceCtorEq, decide_false, decide_true, Bool.or_false,
          Bool.false_or, Bool.or_true, Bool.true_or, Bool.false_eq_true] at *; done)
      | dsimp only
      | (simp only [nuL, reduceCtorEq, decide_false, decide_true, Bool.or_false,
          Bool.false_or, Bool.or_true, Bool.true_or, Bool.false_eq_true, UsesOnceH])
      | split)

omit [DecidableEq Tr] [DecidableEq Sec] in
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **The derivation of the key of a session uses each application name once.** -/
theorem usesOnceH_appKeys {α : Type} (m : KSName) (hm : m ∈ appKeyNames) (hHS : KHd W Tr)
    (tSF tCF : Tr) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : TKey Sec → HProg W Tr Hs VK SK Sig Sec α) (hf : UsesOnceH A (nuL m) true fail)
    (hk : ∀ x, UsesOnceH A (nuL m) true (k x)) :
    UsesOnceH A (nuL m) false (appKeys a0 hHS tSF tCF fail k) := by
  have hf' := UsesOnceH.of_true A hf
  simp only [appKeyNames, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;>
  · simp only [appKeys, askHdl, askKey]
    repeat' (first
      | trivial
      | exact hk _
      | (refine ⟨fun h => ?_, fun _ => ?_⟩)
      | (simp only [nuL, reduceCtorEq, decide_false, decide_true, Bool.or_false,
          Bool.false_or, Bool.or_true, Bool.true_or, Bool.false_eq_true] at *; done)
      | dsimp only
      | (simp only [nuL, reduceCtorEq, decide_false, decide_true, Bool.or_false,
          Bool.false_or, Bool.or_true, Bool.true_or, Bool.false_eq_true, UsesOnceH])
      | split)

omit [DecidableEq Tr] in
/-- `srvFin` uses each application name at most once. -/
theorem usesOnceH_kSrvFin (m : KSName) (hm : m ∈ appKeyNames) (s : KRSt W Tr VK SK Sec)
    (x : Inst) (cfin : Sec) :
    UsesOnceH (Hs := Hs) A (nuL m) false (kSrvFin A a0 s x cfin) := by
  unfold kSrvFin
  split
  · split_ifs
    · exact usesOnceH_appKeys A a0 m hm _ _ _ _ _ trivial fun _ => trivial
    · trivial
  · trivial

/-- `cliRecv` uses each application name at most once. -/
theorem usesOnceH_kCliRecv (m : KSName) (hm : m ∈ appKeyNames) (f : Bool)
    (s : KRSt W Tr VK SK Sec) (x : Inst) (Y : W) (sg : Sig) (sf : Sec) :
    UsesOnceH (Hs := Hs) A (nuL m) false (kCliRecv A a0 f s x Y sg sf) := by
  unfold kCliRecv
  split
  · split_ifs
    · unfold ltProg
      split
      all_goals first
        | (refine usesOnceH_hsSecrets A a0 m hm false _ _ _ _ trivial fun hk => ?_)
        | (intro l; refine usesOnceH_hsSecrets A a0 m hm false _ _ _ _ trivial fun hk => ?_)
      all_goals
        simp only [UsesOnceH]
        split_ifs
        · simp only [UsesOnceH]
          exact usesOnceH_appKeys A a0 m hm _ _ _ _ _ trivial fun _ => trivial
        · trivial
    · trivial
  · trivial

omit [DecidableEq Tr] [DecidableEq Sec] in
/-- `srvRecv` uses no application name. -/
theorem usesOnceH_kSrvRecv (m : KSName) (hm : m ∈ appKeyNames) (s : KRSt W Tr VK SK Sec)
    (x : Inst) (X : W) :
    UsesOnceH (Hs := Hs) (Sig := Sig) A (nuL m) false (kSrvRecv A a0 s x X) := by
  unfold kSrvRecv
  split
  · split_ifs
    · unfold ltProg
      split
      all_goals first
        | (unfold askShare; refine ⟨fun _ => rfl, fun a => ?_⟩)
        | (intro l; unfold askShare; refine ⟨fun _ => rfl, fun a => ?_⟩)
      all_goals
        simp only [nuL, Bool.or_false]
        split
        · intro sg
          refine usesOnceH_hsSecrets A a0 m hm false _ _ _ _ trivial fun hk => ?_
          simp only [UsesOnceH]
        · trivial
    · trivial
  · trivial

omit [DecidableEq Tr] [DecidableEq Sec] in
/-- `hello` uses no application name. -/
theorem usesOnceH_kHello (m : KSName) (s : KRSt W Tr VK SK Sec) (x : Inst) :
    UsesOnceH (Hs := Hs) (Sig := Sig) A (nuL m) false (kHello s x) := by
  unfold kHello
  split
  · split_ifs
    · split
      · trivial
      · unfold askShare
        refine ⟨fun _ => rfl, fun a => ?_⟩
        simp only [nuL, Bool.or_false]
        split <;> trivial
    · trivial
  · trivial

/-- **An activation of the adversary port uses each application name at most once.** -/
theorem usesOnceH_kAdv (m : KSName) (hm : m ∈ appKeyNames) (f : Bool) (s : KRSt W Tr VK SK Sec)
    (e : TEv W Tr Sig Sec) :
    UsesOnceH (Hs := Hs) A (nuL m) false (kAdv A a0 f s e) := by
  cases e with
  | srvFin sid pid cfin => exact usesOnceH_kSrvFin A a0 m hm s _ cfin
  | cliRecv sid pid Y sg sf => exact usesOnceH_kCliRecv A a0 m hm f s _ Y sg sf
  | srvRecv sid pid X => exact usesOnceH_kSrvRecv A a0 m hm s _ X
  | hello sid pid => exact usesOnceH_kHello A m s _
  | pub pid =>
    simp only [kAdv, ltProg]
    split
    · trivial
    · exact fun _ => trivial
  | corrupt pid =>
    simp only [kAdv, ltProg]
    split_ifs
    · trivial
    · split
      · trivial
      · exact fun _ => trivial
  | _ => trivial

/-- **An activation of the handshake uses each application name at most once**: the extract and
expand steps of an application name are asked only in the derivation `appKeys` of the key of
one session. -/
theorem usesOnceH_hsStep (m : KSName) (hm : m ∈ appKeyNames) (f : Bool) (s : KRSt W Tr VK SK Sec)
    (e : TOEv W Tr Sig Sec) :
    UsesOnceH (Hs := Hs) A (nuL m) false (hsStep A a0 f s e) := by
  rcases e with h | e
  · trivial
  refine usesOnceH_bind_ret A _ _ _ _ ?_
  cases e with
  | srvFin sid pid cfin => exact usesOnceH_kSrvFin A a0 m hm s _ cfin
  | cliRecv sid pid Y sg sf => exact usesOnceH_kCliRecv A a0 m hm f s _ Y sg sf
  | srvRecv sid pid X => exact usesOnceH_kSrvRecv A a0 m hm s _ X
  | hello sid pid => exact usesOnceH_kHello A m s _
  | pub pid =>
    simp only [kAdv, ltProg]
    split
    · trivial
    · exact fun _ => trivial
  | corrupt pid =>
    simp only [kAdv, ltProg]
    split_ifs
    · trivial
    · split
      · trivial
      · exact fun _ => trivial
  | _ => trivial

end HsUse

section EarlyL

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] in
/-- The application names are derived. -/
theorem derived_app (m : KSName) (hm : m ∈ appKeyNames) : (tlsInst π).G.derived m = true := by
  simp only [appKeyNames, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> rfl

/-- **Early sampling of the table value of one application name** in a run against `ovTop`. -/
theorem run_ovTop_early {β : Type} (m : KSName) (hm : m ∈ appKeyNames) (p : KSName → Option Sec)
    (hp : p m = none) (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) β)
    (hP : UsesOnce (nuL m) false P) (s : (ksCopy π).State) :
    OracleAdv.run (ovTop π p) P s =
      π.u.bind fun v => OracleAdv.run (ovTop π (Function.update p m (some v))) P s :=
  run_early π.u (ovTop π p) (fun v => ovTop π (Function.update p m (some v))) (nuL m)
    (fun v s q hq => ovTop_off π p m (derived_app π m hm) v s q hq)
    (fun s q hq => ovTop_on π p m hp hm (derived_app π m hm) s q hq) P hP s

/-- The table values of the four application names given by a key. -/
def pOf (w : TKey Sec) : KSName → Option Sec :=
  Function.update (Function.update (Function.update (Function.update (fun _ => none)
    .CAT (some w.1)) .SAT (some w.2.1)) .EAM (some w.2.2.1)) .RM (some w.2.2.2)

/-- **The four table values of the application names drawn first**: the run of a program that
asks the extract and expand steps of each application name at most once, against `ksCopy π`, is
the average over four values from `π.u` of its runs with these table values fixed. -/
theorem run_ksCopy_early {β : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) β)
    (hP : ∀ m ∈ appKeyNames, UsesOnce (nuL m) false P) (s : (ksCopy π).State) :
    OracleAdv.run ((ksCopy π).oracle ()) P s =
      π.u.bind fun v₁ => π.u.bind fun v₂ => π.u.bind fun v₃ => π.u.bind fun v₄ =>
        OracleAdv.run (ovTop π (pOf (v₁, v₂, v₃, v₄))) P s := by
  have mem : ∀ m, m = KSName.CAT ∨ m = .SAT ∨ m = .EAM ∨ m = .RM → m ∈ appKeyNames := by
    intro m hm
    simp only [appKeyNames, List.mem_cons, List.not_mem_nil, or_false]
    exact hm
  rw [← ovTop_none, run_ovTop_early π .CAT (mem _ (by simp)) _ rfl P (hP _ (mem _ (by simp)))]
  refine congrArg _ (funext fun v₁ => ?_)
  rw [run_ovTop_early π .SAT (mem _ (by simp)) _ (by simp [Function.update_of_ne]) P
    (hP _ (mem _ (by simp)))]
  refine congrArg _ (funext fun v₂ => ?_)
  rw [run_ovTop_early π .EAM (mem _ (by simp)) _ (by simp [Function.update_of_ne]) P
    (hP _ (mem _ (by simp)))]
  refine congrArg _ (funext fun v₃ => ?_)
  rw [run_ovTop_early π .RM (mem _ (by simp)) _ (by simp [Function.update_of_ne]) P
    (hP _ (mem _ (by simp)))]
  rfl

omit [DecidableEq Sec] in
/-- A uniform key is four independent uniform values. -/
theorem uniform_tkey_bind {β : Type} [Fintype Sec] [Nonempty Sec] (f : TKey Sec → PMF β) :
    (PMF.uniformFintype (TKey Sec)).bind f =
      (PMF.uniformFintype Sec).bind fun a => (PMF.uniformFintype Sec).bind fun b =>
        (PMF.uniformFintype Sec).bind fun c => (PMF.uniformFintype Sec).bind fun d =>
          f (a, b, c, d) := by
  simp only [TLSSquare.TKey, PMF.uniform_prod_eq_bind, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]

/-- **EARLY-L: a step of the split handshake with the table values of the application names
drawn first.** With `π.u` uniform, a step of `OstOver` over `ksCopy π` is the average over a
uniform key `w` of the step against `ovTop π (pOf w)`, whose four application packages write
the components of `w` as the table values of new honest handles. -/
theorem ostOver_ksCopy_early [Fintype Sec] [Nonempty Sec] (hu : π.u = PMF.uniformFintype Sec)
    (a0 : Tr) (f : Bool) (σ : KRSt W Tr VK SK Sec × (ksCopy π).State) (e : TOEv W Tr Sig Sec) :
    OstOver A a0 (ksCopy π) f () σ e = (PMF.uniformFintype (TKey Sec)).bind fun w =>
      (OracleAdv.run (ovTop π (pOf w)) ((hsStep (Hs := Hs) A a0 f σ.1 e).toAdv A) σ.2).map
        fun x => (x.1.2, (x.1.1, x.2)) := by
  unfold OstOver
  rw [run_ksCopy_early π _
      (fun m hm => usesOnce_toAdv A _ _ _ (usesOnceH_hsStep A a0 m hm f σ.1 e)),
    uniform_tkey_bind, hu]
  simp only [PMF.map_bind]

/-- **The copy of the simulator with the table values of the application names drawn first.**
With `π.u` uniform, a run of the copy of the split key-schedule game on a program that asks the
extract and expand steps of each application name at most once is the average over a uniform key
`w` of its run against `ovTop π (pOf w)`. -/
theorem runKS_early [Fintype Sec] [Nonempty Sec] (hu : π.u = PMF.uniformFintype Sec) {β : Type}
    (g : KGSt π) (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) β)
    (hP : ∀ m ∈ appKeyNames, UsesOnce (nuL m) false P) :
    runKS π g P = (PMF.uniformFintype (TKey Sec)).bind fun w =>
      (OracleAdv.run (ovTop π (pOf w)) P g.2).map fun x =>
        ((x.1, (some (), x.2)) : β × KGSt π) := by
  rcases g with ⟨_ | ⟨⟩, g⟩
  · change ((PMF.pure ()).bind fun k => (OracleAdv.run ((ksCopy π).oracle k) P g).map
      fun x => (x.1, (some k, x.2))) = _
    rw [PMF.pure_bind, run_ksCopy_early π P hP, uniform_tkey_bind, hu]
    simp only [PMF.map_bind]
    rfl
  · change (OracleAdv.run ((ksCopy π).oracle ()) P g).map (fun x => (x.1, (some (), x.2))) = _
    rw [run_ksCopy_early π P hP, uniform_tkey_bind, hu]
    simp only [PMF.map_bind]
    rfl

end EarlyL

section CopyEarly

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The run of the copy against the split game with the table values of the application names
fixed to `w`. -/
noncomputable def runKSW {α : Type} (w : TKey Sec) (g : KGSt π)
    (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α) : PMF (α × KGSt π) :=
  (OracleAdv.run (ovTop π (pOf w)) P g.2).map fun x => ((x.1, (some (), x.2)) : α × KGSt π)

/-- **The start of the simulator with the table values of its copy fixed to `w`**: `simCoreKS`
with every run of the copy against `ovTop π (pOf w)`. -/
noncomputable def simCoreKSW (w : TKey Sec) (s : KSimSt π VK SK Sig) :
    TOEv W Tr Sig Sec →
      PMF (KSimSt π VK SK Sig × (FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec))
  | .inl h => PMF.pure (((kHon s.1 h).2, s.2.1, none), .inl (.inl h))
  | .inr (.corrupt pid) =>
      if kPending s.1 pid then PMF.pure ((s.1, s.2.1, none), .inr .ack) else
        (runKSW π w s.2.1 ((kAdv A π.F.a0 true s.1 (.corrupt pid)).toAdv A)).map fun p =>
          ((p.1.1, p.2, some p.1.2), .inl (.inr (.corrupt pid)))
  | .inr (.srvRecv sid pid X) =>
      (runKSW π w s.2.1 ((kSrvRecv A π.F.a0 s.1 (sid, pid) X).toAdv A)).map fun p =>
        if kImpersonated s.1 (sid, pid) X && (p.1.1.srv (sid, pid)).isSome then
          (({ p.1.1 with st := impStepOf srvImp p.1.1.st (sid, pid) }, p.2, some p.1.2),
            .inl (.inr (.impersonate sid pid)))
        else ((p.1.1, p.2, none), .inr p.1.2)
  | .inr (.cliRecv sid pid Y sg sf) =>
      (runKSW π w s.2.1 ((kCliRecv A π.F.a0 true s.1 (sid, pid) Y sg sf).toAdv A)).map fun p =>
        (((simDeliver s.1 p.1.1 (sid, pid) p.1.2).1.1, p.2,
          (simDeliver s.1 p.1.1 (sid, pid) p.1.2).1.2),
          (simDeliver s.1 p.1.1 (sid, pid) p.1.2).2)
  | .inr (.srvFin sid pid cfin) =>
      (runKSW π w s.2.1 ((kSrvFin A π.F.a0 s.1 (sid, pid) cfin).toAdv A)).map fun p =>
        (((simDeliver s.1 p.1.1 (sid, pid) p.1.2).1.1, p.2,
          (simDeliver s.1 p.1.1 (sid, pid) p.1.2).1.2),
          (simDeliver s.1 p.1.1 (sid, pid) p.1.2).2)
  | .inr e =>
      (runKSW π w s.2.1 ((kAdv A π.F.a0 true s.1 e).toAdv A)).map fun p =>
        ((p.1.1, p.2, none), .inr p.1.2)

/-- **The start of the simulator with the table values of its copy drawn first.** -/
theorem simCoreKS_early (hu : π.u = PMF.uniformFintype Sec) (s : KSimSt π VK SK Sig)
    (e : TOEv W Tr Sig Sec) :
    simCoreKS A π s e = (PMF.uniformFintype (TKey Sec)).bind fun w => simCoreKSW A π w s e := by
  have hK := fun {β : Type} (P : HProg W Tr Hs VK SK Sig Sec β)
      (hP : ∀ m ∈ appKeyNames, UsesOnceH A (nuL m) false P) =>
    runKS_early π hu s.2.1 (P.toAdv A) fun m hm => usesOnce_toAdv A _ _ _ (hP m hm)
  rcases e with h | e
  · simp only [simCoreKS, simCoreKSW, PMF.bind_const]
  cases e with
  | corrupt pid =>
    simp only [simCoreKS, simCoreKSW]
    split_ifs
    · rw [PMF.bind_const]
    · rw [hK _ fun m hm => usesOnceH_kAdv A _ m hm true s.1 _]
      simp only [PMF.map_bind]
      rfl
  | srvRecv sid pid X =>
    simp only [simCoreKS, simCoreKSW]
    rw [hK _ fun m hm => usesOnceH_kSrvRecv A _ m hm s.1 _ X]
    simp only [PMF.map_bind]
    rfl
  | cliRecv sid pid Y sg sf =>
    simp only [simCoreKS, simCoreKSW]
    rw [hK _ fun m hm => usesOnceH_kCliRecv A _ m hm true s.1 _ Y sg sf]
    simp only [PMF.map_bind]
    rfl
  | srvFin sid pid cfin =>
    simp only [simCoreKS, simCoreKSW]
    rw [hK _ fun m hm => usesOnceH_kSrvFin A _ m hm s.1 _ cfin]
    simp only [PMF.map_bind]
    rfl
  | _ =>
    simp only [simCoreKS, simCoreKSW]
    rw [hK _ fun m hm => usesOnceH_kAdv A _ m hm true s.1 _]
    simp only [PMF.map_bind]
    rfl

omit [Fintype Sec] [Nonempty Sec] in
/-- **The steps against one oracle of the joint states with equal game states**: a step of the
handshake against `ovTop π p` from two handshake states that agree up to the stored keys and from
one game state couples with the final states equal up to the stored keys, the outputs equal up to
the key that `getKey` answers, and equal game states. With `couples_step_of_copy` it gives the
run of the left world and the run of the copy against the same patched oracle. -/
theorem run_ovTop_same (p : KSName → Option Sec) (a0 : Tr) (f : Bool) {s s' : KRSt W Tr VK SK Sec}
    (hs : StEq s s') (e : TOEv W Tr Sig Sec) (g : (ksCopy π).State) :
    Couples (OracleAdv.run (ovTop π p) ((hsStep (Hs := Hs) A a0 f s e).toAdv A) g)
      (OracleAdv.run (ovTop π p) ((hsStep (Hs := Hs) A a0 f s' e).toAdv A) g)
      (fun x y => (StEq x.1.1 y.1.1 ∧ OutEq x.1.2 y.1.2) ∧ x.2 = y.2) :=
  hsStep_run_rel A a0 f (· = ·) _ _ (fun g g' q hg => by
    subst hg
    exact CatCrypt.XDijkstra.Couples_mono_rel (fun x y hxy => ⟨Or.inl (congrArg Prod.fst hxy),
      congrArg Prod.snd hxy⟩) (Couples_same _)) hs e g g rfl

end CopyEarly

/-! ## The bound of the remainder from one coupled step -/

section Couple

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The per-step coupling of the split handshake and the simulated world** for a relation
`Rel` of their states: from related states, with the flag of `CollKS2` unset, a step of
`OstOver` at the split game and a step of `simOrc` flagged by `CollKS2` are coupled for a set
flag, or for equal answers, an unset flag and related states. -/
def CoupleStep (Rel : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State →
    KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec) → Prop) : Prop :=
  ∀ σ y (e : TOEv W Tr Sig Sec), Rel σ y →
    Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e)
      (OracleAdv.flagWhen (CollKS2 A G π0) (simOrc A (sodhOf G π0)) (y, false) e)
      (fun x z => z.2.2 = true ∨ (x.1 = z.1 ∧ z.2.2 = false ∧ Rel x.2 z.2.1))

/-- **The per-step coupling against the unflagged simulated world.** A coupling of a step of
`OstOver` and a step of `simOrc` for a collision of the step or equal answers and related states
is a coupling for `CoupleStep`: the flag of `CollKS2` is set exactly at the collisions. -/
theorem coupleStep_of (Rel : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State →
      KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec) → Prop)
    (h : ∀ σ y (e : TOEv W Tr Sig Sec), Rel σ y →
      Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e)
        (simOrc A (sodhOf G π0) y e)
        (fun x z => CollKS2 A G π0 y e z ∨ (x.1 = z.1 ∧ Rel x.2 z.2))) :
    CoupleStep A G π0 Rel := by
  intro σ y e hR
  unfold OracleAdv.flagWhen
  refine couples_map_right (h σ y e hR) _ _ fun x z hxz => ?_
  by_cases hb : CollKS2 A G π0 y e z
  · left
    simp [hb]
  · rcases hxz with hc | ⟨he, hR'⟩
    · exact absurd hc hb
    · right
      refine ⟨he, ?_, hR'⟩
      simp [hb]

/-- **The bound of the remainder from the per-step coupling.** For every relation of the joint
state of the split handshake and the state of the simulated world that holds at the initial
states and is kept by `CoupleStep`, the remainder `splitGapKS` is at most `tlsCollBound2`: the
two acceptance probabilities are those of the runs of `OstOver` and `simOrc`, they differ by at
most the probability of the flag of `CollKS2` (`absDiff_run_le_flag`), and the flag costs
`tlsCollBound2` (`run_simOrc_collKS2_le`). -/
theorem splitGapKS_le_of_coupleStep (hT : TLSSquareGDH.TrInj A.toTrOps)
    (Rel : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State →
      KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec) → Prop)
    (h0 : Rel (kInit, (ksCopy (sodhOf G π0)).init) (simInitW A (sodhOf G π0)))
    (hS : CoupleStep A G π0 Rel) {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  unfold splitGapKS
  rw [accept_split_hsKS, accept_copy_simWorld]
  have hR : (OracleAdv.run (simOrc A (sodhOf G π0)) (OProt.oracle.reduction Z)
        (simInitW A (sodhOf G π0))).map Prod.fst =
      (OracleAdv.run (OracleAdv.flagWhen (CollKS2 A G π0) (simOrc A (sodhOf G π0)))
        (OProt.oracle.reduction Z) (simInitW A (sodhOf G π0), false)).map Prod.fst := by
    rw [← OracleAdv.run_flagWhen_map (CollKS2 A G π0) (simOrc A (sodhOf G π0))
      (OProt.oracle.reduction Z) (simInitW A (sodhOf G π0)) false, PMF.map_comp]
    rfl
  rw [hR, map_fst_true_eq, map_fst_true_eq]
  refine (absDiff_run_le_flag Rel (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true ())
    (OracleAdv.flagWhen (CollKS2 A G π0) (simOrc A (sodhOf G π0)))
    (flagWhen_keep _ _) hS (OProt.oracle.reduction Z) _ _ h0 {true}).trans ?_
  exact run_simOrc_collKS2_le A G π0 hT (OProt.oracle.reduction Z) _
    (OProt.isQueryBound_oracle_reduction Z)

/-- **The pairing of the table values with the key of the functionality, at one step.** With
`π.u` uniform, the table values of the application names in a step of the split handshake are a
uniform key drawn first (`ostOver_ksCopy_early`), and so is the key of the functionality in a step
of the simulated world (`simWorldP_eq_bind_kf`). Couplings, for every key `w`, of the left step
with the table values `w` and the right step with the key `w` give a coupling of the two steps.
The pairing fits the steps that complete a non-exposed session at new handles; an exposed session
receives the table value of the copy, which this pairing leaves free. -/
theorem couples_step_of_kf (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (e : TOEv W Tr Sig Sec)
    (S : TOOut W VK SK Sig Sec × (KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State) →
      TOOut W VK SK Sig Sec × (KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) → Prop)
    (h : ∀ w : TKey Sec,
      Couples ((OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((hsStep (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).map
            fun x => (x.1.2, (x.1.1, x.2)))
        (((simCoreKS A (sodhOf G π0) y.1 e).map (simWorldNext (sodhOf G π0) w y)).map
          Prod.swap) S) :
    Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e)
      (simOrc A (sodhOf G π0) y e) S := by
  rw [ostOver_ksCopy_early A (sodhOf G π0) hu, simOrc, simWorldP_eq_bind_kf, PMF.map_bind]
  refine Couples_bind (Couples_same _) fun w w' hw => ?_
  obtain rfl : w = w' := hw
  exact h w

/-- **The pairing of the table values of the left run with those of the copy, at one step.**
With `π.u` uniform, the table values of the application names in a step of the split handshake
and in the step of the copy of the simulator are both uniform keys drawn first
(`ostOver_ksCopy_early`, `simCoreKS_early`). Couplings, for every key `w`, of the left step with
the table values `w` and the right step with the table values of the copy `w` give a coupling of
the two steps. The pairing fits the steps that complete an exposed session, which receives the
table value of the copy. -/
theorem couples_step_of_copy (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (e : TOEv W Tr Sig Sec)
    (S : TOOut W VK SK Sig Sec × (KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State) →
      TOOut W VK SK Sig Sec × (KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) → Prop)
    (h : ∀ w : TKey Sec,
      Couples ((OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((hsStep (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).map
            fun x => (x.1.2, (x.1.1, x.2)))
        (((PMF.uniformFintype (TKey Sec)).bind fun kf =>
          (simCoreKSW A (sodhOf G π0) w y.1 e).map (simWorldNext (sodhOf G π0) kf y)).map
            Prod.swap) S) :
    Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e)
      (simOrc A (sodhOf G π0) y e) S := by
  rw [ostOver_ksCopy_early A (sodhOf G π0) hu, simOrc, simWorldP_eq_bind_kf,
    simCoreKS_early A (sodhOf G π0) hu]
  simp only [PMF.map_bind]
  rw [PMF.bind_comm (PMF.uniformFintype (TKey Sec)) (PMF.uniformFintype (TKey Sec))]
  refine Couples_bind (Couples_same _) fun w w' hw => ?_
  obtain rfl : w = w' := hw
  simpa only [PMF.map_bind] using h w

/-- **The honest events of the per-step coupling.** An honest event asks no query on either side:
the two steps are point masses, coupled when the answers agree and the next states are related. -/
theorem couples_step_inl (Rel : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State →
      KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec) → Prop)
    (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (h : HEv)
    (hans : (kHon σ.1 h).1 = (honStep y.2 h).2)
    (hrel : Rel ((kHon σ.1 h).2, σ.2) (((kHon y.1.1 h).2, y.1.2.1, none), (honStep y.2 h).1)) :
    Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ (.inl h))
      (simOrc A (sodhOf G π0) y (.inl h))
      (fun x z => CollKS2 A G π0 y (.inl h) z ∨ (x.1 = z.1 ∧ Rel x.2 z.2)) := by
  rw [ostOver_inl A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ h, simOrc_inl]
  exact Couples_pure (Or.inr ⟨by rw [hans], hrel⟩)

end Couple


/-! ## Relational runs of programs over two oracles -/

section ARel

variable {D R : Type}

/-- **Two programs related at the answers `Rq`**: they ask the same queries, each satisfying
`G`, draw from the same distributions and continue in related ways from answers related by
`Rq`; the results are related by `Rout`. -/
inductive ARel (G : D → Prop) (Rq : D → R → R → Prop) {α β : Type} (Rout : α → β → Prop) :
    OracleAdv D R α → OracleAdv D R β → Prop where
  | ret {a b} : Rout a b → ARel G Rq Rout (.ret a) (.ret b)
  | rand {γ : Type} {p : PMF γ} {k k'} : (∀ c, ARel G Rq Rout (k c) (k' c)) →
      ARel G Rq Rout (.rand p k) (.rand p k')
  | query {d k k'} : G d → (∀ a a', Rq d a a' → ARel G Rq Rout (k a) (k' a')) →
      ARel G Rq Rout (.query d k) (.query d k')

/-- Images of coupled distributions under two maps are coupled. -/
theorem couples_map₂ {X Y X' Y' : Type} {μ : PMF X} {ν : PMF Y} {Q : X → Y → Prop}
    (h : Couples μ ν Q) (f : X → X') (g : Y → Y') (Q' : X' → Y' → Prop)
    (hfg : ∀ x y, Q x y → Q' (f x) (g y)) : Couples (μ.map f) (ν.map g) Q' := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact Couples_bind h fun x y hxy => Couples_pure (hfg x y hxy)

/-- **The run of two related programs** against two oracles whose answers to a query of `G`
are coupled for `Rq` and a relation `T` of the states: the results are related by `Rout` and
the final states by `T`. -/
theorem run_arel {S S' α β : Type} {G : D → Prop} {Rq : D → R → R → Prop}
    {Rout : α → β → Prop} (T : S → S' → Prop) (O : S → D → PMF (R × S))
    (O' : S' → D → PMF (R × S'))
    (hO : ∀ g g' d, G d → T g g' →
      Couples (O g d) (O' g' d) (fun x y => Rq d x.1 y.1 ∧ T x.2 y.2))
    {P : OracleAdv D R α} {P' : OracleAdv D R β} (hP : ARel G Rq Rout P P')
    (g : S) (g' : S') (hg : T g g') :
    Couples (OracleAdv.run O P g) (OracleAdv.run O' P' g')
      (fun x y => Rout x.1 y.1 ∧ T x.2 y.2) := by
  induction hP generalizing g g' with
  | ret h => exact Couples_pure ⟨h, hg⟩
  | rand _ ih =>
    simp only [OracleAdv.run_rand]
    refine Couples_bind (Couples_same _) fun c c' hc => ?_
    obtain rfl : c = c' := hc
    exact ih c g g' hg
  | query hd _ ih =>
    simp only [OracleAdv.run_query]
    exact Couples_bind (hO g g' _ hd hg) fun x y hxy => ih x.1 y.1 hxy.1 x.2 y.2 hxy.2

/-- **The relation through a protocol layer**: when every program of the layer at a query of
`G` is related to itself at the inner answers `Rq'`, for the outer answer `Rq` and equal
layer states, two oracles coupled for `Rq'` and `T` give simulated oracles coupled for `Rq`,
equal layer states and `T`. -/
theorem simOracle_arel {Su U U' D' R' : Type} (impl : Su → D → OracleAdv D' R' (R × Su))
    {G' : D' → Prop} {Rq' : D' → R' → R' → Prop} (G : D → Prop) (Rq : D → R → R → Prop)
    (T : U → U' → Prop) (O : U → D' → PMF (R' × U)) (O' : U' → D' → PMF (R' × U'))
    (hO : ∀ g g' q, G' q → T g g' →
      Couples (O g q) (O' g' q) (fun x y => Rq' q x.1 y.1 ∧ T x.2 y.2))
    (himpl : ∀ u d, G d → ARel G' Rq' (fun x y : R × Su => Rq d x.1 y.1 ∧ x.2 = y.2)
      (impl u d) (impl u d)) :
    ∀ (s : Su × U) (s' : Su × U') (d : D), G d → s.1 = s'.1 → T s.2 s'.2 →
      Couples (OracleAdv.simOracle impl O s d) (OracleAdv.simOracle impl O' s' d)
        (fun x y => Rq d x.1 y.1 ∧ (x.2.1 = y.2.1 ∧ T x.2.2 y.2.2)) := by
  rintro ⟨u, g⟩ ⟨u', g'⟩ d hd hu hg
  obtain rfl : u = u' := hu
  unfold OracleAdv.simOracle
  exact couples_map₂ (run_arel T O O' hO (himpl u d hd) g g' hg) _ _ _
    fun x y hxy => ⟨hxy.1.1, hxy.1.2, hxy.2⟩

/-- **Support strengthening**: a coupling for `S` is a coupling for `S` on the supports. -/
theorem couples_support {X Y : Type} {μ : PMF X} {ν : PMF Y} {S : X → Y → Prop}
    (h : Couples μ ν S) :
    Couples μ ν (fun x y => S x y ∧ x ∈ μ.support ∧ y ∈ ν.support) := by
  obtain ⟨κ, hκ⟩ := h
  refine ⟨κ, ?_⟩
  refine ⟨hκ.marg_fst, hκ.marg_snd, fun p hp => ⟨hκ.supp p hp, ?_, ?_⟩⟩
  · rw [← hκ.marg_fst]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨p, hp, rfl⟩
  · rw [← hκ.marg_snd]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨p, hp, rfl⟩

end ARel


/-! ## States of the split game equal up to honest table values of the application names -/

section TabRel

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]

/-- **Two states of a key package equal up to the values of the honest table entries**: equal
logs and evaluation tables, the same handles with the same honesty, and equal dishonest values. -/
structure KPRel (σ σ' : KPSt N L SH W A Hs Sec) : Prop where
  log : σ'.log = σ.log
  rf : σ'.rf = σ.rf
  hon : ∀ h, (σ'.tab h).map Prod.snd = (σ.tab h).map Prod.snd
  dis : ∀ h k, σ.tab h = some (k, false) → σ'.tab h = some (k, false)

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem KPRel.refl (σ : KPSt N L SH W A Hs Sec) : KPRel σ σ :=
  ⟨rfl, rfl, fun _ => rfl, fun _ _ h => h⟩

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem KPRel.tab_none {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') (h : GH N SH A)
    (e : σ.tab h = none) : σ'.tab h = none := by
  have := hR.hon h
  rw [e] at this
  simpa using this

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem KPRel.tab_some {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') (h : GH N SH A)
    {v : Sec} {b : Bool} (e : σ.tab h = some (v, b)) :
    ∃ v', σ'.tab h = some (v', b) ∧ (b = false → v' = v) := by
  have := hR.hon h
  rw [e] at this
  rcases e' : σ'.tab h with _ | ⟨v', b'⟩
  · rw [e'] at this
    cases this
  · rw [e'] at this
    simp only [Option.map_some, Option.some.injEq] at this
    subst this
    refine ⟨v', rfl, fun hb => ?_⟩
    subst hb
    have := hR.dis h v e
    rw [e'] at this
    simpa using this

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem KPRel.isNone {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') (h : GH N SH A) :
    (σ'.tab h).isNone = (σ.tab h).isNone := by
  have := hR.hon h
  rcases e : σ.tab h with _ | x <;> rcases e' : σ'.tab h with _ | x' <;> simp_all

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
/-- The replacement of an honest value keeps the honesty. -/
theorem snd_comp_reTabF (w : Sec) :
    (Prod.snd ∘ fun x : Sec × Bool => if x.2 then (w, true) else x) = Prod.snd :=
  funext fun x => by rcases x with ⟨a, _ | _⟩ <;> rfl

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- The relation survives a replacement of the honest value at a handle, by any two values. -/
theorem KPRel.reTab {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') (h : GH N SH A)
    (v v' : Sec) : KPRel (reTab h v σ) (reTab h v' σ') := by
  refine ⟨hR.log, hR.rf, fun g => ?_, fun g k hg => ?_⟩
  · by_cases e : g = h
    · subst e
      simp only [CatCrypt.Crypto.KeySchedule.reTab, Function.update_self, Option.map_map]
      rw [snd_comp_reTabF, snd_comp_reTabF]
      exact hR.hon g
    · simp only [CatCrypt.Crypto.KeySchedule.reTab, Function.update_of_ne e]
      exact hR.hon g
  · by_cases e : g = h
    · subst e
      simp only [CatCrypt.Crypto.KeySchedule.reTab, Function.update_self] at hg ⊢
      rcases e1 : σ.tab g with _ | ⟨y, b⟩
      · simp [e1] at hg
      · rw [e1] at hg
        cases b
        · simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hg
          obtain ⟨rfl, -⟩ := hg
          rw [hR.dis g y e1]
          simp
        · simp at hg
    · simp only [CatCrypt.Crypto.KeySchedule.reTab, Function.update_of_ne e] at hg ⊢
      exact hR.dis g k hg

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] in
/-- A registration from related states answers equally and keeps the relation. -/
theorem regK_rel {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ')
    (pat : CatCrypt.Crypto.TLS.KeySchedule.Pat) (h : GH N SH A) (hon : Bool) (k : Sec) :
    (regK (SA := SA) pat σ' h hon k).1 = (regK (SA := SA) pat σ h hon k).1 ∧
      KPRel (regK (SA := SA) pat σ h hon k).2 (regK (SA := SA) pat σ' h hon k).2 := by
  have hput : KPRel
      ({ σ with tab := Function.update σ.tab h (some (k, hon)), log := σ.log ++ [(h, k, hon)] } :
        KPSt N L SH W A Hs Sec)
      { σ' with tab := Function.update σ'.tab h (some (k, hon)),
                log := σ.log ++ [(h, k, hon)] } := by
    refine ⟨rfl, hR.rf, fun g => ?_, fun g k' hg => ?_⟩
    · by_cases e : g = h
      · subst e
        simp
      · simp only [Function.update_of_ne e]
        exact hR.hon g
    · by_cases e : g = h
      · subst e
        simpa using hg
      · simp only [Function.update_of_ne e] at hg ⊢
        exact hR.dis g k' hg
  unfold regK
  simp only [hR.log]
  rcases logHonP σ.log k with _ | hon'
  · exact ⟨rfl, hput⟩
  · simp only
    rcases CatCrypt.Crypto.TLS.KeySchedule.patAct pat hon hon' with _ | w
    · exact ⟨rfl, hput⟩
    · exact ⟨rfl, hR⟩

/-- The answers of a component agree, or the query reads a key and the answers differ in its
value only. -/
def CAEq (c : CQ N L SH SQ W A Hs Sec) (a a' : CA N SH SA A Hs Sec) : Prop :=
  a = a' ∨ ∃ (h : GH N SH A) (v v' : Sec) (hon : Bool), c = .get h ∧ a = .key v hon ∧
    a' = .key v' hon

/-- **A step of a key package from related states**, at a query other than an evaluation. -/
theorem keyStep_rel (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (pat : CatCrypt.Crypto.TLS.KeySchedule.Pat)
    {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') (c : CQ N L SH SQ W A Hs Sec)
    (hc : ∀ h x, c ≠ .eval h x) :
    Couples (keyStep (SA := SA) u f dom ideal evl pat σ c)
      (keyStep (SA := SA) u f dom ideal evl pat σ' c)
      (fun x y => CAEq c x.1 y.1 ∧ KPRel x.2 y.2) := by
  cases c with
  | set h hon k =>
    rcases e : σ.tab h with _ | x
    · have e' := hR.tab_none h e
      simp only [keyStep, e, e']
      exact couples_map₂ (Couples_same _) _ _ _ fun a b hab => by
        subst hab
        obtain ⟨h1, h2⟩ := regK_rel (SA := SA) hR pat h hon a
        exact ⟨Or.inl h1.symm, h2⟩
    · obtain ⟨v, b⟩ := x
      obtain ⟨v', e', -⟩ := hR.tab_some h e
      simp only [keyStep, e, e']
      exact Couples_pure ⟨Or.inl rfl, hR⟩
  | get h =>
    rcases e : σ.tab h with _ | ⟨v, b⟩
    · have e' := hR.tab_none h e
      simp only [keyStep, e, e']
      exact Couples_pure ⟨Or.inl rfl, hR⟩
    · obtain ⟨v', e', hv⟩ := hR.tab_some h e
      simp only [keyStep, e, e']
      refine Couples_pure ⟨?_, hR⟩
      cases b
      · rw [hv rfl]
        exact Or.inl rfl
      · exact Or.inr ⟨h, v, v', true, rfl, rfl, rfl⟩
  | has h =>
    rcases e : σ.tab h with _ | ⟨v, b⟩
    · have e' := hR.tab_none h e
      simp only [keyStep, e, e']
      exact Couples_pure ⟨Or.inl rfl, hR⟩
    · obtain ⟨v', e', -⟩ := hR.tab_some h e
      simp only [keyStep, e, e']
      exact Couples_pure ⟨Or.inl rfl, hR⟩
  | eval h x => exact absurd rfl (hc h x)
  | xtr => exact Couples_pure ⟨Or.inl rfl, hR⟩
  | xpd => exact Couples_pure ⟨Or.inl rfl, hR⟩
  | hash => exact Couples_pure ⟨Or.inl rfl, hR⟩
  | srcOwn => exact Couples_pure ⟨Or.inl rfl, hR⟩
  | srcXtr => exact Couples_pure ⟨Or.inl rfl, hR⟩

/-- **A step of the split key package from related states**, at a query other than an
evaluation. -/
theorem splitStep_rel (u₁ u₂ : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (pat : CatCrypt.Crypto.TLS.KeySchedule.Pat)
    {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') (c : CQ N L SH SQ W A Hs Sec)
    (hc : ∀ h x, c ≠ .eval h x) :
    Couples (splitStep (SA := SA) u₁ u₂ f dom evl pat σ c)
      (splitStep (SA := SA) u₁ u₂ f dom evl pat σ' c)
      (fun x y => CAEq c x.1 y.1 ∧ KPRel x.2 y.2) := by
  cases c with
  | set h hon k =>
    simp only [splitStep]
    refine Couples_bind (Couples_same u₂) fun v v' hv => ?_
    obtain rfl : v = v' := hv
    rw [hR.isNone h]
    refine couples_map₂ (keyStep_rel u₁ f dom true evl pat hR _ hc) _ _ _ fun x y hxy => ?_
    refine ⟨hxy.1, ?_⟩
    split_ifs
    · exact hxy.2.reTab h v v
    · exact hxy.2
  | get h => exact keyStep_rel u₁ f dom true evl pat hR _ hc
  | has h => exact keyStep_rel u₁ f dom true evl pat hR _ hc
  | eval h x => exact absurd rfl (hc h x)
  | xtr => exact keyStep_rel u₁ f dom true evl pat hR _ hc
  | xpd => exact keyStep_rel u₁ f dom true evl pat hR _ hc
  | hash => exact keyStep_rel u₁ f dom true evl pat hR _ hc
  | srcOwn => exact keyStep_rel u₁ f dom true evl pat hR _ hc
  | srcXtr => exact keyStep_rel u₁ f dom true evl pat hR _ hc

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem KPRel.symm {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') : KPRel σ' σ := by
  refine ⟨hR.log.symm, hR.rf.symm, fun h => (hR.hon h).symm, fun h k e => ?_⟩
  have := hR.hon h
  rw [e] at this
  rcases e' : σ.tab h with _ | ⟨v, b⟩
  · rw [e'] at this
    cases this
  · rw [e'] at this
    simp only [Option.map_some, Option.some.injEq] at this
    subst this
    have := hR.dis h v e'
    rw [e] at this
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at this
    rw [this]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- The relation survives a replacement of an honest value on the right. -/
theorem KPRel.reTab_r {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') (h : GH N SH A)
    (v : Sec) : KPRel σ (CatCrypt.Crypto.KeySchedule.reTab h v σ') := by
  refine ⟨hR.log, hR.rf, fun g => ?_, fun g k hg => ?_⟩
  · by_cases e : g = h
    · subst e
      simp only [CatCrypt.Crypto.KeySchedule.reTab, Function.update_self, Option.map_map]
      rw [snd_comp_reTabF]
      exact hR.hon g
    · simp only [CatCrypt.Crypto.KeySchedule.reTab, Function.update_of_ne e]
      exact hR.hon g
  · have h' := hR.dis g k hg
    by_cases e : g = h
    · subst e
      simp only [CatCrypt.Crypto.KeySchedule.reTab, Function.update_self, h']
      simp
    · simp only [CatCrypt.Crypto.KeySchedule.reTab, Function.update_of_ne e]
      exact h'

/-- The replacement of the honest value at a handle by an optional value. -/
def reTabO (h : GH N SH A) (o : Option Sec) (σ : KPSt N L SH W A Hs Sec) :
    KPSt N L SH W A Hs Sec :=
  match o with
  | some v => reTab h v σ
  | none => σ

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
theorem KPRel.reTabO {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') (h : GH N SH A)
    (o o' : Option Sec) : KPRel (reTabO h o σ) (reTabO h o' σ') := by
  rcases o with _ | v <;> rcases o' with _ | v'
  · exact hR
  · exact hR.reTab_r h v'
  · exact (hR.symm.reTab_r h v).symm
  · exact hR.reTab h v v'

end TabRel


section TabRelI

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The relation of the component `i` of the indexed sum of `ksCopy π`: at an application
name, equal keys and `KPRel`; elsewhere equality. -/
def TRIc : (i : Ix KSName) → (Option (KCmp π i).Key × (KCmp π i).State) →
    (Option (KCmp π i).Key × (KCmp π i).State) → Prop
  | .key m, a, b => if m ∈ appKeyNames then a.1 = b.1 ∧ KPRel a.2 b.2 else a = b
  | .hash, a, b => a = b
  | .src _, a, b => a = b

/-- **Two states of the indexed sum of `ksCopy π` equal up to the honest table values of the
four application packages.** -/
def TRI (s s' : isumState (KCmp π)) : Prop := ∀ i, TRIc π i (s i) (s' i)

theorem TRIc_refl (i : Ix KSName) (a : Option (KCmp π i).Key × (KCmp π i).State) :
    TRIc π i a a := by
  rcases i with _ | m | m
  · exact rfl
  · by_cases hm : m ∈ appKeyNames
    · simp only [TRIc, hm, ↓reduceIte, true_and]
      exact KPRel.refl _
    · simp only [TRIc, hm, ↓reduceIte]
  · exact rfl

theorem TRI_refl (s : isumState (KCmp π)) : TRI π s s := fun i => TRIc_refl π i (s i)

theorem TRI_update {s s' : isumState (KCmp π)} (hs : TRI π s s') (i : Ix KSName)
    (r r' : Option (KCmp π i).Key × (KCmp π i).State) (hr : TRIc π i r r') :
    TRI π (Function.update s i r) (Function.update s' i r') := by
  intro j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    exact hr
  · simp only [Function.update_of_ne hj]
    exact hs j

/-- The queries other than an evaluation under a key of an application name. -/
def NoAppEval : KQ W Tr Hs Sec → Prop
  | ⟨.key m, .eval _ _⟩ => m ∉ appKeyNames
  | _ => True

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] in
theorem caEq_ansEq {m : KSName} (hm : m ∈ appKeyNames)
    {c : CQ KSName String (ℕ × W) Unit W Tr Hs Sec}
    {a a' : CA KSName (ℕ × W) W Tr Hs Sec} (h : CAEq c a a') :
    AnsEq True (⟨.key m, c⟩ : KQ W Tr Hs Sec) ⟨.key m, a⟩ ⟨.key m, a'⟩ := by
  rcases h with rfl | ⟨h, v, v', hon, rfl, rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨Or.inl hm, fun _ => hm, m, v, v', hon, rfl, rfl⟩

/-- A step of the indexed sum at a component where the two states agree. -/
theorem isum_rel_eq {s s' : isumState (KCmp π)} (hs : TRI π s s') (i : Ix KSName)
    (c : CQ KSName String (ℕ × W) Unit W Tr Hs Sec) (he : s' i = s i) :
    Couples (isumOracle (KCmp π) s ⟨i, c⟩) (isumOracle (KCmp π) s' ⟨i, c⟩)
      (fun x y => x.1 = y.1 ∧ TRI π x.2 y.2) := by
  simp only [isumOracle]
  rw [he]
  exact couples_map₂ (Couples_same _) _ _ _ fun a b hab => by
    subst hab
    exact ⟨rfl, TRI_update π hs i _ _ (TRIc_refl π i _)⟩

theorem isum_rel_eq' {s s' : isumState (KCmp π)} (hs : TRI π s s') (i : Ix KSName)
    (c : CQ KSName String (ℕ × W) Unit W Tr Hs Sec) (he : s' i = s i) :
    Couples (isumOracle (KCmp π) s ⟨i, c⟩) (isumOracle (KCmp π) s' ⟨i, c⟩)
      (fun x y => AnsEq True (⟨i, c⟩ : KQ W Tr Hs Sec) x.1 y.1 ∧ TRI π x.2 y.2) :=
  CatCrypt.XDijkstra.Couples_mono_rel (fun _ _ hxy => ⟨Or.inl hxy.1, hxy.2⟩)
    (isum_rel_eq π hs i c he)

/-- A step of the indexed sum at an application package, at a query other than an evaluation. -/
theorem isum_rel_app {s s' : isumState (KCmp π)} (hs : TRI π s s') (m : KSName)
    (hm : m ∈ appKeyNames) (c : CQ KSName String (ℕ × W) Unit W Tr Hs Sec)
    (hc : ∀ h x, c ≠ .eval h x) :
    Couples (isumOracle (KCmp π) s ⟨.key m, c⟩) (isumOracle (KCmp π) s' ⟨.key m, c⟩)
      (fun x y => AnsEq True (⟨.key m, c⟩ : KQ W Tr Hs Sec) x.1 y.1 ∧ TRI π x.2 y.2) := by
  have hsm := hs (.key m)
  simp only [TRIc, hm, ↓reduceIte] at hsm
  have hsp : inList appKeyNames m = true := by simpa [inList] using hm
  simp only [isumOracle, lazyStep]
  rw [← hsm.1]
  simp only [PMF.map_bind]
  refine Couples_bind (Couples_same _) fun k k' hk => ?_
  obtain rfl : k = k' := hk
  simp only [KCmp, compF, kpF, hsp, ite_true, PMF.map_comp]
  refine couples_map₂ (splitStep_rel _ _ _ _ _ _ hsm.2 c hc) _ _ _ fun x y hxy =>
    ⟨caEq_ansEq hm hxy.1, TRI_update π hs (.key m) _ _ ?_⟩
  simp only [TRIc, hm, ↓reduceIte, true_and]
  exact hxy.2

/-- The patch of `ovI` at a registration of the name `m` at `h` with the optional value `o`. -/
noncomputable def patchI (s : isumState (KCmp π)) (m : KSName) (h : KHd W Tr) (o : Option Sec)
    (t : isumState (KCmp π)) : isumState (KCmp π) :=
  Function.update t (.key m) ((t (.key m)).1,
    if ((s (.key m)).2.tab h).isNone then reTabO h o (t (.key m)).2 else (t (.key m)).2)

theorem ovI_set (p : KSName → Option Sec) (s : isumState (KCmp π)) (m : KSName) (h : KHd W Tr)
    (hon : Bool) (k : Sec) :
    ovI π p s ⟨.key m, .set h hon k⟩ =
      (isumOracle (KCmp π) s ⟨.key m, .set h hon k⟩).map fun x =>
        (x.1, patchI π s m h (p m) x.2) := by
  rcases e : p m with _ | v
  · simp only [ovI, e, patchI, reTabO, ite_self, Function.update_eq_self]
    exact (PMF.map_id _).symm
  · simp only [ovI, e, patchI, reTabO]

theorem TRI_patch {s s' t t' : isumState (KCmp π)} (ht : TRI π t t') (m : KSName)
    (hm : m ∈ appKeyNames) (h : KHd W Tr)
    (hpre : ((s' (.key m)).2.tab h).isNone = ((s (.key m)).2.tab h).isNone)
    (o o' : Option Sec) : TRI π (patchI π s m h o t) (patchI π s' m h o' t') := by
  have htm := ht (.key m)
  simp only [TRIc, hm, ↓reduceIte] at htm
  refine TRI_update π ht (.key m) _ _ ?_
  simp only [TRIc, hm, ↓reduceIte]
  refine ⟨htm.1, ?_⟩
  rw [hpre]
  split_ifs
  · exact htm.2.reTabO h o o'
  · exact htm.2

/-- **The patched indexed sums from related states**: two patched oracles `ovI π p` and
`ovI π p'` with values only at application names, from states equal up to the honest table
values of the application packages, at a query other than an evaluation under an application
name, answer equally up to the value of a key read at an application name and keep the
relation. -/
theorem ovI_rel (p p' : KSName → Option Sec) (hp : ∀ m, m ∉ appKeyNames → p m = none)
    (hp' : ∀ m, m ∉ appKeyNames → p' m = none) {s s' : isumState (KCmp π)} (hs : TRI π s s')
    (d : KQ W Tr Hs Sec) (hd : NoAppEval d) :
    Couples (ovI π p s d) (ovI π p' s' d)
      (fun x y => AnsEq True d x.1 y.1 ∧ TRI π x.2 y.2) := by
  rcases d with ⟨i, c⟩
  rcases i with _ | m | m
  · have := isum_rel_eq' π hs .hash c (hs .hash).symm
    cases c <;> exact this
  · by_cases hm : m ∈ appKeyNames
    · cases c
      case set h hon k =>
        rw [ovI_set, ovI_set]
        have hsm := hs (.key m)
        simp only [TRIc, hm, ↓reduceIte] at hsm
        exact couples_map₂ (isum_rel_app π hs m hm _ (fun _ _ e => by cases e)) _ _ _
          fun x y hxy => ⟨hxy.1, TRI_patch π hxy.2 m hm h (hsm.2.isNone h) _ _⟩
      case eval h x => exact absurd hm hd
      all_goals exact isum_rel_app π hs m hm _ (fun _ _ e => by cases e)
    · have he : s' (.key m) = s (.key m) := by
        have := hs (.key m)
        simp only [TRIc, hm, ↓reduceIte] at this
        exact this.symm
      have := isum_rel_eq' π hs (.key m) c he
      cases c
      case set h hon k =>
        have e1 : ovI π p s ⟨.key m, .set h hon k⟩ =
            isumOracle (KCmp π) s ⟨.key m, .set h hon k⟩ := by simp only [ovI, hp m hm]
        have e2 : ovI π p' s' ⟨.key m, .set h hon k⟩ =
            isumOracle (KCmp π) s' ⟨.key m, .set h hon k⟩ := by simp only [ovI, hp' m hm]
        rw [e1, e2]
        exact this
      all_goals exact this
  · have := isum_rel_eq' π hs (.src m) c (hs (.src m)).symm
    cases c <;> exact this

end TabRelI


section ARelMore

variable {D R : Type}

/-- A relation of two programs passes to their images under two maps of the results. -/
theorem ARel.bind_ret {α β α' β' : Type} {G : D → Prop} {Rq : D → R → R → Prop}
    {Rout : α → β → Prop} {Rout' : α' → β' → Prop} {P : OracleAdv D R α}
    {P' : OracleAdv D R β} (h : ARel G Rq Rout P P') (f : α → α') (g : β → β')
    (hfg : ∀ a b, Rout a b → Rout' (f a) (g b)) :
    ARel G Rq Rout' (P.bind fun a => .ret (f a)) (P'.bind fun b => .ret (g b)) := by
  induction h with
  | ret hab => exact .ret (hfg _ _ hab)
  | rand _ ih => exact .rand fun c => ih c
  | query hd _ ih => exact .query hd fun a a' h => ih a a' h

/-- A program whose queries are all answered equally under `Rq` is related to itself, with
equal results. -/
theorem arel_of_allQ {α : Type} {G G' : D → Prop} {Rq : D → R → R → Prop}
    (hG : ∀ d, G d → G' d) (hRq : ∀ d a a', G d → Rq d a a' → a = a') {P : OracleAdv D R α}
    (hP : OracleAdv.AllQ G P) : ARel G' Rq (· = ·) P P := by
  induction P with
  | ret a => exact .ret rfl
  | rand p k ih => exact .rand fun c => ih c (hP c)
  | query d k ih =>
    refine .query (hG d hP.1) fun a a' h => ?_
    obtain rfl := hRq d a a' hP.1 h
    exact ih a (hP.2 a)

end ARelMore

section LayerRel

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The guard of the programs of the layer: no evaluation under an application name and no read
of a key at an application name or a handshake traffic secret. -/
def LGuard (q : KQ W Tr Hs Sec) : Prop := NoAppEval q ∧ ¬ isKeyGet q

set_option linter.flexible false in
/-- The parents of the expand steps of TLS 1.3 are not application names. -/
theorem parent_not_app (n p : KSName) (h : tlsKind n = .xpd p ∨ tlsKind n = .mac p) :
    p ∉ appKeyNames := by
  cases n <;> simp [tlsKind] at h <;> subst h <;> decide

set_option linter.flexible false in
/-- The parents of the extract steps of TLS 1.3 are neither application names nor handshake
traffic secrets. -/
theorem xtr_parents (n s i : KSName) (t : XKey) (h : tlsKind n = .xtr s i t) :
    s ∉ appKeyNames ∧ i ∉ appKeyNames ∧ s ≠ .CHT ∧ s ≠ .SHT := by
  cases n <;> simp [tlsKind] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> decide

abbrev LPg := Pg KSName String (ℕ × W) Unit W W Tr Hs Sec

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] in
theorem allQ_hasK (h : KHd W Tr) {k : LPg (W := W) (Tr := Tr) (Hs := Hs) (Sec := Sec)}
    (hk : OracleAdv.AllQ LGuard k) : OracleAdv.AllQ LGuard (hasK h k) := by
  refine ⟨⟨trivial, fun e => e⟩, fun r => ?_⟩
  dsimp only
  split
  · exact hk
  · trivial

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] in
theorem allQ_digK (a : Tr) {k : Hs → LPg (W := W) (Tr := Tr) (Hs := Hs) (Sec := Sec)}
    (hk : ∀ d, OracleAdv.AllQ LGuard (k d)) : OracleAdv.AllQ LGuard (digK a k) := by
  refine ⟨⟨trivial, fun e => e⟩, fun r => ?_⟩
  dsimp only
  split
  · exact hk _
  · trivial

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] in
theorem allQ_evalK (h : KHd W Tr) (x : DIn String W Hs) (hh : h.name ∉ appKeyNames)
    {k : Sec → Bool → LPg (W := W) (Tr := Tr) (Hs := Hs) (Sec := Sec)}
    (hk : ∀ v hon, OracleAdv.AllQ LGuard (k v hon)) : OracleAdv.AllQ LGuard (evalK h x k) := by
  refine ⟨⟨hh, fun e => e⟩, fun r => ?_⟩
  dsimp only
  split
  · exact hk _ _
  · trivial

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] in
theorem allQ_getK (h : KHd W Tr) (hh : h.name ∉ appKeyNames ∧ h.name ≠ .CHT ∧ h.name ≠ .SHT)
    {k : Sec → Bool → LPg (W := W) (Tr := Tr) (Hs := Hs) (Sec := Sec)}
    (hk : ∀ v hon, OracleAdv.AllQ LGuard (k v hon)) : OracleAdv.AllQ LGuard (getK h k) := by
  refine ⟨⟨trivial, fun e => ?_⟩, fun r => ?_⟩
  · rcases e with e | e | e
    · exact hh.1 e
    · exact hh.2.1 e
    · exact hh.2.2 e
  · dsimp only
    split
    · exact hk _ _
    · trivial

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] in
theorem allQ_setK (h : KHd W Tr) (hon : Bool) (v : Sec) :
    OracleAdv.AllQ LGuard (setK (N := KSName) (L := String) (SQ := Unit) (SA := W) (W := W)
      (Hs := Hs) h hon v) :=
  ⟨⟨trivial, fun e => e⟩, fun _ => trivial⟩

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] in
theorem allQ_doXpd (n : KSName) (h : KHd W Tr) (a : Tr) :
    OracleAdv.AllQ LGuard (doXpd (tlsInst π) n h a) := by
  unfold doXpd
  rcases hk : (tlsInst π).G.kind n with _ | _ | _ | ⟨s, i, t⟩ | p | p
  · trivial
  · trivial
  · trivial
  · trivial
  · dsimp only
    split_ifs with hc
    · have hp : h.name ∉ appKeyNames := by rw [hc.1]; exact parent_not_app n p (Or.inl hk)
      refine allQ_hasK h (allQ_digK a fun d => ?_)
      split
      · exact allQ_evalK h _ hp fun v hon => allQ_setK _ hon v
      · trivial
    · trivial
  · dsimp only
    split_ifs with hc
    · have hp : h.name ∉ appKeyNames := by rw [hc.1]; exact parent_not_app n p (Or.inr hk)
      exact allQ_hasK h (allQ_digK a fun d => allQ_evalK h _ hp fun v hon => allQ_setK _ hon v)
    · trivial

omit [DecidableEq Hs] [DecidableEq Sec] in
theorem allQ_doXtr (n : KSName) (h₁ h₂ : KHd W Tr) :
    OracleAdv.AllQ LGuard (doXtr (tlsInst π) n h₁ h₂) := by
  unfold doXtr
  rcases hk : (tlsInst π).G.kind n with _ | _ | _ | ⟨s, i, t⟩ | p | p
  · trivial
  · trivial
  · trivial
  · have hx := xtr_parents n s i t hk
    rcases t with _ | _ | _ <;> dsimp only
    · split_ifs with hc
      · exact allQ_evalK h₁ _ (by rw [hc.1]; exact hx.1) fun v hon => allQ_setK _ hon v
      · trivial
    · split_ifs with hc
      · exact allQ_evalK h₂ _ (by rw [hc.2]; exact hx.2.1) fun v hon => allQ_setK _ hon v
      · trivial
    · split
      · split_ifs with hc
        · refine allQ_getK h₁ (by rw [hc.1]; exact ⟨hx.1, hx.2.2⟩) fun salt hon₁ => ?_
          refine ⟨⟨trivial, fun e => e⟩, fun r => ?_⟩
          dsimp only
          split
          · exact allQ_setK _ _ _
          · trivial
        · trivial
      · trivial
  · trivial
  · trivial

end LayerRel


section TopRel

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The relation of the results of a program of the layer or of the interface at the outer query
`d`: answers related by `AnsEq True d`, equal states. -/
abbrev OutRelU (d : KQ W Tr Hs Sec) (x y : KA W Tr Hs Sec × Unit) : Prop :=
  AnsEq True d x.1 y.1 ∧ x.2 = y.2

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] in
/-- A program of the layer whose queries satisfy `LGuard`, with its result swapped, is related
to itself for every outer query. -/
theorem arel_allQ_swap (d : KQ W Tr Hs Sec)
    {P : LPg (W := W) (Tr := Tr) (Hs := Hs) (Sec := Sec)} (hP : OracleAdv.AllQ LGuard P) :
    ARel NoAppEval (AnsEq True)
      (OutRelU d)
      (P.bind fun p => .ret (p.2, p.1)) (P.bind fun p => .ret (p.2, p.1)) :=
  (arel_of_allQ (fun _ h => h.1) (fun _ _ _ h hq => ansEq_eq h.2 hq) hP).bind_ret _ _
    fun a b hab => by subst hab; exact ⟨Or.inl rfl, rfl⟩

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] in
/-- A forwarded query, with its result swapped, is related to itself. -/
theorem arel_fwd_swap (d : KQ W Tr Hs Sec) (hd : NoAppEval d) :
    ARel NoAppEval (AnsEq True)
      (OutRelU d)
      ((fwd d : LPg (W := W) (Tr := Tr) (Hs := Hs) (Sec := Sec)).bind fun p => .ret (p.2, p.1))
      ((fwd d : LPg (W := W) (Tr := Tr) (Hs := Hs) (Sec := Sec)).bind fun p => .ret (p.2, p.1)) :=
  .query hd fun _ _ h => .ret ⟨h, rfl⟩

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] in
theorem endA_ansEq {d : KQ W Tr Hs Sec} {a a' : KA W Tr Hs Sec} (h : AnsEq True d a a') :
    endA a = endA a' := by
  rcases h with rfl | ⟨-, -, n, v, v', hon, rfl, rfl⟩ <;> rfl

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] in
/-- The programs of the latch are related to themselves. -/
theorem arel_latch (u : Option Bool) (d : KQ W Tr Hs Sec) (hd : NoAppEval d) :
    ARel NoAppEval (AnsEq True)
      (fun x y : KA W Tr Hs Sec × Option Bool => AnsEq True d x.1 y.1 ∧ x.2 = y.2)
      ((CatCrypt.GameLang.latchProt (Q := KQ W Tr Hs Sec) endA deadA).impl u d)
      ((CatCrypt.GameLang.latchProt (Q := KQ W Tr Hs Sec) endA deadA).impl u d) := by
  rcases u with _ | b
  · exact .query hd fun _ _ h => .ret ⟨h, endA_ansEq h⟩
  · exact .ret ⟨Or.inl rfl, rfl⟩

omit [DecidableEq Hs] [DecidableEq Sec] in
/-- The programs of the layer of every name are related to themselves at the queries of
`NoAppEval`. -/
theorem arel_layer (u : Unit) (d : KQ W Tr Hs Sec) (hd : NoAppEval d) :
    ARel NoAppEval (AnsEq True)
      (OutRelU d)
      ((layer (tlsInst π) allN).impl u d) ((layer (tlsInst π) allN).impl u d) := by
  rcases d with ⟨i, c⟩
  unfold OProt.impl
  rcases i with _ | n | n <;> cases c <;> simp only [layer, allN] <;> (try split_ifs) <;>
    first
      | exact arel_fwd_swap _ hd
      | exact arel_allQ_swap _ (allQ_doXtr π _ _ _)
      | exact arel_allQ_swap _ (allQ_doXpd π _ _ _)
      | (rename_i hc; simp only [hc, ↓reduceIte, Bool.false_eq_true]
         first | exact arel_fwd_swap _ hd | exact .ret ⟨Or.inl rfl, rfl⟩)

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] in
/-- The programs of the adversary's interface are related to themselves. -/
theorem arel_outL (u : Unit) (d : KQ W Tr Hs Sec) :
    ARel NoAppEval (AnsEq True)
      (OutRelU d)
      ((outL (tlsInst π)).impl u d) ((outL (tlsInst π)).impl u d) := by
  rcases d with ⟨i, c⟩
  unfold OProt.impl
  rcases i with _ | n | n <;> cases c <;> simp only [outL] <;> (try split) <;> (try split_ifs) <;>
    first
      | exact arel_fwd_swap _ trivial
      | exact .ret ⟨Or.inl rfl, rfl⟩

/-- **States of `ksCopy π` equal up to the honest table values of the application packages**:
equal states of the interface, the layer and the latch, and `TRI` on the indexed sum. -/
def TRT (g g' : (ksCopy π).State) : Prop :=
  g.1 = g'.1 ∧ g.2.1 = g'.2.1 ∧ g.2.2.1 = g'.2.2.1 ∧ TRI π g.2.2.2 g'.2.2.2

theorem TRT_refl (g : (ksCopy π).State) : TRT π g g := ⟨rfl, rfl, rfl, TRI_refl π _⟩

/-- **The patched oracles of `ksCopy π` from related states**: `ovTop π p` and `ovTop π p'`, for
patches with values only at application names, from `TRT`-related states answer equally up to
the value of a key read at an application name and keep `TRT`. -/
theorem ovTop_rel (p p' : KSName → Option Sec) (hp : ∀ m, m ∉ appKeyNames → p m = none)
    (hp' : ∀ m, m ∉ appKeyNames → p' m = none) (g g' : (ksCopy π).State) (q : KQ W Tr Hs Sec)
    (hg : TRT π g g') :
    Couples (ovTop π p g q) (ovTop π p' g' q)
      (fun x y => AnsEq True q x.1 y.1 ∧ TRT π x.2 y.2) := by
  have h1 := simOracle_arel (CatCrypt.GameLang.latchProt (Q := KQ W Tr Hs Sec) endA deadA).impl
    NoAppEval (AnsEq True) (TRI π) (ovI π p) (ovI π p')
    (fun s s' d hd hs => ovI_rel π p p' hp hp' hs d hd) (fun u d hd => arel_latch u d hd)
  have h2 := simOracle_arel (layer (tlsInst π) allN).impl NoAppEval (AnsEq True)
    (fun a b => a.1 = b.1 ∧ TRI π a.2 b.2)
    (OracleAdv.simOracle (CatCrypt.GameLang.latchProt endA deadA).impl (ovI π p))
    (OracleAdv.simOracle (CatCrypt.GameLang.latchProt endA deadA).impl (ovI π p'))
    (fun g g' d hd hT => h1 g g' d hd hT.1 hT.2) (fun u d hd => arel_layer π u d hd)
  have h3 := simOracle_arel (outL (tlsInst π)).impl (fun _ => True) (AnsEq True)
    (fun a b => a.1 = b.1 ∧ (a.2.1 = b.2.1 ∧ TRI π a.2.2 b.2.2))
    (OracleAdv.simOracle (layer (tlsInst π) allN).impl
      (OracleAdv.simOracle (CatCrypt.GameLang.latchProt endA deadA).impl (ovI π p)))
    (OracleAdv.simOracle (layer (tlsInst π) allN).impl
      (OracleAdv.simOracle (CatCrypt.GameLang.latchProt endA deadA).impl (ovI π p')))
    (fun g g' d hd hT => h2 g g' d hd hT.1 hT.2) (fun u d _ => arel_outL π u d)
  exact h3 g g' q trivial hg.1 hg.2

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] in
/-- The patch of a key has values only at application names. -/
theorem pOf_none (w : TKey Sec) (m : KSName) (hm : m ∉ appKeyNames) : pOf w m = none := by
  simp only [appKeyNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
  simp [pOf, Function.update_of_ne hm.1, Function.update_of_ne hm.2.1,
    Function.update_of_ne hm.2.2.1, Function.update_of_ne hm.2.2.2]

variable {VK SK Sig : Type} (A : KSAlg W Tr VK SK Sig Sec)

/-- **Obligation 2: the program coupling against two patched oracles.** A step of the handshake
from two handshake states equal up to the stored keys, run against `ovTop π p` and `ovTop π p'`
from `TRT`-related states, couples with the final handshake states equal up to the stored keys,
the outputs equal up to the key that `getKey` answers, and `TRT`-related game states. With
`p' = fun _ => none` the second oracle is that of `ksCopy π` (`ovTop_none`). -/
theorem run_ovTop_rel (p p' : KSName → Option Sec) (hp : ∀ m, m ∉ appKeyNames → p m = none)
    (hp' : ∀ m, m ∉ appKeyNames → p' m = none) (a0 : Tr) (f : Bool)
    {s s' : KRSt W Tr VK SK Sec} (hs : StEq s s') (e : TOEv W Tr Sig Sec)
    (g g' : (ksCopy π).State) (hg : TRT π g g') :
    Couples (OracleAdv.run (ovTop π p) ((hsStep (Hs := Hs) A a0 f s e).toAdv A) g)
      (OracleAdv.run (ovTop π p') ((hsStep (Hs := Hs) A a0 f s' e).toAdv A) g')
      (fun x y => (StEq x.1.1 y.1.1 ∧ OutEq x.1.2 y.1.2) ∧ TRT π x.2 y.2) :=
  hsStep_run_rel A a0 f (TRT π) _ _ (fun g g' q hg => ovTop_rel π p p' hp hp' g g' q hg) hs e
    g g' hg

end TopRel


section EraseRel

variable {W Tr Hs VK SK Sig Sec : Type}

/-- **A relation of two programs mapped at their results** is a relation of the programs at the
images of the results. -/
theorem hrel_of_bind_ret {α β α' β' : Type} {strict : Prop} {R : α' → β' → Prop}
    (E : α → α') (E' : β → β') :
    ∀ (P : HProg W Tr Hs VK SK Sig Sec α) (P' : HProg W Tr Hs VK SK Sig Sec β),
      HRel strict R (P.bind fun a => .ret (E a)) (P'.bind fun b => .ret (E' b)) →
      HRel strict (fun a b => R (E a) (E' b)) P P' := by
  intro P
  induction P with
  | ret a =>
    intro P' h
    cases P' <;> simp only [HProg.bind] at h <;> cases h
    exact .ret ‹_›
  | ask q k ih =>
    intro P' h
    cases P' <;> simp only [HProg.bind] at h <;> cases h
    rename_i k' hk
    exact .ask fun x x' hx => ih x (k' x') (hk x x' hx)
  | keygen pid k ih =>
    intro P' h
    cases P' <;> simp only [HProg.bind] at h <;> cases h
    rename_i k' hk
    exact .keygen fun l => ih l (k' l) (hk l)
  | sign pid sk t k ih =>
    intro P' h
    cases P' <;> simp only [HProg.bind] at h <;> cases h
    rename_i k' hk
    exact .sign fun x => ih x (k' x) (hk x)
  | fin h key hon t k ih =>
    intro P' hP
    cases P' <;> simp only [HProg.bind] at hP <;> cases hP
    rename_i key' k' hkey hk
    exact .fin hkey fun v => ih v (k' v) (hk v)

variable [DecidableEq Tr] [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec)

/-- **An activation from two states equal up to statuses and stored keys**: the results are
equal up to statuses and stored keys, the outputs up to the key that `getKey` answers. -/
theorem hsStep_relE (a0 : Tr) (f : Bool) {s s' : KRSt W Tr VK SK Sec}
    (hs : StEq (eraseSt s) (eraseSt s')) (e : TOEv W Tr Sig Sec) :
    HRel True (fun r r' => StEq (eraseSt r.1) (eraseSt r'.1) ∧ OutEq r.2 r'.2)
      (hsStep (Hs := Hs) A a0 f s e) (hsStep (Hs := Hs) A a0 f s' e) := by
  have h := hsStep_rel (Hs := Hs) (strict := True) A a0 f hs e
  rw [hsStep_erase, hsStep_erase] at h
  exact hrel_of_bind_ret (fun r : KRSt W Tr VK SK Sec × TOOut W VK SK Sig Sec => (eraseSt r.1, r.2))
    (fun r : KRSt W Tr VK SK Sec × TOOut W VK SK Sig Sec => (eraseSt r.1, r.2)) _ _ h

variable [DecidableEq W] [DecidableEq Hs] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **Obligation 2 with statuses erased**: `run_ovTop_rel` from two handshake states equal up to
statuses and stored keys. -/
theorem run_ovTop_relE (p p' : KSName → Option Sec) (hp : ∀ m, m ∉ appKeyNames → p m = none)
    (hp' : ∀ m, m ∉ appKeyNames → p' m = none) (a0 : Tr) (f : Bool)
    {s s' : KRSt W Tr VK SK Sec} (hs : StEq (eraseSt s) (eraseSt s')) (e : TOEv W Tr Sig Sec)
    (g g' : (ksCopy π).State) (hg : TRT π g g') :
    Couples (OracleAdv.run (ovTop π p) ((hsStep (Hs := Hs) A a0 f s e).toAdv A) g)
      (OracleAdv.run (ovTop π p') ((hsStep (Hs := Hs) A a0 f s' e).toAdv A) g')
      (fun x y => (StEq (eraseSt x.1.1) (eraseSt y.1.1) ∧ OutEq x.1.2 y.1.2) ∧ TRT π x.2 y.2) :=
  run_toAdv_rel A (TRT π) _ _ (fun g g' q hg => ovTop_rel π p p' hp hp' g g' q hg)
    (hsStep_relE A a0 f hs e) g g' hg

end EraseRel


section KRelSec

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] in
theorem stEq_refl (s : KRSt W Tr VK SK Sec) : StEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x => by
    rcases s.st.recs x with _ | r
    · trivial
    · exact ⟨rfl, rfl, rfl, rfl⟩⟩

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] in
/-- A new session has no key: `addSession` keeps every key. -/
theorem keyOf_addSession' (t : St (TKey Sec)) (x y : Inst) (peer : PartyId) (role : Role) :
    keyOf (addSession t x peer role) y = keyOf t y := by
  unfold addSession
  rcases hx : t.recs x with _ | r
  · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    unfold FAKE.keyOf
    by_cases hy : y = x
    · subst hy
      simp [hx]
    · simp [Function.update_of_ne hy]
  · simp

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] in
theorem keyOf_kHon (s : KRSt W Tr VK SK Sec) (h : HEv) (y : Inst) :
    keyOf (kHon s h).2.st y = keyOf s.st y := by
  cases h with
  | newSession sid pid peer role =>
    simp only [kHon]
    split_ifs
    · exact keyOf_addSession' _ _ _ _ _
    · rfl
  | getKey sid pid => rfl

/-- **The relation of the coupling, the clauses established so far**: no stored output in the
simulator; the handshake state and the copy of the simulator equal up to statuses and stored
keys; the keys of the handshake are those of the functionality; the game states equal up to the
honest table values of the application packages (`TRT`); `World` and the distinctness of the
generated shares on the simulated world; `KeyTab4` on both sides. The clause on the honest table
values that differ (they lie at handles that no later completion reads outside a collision) is
not yet stated. -/
structure KRel (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) : Prop where
  out : y.1.2.2 = none
  hs : StEq (eraseSt σ.1) (eraseSt y.1.1)
  key : ∀ x, keyOf σ.1.st x = keyOf y.2 x
  game : TRT (sodhOf G π0) σ.2 y.1.2.1.2
  world : World A y.1.1 y.2
  nodup : SrcNodup G π0 y
  tabL : KeyTab4 A (sodhOf G π0) (sodhOf G π0).F.a0 σ.1 σ.2
  tabR : KeyTab4 A (sodhOf G π0) (sodhOf G π0).F.a0 y.1.1 y.1.2.1.2

/-- **`KRel` holds at the initial states.** -/
theorem kRel_init :
    KRel A G π0 (kInit, (ksCopy (sodhOf G π0)).init) (simInitW A (sodhOf G π0)) where
  out := rfl
  hs := stEq_refl _
  key _ := rfl
  game := TRT_refl _ _
  world := world_init A
  nodup := by
    change ((srcL G π0 (ksCopy (sodhOf G π0)).init).map G.pub).Nodup
    rw [show srcL G π0 (ksCopy (sodhOf G π0)).init = [] from rfl]
    exact List.nodup_nil
  tabL := keyTab4_init A (sodhOf G π0)
  tabR := keyTab4_init A (sodhOf G π0)

/-- **The honest events of the coupling**: from `KRel`, an honest event gives equal answers
and `KRel` at the next states. -/
theorem coupleStep_inl (hT : TLSSquareGDH.TrInj A.toTrOps)
    (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (h : HEv) (hR : KRel A G π0 σ y) :
    Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ (.inl h))
      (simOrc A (sodhOf G π0) y (.inl h))
      (fun x z => CollKS2 A G π0 y (.inl h) z ∨ (x.1 = z.1 ∧ KRel A G π0 x.2 z.2)) := by
  refine couples_step_inl A G π0 (KRel A G π0) σ y h ?_ ?_
  · cases h with
    | newSession =>
      simp only [kHon, honStep]
      split_ifs <;> rfl
    | getKey sid pid =>
      simp only [kHon, honStep]
      rw [hR.key]
  · refine ⟨rfl, ?_, fun x => ?_, hR.game, ?_, hR.nodup, ?_, ?_⟩
    · have e := (kHon_rel (Sig := Sig) hR.hs h).1
      rw [kHon_erase, kHon_erase] at e
      exact e
    · rw [keyOf_kHon]
      cases h with
      | newSession sid pid peer role =>
        simp only [honStep]
        rw [keyOf_addSession']
        exact hR.key x
      | getKey sid pid => exact hR.key x
    · exact world_inl A hT hR.world h (Classical.arbitrary _)
    · exact ⟨hR.tabL.1, appTab4_kHon A hR.tabL.2.1 h, hR.tabL.2.2.congr (kHon_srv _ _)⟩
    · exact ⟨hR.tabR.1, appTab4_kHon A hR.tabR.2.1 h, hR.tabR.2.2.congr (kHon_srv _ _)⟩

/-- **The bound of the remainder from the adversary events.** With `KRel` as the relation, the
initial states and the honest events are discharged; the bound `splitGapKS ≤ tlsCollBound2`
follows from the per-step coupling at the adversary events. -/
theorem splitGapKS_le_of_adv (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hS : ∀ σ y (e : TEv W Tr Sig Sec), KRel A G π0 σ y →
      Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ (.inr e))
        (simOrc A (sodhOf G π0) y (.inr e))
        (fun x z => CollKS2 A G π0 y (.inr e) z ∨ (x.1 = z.1 ∧ KRel A G π0 x.2 z.2)))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds :=
  splitGapKS_le_of_coupleStep A G π0 hT (KRel A G π0) (kRel_init A G π0)
    (coupleStep_of A G π0 _ fun σ y e hR => by
      rcases e with h | e
      · exact coupleStep_inl A G π0 hT σ y h hR
      · exact hS σ y e hR) Z

end KRelSec



section KeyTabL

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {π : Par (ℕ × W) Unit W W Tr Hs Sec}

omit [Fintype Sec] [Nonempty Sec] in
/-- A run against the oracle of the copy lies in the support of `runKS` from `some ()`. -/
theorem mem_runKS_some {α : Type} (st : (ksCopy π).State)
    (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α) (z : α × (ksCopy π).State)
    (hz : z ∈ (OracleAdv.run ((ksCopy π).oracle ()) P st).support) :
    (z.1, (some (), z.2)) ∈ (runKS π (some (), st) P).support := by
  change _ ∈ ((OracleAdv.run ((ksCopy π).oracle ()) P st).map
    fun x => (x.1, ((some () : Option Unit), x.2))).support
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩

/-- **The four keys of the left run against its table over an adversary activation.** -/
theorem keyTab4_kAdv (hF : SplitFacts π) (s : KRSt W Tr VK SK Sec) (st : (ksCopy π).State)
    (hK : KeyTab4 A π π.F.a0 s st) (e : TEv W Tr Sig Sec) :
    RunPost A ((ksCopy π).oracle ()) (kAdv (Hs := Hs) A π.F.a0 true s e) st
      (fun z => KeyTab4 A π π.F.a0 z.1.1 z.2) := by
  have hR : ∀ P : HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec),
      (∀ p ∈ (runKS π (some (), st) (P.toAdv A)).support, KeyTab4 A π π.F.a0 p.1.1 p.2.2) →
      RunPost A ((ksCopy π).oracle ()) P st (fun z => KeyTab4 A π π.F.a0 z.1.1 z.2) :=
    fun P h z hz => h _ (mem_runKS_some st _ z hz)
  let y0 : KSimSt π VK SK Sig := (s, (some (), st), none)
  have hy : KeyTab4 A π π.F.a0 y0.1 y0.2.1.2 := hK
  cases e with
  | corrupt pid =>
    by_cases hp : kPending s pid = true
    · simp only [kAdv, hp, ↓reduceIte]
      exact runPost_ret A _ _ _ _ hK
    · have hp' : kPending s pid = false := by simpa using hp
      refine hR _ fun p hp1 => ?_
      obtain ⟨ho, hc⟩ := runKS_aux A hF (some (), st) _ _ (kCorrupt_out A π.F.a0 true s pid hp')
        (hK.ctx A) p hp1
      exact hK.step A hc (fun x d hd => by rw [ho.done] at hd; exact hd)
        (fun x kk hk => by rw [keyOf_congr_recs ho.recs] at hk; exact hk) ho.srv
  | srvRecv sid pid X => exact kSrvRecv_keyTab4 A hF (sid, pid) X hK
  | cliRecv sid pid Y sg sf => exact kCliRecv_keyTab4 A hF true (sid, pid) Y sg sf hK
  | srvFin sid pid cfin => exact kSrvFin_keyTab4 A hF (sid, pid) cfin hK
  | idle => exact hR _ (keyTab4_rest A hF _ hy .idle (by simp) (by simp) (by simp) (by simp))
  | poll => exact hR _ (keyTab4_rest A hF _ hy .poll (by simp) (by simp) (by simp) (by simp))
  | pub q => exact hR _ (keyTab4_rest A hF _ hy (.pub q) (by simp) (by simp) (by simp) (by simp))
  | hello sid pid =>
    exact hR _ (keyTab4_rest A hF _ hy (.hello sid pid) (by simp) (by simp) (by simp) (by simp))
  | kdf z => exact hR _ (keyTab4_rest A hF _ hy (.kdf z) (by simp) (by simp) (by simp) (by simp))

/-- **`KeyTab4` over a step of the left run** (the handshake over the copy of the split
game). -/
theorem keyTab4_ostOver (hF : SplitFacts π) (σ : KRSt W Tr VK SK Sec × (ksCopy π).State)
    (hK : KeyTab4 A π π.F.a0 σ.1 σ.2) (e : TOEv W Tr Sig Sec) :
    ∀ z ∈ (OstOver A π.F.a0 (ksCopy π) true () σ e).support, KeyTab4 A π π.F.a0 z.2.1 z.2.2 := by
  intro z hz
  unfold OstOver at hz
  rw [PMF.mem_support_map_iff] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rcases e with h | e
  · simp only [hsStep, HProg.toAdv, OracleAdv.run_ret, PMF.support_pure,
      Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨hK.1, appTab4_kHon A hK.2.1 h, hK.2.2.congr (kHon_srv _ _)⟩
  · simp only [hsStep] at hx
    rw [run_toAdv_bind] at hx
    simp only [PMF.mem_support_bind_iff, HProg.toAdv, OracleAdv.run_ret, PMF.support_pure,
      Set.mem_singleton_iff] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    exact keyTab4_kAdv A hF σ.1 σ.2 hK e r hr

end KeyTabL

section KRelCore

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The clauses of `KRel` that a step must establish itself**; `World`, `SrcNodup` and
`KeyTab4` on both sides follow from the supports of the two steps and the absence of
`CollKS2`. -/
structure KCore (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) : Prop where
  out : y.1.2.2 = none
  hs : StEq (eraseSt σ.1) (eraseSt y.1.1)
  key : ∀ x, keyOf σ.1.st x = keyOf y.2 x
  game : TRT (sodhOf G π0) σ.2 y.1.2.1.2

/-- **`KRel` after a step from `KCore`**: on the support of a step of the simulated world
without `CollKS2`, `KCore` at the next states gives `KRel`. -/
theorem kRel_of_core (hT : TLSSquareGDH.TrInj A.toTrOps)
    (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (e : TOEv W Tr Sig Sec)
    (hR : KRel A G π0 σ y) (x : TOOut W VK SK Sig Sec × (KRSt W Tr VK SK Sec ×
      (ksCopy (sodhOf G π0)).State))
    (z : TOOut W VK SK Sig Sec × (KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)))
    (hx : x ∈ (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e).support)
    (hz : z ∈ (simOrc A (sodhOf G π0) y e).support) (hc : ¬ CollKS2 A G π0 y e z)
    (hC : KCore G π0 x.2 z.2) : KRel A G π0 x.2 z.2 := by
  have hW := collKS2_step_inv A G π0 hT y ⟨hR.world, hR.nodup⟩ e z hz hc
  exact ⟨hC.out, hC.hs, hC.key, hC.game, hW.1, hW.2,
    keyTab4_ostOver A (splitFacts (sodhOf G π0)) σ hR.tabL e x hx,
    keyTab4_simOrc A (splitFacts (sodhOf G π0)) y hR.tabR e z hz⟩

/-- **The adversary-event obligation with `KCore` in place of `KRel`.** -/
theorem coupleStep_of_core (hT : TLSSquareGDH.TrInj A.toTrOps)
    (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (e : TOEv W Tr Sig Sec)
    (hR : KRel A G π0 σ y)
    (h : Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e)
      (simOrc A (sodhOf G π0) y e)
      (fun x z => CollKS2 A G π0 y e z ∨ (x.1 = z.1 ∧ KCore G π0 x.2 z.2))) :
    Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e)
      (simOrc A (sodhOf G π0) y e)
      (fun x z => CollKS2 A G π0 y e z ∨ (x.1 = z.1 ∧ KRel A G π0 x.2 z.2)) := by
  refine CatCrypt.XDijkstra.Couples_mono_rel (fun x z hxz => ?_) (couples_support h)
  obtain ⟨hxz, hx, hz⟩ := hxz
  by_cases hc : CollKS2 A G π0 y e z
  · exact Or.inl hc
  · rcases hxz with hxz | ⟨h1, h2⟩
    · exact absurd hxz hc
    · exact Or.inr ⟨h1, kRel_of_core A G π0 hT σ y e hR x z hx hz hc h2⟩

/-- **The bound from the adversary events with `KCore`.** -/
theorem splitGapKS_le_of_core (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hS : ∀ σ y (e : TEv W Tr Sig Sec), KRel A G π0 σ y →
      Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ (.inr e))
        (simOrc A (sodhOf G π0) y (.inr e))
        (fun x z => CollKS2 A G π0 y (.inr e) z ∨ (x.1 = z.1 ∧ KCore G π0 x.2 z.2)))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds :=
  splitGapKS_le_of_adv A G π0 hT
    (fun σ y e hR => coupleStep_of_core A G π0 hT σ y (.inr e) hR (hS σ y e hR)) Z

variable (π : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [Fintype Sec] [Nonempty Sec] in
/-- **The copy of the simulator as the oracle with no fixed value.** -/
theorem runKS_eq_none {α : Type} (g : KGSt π)
    (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α) :
    runKS π g P = (OracleAdv.run (ovTop π (fun _ => none)) P g.2).map
      fun x => ((x.1, (some (), x.2)) : α × KGSt π) := by
  rw [ovTop_none]
  rcases g with ⟨_ | k, g⟩
  · exact bind_eq_of_const _ _ () fun _ => rfl
  · rfl

end KRelCore


section RestEv

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)

omit [DecidableEq W] [DecidableEq Hs] [Fintype Sec] [Nonempty Sec] in
/-- An outcome of an adversary activation is the outcome of `kAdv` with its output on the
adversary port. -/
theorem mem_run_hsStep_inr {S : Type} (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))
    (a0 : Tr) (f : Bool) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec) (g : S)
    (x : (KRSt W Tr VK SK Sec × TOOut W VK SK Sig Sec) × S)
    (hx : x ∈ (OracleAdv.run O ((hsStep (Hs := Hs) A a0 f s (.inr e)).toAdv A) g).support) :
    ∃ r ∈ (OracleAdv.run O ((kAdv (Hs := Hs) A a0 f s e).toAdv A) g).support,
      x = ((r.1.1, .inr r.1.2), r.2) := by
  simp only [hsStep] at hx
  rw [run_toAdv_bind] at hx
  simp only [PMF.mem_support_bind_iff, HProg.toAdv, OracleAdv.run_ret, PMF.support_pure,
    Set.mem_singleton_iff] at hx
  exact hx

omit [DecidableEq W] [DecidableEq Hs] [Fintype Sec] [Nonempty Sec] in
/-- The run of an adversary activation is the run of `kAdv` with its output on the adversary
port. -/
theorem run_hsStep_inr {S : Type} (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))
    (a0 : Tr) (f : Bool) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec) (g : S) :
    OracleAdv.run O ((hsStep (Hs := Hs) A a0 f s (.inr e)).toAdv A) g =
      (OracleAdv.run O ((kAdv (Hs := Hs) A a0 f s e).toAdv A) g).map
        fun r => ((r.1.1, .inr r.1.2), r.2) := by
  simp only [hsStep]
  rw [run_toAdv_bind, ← PMF.bind_pure_comp]
  rfl

variable (π : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [Fintype Sec] [Nonempty Sec] in
/-- An adversary event other than `corrupt`, `srvRecv`, `cliRecv`, `srvFin` is handled by
the simulator as a run of `kAdv` on its copy, output on the adversary port. -/
theorem simCoreKS_rest (s : KSimSt π VK SK Sig) (e : TEv W Tr Sig Sec)
    (hc : ∀ pid, e ≠ .corrupt pid) (hs : ∀ sid pid X, e ≠ .srvRecv sid pid X)
    (hcl : ∀ sid pid Y sg sf, e ≠ .cliRecv sid pid Y sg sf)
    (hf : ∀ sid pid cfin, e ≠ .srvFin sid pid cfin) :
    simCoreKS A π s (.inr e) = (runKS π s.2.1 ((kAdv A π.F.a0 true s.1 e).toAdv A)).map
      fun p => ((p.1.1, p.2, none), .inr p.1.2) := by
  cases e with
  | corrupt pid => exact absurd rfl (hc pid)
  | srvRecv sid pid X => exact absurd rfl (hs sid pid X)
  | cliRecv sid pid Y sg sf => exact absurd rfl (hcl sid pid Y sg sf)
  | srvFin sid pid cfin => exact absurd rfl (hf sid pid cfin)
  | _ => rfl

/-- **The simulated world at an event of the rest**: the run of the activation on the copy
(against the oracle with no fixed value), the functionality untouched. -/
theorem simOrc_rest (y : KSimSt π VK SK Sig × St (TKey Sec)) (e : TEv W Tr Sig Sec)
    (hc : ∀ pid, e ≠ .corrupt pid) (hs : ∀ sid pid X, e ≠ .srvRecv sid pid X)
    (hcl : ∀ sid pid Y sg sf, e ≠ .cliRecv sid pid Y sg sf)
    (hf : ∀ sid pid cfin, e ≠ .srvFin sid pid cfin) :
    simOrc A π y (.inr e) =
      (OracleAdv.run (ovTop π (fun _ => none))
        ((hsStep (Hs := Hs) A π.F.a0 true y.1.1 (.inr e)).toAdv A) y.1.2.1.2).map
        fun x => (x.1.2, ((x.1.1, (some (), x.2), none), y.2)) := by
  rw [run_hsStep_inr, PMF.map_comp]
  unfold simOrc simWorldP
  rw [simCoreKS_rest A π y.1 e hc hs hcl hf, runKS_eq_none]
  simp only [← PMF.bind_pure_comp, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
  rfl

end RestEv


section RestCouple

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The coupling at an event of the rest** (`idle`, `poll`, `pub`, `hello`, `kdf`): both
sides run the same activation against the oracle of the split game with no fixed value, from
game states related by `TRT`; outputs are equal and `KCore` holds at the next states. -/
theorem coupleStep_rest (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (e : TEv W Tr Sig Sec)
    (hc : ∀ pid, e ≠ .corrupt pid) (hs : ∀ sid pid X, e ≠ .srvRecv sid pid X)
    (hcl : ∀ sid pid Y sg sf, e ≠ .cliRecv sid pid Y sg sf)
    (hf : ∀ sid pid cfin, e ≠ .srvFin sid pid cfin) (hR : KRel A G π0 σ y) :
    Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ (.inr e))
      (simOrc A (sodhOf G π0) y (.inr e))
      (fun x z => CollKS2 A G π0 y (.inr e) z ∨ (x.1 = z.1 ∧ KCore G π0 x.2 z.2)) := by
  have hL : OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ (.inr e) =
      (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
        ((hsStep (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 (.inr e)).toAdv A) σ.2).map
        fun x => (x.1.2, (x.1.1, x.2)) := by
    unfold OstOver
    rw [ovTop_none]
  rw [hL, simOrc_rest A _ y e hc hs hcl hf]
  have hC := couples_support (run_ovTop_relE A (sodhOf G π0) (fun _ => none) (fun _ => none)
    (fun _ _ => rfl) (fun _ _ => rfl) (sodhOf G π0).F.a0 true hR.hs (.inr e) σ.2 y.1.2.1.2
    hR.game)
  refine couples_map₂ hC _ _ _ fun x x' hxx => Or.inr ?_
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hx, hx'⟩ := hxx
  obtain ⟨r, hr, rfl⟩ := mem_run_hsStep_inr A _ _ _ _ _ _ x hx
  obtain ⟨r', -, rfl⟩ := mem_run_hsStep_inr A _ _ _ _ _ _ x' hx'
  refine ⟨?_, rfl, h1, fun i => ?_, h3⟩
  · rcases h2 with h2 | ⟨k, k', -, h2, -⟩
    · exact h2
    · cases h2
  · rw [ovTop_none] at hr
    have hT := runKS_support_allRet A (sodhOf G π0) _ (some (), σ.2) _
      (kAdv_rest A (sodhOf G π0).F.a0 true σ.1 e hc hs hcl hf) _ (mem_runKS_some σ.2 _ r hr)
    rw [hT.1.toTame.keyOf]
    exact hR.key i

/-- **The bound from the four session events.** With `KRel`, the honest events and the
events `idle`, `poll`, `pub`, `hello`, `kdf` are discharged; the bound
`splitGapKS ≤ tlsCollBound2` follows from the couplings at `corrupt`, `srvRecv`, `cliRecv` and
`srvFin`. -/
theorem splitGapKS_le_of_four (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hS : ∀ σ y (e : TEv W Tr Sig Sec), KRel A G π0 σ y →
      ((∃ pid, e = .corrupt pid) ∨ (∃ sid pid X, e = .srvRecv sid pid X) ∨
        (∃ sid pid Y sg sf, e = .cliRecv sid pid Y sg sf) ∨
        (∃ sid pid cfin, e = .srvFin sid pid cfin)) →
      Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ (.inr e))
        (simOrc A (sodhOf G π0) y (.inr e))
        (fun x z => CollKS2 A G π0 y (.inr e) z ∨ (x.1 = z.1 ∧ KCore G π0 x.2 z.2)))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  refine splitGapKS_le_of_core A G π0 hT (fun σ y e hR => ?_) Z
  by_cases h4 : (∃ pid, e = .corrupt pid) ∨ (∃ sid pid X, e = .srvRecv sid pid X) ∨
      (∃ sid pid Y sg sf, e = .cliRecv sid pid Y sg sf) ∨
      (∃ sid pid cfin, e = .srvFin sid pid cfin)
  · exact hS σ y e hR h4
  · simp only [not_or, not_exists] at h4
    exact coupleStep_rest A G π0 σ y e h4.1 h4.2.1 h4.2.2.1 h4.2.2.2 hR

end RestCouple


section SrvRecvCouple

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] in
/-- `impStepOf` changes no key. -/
theorem keyOf_impStepOf_eq (s : KRSt W Tr VK SK Sec) (imp : Rec (TKey Sec) → Bool) (x z : Inst) :
    keyOf (impStepOf imp s.st x) z = keyOf s.st z := by
  have h1 := keyOf_erase ({ s with st := impStepOf imp s.st x } : KRSt W Tr VK SK Sec) z
  have h2 := keyOf_erase s z
  simp only [eraseSt] at h1 h2
  rw [eraseT_impStepOf] at h1
  exact h1.symm.trans h2

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] in
theorem eraseSt_impStepOf (s : KRSt W Tr VK SK Sec) (imp : Rec (TKey Sec) → Bool) (x : Inst) :
    eraseSt ({ s with st := impStepOf imp s.st x } : KRSt W Tr VK SK Sec) = eraseSt s := by
  simp only [eraseSt]
  rw [eraseT_impStepOf]

variable (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The simulated world at `srvRecv`**: the run of the activation on the copy, followed, when
the share is impersonated and the server stored its state, by `impersonate` at the
functionality. -/
theorem simOrc_srvRecv (y : KSimSt π VK SK Sig × St (TKey Sec)) (sid : SessionId)
    (pid : PartyId) (X : W) :
    simOrc A π y (.inr (.srvRecv sid pid X)) =
      (OracleAdv.run (ovTop π (fun _ => none))
        ((hsStep (Hs := Hs) A π.F.a0 true y.1.1 (.inr (.srvRecv sid pid X))).toAdv A)
          y.1.2.1.2).map fun x =>
        if kImpersonated y.1.1 (sid, pid) X && (x.1.1.srv (sid, pid)).isSome then
          (x.1.2, ((({ x.1.1 with st := impStepOf srvImp x.1.1.st (sid, pid) }, (some (), x.2),
            none) : KSimSt π VK SK Sig), impStepOf srvImp y.2 (sid, pid)))
        else (x.1.2, (((x.1.1, (some (), x.2), none) : KSimSt π VK SK Sig), y.2)) := by
  rw [run_hsStep_inr]
  unfold simOrc simWorldP
  simp only [simCoreKS]
  rw [runKS_eq_none]
  simp only [← PMF.bind_pure_comp, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
  congr 1
  funext p
  split_ifs
  · simp only [fStepDI, advDI, fwdOut, simResetKS, Function.comp_def, PMF.pure_bind,
      PMF.bind_const]
    rfl
  · simp only [PMF.pure_bind, Function.comp_apply]
    rfl

end SrvRecvCouple


section CorruptSrvCouple

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)

variable (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The simulated world at `corrupt` of a party with a pending session: no change. -/
theorem simOrc_corrupt_pend (y : KSimSt π VK SK Sig × St (TKey Sec)) (pid : PartyId)
    (hp : kPending y.1.1 pid = true) :
    simOrc A π y (.inr (.corrupt pid)) = PMF.pure (.inr .ack, ((y.1.1, y.1.2.1, none), y.2)) := by
  unfold simOrc simWorldP
  simp only [simCoreKS, hp, ↓reduceIte, PMF.pure_bind, PMF.pure_map]
  rfl

/-- The simulated world at `corrupt` of a party without a pending session: the run of the
activation on the copy, then `corrupt` at the functionality. -/
theorem simOrc_corrupt (y : KSimSt π VK SK Sig × St (TKey Sec)) (pid : PartyId)
    (hp : kPending y.1.1 pid = false) :
    simOrc A π y (.inr (.corrupt pid)) =
      (OracleAdv.run (ovTop π (fun _ => none))
        ((hsStep (Hs := Hs) A π.F.a0 true y.1.1 (.inr (.corrupt pid))).toAdv A)
          y.1.2.1.2).map fun x =>
        (x.1.2, (((x.1.1, (some (), x.2), none) : KSimSt π VK SK Sig), corruptStep y.2 pid)) := by
  rw [run_hsStep_inr]
  unfold simOrc simWorldP
  simp only [simCoreKS, hp, Bool.false_eq_true, ↓reduceIte]
  rw [runKS_eq_none]
  simp only [← PMF.bind_pure_comp, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
  congr 1
  funext p
  simp only [fStepDI, advDI, fwdOut, simResetKS, PMF.bind_const]
  rfl

omit [Fintype Sec] [Nonempty Sec] in
/-- The left run at `corrupt` of a party with a pending session: no change. -/
theorem ostOver_corrupt_pend (a0 : Tr) (σ : KRSt W Tr VK SK Sec × (ksCopy π).State)
    (pid : PartyId) (hp : kPending σ.1 pid = true) :
    OstOver A a0 (ksCopy π) true () σ (.inr (.corrupt pid)) = PMF.pure (.inr .ack, σ) := by
  unfold OstOver
  simp only [hsStep, kAdv, hp, ↓reduceIte, HProg.bind, HProg.toAdv, OracleAdv.run_ret,
    PMF.pure_map]

omit [DecidableEq W] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] in
/-- Equal outputs from `OutEq` at adversary outputs. -/
theorem outEq_inr {o o' : TOut W VK SK Sig Sec}
    (h : OutEq (W := W) (VK := VK) (SK := SK) (Sig := Sig) (Sec := Sec) (.inr o) (.inr o')) :
    (.inr o : TOOut W VK SK Sig Sec) = .inr o' := by
  rcases h with h | ⟨k, k', -, h, -⟩
  · exact h
  · cases h

end CorruptSrvCouple

section AdvCouple

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [Fintype Sec] [Nonempty Sec] in
/-- The left run as a run against the oracle with no fixed value. -/
theorem ostOver_eq_none (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (e : TOEv W Tr Sig Sec) :
    OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e =
      (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
        ((hsStep (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).map
        fun x => (x.1.2, (x.1.1, x.2)) := by
  unfold OstOver
  rw [ovTop_none]


/-- **The coupling at `srvRecv`**: no session completes; the impersonation decision of the
simulator changes statuses only. -/
theorem coupleStep_srvRecv (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (sid : SessionId) (pid : PartyId)
    (X : W) (hR : KRel A G π0 σ y) :
    Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ
        (.inr (.srvRecv sid pid X)))
      (simOrc A (sodhOf G π0) y (.inr (.srvRecv sid pid X)))
      (fun x z => CollKS2 A G π0 y (.inr (.srvRecv sid pid X)) z ∨
        (x.1 = z.1 ∧ KCore G π0 x.2 z.2)) := by
  rw [ostOver_eq_none, simOrc_srvRecv]
  have hC := couples_support (run_ovTop_relE A (sodhOf G π0) (fun _ => none) (fun _ => none)
    (fun _ _ => rfl) (fun _ _ => rfl) (sodhOf G π0).F.a0 true hR.hs
    (.inr (.srvRecv sid pid X)) σ.2 y.1.2.1.2 hR.game)
  refine couples_map₂ hC _ _ _ fun x x' hxx => Or.inr ?_
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hx, hx'⟩ := hxx
  obtain ⟨r, hr, rfl⟩ := mem_run_hsStep_inr A _ _ _ _ _ _ x hx
  obtain ⟨r', -, rfl⟩ := mem_run_hsStep_inr A _ _ _ _ _ _ x' hx'
  have hk : ∀ i, keyOf r.1.1.st i = keyOf y.2 i := by
    intro i
    rw [ovTop_none] at hr
    have hT := runKS_support_allRet A (sodhOf G π0) _ (some (), σ.2) _
      (kSrvRecv_out A (sodhOf G π0).F.a0 σ.1 (sid, pid) X) _ (mem_runKS_some σ.2 _ r hr)
    rw [hT.tame.keyOf]
    exact hR.key i
  dsimp only
  split_ifs
  · refine ⟨outEq_inr h2, rfl, ?_, fun i => ?_, h3⟩
    · dsimp only
      rw [eraseSt_impStepOf]
      exact h1
    · rw [hk i]
      exact (keyOf_impStepOf_eq ⟨y.2, r'.1.1.lt, r'.1.1.eph, r'.1.1.srv, r'.1.1.log, r'.1.1.cnt,
        r'.1.1.done⟩ srvImp (sid, pid) i).symm
  · exact ⟨outEq_inr h2, rfl, h1, hk, h3⟩

/-- **The coupling at `corrupt`**: no session completes; the functionality marks the party. -/
theorem coupleStep_corrupt (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (pid : PartyId)
    (hR : KRel A G π0 σ y) :
    Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ (.inr (.corrupt pid)))
      (simOrc A (sodhOf G π0) y (.inr (.corrupt pid)))
      (fun x z => CollKS2 A G π0 y (.inr (.corrupt pid)) z ∨
        (x.1 = z.1 ∧ KCore G π0 x.2 z.2)) := by
  have hpp : kPending σ.1 pid = kPending y.1.1 pid := by
    rw [← kPending_erase σ.1, ← kPending_erase y.1.1, stEq_kPending hR.hs]
  by_cases hp : kPending y.1.1 pid = true
  · rw [ostOver_corrupt_pend A _ _ σ pid (hpp.trans hp), simOrc_corrupt_pend A _ y pid hp]
    exact Couples_pure (Or.inr ⟨rfl, rfl, hR.hs, hR.key, hR.game⟩)
  have hp' : kPending y.1.1 pid = false := by simpa using hp
  rw [ostOver_eq_none, simOrc_corrupt A _ y pid hp']
  have hC := couples_support (run_ovTop_relE A (sodhOf G π0) (fun _ => none) (fun _ => none)
    (fun _ _ => rfl) (fun _ _ => rfl) (sodhOf G π0).F.a0 true hR.hs
    (.inr (.corrupt pid)) σ.2 y.1.2.1.2 hR.game)
  refine couples_map₂ hC _ _ _ fun x x' hxx => Or.inr ?_
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hx, hx'⟩ := hxx
  obtain ⟨r, hr, rfl⟩ := mem_run_hsStep_inr A _ _ _ _ _ _ x hx
  obtain ⟨r', -, rfl⟩ := mem_run_hsStep_inr A _ _ _ _ _ _ x' hx'
  refine ⟨outEq_inr h2, rfl, h1, fun i => ?_, h3⟩
  rw [ovTop_none] at hr
  have hT := runKS_support_allRet A (sodhOf G π0) _ (some (), σ.2) _
    (kCorrupt_out A (sodhOf G π0).F.a0 true σ.1 pid (hpp.trans hp')) _
    (mem_runKS_some σ.2 _ r hr)
  rw [keyOf_congr_recs hT.recs]
  exact hR.key i

/-- **The bound from the two completing events.** With `KRel`, the honest events and every
adversary event other than `cliRecv` and `srvFin` are discharged; the bound
`splitGapKS ≤ tlsCollBound2` follows from the couplings at `cliRecv` and `srvFin`. -/
theorem splitGapKS_le_of_two (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hS : ∀ σ y (e : TEv W Tr Sig Sec), KRel A G π0 σ y →
      ((∃ sid pid Y sg sf, e = .cliRecv sid pid Y sg sf) ∨
        (∃ sid pid cfin, e = .srvFin sid pid cfin)) →
      Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ (.inr e))
        (simOrc A (sodhOf G π0) y (.inr e))
        (fun x z => CollKS2 A G π0 y (.inr e) z ∨ (x.1 = z.1 ∧ KCore G π0 x.2 z.2)))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  refine splitGapKS_le_of_four A G π0 hT (fun σ y e hR h4 => ?_) Z
  rcases h4 with ⟨pid, rfl⟩ | ⟨sid, pid, X, rfl⟩ | h2
  · exact coupleStep_corrupt A G π0 σ y pid hR
  · exact coupleStep_srvRecv A G π0 σ y sid pid X hR
  · exact hS σ y e hR h2

end AdvCouple


section InvCouple

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [Fintype Sec] [Nonempty Sec] in
theorem KRel.core {σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State}
    {y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)} (h : KRel A G π0 σ y) :
    KCore G π0 σ y :=
  ⟨h.out, h.hs, h.key, h.game⟩

/-- **The bound with an additional invariant.** For a predicate `J` of the joint states that
holds initially and is kept, on the supports and outside `CollKS2`, by every event other than
`cliRecv` and `srvFin` whenever `KCore` holds at the next states, the bound
`splitGapKS ≤ tlsCollBound2` follows from the couplings under `KRel ∧ J` at `cliRecv` and
`srvFin`. -/
theorem splitGapKS_le_of_two_inv (hT : TLSSquareGDH.TrInj A.toTrOps)
    (J : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State →
      KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec) → Prop)
    (hJ0 : J (kInit, (ksCopy (sodhOf G π0)).init) (simInitW A (sodhOf G π0)))
    (hJframe : ∀ σ y (e : TOEv W Tr Sig Sec), KRel A G π0 σ y → J σ y →
      (∀ sid pid Y sg sf, e ≠ .inr (.cliRecv sid pid Y sg sf)) →
      (∀ sid pid cfin, e ≠ .inr (.srvFin sid pid cfin)) →
      ∀ x z, x ∈ (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e).support →
        z ∈ (simOrc A (sodhOf G π0) y e).support → ¬ CollKS2 A G π0 y e z →
        KCore G π0 x.2 z.2 → J x.2 z.2)
    (hS : ∀ σ y (e : TEv W Tr Sig Sec), KRel A G π0 σ y → J σ y →
      ((∃ sid pid Y sg sf, e = .cliRecv sid pid Y sg sf) ∨
        (∃ sid pid cfin, e = .srvFin sid pid cfin)) →
      Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ (.inr e))
        (simOrc A (sodhOf G π0) y (.inr e))
        (fun x z => CollKS2 A G π0 y (.inr e) z ∨
          (x.1 = z.1 ∧ KCore G π0 x.2 z.2 ∧ J x.2 z.2)))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  refine splitGapKS_le_of_coupleStep A G π0 hT (fun σ y => KRel A G π0 σ y ∧ J σ y)
    ⟨kRel_init A G π0, hJ0⟩ (coupleStep_of A G π0 _ fun σ y e hR => ?_) Z
  have lift : Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e)
      (simOrc A (sodhOf G π0) y e)
      (fun x z => CollKS2 A G π0 y e z ∨ (x.1 = z.1 ∧ KCore G π0 x.2 z.2 ∧ J x.2 z.2)) →
      Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e)
        (simOrc A (sodhOf G π0) y e)
        (fun x z => CollKS2 A G π0 y e z ∨ (x.1 = z.1 ∧ (KRel A G π0 x.2 z.2 ∧ J x.2 z.2))) :=
    fun C => by
      refine CatCrypt.XDijkstra.Couples_mono_rel (fun x z hxz => ?_) (couples_support C)
      obtain ⟨hxz, hx, hz⟩ := hxz
      by_cases hc : CollKS2 A G π0 y e z
      · exact Or.inl hc
      · rcases hxz with hxz | ⟨h1, h2, h3⟩
        · exact absurd hxz hc
        · exact Or.inr ⟨h1, kRel_of_core A G π0 hT σ y e hR.1 x z hx hz hc h2, h3⟩
  have frame : (∀ sid pid Y sg sf, e ≠ .inr (.cliRecv sid pid Y sg sf)) →
      (∀ sid pid cfin, e ≠ .inr (.srvFin sid pid cfin)) →
      Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e)
        (simOrc A (sodhOf G π0) y e)
        (fun x z => CollKS2 A G π0 y e z ∨ (x.1 = z.1 ∧ KCore G π0 x.2 z.2)) →
      Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e)
        (simOrc A (sodhOf G π0) y e)
        (fun x z => CollKS2 A G π0 y e z ∨ (x.1 = z.1 ∧ KCore G π0 x.2 z.2 ∧ J x.2 z.2)) :=
    fun hn1 hn2 C => by
      refine CatCrypt.XDijkstra.Couples_mono_rel (fun x z hxz => ?_) (couples_support C)
      obtain ⟨hxz, hx, hz⟩ := hxz
      by_cases hc : CollKS2 A G π0 y e z
      · exact Or.inl hc
      · rcases hxz with hxz | ⟨h1, h2⟩
        · exact absurd hxz hc
        · exact Or.inr ⟨h1, h2, hJframe σ y e hR.1 hR.2 hn1 hn2 x z hx hz hc h2⟩
  apply lift
  rcases e with h | e
  · exact frame (fun _ _ _ _ _ h' => Sum.inl_ne_inr h') (fun _ _ _ h' => Sum.inl_ne_inr h')
      (CatCrypt.XDijkstra.Couples_mono_rel
        (fun x z hxz => hxz.imp_right fun h' => ⟨h'.1, h'.2.core⟩)
        (coupleStep_inl A G π0 hT σ y h hR.1))
  by_cases h2 : (∃ sid pid Y sg sf, e = .cliRecv sid pid Y sg sf) ∨
      (∃ sid pid cfin, e = .srvFin sid pid cfin)
  · exact hS σ y e hR.1 hR.2 h2
  simp only [not_or, not_exists] at h2
  refine frame (fun sid pid Y sg sf h' => h2.1 sid pid Y sg sf (Sum.inr.inj h'))
    (fun sid pid cfin h' => h2.2 sid pid cfin (Sum.inr.inj h')) ?_
  cases e with
  | corrupt pid => exact coupleStep_corrupt A G π0 σ y pid hR.1
  | srvRecv sid pid X => exact coupleStep_srvRecv A G π0 σ y sid pid X hR.1
  | cliRecv sid pid Y sg sf => exact absurd rfl (h2.1 sid pid Y sg sf)
  | srvFin sid pid cfin => exact absurd rfl (h2.2 sid pid cfin)
  | idle => exact coupleStep_rest A G π0 σ y _ (by simp) (by simp) (by simp) (by simp) hR.1
  | poll => exact coupleStep_rest A G π0 σ y _ (by simp) (by simp) (by simp) (by simp) hR.1
  | pub q => exact coupleStep_rest A G π0 σ y _ (by simp) (by simp) (by simp) (by simp) hR.1
  | hello sid pid =>
    exact coupleStep_rest A G π0 σ y _ (by simp) (by simp) (by simp) (by simp) hR.1
  | kdf z => exact coupleStep_rest A G π0 σ y _ (by simp) (by simp) (by simp) (by simp) hR.1

end InvCouple


section DeliverNext

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A delivery of the simulator followed by the step of the functionality**, at any key `kf`:
the output is the output of the copy on the adversary port, no output stays stored, the copy's
handshake state is the state after the step and its game state is unchanged. -/
theorem simWorldNext_simDeliver (kf : TKey Sec) (t : KSimSt π VK SK Sig × St (TKey Sec))
    (s₀ s₁ : KRSt W Tr VK SK Sec) (x : Inst) (o : TOut W VK SK Sig Sec) (g : KGSt π) :
    (simWorldNext π kf t (((simDeliver s₀ s₁ x o).1.1, g, (simDeliver s₀ s₁ x o).1.2),
        (simDeliver s₀ s₁ x o).2)).2 = .inr o ∧
      (simWorldNext π kf t (((simDeliver s₀ s₁ x o).1.1, g, (simDeliver s₀ s₁ x o).1.2),
        (simDeliver s₀ s₁ x o).2)).1.1 = (s₁, g, none) := by
  rcases hD : (simDeliver s₀ s₁ x o).2 with ev | q
  · have h1 := simDeliver_inl s₀ s₁ x o ev hD
    simp only [simWorldNext, h1, fwdOut, simResetKS, simDeliver_fst, and_self]
  · have h1 := simDeliver_inr s₀ s₁ x o q hD
    have h2 := simDeliver_inr_none s₀ s₁ x o q hD
    subst h1
    simp only [simWorldNext, h2, simDeliver_fst, and_self]

end DeliverNext


section DeliverCouple

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)

omit [DecidableEq W] [DecidableEq Hs] [Fintype Sec] [Nonempty Sec] in
/-- **An adversary activation from two states equal up to statuses and stored keys**: equal
outputs and states equal up to statuses and stored keys. -/
theorem kAdv_relE (a0 : Tr) (f : Bool) {s s' : KRSt W Tr VK SK Sec}
    (hs : StEq (eraseSt s) (eraseSt s')) (e : TEv W Tr Sig Sec) :
    HRel True (fun r r' => StEq (eraseSt r.1) (eraseSt r'.1) ∧ r.2 = r'.2)
      (kAdv (Hs := Hs) A a0 f s e) (kAdv (Hs := Hs) A a0 f s' e) := by
  have h := kAdv_rel (Hs := Hs) (strict := True) A a0 f hs e
  rw [kAdv_erase, kAdv_erase] at h
  exact hrel_of_bind_ret (fun r : KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec => (eraseSt r.1, r.2))
    (fun r : KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec => (eraseSt r.1, r.2)) _ _ h

variable (π : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [Fintype Sec] [Nonempty Sec] in
/-- **An adversary activation against two patched oracles** from `TRT`-related game states. -/
theorem run_ovTop_kAdvE (p p' : KSName → Option Sec) (hp : ∀ m, m ∉ appKeyNames → p m = none)
    (hp' : ∀ m, m ∉ appKeyNames → p' m = none) (a0 : Tr) (f : Bool)
    {s s' : KRSt W Tr VK SK Sec} (hs : StEq (eraseSt s) (eraseSt s')) (e : TEv W Tr Sig Sec)
    (g g' : (ksCopy π).State) (hg : TRT π g g') :
    Couples (OracleAdv.run (ovTop π p) ((kAdv (Hs := Hs) A a0 f s e).toAdv A) g)
      (OracleAdv.run (ovTop π p') ((kAdv (Hs := Hs) A a0 f s' e).toAdv A) g')
      (fun x y => (StEq (eraseSt x.1.1) (eraseSt y.1.1) ∧ x.1.2 = y.1.2) ∧ TRT π x.2 y.2) :=
  run_toAdv_rel A (TRT π) _ _ (fun g g' q hg => ovTop_rel π p p' hp hp' g g' q hg)
    (kAdv_relE A a0 f hs e) g g' hg

/-- The outcome of the simulated world after the run `q` of the copy at a completing event of
the session `x`, with the key `kf` of the functionality. -/
noncomputable def delivNext (kf : TKey Sec) (y : KSimSt π VK SK Sig × St (TKey Sec)) (x : Inst)
    (q : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × (ksCopy π).State) :
    TOOut W VK SK Sig Sec × (KSimSt π VK SK Sig × St (TKey Sec)) :=
  Prod.swap (simWorldNext π kf y
    ((((simDeliver y.1.1 q.1.1 x q.1.2).1.1, ((some (), q.2) : KGSt π),
      (simDeliver y.1.1 q.1.1 x q.1.2).1.2) : KSimSt π VK SK Sig),
      (simDeliver y.1.1 q.1.1 x q.1.2).2))

/-- **A completing event against two patched oracles, up to the keys.** For an adversary event
whose step on the copy is followed by `simDeliver` at the session `x` and the step of the
functionality at any key `kf`, the left step against `ovTop π p` and the step of the simulated
world with its copy against `ovTop π p'` couple for equal outputs, no stored output, handshake
states equal up to statuses and stored keys, `TRT`, and a residual `Q` that holds at every
pair of related outcomes of the two runs. -/
theorem couple_deliver_core (p p' : KSName → Option Sec)
    (hp : ∀ m, m ∉ appKeyNames → p m = none) (hp' : ∀ m, m ∉ appKeyNames → p' m = none)
    (kf : TKey Sec) (σ : KRSt W Tr VK SK Sec × (ksCopy π).State)
    (y : KSimSt π VK SK Sig × St (TKey Sec)) (x : Inst) (e : TEv W Tr Sig Sec)
    (hs : StEq (eraseSt σ.1) (eraseSt y.1.1)) (hg : TRT π σ.2 y.1.2.1.2)
    (Q : TOOut W VK SK Sig Sec × (KRSt W Tr VK SK Sec × (ksCopy π).State) →
      TOOut W VK SK Sig Sec × (KSimSt π VK SK Sig × St (TKey Sec)) → Prop)
    (hQ : ∀ r q,
      r ∈ (OracleAdv.run (ovTop π p) ((kAdv (Hs := Hs) A π.F.a0 true σ.1 e).toAdv A) σ.2).support →
      q ∈ (OracleAdv.run (ovTop π p') ((kAdv (Hs := Hs) A π.F.a0 true y.1.1 e).toAdv A)
        y.1.2.1.2).support →
      StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT π r.2 q.2 →
      Q (.inr r.1.2, (r.1.1, r.2)) (delivNext π kf y x q)) :
    Couples ((OracleAdv.run (ovTop π p)
        ((hsStep (Hs := Hs) A π.F.a0 true σ.1 (.inr e)).toAdv A) σ.2).map
          fun x => (x.1.2, (x.1.1, x.2)))
      ((OracleAdv.run (ovTop π p') ((kAdv (Hs := Hs) A π.F.a0 true y.1.1 e).toAdv A)
        y.1.2.1.2).map fun q => delivNext π kf y x q)
      (fun a b => (a.1 = b.1 ∧ b.2.1.2.2 = none ∧ StEq (eraseSt a.2.1) (eraseSt b.2.1.1) ∧
        TRT π a.2.2 b.2.1.2.1.2) ∧ Q a b) := by
  rw [run_hsStep_inr, PMF.map_comp]
  refine couples_map₂
    (couples_support (run_ovTop_kAdvE A π p p' hp hp' π.F.a0 true hs e σ.2 y.1.2.1.2 hg))
    _ _ _ fun r q hrq => ?_
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hr, hq⟩ := hrq
  refine ⟨?_, hQ r q hr hq h1 h2 h3⟩
  obtain ⟨e1, e2⟩ := simWorldNext_simDeliver π kf y y.1.1 q.1.1 x q.1.2 ((some (), q.2) : KGSt π)
  simp only [Function.comp_apply, delivNext, Prod.fst_swap, Prod.snd_swap, e1, e2]
  exact ⟨by rw [h2], trivial, h1, h3⟩

end DeliverCouple


section DeliverPair

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The completing adversary events: `cliRecv` at `(sid, pid)` and `srvFin` at `(sid, pid)`. -/
def DelivEv (e : TEv W Tr Sig Sec) (x : Inst) : Prop :=
  (∃ Y sg sf, e = .cliRecv x.1 x.2 Y sg sf) ∨ (∃ cfin, e = .srvFin x.1 x.2 cfin)

omit [Fintype Sec] [Nonempty Sec] in
/-- **The start of the simulator at a completing event, followed by the functionality at
`kf`**, as a run of the activation on the copy against the oracle with the table values `p`
(`p = fun _ => none` for `simCoreKS`, `p = pOf w` for `simCoreKSW w`). -/
theorem simCoreKS_deliv (kf : TKey Sec) (y : KSimSt π VK SK Sig × St (TKey Sec))
    (e : TEv W Tr Sig Sec) (x : Inst) (he : DelivEv e x) :
    (simCoreKS A π y.1 (.inr e)).map (simWorldNext π kf y) =
      (OracleAdv.run (ovTop π (fun _ => none)) ((kAdv (Hs := Hs) A π.F.a0 true y.1.1 e).toAdv A)
        y.1.2.1.2).map fun q => simWorldNext π kf y
          ((((simDeliver y.1.1 q.1.1 x q.1.2).1.1, ((some (), q.2) : KGSt π),
            (simDeliver y.1.1 q.1.1 x q.1.2).1.2) : KSimSt π VK SK Sig),
            (simDeliver y.1.1 q.1.1 x q.1.2).2) := by
  rcases he with ⟨Y, sg, sf, rfl⟩ | ⟨cfin, rfl⟩ <;>
  · simp only [simCoreKS]
    rw [runKS_eq_none, PMF.map_comp, PMF.map_comp]
    rfl

omit [Fintype Sec] [Nonempty Sec] in
theorem simCoreKSW_deliv (w kf : TKey Sec) (y : KSimSt π VK SK Sig × St (TKey Sec))
    (e : TEv W Tr Sig Sec) (x : Inst) (he : DelivEv e x) :
    (simCoreKSW A π w y.1 (.inr e)).map (simWorldNext π kf y) =
      (OracleAdv.run (ovTop π (pOf w)) ((kAdv (Hs := Hs) A π.F.a0 true y.1.1 e).toAdv A)
        y.1.2.1.2).map fun q => simWorldNext π kf y
          ((((simDeliver y.1.1 q.1.1 x q.1.2).1.1, ((some (), q.2) : KGSt π),
            (simDeliver y.1.1 q.1.1 x q.1.2).1.2) : KSimSt π VK SK Sig),
            (simDeliver y.1.1 q.1.1 x q.1.2).2) := by
  rcases he with ⟨Y, sg, sf, rfl⟩ | ⟨cfin, rfl⟩ <;>
  · simp only [simCoreKSW, runKSW]
    rw [PMF.map_comp, PMF.map_comp]
    rfl

end DeliverPair


section DeliverPairs

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The clauses of `KCore` other than the keys, with equal outputs. -/
def DelivRel (a : TOOut W VK SK Sig Sec × (KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State))
    (b : TOOut W VK SK Sig Sec × (KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec))) : Prop :=
  a.1 = b.1 ∧ b.2.1.2.2 = none ∧ StEq (eraseSt a.2.1) (eraseSt b.2.1.1) ∧
    TRT (sodhOf G π0) a.2.2 b.2.1.2.1.2

/-- **A completing event with the table values of the left run paired with the key of the
functionality** (`couples_step_of_kf`): equal outputs, the clauses of `KCore` other than the
keys, and a residual `Q` established at every pair of related outcomes of the runs against
`ovTop _ (pOf w)` and the copy, with the key `w` of the functionality. -/
theorem couples_deliv_kf (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (e : TEv W Tr Sig Sec) (x : Inst)
    (he : DelivEv e x) (hR : KRel A G π0 σ y)
    (Q : TOOut W VK SK Sig Sec × (KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State) →
      TOOut W VK SK Sig Sec × (KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) → Prop)
    (hQ : ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
        ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
      q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
        ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
      StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
      Q (.inr r.1.2, (r.1.1, r.2)) (delivNext (sodhOf G π0) w y x q)) :
    Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ (.inr e))
      (simOrc A (sodhOf G π0) y (.inr e)) (fun a b => DelivRel G π0 a b ∧ Q a b) :=
  couples_step_of_kf A G π0 hu σ y (.inr e) _ fun w => by
    rw [simCoreKS_deliv A _ w y e x he, PMF.map_comp]
    exact couple_deliver_core A _ (pOf w) (fun _ => none) (pOf_none w) (fun _ _ => rfl) w σ y x e
      hR.hs hR.game Q (hQ w)

/-- **A completing event with the table values of the left run paired with those of the copy**
(`couples_step_of_copy`): equal outputs, the clauses of `KCore` other than the keys, and a
residual `Q` established at every pair of related outcomes of the two runs against
`ovTop _ (pOf w)`, with any key `kf` of the functionality. -/
theorem couples_deliv_copy (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (e : TEv W Tr Sig Sec) (x : Inst)
    (he : DelivEv e x) (hR : KRel A G π0 σ y)
    (Q : TOOut W VK SK Sig Sec × (KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State) →
      TOOut W VK SK Sig Sec × (KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) → Prop)
    (hQ : ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
        ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
      q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
        ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
      StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
      Q (.inr r.1.2, (r.1.1, r.2)) (delivNext (sodhOf G π0) kf y x q)) :
    Couples (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ (.inr e))
      (simOrc A (sodhOf G π0) y (.inr e)) (fun a b => DelivRel G π0 a b ∧ Q a b) :=
  couples_step_of_copy A G π0 hu σ y (.inr e) _ fun w => by
    rw [PMF.map_bind, ← PMF.bind_const (PMF.uniformFintype (TKey Sec))
      ((OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
        ((hsStep (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 (.inr e)).toAdv A) σ.2).map
          fun x => (x.1.2, (x.1.1, x.2)))]
    refine Couples_bind (Couples_same _) fun kf kf' hk => ?_
    obtain rfl : kf = kf' := hk
    rw [simCoreKSW_deliv A _ w kf y e x he, PMF.map_comp]
    exact couple_deliver_core A _ (pOf w) (pOf w) (pOf_none w) (pOf_none w) kf σ y x e
      hR.hs hR.game Q (hQ w kf)

/-- **The bound from a pointwise obligation at the completing events.** With the invariant `J`
(`hJ0`, `hJframe` as in `splitGapKS_le_of_two_inv`) and `hu`, the bound `splitGapKS ≤
tlsCollBound2` follows from two pointwise facts at `cliRecv` and `srvFin` of the session `x`, on
the supports of the runs of the activation against the patched oracles: for a session exposed
in the copy before the step (the table values of the two runs fixed to the same `w`, any key
`kf`) and otherwise (the left table values and the key of the functionality equal to `w`, the
copy free), `CollKS2` holds or the keys agree and `J` holds at the next states. -/
theorem splitGapKS_le_of_deliv (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (J : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State →
      KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec) → Prop)
    (hJ0 : J (kInit, (ksCopy (sodhOf G π0)).init) (simInitW A (sodhOf G π0)))
    (hJframe : ∀ σ y (e : TOEv W Tr Sig Sec), KRel A G π0 σ y → J σ y →
      (∀ sid pid Y sg sf, e ≠ .inr (.cliRecv sid pid Y sg sf)) →
      (∀ sid pid cfin, e ≠ .inr (.srvFin sid pid cfin)) →
      ∀ x z, x ∈ (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e).support →
        z ∈ (simOrc A (sodhOf G π0) y e).support → ¬ CollKS2 A G π0 y e z →
        KCore G π0 x.2 z.2 → J x.2 z.2)
    (hExp : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y → J σ y → DelivEv e x →
      (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) kf y x q) ∨
          ((∀ i, keyOf r.1.1.st i = keyOf (delivNext (sodhOf G π0) kf y x q).2.2 i) ∧
            J (r.1.1, r.2) (delivNext (sodhOf G π0) kf y x q).2))
    (hFresh : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y → J σ y → DelivEv e x →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          ((∀ i, keyOf r.1.1.st i = keyOf (delivNext (sodhOf G π0) w y x q).2.2 i) ∧
            J (r.1.1, r.2) (delivNext (sodhOf G π0) w y x q).2))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  refine splitGapKS_le_of_two_inv A G π0 hT J hJ0 hJframe (fun σ y e hR hJ h2 => ?_) Z
  obtain ⟨x, he⟩ : ∃ x, DelivEv e x := by
    rcases h2 with ⟨sid, pid, Y, sg, sf, rfl⟩ | ⟨sid, pid, cfin, rfl⟩
    · exact ⟨(sid, pid), Or.inl ⟨Y, sg, sf, rfl⟩⟩
    · exact ⟨(sid, pid), Or.inr ⟨cfin, rfl⟩⟩
  let Q : TOOut W VK SK Sig Sec × (KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State) →
      TOOut W VK SK Sig Sec × (KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) → Prop :=
    fun a b => CollKS2 A G π0 y (.inr e) b ∨ ((∀ i, keyOf a.2.1.st i = keyOf b.2.2 i) ∧ J a.2 b.2)
  have fin : ∀ a b, DelivRel G π0 a b ∧ Q a b →
      CollKS2 A G π0 y (.inr e) b ∨ (a.1 = b.1 ∧ KCore G π0 a.2 b.2 ∧ J a.2 b.2) := by
    rintro a b ⟨⟨d1, d2, d3, d4⟩, hq | ⟨hk, hj⟩⟩
    · exact Or.inl hq
    · exact Or.inr ⟨d1, ⟨d2, d3, hk, d4⟩, hj⟩
  by_cases hx : ∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr
  · exact CatCrypt.XDijkstra.Couples_mono_rel fin (couples_deliv_copy A G π0 hu σ y e x he hR Q
      (hExp σ y e x hR hJ he hx))
  · exact CatCrypt.XDijkstra.Couples_mono_rel fin (couples_deliv_kf A G π0 hu σ y e x he hR Q
      (hFresh σ y e x hR hJ he hx))

end DeliverPairs


section KeyFrame

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec)

omit [DecidableEq W] [DecidableEq Hs] in
/-- **A completing handler changes the key of no other session.** -/
theorem compOut_keyOf_ne {s s' : KRSt W Tr VK SK Sec} {x : Inst} (h : CompOut A s s' x)
    {i : Inst} (hi : i ≠ x) : keyOf s'.st i = keyOf s.st i := by
  rcases h with ⟨h0, -⟩ | ⟨s₁, k, hh, tr, r, h0, -, rfl, hr, -, -, -⟩
  · simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, h0.recs]
  · have hr1 : s₁.st.recs x = some r := by rw [h0.recs]; exact hr
    obtain ⟨e1, -⟩ := kSetKey_recs s₁ x r hr1 k hh tr
    simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, e1, Function.update_of_ne hi, h0.recs]

omit [DecidableEq W] [DecidableEq Hs] in
/-- The completing adversary events are completing handlers. -/
theorem kAdv_deliv_out (a0 : Tr) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec) (x : Inst)
    (he : DelivEv e x) :
    AllRet (fun r => CompOut A s r.1 x) (kAdv (Hs := Hs) A a0 true s e) := by
  rcases he with ⟨Y, sg, sf, rfl⟩ | ⟨cfin, rfl⟩
  · exact kCliRecv_out A a0 true s x Y sg sf
  · exact kSrvFin_out A a0 s x cfin

omit [DecidableEq W] [DecidableEq Hs] in
/-- **The outcomes of a completing event against any oracle** are completing outcomes. -/
theorem run_deliv_compOut {S : Type} (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))
    (a0 : Tr) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec) (x : Inst) (he : DelivEv e x)
    (g : S) :
    ∀ z ∈ (OracleAdv.run O ((kAdv (Hs := Hs) A a0 true s e).toAdv A) g).support,
      CompOut A s z.1.1 x :=
  support_run_toAdv A O _ _ (kAdv_deliv_out A a0 s e x he) g

omit [DecidableEq Sec] in
/-- The calls of the functionality that `simDeliver` makes are deliveries at `x`. -/
theorem simDeliver_inl_ev (s₀ s₁ : KRSt W Tr VK SK Sec) (x : Inst) (o : TOut W VK SK Sig Sec)
    (ev : FEv (TKey Sec)) (h : (simDeliver s₀ s₁ x o).2 = .inl ev) :
    ∃ k, ev = .inr (.newKey x.1 x.2 k) ∨ ev = .inr (.newKeyUnlinked x.1 x.2 k) := by
  unfold simDeliver at h
  split at h
  · split_ifs at h <;> simp only [Sum.inl.injEq] at h <;> subst h <;>
      first | exact ⟨_, Or.inl rfl⟩ | exact ⟨_, Or.inr rfl⟩
  · simp at h

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] in
theorem keyOf_newKeyStep_ne (t : St (TKey Sec)) {x i : Inst} (k kf : TKey Sec) (hi : i ≠ x) :
    keyOf (newKeyStep t x k kf) i = keyOf t i := by
  unfold newKeyStep
  split
  · split_ifs <;> first | rfl |
      simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, setRec, Function.update_of_ne hi]
  · rfl

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] in
theorem keyOf_newKeyFreshStep_ne (t : St (TKey Sec)) {x i : Inst} (k kf : TKey Sec)
    (hi : i ≠ x) : keyOf (newKeyFreshStep t x k kf) i = keyOf t i := by
  unfold newKeyFreshStep
  split
  · split_ifs <;> first | rfl |
      simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, setRec, Function.update_of_ne hi]
  · rfl

variable [Fintype Sec] [Nonempty Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [Fintype Sec] [Nonempty Sec] in
/-- **The functionality after a delivery at `x`** keeps the keys of the other sessions. -/
theorem delivNext_keyOf_ne (kf : TKey Sec) (y : KSimSt π VK SK Sig × St (TKey Sec)) (x : Inst)
    (q : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × (ksCopy π).State) {i : Inst}
    (hi : i ≠ x) : keyOf (delivNext π kf y x q).2.2 i = keyOf y.2 i := by
  unfold delivNext
  rcases hD : ((simDeliver y.1.1 q.1.1 x q.1.2).2 : FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec) with
      ev | o
  · obtain ⟨k, rfl | rfl⟩ := simDeliver_inl_ev y.1.1 q.1.1 x q.1.2 ev hD
    · simp only [simWorldNext, Prod.snd_swap, fStepDI, advDI]
      exact keyOf_newKeyStep_ne y.2 k kf hi
    · simp only [simWorldNext, Prod.snd_swap, fStepDI, advDI]
      exact keyOf_newKeyFreshStep_ne y.2 k kf hi
  · simp only [simWorldNext, Prod.snd_swap]

omit [Fintype Sec] [Nonempty Sec] in
/-- **The functionality after a step of the copy that completes nothing** is unchanged. -/
theorem delivNext_tame (kf : TKey Sec) (y : KSimSt π VK SK Sig × St (TKey Sec)) (x : Inst)
    (q : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × (ksCopy π).State)
    (h : Tame y.1.1 q.1.1) : (delivNext π kf y x q).2.2 = y.2 := by
  unfold delivNext
  have hD := simDeliver_tame h x q.1.2
  simp only [hD, simWorldNext, Prod.snd_swap]

end KeyFrame


section KeyFrameK

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [Fintype Sec] [Nonempty Sec] in
/-- **The key clause off the completion**: from `KRel`, after a completing event at `x` on the
two copies with equal `done` values, the keys of the real handshake and of the functionality
agree at every session once they agree at `x` when `x` completes now. The other sessions keep
their keys on both sides; when the copy completes nothing, the functionality is unchanged, and
the real handshake cannot complete while the copy does not. -/
theorem key_clause_reduce {σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State}
    {y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)} (hR : KRel A G π0 σ y)
    {e : TEv W Tr Sig Sec} {x : Inst} (he : DelivEv e x) (p p' : KSName → Option Sec)
    (kf : TKey Sec)
    {r q : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × (ksCopy (sodhOf G π0)).State}
    (hr : r ∈ (OracleAdv.run (ovTop (sodhOf G π0) p)
      ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support)
    (hq : q ∈ (OracleAdv.run (ovTop (sodhOf G π0) p')
      ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support)
    (hs : StEq (eraseSt r.1.1) (eraseSt q.1.1))
    (hC : σ.1.done x = none → (r.1.1.done x).isSome →
      keyOf r.1.1.st x = keyOf (delivNext (sodhOf G π0) kf y x q).2.2 x) :
    ∀ i, keyOf r.1.1.st i = keyOf (delivNext (sodhOf G π0) kf y x q).2.2 i := by
  have hl := run_deliv_compOut A (ovTop (sodhOf G π0) p) _ σ.1 e x he σ.2 r hr
  have hq' := run_deliv_compOut A (ovTop (sodhOf G π0) p') _ y.1.1 e x he _ q hq
  intro i
  by_cases hi : i = x
  · rw [hi]
    have hdone : y.1.1.done = σ.1.done := by simpa using hR.hs.done
    have hdq : q.1.1.done = r.1.1.done := by simpa using hs.done
    have hL := hR.world.2.1
    rcases hl with ⟨hl0, -⟩ | ⟨s₁, k, hh, tr, rr, hl0, -, hrs, hrr, hkn, -, -⟩
    · rcases hq' with ⟨hq0, -⟩ | ⟨s₁', k', hh', tr', rr', hq0, -, hqs, hqr, hkn', -, -⟩
      · rw [delivNext_tame _ kf y x q hq0.toTame, ← hR.key x]
        simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hl0.recs]
      · exfalso
        have h1 : q.1.1.done x = some (hh', tr') := by rw [hqs]; simp [kSetKey]
        have hk : keyOf y.1.1.st x = none := by
          simp [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hqr, hkn']
        have h2 : y.1.1.done x = none := by
          have := hL.doneKey x
          rw [hk] at this
          simpa using this
        rw [hdq, hl0.done, ← hdone, h2] at h1
        exact absurd h1 (by simp)
    · refine hC ?_ (by rw [hrs]; simp [kSetKey])
      have hk : keyOf σ.1.st x = none := by
        simp [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hrr, hkn]
      have hk' : (keyOf y.1.1.st x).isSome = false := by
        have := stEq_keyOf hR.hs x
        rw [keyOf_erase, keyOf_erase, hk] at this
        simpa using this
      have := hL.doneKey x
      rw [hk', hdone] at this
      simpa using this
  · rw [compOut_keyOf_ne A hl hi, delivNext_keyOf_ne _ kf y x q hi]
    exact hR.key i

end KeyFrameK


section DeliverX

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The bound from the key at the completing session**: `splitGapKS_le_of_deliv` with the key
clause of `hExp` and `hFresh` asked only at the session `x` and only when `x` completes at
the step (its `done` value is set from `none`); `key_clause_reduce` gives the other sessions
and the steps that complete nothing. -/
theorem splitGapKS_le_of_deliv_x (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (J : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State →
      KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec) → Prop)
    (hJ0 : J (kInit, (ksCopy (sodhOf G π0)).init) (simInitW A (sodhOf G π0)))
    (hJframe : ∀ σ y (e : TOEv W Tr Sig Sec), KRel A G π0 σ y → J σ y →
      (∀ sid pid Y sg sf, e ≠ .inr (.cliRecv sid pid Y sg sf)) →
      (∀ sid pid cfin, e ≠ .inr (.srvFin sid pid cfin)) →
      ∀ x z, x ∈ (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e).support →
        z ∈ (simOrc A (sodhOf G π0) y e).support → ¬ CollKS2 A G π0 y e z →
        KCore G π0 x.2 z.2 → J x.2 z.2)
    (hExp : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y → J σ y → DelivEv e x →
      (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) kf y x q) ∨
          ((σ.1.done x = none → (r.1.1.done x).isSome →
              keyOf r.1.1.st x = keyOf (delivNext (sodhOf G π0) kf y x q).2.2 x) ∧
            J (r.1.1, r.2) (delivNext (sodhOf G π0) kf y x q).2))
    (hFresh : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y → J σ y → DelivEv e x →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          ((σ.1.done x = none → (r.1.1.done x).isSome →
              keyOf r.1.1.st x = keyOf (delivNext (sodhOf G π0) w y x q).2.2 x) ∧
            J (r.1.1, r.2) (delivNext (sodhOf G π0) w y x q).2))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  refine splitGapKS_le_of_deliv A G π0 hT hu J hJ0 hJframe
    (fun σ y e x hR hJ he hx w kf r q hr hq hs ho hg => ?_)
    (fun σ y e x hR hJ he hx w r q hr hq hs ho hg => ?_) Z
  · rcases hExp σ y e x hR hJ he hx w kf r q hr hq hs ho hg with hc | ⟨hk, hj⟩
    · exact Or.inl hc
    · exact Or.inr ⟨key_clause_reduce A G π0 hR he _ _ kf hr hq hs hk, hj⟩
  · rcases hFresh σ y e x hR hJ he hx w r q hr hq hs ho hg with hc | ⟨hk, hj⟩
    · exact Or.inl hc
    · exact Or.inr ⟨key_clause_reduce A G π0 hR he _ _ w hr hq hs hk, hj⟩

end DeliverX


section PatchSupp

/-- **Runs against an oracle with smaller supports** have smaller supports. -/
theorem run_support_subset {D R α S : Type} (O O' : S → D → PMF (R × S))
    (h : ∀ s d, (O' s d).support ⊆ (O s d).support) (P : OracleAdv D R α) (s : S) :
    (OracleAdv.run O' P s).support ⊆ (OracleAdv.run O P s).support := by
  induction P generalizing s with
  | ret a => exact fun _ hz => hz
  | rand p k ih =>
    intro z hz
    simp only [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz ⊢
    obtain ⟨b, hb, hz⟩ := hz
    exact ⟨b, hb, ih b s hz⟩
  | query d k ih =>
    intro z hz
    simp only [OracleAdv.run_query, PMF.mem_support_bind_iff] at hz ⊢
    obtain ⟨x, hx, hz⟩ := hz
    exact ⟨x, h s d hx, ih x.1 x.2 hz⟩

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **Fixing the table value of an application name to a possible draw** shrinks the supports
of the oracle. -/
theorem ovTop_update_support (p : KSName → Option Sec) (m : KSName) (hp : p m = none)
    (hm : m ∈ appKeyNames) (v : Sec) (hv : v ∈ π.u.support) (s : (ksCopy π).State)
    (q : KQ W Tr Hs Sec) :
    (ovTop π (Function.update p m (some v)) s q).support ⊆ (ovTop π p s q).support := by
  cases hq : nuL m q
  · rw [ovTop_off π p m (derived_app π m hm) v s q hq]
  · intro z hz
    rw [← ovTop_on π p m hp hm (derived_app π m hm) s q hq, PMF.mem_support_bind_iff]
    exact ⟨v, hv, hz⟩

/-- **The oracle with the four application values fixed** answers within the supports of the
oracle of the copy, when every value is a possible draw. -/
theorem ovTop_pOf_support (hu : ∀ v, v ∈ π.u.support) (w : TKey Sec) (s : (ksCopy π).State)
    (q : KQ W Tr Hs Sec) :
    (ovTop π (pOf w) s q).support ⊆ ((ksCopy π).oracle () s q).support := by
  rw [← ovTop_none]
  unfold pOf
  refine (ovTop_update_support π _ .RM (by simp) (by decide) _ (hu _) s q).trans ?_
  refine (ovTop_update_support π _ .EAM (by simp) (by decide) _ (hu _) s q).trans ?_
  refine (ovTop_update_support π _ .SAT (by simp) (by decide) _ (hu _) s q).trans ?_
  exact ovTop_update_support π _ .CAT rfl (by decide) _ (hu _) s q

/-- **A run against the patched oracle is a run of the copy**: its outcomes lie in the support
of the run against the oracle of `ksCopy π`. -/
theorem run_ovTop_pOf_support (hu : ∀ v, v ∈ π.u.support) (w : TKey Sec) {α : Type}
    (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α) (g : (ksCopy π).State) :
    (OracleAdv.run (ovTop π (pOf w)) P g).support ⊆
      (OracleAdv.run ((ksCopy π).oracle ()) P g).support :=
  run_support_subset _ _ (ovTop_pOf_support π hu w) P g

end PatchSupp


section DeliverKeyX

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [Fintype Sec] [Nonempty Sec] in
/-- **The key of the functionality at a completing session**: when the copy completes `x` with
the key `kR`, the functionality gives `x` the key `kR` when `x` is exposed in the copy, the
value of `newKey` when the partner of `x` in the copy has not completed or completed at the
same `done` value, and the fresh key `kf` otherwise. -/
theorem delivNext_complete_keyOf (kf : TKey Sec) {y : KSimSt π VK SK Sig × St (TKey Sec)}
    (hL : Link A y.1.1 y.2) {x : Inst}
    {q : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × (ksCopy π).State}
    {s₁ : KRSt W Tr VK SK Sec} {kR : TKey Sec} {hh : KHd W Tr} {tr : Tr} {rr : Rec (TKey Sec)}
    (hs₁ : Tame y.1.1 s₁) (hr : y.1.1.st.recs x = some rr) (hk : rr.key = none)
    (hq : q.1.1 = kSetKey s₁ x kR hh tr) :
    ∃ r', y.2.recs x = some r' ∧ RecLink rr r' ∧
      keyOf (delivNext π kf y x q).2.2 x = some (if Exposed y.1.1.st x rr then kR
        else if ((kSetKey s₁ x kR hh tr).done (x.1, rr.peer)).all (· = (hh, tr)) then
          newKeyVal y.2 x r' kR kf
        else kf) := by
  obtain ⟨r', hr', hl⟩ := optLink_some (hL.recs x) hr
  have hk' : r'.key.isNone = true := by rw [hl.keyNone, hk]; rfl
  have hE : Exposed y.2 x r' ↔ Exposed y.1.1.st x rr := by
    unfold Exposed
    rw [hL.corrupt, hl.peer, hl.status (by simp [hk])]
  refine ⟨r', hr', hl, ?_⟩
  unfold delivNext
  rw [hq, simDeliver_complete hs₁ hr hk kR hh tr q.1.2]
  by_cases hx : Exposed y.1.1.st x rr
  · simp only [hx, ↓reduceIte, simWorldNext, Prod.snd_swap, fStepDI, advDI, Prod.mk.eta]
    unfold newKeyStep
    simp [hr', hk', CatCrypt.Crypto.UCTransparent.FAKE.keyOf, setRec, newKeyVal, hE.2 hx]
  · simp only [hx, ↓reduceIte]
    split_ifs with hd
    · simp only [simWorldNext, Prod.snd_swap, fStepDI, advDI, Prod.mk.eta]
      unfold newKeyStep
      simp [hr', hk', CatCrypt.Crypto.UCTransparent.FAKE.keyOf, setRec]
    · simp only [simWorldNext, Prod.snd_swap, fStepDI, advDI, Prod.mk.eta]
      unfold newKeyFreshStep
      simp [hr', hk', CatCrypt.Crypto.UCTransparent.FAKE.keyOf, setRec, hE, hx]

end DeliverKeyX


section DeliverTab

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [Fintype Sec] [Nonempty Sec] in
/-- **A completion on the real side is a completion on both copies**: from `KRel`, when the
real handshake completes `x` from `done = none`, both completing handlers set the key of `x`,
at one `done` value `d`, and the copy of the simulator completes from a tame state in which
`x` has a record without a key. -/
theorem deliv_complete_data {σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State}
    {y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)} (hR : KRel A G π0 σ y)
    {e : TEv W Tr Sig Sec} {x : Inst} (he : DelivEv e x) (p p' : KSName → Option Sec)
    {r q : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × (ksCopy (sodhOf G π0)).State}
    (hr : r ∈ (OracleAdv.run (ovTop (sodhOf G π0) p)
      ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support)
    (hq : q ∈ (OracleAdv.run (ovTop (sodhOf G π0) p')
      ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support)
    (hs : StEq (eraseSt r.1.1) (eraseSt q.1.1)) (h0 : σ.1.done x = none)
    (h1 : (r.1.1.done x).isSome) :
    ∃ (kL kR : TKey Sec) (d : KHd W Tr × Tr) (s₁ : KRSt W Tr VK SK Sec) (rr : Rec (TKey Sec)),
      keyOf r.1.1.st x = some kL ∧ r.1.1.done x = some d ∧ keyOf q.1.1.st x = some kR ∧
        q.1.1.done x = some d ∧ Tame y.1.1 s₁ ∧ y.1.1.st.recs x = some rr ∧ rr.key = none ∧
        q.1.1 = kSetKey s₁ x kR d.1 d.2 := by
  have hl := run_deliv_compOut A (ovTop (sodhOf G π0) p) _ σ.1 e x he σ.2 r hr
  have hq' := run_deliv_compOut A (ovTop (sodhOf G π0) p') _ y.1.1 e x he _ q hq
  have hdone : y.1.1.done = σ.1.done := by simpa using hR.hs.done
  have hdq : q.1.1.done = r.1.1.done := by simpa using hs.done
  rcases hl with ⟨hl0, -⟩ | ⟨s₁, kL, hh, tr, rr, hl0, -, hrs, hrr, hkn, -, -⟩
  · rw [hl0.done, h0] at h1
    exact absurd h1 (by simp)
  rcases hq' with ⟨hq0, -⟩ | ⟨s₁', kR, hh', tr', rr', hq0, -, hqs, hqr, hkn', -, -⟩
  · rw [← hdq, hq0.done, hdone, h0] at h1
    exact absurd h1 (by simp)
  have hr1 : s₁.st.recs x = some rr := by rw [hl0.recs]; exact hrr
  have hq1 : s₁'.st.recs x = some rr' := by rw [hq0.recs]; exact hqr
  obtain ⟨e1, -, -, e4, -⟩ := kSetKey_recs s₁ x rr hr1 kL hh tr
  obtain ⟨e1', -, -, e4', -⟩ := kSetKey_recs s₁' x rr' hq1 kR hh' tr'
  have hdr : r.1.1.done x = some (hh, tr) := by rw [hrs, e4]; simp
  have hdq' : q.1.1.done x = some (hh', tr') := by rw [hqs, e4']; simp
  have hd : (hh', tr') = (hh, tr) := by
    rw [hdq, hdr] at hdq'
    exact (Option.some.inj hdq').symm
  obtain ⟨e5, e6⟩ := Prod.mk.inj hd
  subst e5 e6
  refine ⟨kL, kR, (hh', tr'), s₁', rr', ?_, hdr, ?_, hdq', hq0.toTame, hqr, hkn', hqs⟩
  · rw [hrs]; simp [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, e1]
  · rw [hqs]; simp [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, e1']

/-- **The key clause at an exposed completing session from the tables**: under `hu`, when `x` is
exposed in the copy and both runs are against the oracle with the table values of `w`, the
real key of `x` is the key the functionality gives it once the two tables of the copies record
equal keys at the four handles of a completion. -/
theorem key_x_exposed (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    {σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State}
    {y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)} (hR : KRel A G π0 σ y)
    {e : TEv W Tr Sig Sec} {x : Inst} (he : DelivEv e x)
    (hx : ∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) (w kf : TKey Sec)
    {r q : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × (ksCopy (sodhOf G π0)).State}
    (hr : r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
      ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support)
    (hq : q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
      ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support)
    (hs : StEq (eraseSt r.1.1) (eraseSt q.1.1))
    (hTab : ∀ d kL kR, r.1.1.done x = some d →
      KeysAt4 A (sodhOf G π0) (sodhOf G π0).F.a0 d kL r.2 →
      KeysAt4 A (sodhOf G π0) (sodhOf G π0).F.a0 d kR q.2 → kL = kR)
    (h0 : σ.1.done x = none) (h1 : (r.1.1.done x).isSome) :
    keyOf r.1.1.st x = keyOf (delivNext (sodhOf G π0) kf y x q).2.2 x := by
  have hu' : ∀ v, v ∈ (sodhOf G π0).u.support := fun v => by rw [hu]; simp
  obtain ⟨kL, kR, d, s₁, rr, hkL, hdL, hkR, hdR, hs₁, hrr, hkn, hqs⟩ :=
    deliv_complete_data A G π0 hR he _ _ hr hq hs h0 h1
  have hF := splitFacts (sodhOf G π0)
  have hKr := keyTab4_kAdv A hF σ.1 σ.2 hR.tabL e r
    (run_ovTop_pOf_support (sodhOf G π0) hu' w _ σ.2 hr)
  have hKq := keyTab4_kAdv A hF y.1.1 y.1.2.1.2 hR.tabR e q
    (run_ovTop_pOf_support (sodhOf G π0) hu' w _ y.1.2.1.2 hq)
  have hE := hTab d kL kR hdL (hKr.2.1 x d kL hdL hkL) (hKq.2.1 x d kR hdR hkR)
  obtain ⟨r', -, -, hF'⟩ := delivNext_complete_keyOf A (sodhOf G π0) kf hR.world.2.1 hs₁ hrr hkn hqs
  obtain ⟨rr0, hrr0, hx0⟩ := hx
  rw [hrr] at hrr0
  obtain rfl := Option.some.inj hrr0
  rw [hF', hkL, hE]
  simp [hx0]

omit [Fintype Sec] [Nonempty Sec] in
/-- **The key clause at a fresh completing session from the table**: when `x` is not exposed in
the copy, the left run is against the oracle with the table values of `w` and the copy's run is
against the copy, the real key of `x` is the key the functionality gives it at `kf = w` once
the left table records at the four handles of the completion the key of the partner, when the
partner of the copy completed at the same value, and `w` otherwise. -/
theorem key_x_fresh {σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State}
    {y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)} (hR : KRel A G π0 σ y)
    {e : TEv W Tr Sig Sec} {x : Inst} (he : DelivEv e x)
    (hx : ¬ ∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) (w : TKey Sec)
    {r q : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × (ksCopy (sodhOf G π0)).State}
    (hr : r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
      ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support)
    (hq : q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
      ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support)
    (hs : StEq (eraseSt r.1.1) (eraseSt q.1.1))
    (hTab : ∀ d kL kR rr r', y.1.1.st.recs x = some rr → y.2.recs x = some r' →
      RecLink rr r' → r.1.1.done x = some d → keyOf r.1.1.st x = some kL →
      keyOf q.1.1.st x = some kR →
      kL = if (q.1.1.done (x.1, rr.peer)).all (· = d) then newKeyVal y.2 x r' kR w else w)
    (h0 : σ.1.done x = none) (h1 : (r.1.1.done x).isSome) :
    keyOf r.1.1.st x = keyOf (delivNext (sodhOf G π0) w y x q).2.2 x := by
  obtain ⟨kL, kR, d, s₁, rr, hkL, hdL, hkR, hdR, hs₁, hrr, hkn, hqs⟩ :=
    deliv_complete_data A G π0 hR he _ _ hr hq hs h0 h1
  obtain ⟨r', hr', hl, hF'⟩ :=
    delivNext_complete_keyOf A (sodhOf G π0) w hR.world.2.1 hs₁ hrr hkn hqs
  have hx0 : ¬ Exposed y.1.1.st x rr := fun h => hx ⟨rr, hrr, h⟩
  rw [hF', hkL, ← hqs]
  simp only [hx0, ↓reduceIte, Prod.mk.eta]
  rw [hTab d kL kR rr r' hrr hr' hl hdL hkL hkR]

end DeliverTab


section DeliverTabBound

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The bound from the tables of the copies**: `splitGapKS_le_of_deliv_x` with the key clause
at a completing session replaced by statements on the tables after the step. At an exposed
session the two tables record equal keys at the four handles of a completion; at a fresh session
the left table records the key of the partner when the partner of the copy completed at the same
value, and `w` otherwise. -/
theorem splitGapKS_le_of_tab (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (J : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State →
      KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec) → Prop)
    (hJ0 : J (kInit, (ksCopy (sodhOf G π0)).init) (simInitW A (sodhOf G π0)))
    (hJframe : ∀ σ y (e : TOEv W Tr Sig Sec), KRel A G π0 σ y → J σ y →
      (∀ sid pid Y sg sf, e ≠ .inr (.cliRecv sid pid Y sg sf)) →
      (∀ sid pid cfin, e ≠ .inr (.srvFin sid pid cfin)) →
      ∀ x z, x ∈ (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e).support →
        z ∈ (simOrc A (sodhOf G π0) y e).support → ¬ CollKS2 A G π0 y e z →
        KCore G π0 x.2 z.2 → J x.2 z.2)
    (hExp : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y → J σ y → DelivEv e x →
      (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) kf y x q) ∨
          ((σ.1.done x = none → (r.1.1.done x).isSome →
              ∀ d kL kR, r.1.1.done x = some d →
                KeysAt4 A (sodhOf G π0) (sodhOf G π0).F.a0 d kL r.2 →
                KeysAt4 A (sodhOf G π0) (sodhOf G π0).F.a0 d kR q.2 → kL = kR) ∧
            J (r.1.1, r.2) (delivNext (sodhOf G π0) kf y x q).2))
    (hFresh : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y → J σ y → DelivEv e x →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          ((σ.1.done x = none → (r.1.1.done x).isSome →
              ∀ d kL kR rr r', y.1.1.st.recs x = some rr → y.2.recs x = some r' →
                RecLink rr r' → r.1.1.done x = some d → keyOf r.1.1.st x = some kL →
                keyOf q.1.1.st x = some kR →
                kL = if (q.1.1.done (x.1, rr.peer)).all (· = d) then newKeyVal y.2 x r' kR w
                  else w) ∧
            J (r.1.1, r.2) (delivNext (sodhOf G π0) w y x q).2))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  refine splitGapKS_le_of_deliv_x A G π0 hT hu J hJ0 hJframe
    (fun σ y e x hR hJ he hx w kf r q hr hq hs ho hg => ?_)
    (fun σ y e x hR hJ he hx w r q hr hq hs ho hg => ?_) Z
  · rcases hExp σ y e x hR hJ he hx w kf r q hr hq hs ho hg with hc | ⟨hk, hj⟩
    · exact Or.inl hc
    · exact Or.inr ⟨fun h0 h1 => key_x_exposed A G π0 hu hR he hx w kf hr hq hs (hk h0 h1) h0 h1,
        hj⟩
  · rcases hFresh σ y e x hR hJ he hx w r q hr hq hs ho hg with hc | ⟨hk, hj⟩
    · exact Or.inl hc
    · exact Or.inr ⟨fun h0 h1 => key_x_fresh A G π0 hR he hx w hr hq hs (hk h0 h1) h0 h1, hj⟩

end DeliverTabBound


section NoOrphan

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The handles of the four application keys of a completion `d` in a state of the copy: the
handles of CAT, SAT and EAM at `d`, and the handle of RM at a client Finished value of
`ChtAt`. -/
def AppHdlOf (st : (ksCopy π).State) (a0 : Tr) (d : KHd W Tr × Tr) (g : KHd W Tr) : Prop :=
  g = appHdl a0 .CAT d ∨ g = appHdl a0 .SAT d ∨ g = appHdl a0 .EAM d ∨
    ∃ cf, ChtAt A π st d cf ∧ g = appHdl a0 .RM (d.1, A.trCF d.2 cf)

/-- The handle of the master secret above the handle `d.1` of the handshake secret. -/
def asHdl (a0 : Tr) (d : KHd W Tr × Tr) : KHd W Tr :=
  .xtr .AS (.xpd .HSalt d.1 a0) (.const .ZeroIKM)

/-- The layer performs the expand step of the application name `n` at the parent `h` and the
argument `t`, and the output interface answers the read of its key: the check of the step
passes, `n` has a label, and `n` is an output name. -/
def AppOK (n : KSName) (h : KHd W Tr) (t : Tr) : Prop :=
  (tlsInst π).chk n h t = true ∧ (π.lab n).isSome ∧ π.O n = true

/-- **A dead application handle**: a handle of the application keys of a completion `d` one of
whose four expand steps or reads fails by `AppOK`. Such a completion never happens, and the
failure depends on the handles and on the client Finished value of `ChtAt` only. -/
def DeadAt (a0 : Tr) (st : (ksCopy π).State) (g : KHd W Tr) : Prop :=
  ∃ d, AppHdlOf A π st a0 d g ∧
    ((∃ n ∈ [KSName.CAT, .SAT, .EAM], ¬ AppOK π n (asHdl a0 d) d.2) ∨
      ∃ cf, ChtAt A π st d cf ∧ ¬ AppOK π .RM (asHdl a0 d) (A.trCF d.2 cf))

variable {A π} in
/-- `DeadAt` persists along a growing table. -/
theorem DeadAt.persist {a0 : Tr} {st st' : (ksCopy π).State} {g : KHd W Tr}
    (h : DeadAt A π a0 st g) (hp : ∀ g k, TabKey π st g k → TabKey π st' g k) :
    DeadAt A π a0 st' g := by
  obtain ⟨d, ha, hf⟩ := h
  refine ⟨d, ?_, ?_⟩
  · rcases ha with h | h | h | ⟨cf, hc, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨cf, hc.persist hp, h⟩))
  · rcases hf with h | ⟨cf, hc, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨cf, hc.persist hp, h⟩

/-- **No orphan application handles** in a state of the real handshake over the copy: every
recorded handle at an application name is a handle of the completion of a session that holds a
key, or is dead by `DeadAt`, or the latch of the copy has ended. -/
def NoOrphan (a0 : Tr) (σ : KRSt W Tr VK SK Sec × (ksCopy π).State) : Prop :=
  ∀ g kb, g.name ∈ appKeyNames → tabOf π σ.2 g = some kb →
    σ.2.2.2.1.isSome ∨ DeadAt A π a0 σ.2 g ∨
      ∃ z d kk, σ.1.done z = some d ∧ keyOf σ.1.st z = some kk ∧ AppHdlOf A π σ.2 a0 d g

omit [Fintype Sec] [Nonempty Sec] in
/-- **The initial state has no orphan handles**: the tables of the application names are
empty. -/
theorem noOrphan_init (a0 : Tr) :
    NoOrphan A π a0 ((kInit : KRSt W Tr VK SK Sec), (ksCopy π).init) := by
  intro g kb hg hk
  exfalso
  change (kpInit ((tlsInst π).zeroOf g.name)).tab g = some kb at hk
  have hz : (tlsInst π).G.zeroH g.name = false := by
    simp only [appKeyNames, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h <;> simp [h, tlsInst, tlsGraph]
  simp [kpInit, KDInst.zeroOf, hz] at hk

end NoOrphan


section TabFrame

/-- **A run that asks no query of a coordinate keeps an invariant** that the steps at the other
queries keep. -/
theorem run_inv_usesOnce {Q R β S : Type} (O : S → Q → PMF (R × S)) (ν : Q → Bool)
    (M : S → Prop) (hO : ∀ s q, ν q = false → M s → ∀ z ∈ (O s q).support, M z.2)
    (P : OracleAdv Q R β) (hP : UsesOnce ν true P) (s : S) (hs : M s) :
    ∀ z ∈ (OracleAdv.run O P s).support, M z.2 := by
  induction P generalizing s with
  | ret a =>
    intro z hz
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hz
    subst hz
    exact hs
  | rand p k ih =>
    intro z hz
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨b, -, hz⟩ := hz
    exact ih b (hP b) s hs z hz
  | query q k ih =>
    intro z hz
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨x, hx, hz⟩ := hz
    have hν : ν q = false := by
      cases h : ν q
      · rfl
      · exact absurd (hP.1 h) (by simp)
    exact ih x.1 (by simpa [hν] using hP.2 x.1) x.2 (hO s q hν hs x hx) z hz

/-- No query satisfies the empty coordinate. -/
theorem usesOnce_false {Q R β : Type} (P : OracleAdv Q R β) : UsesOnce (fun _ => false) true P := by
  induction P with
  | ret a => trivial
  | rand p k ih => exact fun x => ih x
  | query q k ih => exact ⟨fun h => absurd h (by simp), fun a => by simpa using ih a⟩

/-- **An invariant of the inner states passes through a protocol** at the outer queries whose
programs ask no query of the coordinate. -/
theorem simOracle_inv_usesOnce {Q R Q' R' Su U : Type} (impl : Su → Q → OracleAdv Q' R' (R × Su))
    (O : U → Q' → PMF (R' × U)) (ν : Q' → Bool) (ν' : Q → Bool) (M : U → Prop)
    (himpl : ∀ u q, UsesOnce ν (!ν' q) (impl u q))
    (hO : ∀ s q, ν q = false → M s → ∀ z ∈ (O s q).support, M z.2) :
    ∀ s q, ν' q = false → M s.2 → ∀ z ∈ (OracleAdv.simOracle impl O s q).support, M z.2.2 := by
  intro s q hq hs z hz
  simp only [OracleAdv.simOracle, PMF.support_map, Set.mem_image] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact run_inv_usesOnce O ν M hO (impl s.1 q) (by simpa [hq] using himpl s.1 q) s.2 hs y hy

/-- **A query of a key package other than a registration keeps its table.** -/
theorem keyStep_tab {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L]
    [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]
    (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool) (ideal evl : Bool)
    (pat : CatCrypt.Crypto.TLS.KeySchedule.Pat) (σ : KPSt N L SH W A Hs Sec)
    (c : CQ N L SH SQ W A Hs Sec) (hc : ∀ h hon k, c ≠ .set h hon k) :
    ∀ z ∈ (keyStep (SA := SA) u f dom ideal evl pat σ c).support, z.2.tab = σ.tab := by
  intro z hz
  cases c with
  | set h hon k => exact absurd rfl (hc h hon k)
  | get h =>
    simp only [keyStep] at hz
    split at hz <;> simp_all
  | has h =>
    simp only [keyStep] at hz
    split at hz <;> simp_all
  | eval h x =>
    simp only [keyStep] at hz
    split at hz
    · simp_all
    · split_ifs at hz
      · split at hz
        · simp_all
        · rw [PMF.mem_support_map_iff] at hz
          obtain ⟨v, -, rfl⟩ := hz
          rfl
      · simp_all
      · simp_all
  | xtr h₁ h₂ => simp_all [keyStep]
  | xpd h a => simp_all [keyStep]
  | hash a => simp_all [keyStep]
  | srcOwn q => simp_all [keyStep]
  | srcXtr sh salt => simp_all [keyStep]

end TabFrame


section TabFrameKS

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A query of the indexed sum that registers no key of `m` keeps the table of `m`.** -/
theorem isumOracle_tab_off (m : KSName) (s : isumState (KCmp π)) (d : KQ W Tr Hs Sec)
    (hd : nuI m d = false) :
    ∀ z ∈ (isumOracle (KCmp π) s d).support, (z.2 (.key m)).2.tab = (s (.key m)).2.tab := by
  intro z hz
  rw [isumOracle, PMF.mem_support_map_iff] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  rcases d with ⟨i, c⟩
  by_cases hi : i = .key m
  · subst hi
    simp only [Function.update_self]
    rw [lazyStep, PMF.mem_support_bind_iff] at hr
    obtain ⟨k, -, hr⟩ := hr
    rw [PMF.mem_support_map_iff] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    have hc : ∀ h hon v, c ≠ .set h hon v := by
      rintro h hon v rfl
      simp [nuI] at hd
    simp only [KCmp, compF, kpF] at hr'
    split_ifs at hr' with hsp
    · cases c <;> first
        | exact absurd rfl (hc _ _ _)
        | exact keyStep_tab _ _ _ _ _ _ _ _ hc _ (by simpa [splitStep] using hr')
    · exact keyStep_tab _ _ _ _ _ _ _ _ hc _ hr'
  · exact congrArg (fun x => x.2.tab) (Function.update_of_ne (Ne.symm hi) r.2 s)

/-- **A query of the copy other than an extract or expand step of an application name `m`**
keeps the table of `m`. -/
theorem ksCopy_tab_off (m : KSName) (hm : m ∈ appKeyNames) (st : (ksCopy π).State)
    (q : KQ W Tr Hs Sec) (hq : nuL m q = false) :
    ∀ z ∈ ((ksCopy π).oracle () st q).support,
      (z.2.2.2.2 (.key m)).2.tab = (st.2.2.2 (.key m)).2.tab := by
  rw [← ovTop_none]
  unfold ovTop
  have h0 : ∀ (s : isumState (KCmp π)) (d : KQ W Tr Hs Sec), nuI m d = false →
      (s (.key m)).2.tab = (st.2.2.2 (.key m)).2.tab →
      ∀ z ∈ (ovI π (fun _ => none) s d).support,
        (z.2 (.key m)).2.tab = (st.2.2.2 (.key m)).2.tab := by
    intro s d hd hs z hz
    rw [ovI_none] at hz
    rw [isumOracle_tab_off π m s d hd z hz, hs]
  have h1 := simOracle_inv_usesOnce
    (CatCrypt.GameLang.latchProt (Q := KQ W Tr Hs Sec) endA deadA).impl
    (ovI π (fun _ => none)) (nuI m) (nuI m)
    (fun s : isumState (KCmp π) => (s (.key m)).2.tab = (st.2.2.2 (.key m)).2.tab)
    (fun u q => usesOnce_latch (nuI m) u q) h0
  have h2 := simOracle_inv_usesOnce (layer (tlsInst π) allN).impl _ (nuI m) (nuL m)
    (fun s : Option Bool × isumState (KCmp π) => (s.2 (.key m)).2.tab = (st.2.2.2 (.key m)).2.tab)
    (fun u q => usesOnce_layer (tlsInst π) m (derived_app π m hm) u q) h1
  have h3 := simOracle_inv_usesOnce (outL (tlsInst π)).impl _ (nuL m) (nuL m)
    (fun s : Unit × (Option Bool × isumState (KCmp π)) =>
      (s.2.2 (.key m)).2.tab = (st.2.2.2 (.key m)).2.tab)
    (fun u q => usesOnce_outL (tlsInst π) m u q) h2
  exact h3 st q hq rfl

/-- **An ended latch of the copy stays ended.** -/
theorem ksCopy_latch_mono (st : (ksCopy π).State) (q : KQ W Tr Hs Sec)
    (hs : st.2.2.1.isSome = true) :
    ∀ z ∈ ((ksCopy π).oracle () st q).support, z.2.2.2.1.isSome = true := by
  rw [← ovTop_none]
  unfold ovTop
  have h1 : ∀ (s : Option Bool × isumState (KCmp π)) (d : KQ W Tr Hs Sec),
      (fun _ => false) d = false → s.1.isSome = true →
      ∀ z ∈ (OracleAdv.simOracle (CatCrypt.GameLang.latchProt (Q := KQ W Tr Hs Sec) endA
        deadA).impl (ovI π (fun _ => none)) s d).support, z.2.1.isSome = true := by
    rintro ⟨b, s⟩ d - hb z hz
    obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.mp hb
    rw [CatCrypt.GameLang.simOracle_latch_some, PMF.mem_support_pure_iff] at hz
    subst hz
    rfl
  have h2 := simOracle_inv_usesOnce (layer (tlsInst π) allN).impl _ (fun _ => false)
    (fun _ => false) (fun s : Option Bool × isumState (KCmp π) => s.1.isSome = true)
    (fun u q => by simpa using usesOnce_false _) h1
  have h3 := simOracle_inv_usesOnce (outL (tlsInst π)).impl _ (fun _ => false) (fun _ => false)
    (fun s : Unit × (Option Bool × isumState (KCmp π)) => s.2.1.isSome = true)
    (fun u q => by simpa using usesOnce_false _) h2
  exact h3 st q rfl hs

end TabFrameKS


section AskAllSec

variable {W Tr Hs VK SK Sig Sec : Type}

/-- Every query that the program asks satisfies `p`. -/
def AskAll (p : KQ W Tr Hs Sec → Prop) {α : Type} : HProg W Tr Hs VK SK Sig Sec α → Prop
  | .ret _ => True
  | .ask q k => p q ∧ ∀ a, AskAll p (k a)
  | .keygen _ k => ∀ l, AskAll p (k l)
  | .sign _ _ _ k => ∀ s, AskAll p (k s)
  | .fin _ _ _ _ k => ∀ v, AskAll p (k v)

theorem AskAll.mono {p p' : KQ W Tr Hs Sec → Prop} (h : ∀ q, p q → p' q) {α : Type}
    (P : HProg W Tr Hs VK SK Sig Sec α) (hP : AskAll p P) : AskAll p' P := by
  induction P with
  | ret a => trivial
  | ask q k ih => exact ⟨h q hP.1, fun a => ih a (hP.2 a)⟩
  | keygen pid k ih => exact fun l => ih l (hP l)
  | sign pid sk t k ih => exact fun s => ih s (hP s)
  | fin hh key hon t k ih => exact fun v => ih v (hP v)

theorem AskAll.bind (p : KQ W Tr Hs Sec → Prop) {α β : Type} (P : HProg W Tr Hs VK SK Sig Sec α)
    (f : α → HProg W Tr Hs VK SK Sig Sec β) (hP : AskAll p P) (hf : ∀ a, AskAll p (f a)) :
    AskAll p (P.bind f) := by
  induction P with
  | ret a => exact hf a
  | ask q k ih => exact ⟨hP.1, fun a => ih a (hP.2 a)⟩
  | keygen pid k ih => exact fun l => ih l (hP l)
  | sign pid sk t k ih => exact fun s => ih s (hP s)
  | fin hh key hon t k ih => exact fun v => ih v (hP v)

/-- **A program that asks no query of a coordinate**, as an oracle program, uses it nowhere. -/
theorem AskAll.usesOnce (A : KSAlg W Tr VK SK Sig Sec) (ν : KQ W Tr Hs Sec → Bool) {α : Type}
    (P : HProg W Tr Hs VK SK Sig Sec α) (h : AskAll (fun q => ν q = false) P) :
    UsesOnce ν true (P.toAdv A) := by
  induction P with
  | ret a => trivial
  | ask q k ih => exact ⟨fun hq => absurd hq (by simp [h.1]), fun a => by simpa using ih a (h.2 a)⟩
  | keygen pid k ih => exact fun l => ih l (h l)
  | sign pid sk t k ih => exact fun s => ih s (h s)
  | fin hh key hon t k ih => exact ih _ (h _)

/-- A query that is no extract or expand step of an application name. -/
def NoApp (q : KQ W Tr Hs Sec) : Prop := ∀ m ∈ appKeyNames, nuL m q = false

theorem noApp_key (n : KSName) (hn : n ∉ appKeyNames)
    (c : CQ KSName String (ℕ × W) Unit W Tr Hs Sec) :
    NoApp (⟨.key n, c⟩ : KQ W Tr Hs Sec) := by
  intro m hm
  have hne : n ≠ m := fun h => hn (h ▸ hm)
  cases c <;> simp only [nuL, decide_eq_false_iff_not] <;> exact hne

theorem noApp_src (n : KSName) (c : CQ KSName String (ℕ × W) Unit W Tr Hs Sec) :
    NoApp (⟨.src n, c⟩ : KQ W Tr Hs Sec) := by
  intro m _
  cases c <;> rfl

variable {p : KQ W Tr Hs Sec → Prop}

theorem askAll_askHdl {α : Type} (q : KQ W Tr Hs Sec) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : KHd W Tr → HProg W Tr Hs VK SK Sig Sec α) (hq : p q) (hf : AskAll p fail)
    (hk : ∀ h, AskAll p (k h)) : AskAll p (askHdl q fail k) := by
  unfold askHdl
  refine ⟨hq, fun a => ?_⟩
  beta_reduce
  split
  · exact hk _
  · exact hf

theorem askAll_askKey {α : Type} (q : KQ W Tr Hs Sec) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : Sec → Bool → HProg W Tr Hs VK SK Sig Sec α) (hq : p q) (hf : AskAll p fail)
    (hk : ∀ v hon, AskAll p (k v hon)) : AskAll p (askKey q fail k) := by
  unfold askKey
  refine ⟨hq, fun a => ?_⟩
  beta_reduce
  split
  · exact hk _ _
  · exact hf

theorem askAll_askShare {α : Type} (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : W → HProg W Tr Hs VK SK Sig Sec α) (hq : p ⟨.src .KEM, .srcOwn ()⟩) (hf : AskAll p fail)
    (hk : ∀ X, AskAll p (k X)) : AskAll p (askShare fail k) := by
  unfold askShare
  refine ⟨hq, fun a => ?_⟩
  beta_reduce
  split
  · exact hk _
  · exact hf

theorem askAll_ltProg {α : Type} (s : KRSt W Tr VK SK Sec) (pid : PartyId)
    (k : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec α)
    (hk : ∀ l s', AskAll p (k l s')) : AskAll p (ltProg s pid k) := by
  unfold ltProg
  split
  · exact hk _ _
  · exact fun l => hk _ _

/-- The derivation of the handshake secrets asks no step of an application name. -/
theorem askAll_hsSecrets {α : Type} (a0 : Tr) (sh : ℕ × W) (t1 : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α) (k : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α)
    (hf : AskAll NoApp fail) (hk : ∀ hs, AskAll NoApp (k hs)) :
    AskAll NoApp (hsSecrets a0 sh t1 fail k) := by
  unfold hsSecrets
  refine askAll_askHdl _ _ _ (noApp_key _ (by decide) _) hf fun _ => ?_
  refine askAll_askHdl _ _ _ (noApp_key _ (by decide) _) hf fun _ => ?_
  refine askAll_askHdl _ _ _ (noApp_key _ (by decide) _) hf fun _ => ?_
  refine askAll_askHdl _ _ _ (noApp_key _ (by decide) _) hf fun _ => ?_
  refine askAll_askHdl _ _ _ (noApp_key _ (by decide) _) hf fun _ => ?_
  refine askAll_askKey _ _ _ (noApp_key _ (by decide) _) hf fun _ _ => ?_
  refine askAll_askKey _ _ _ (noApp_key _ (by decide) _) hf fun _ _ => ?_
  exact hk _

variable [DecidableEq Tr] [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem askAll_kHello (s : KRSt W Tr VK SK Sec) (x : Inst) :
    AskAll NoApp (kHello (Hs := Hs) (Sig := Sig) s x) := by
  unfold kHello
  split
  · split
    · split
      · trivial
      · exact askAll_askShare _ _ (noApp_src _ _) trivial fun _ => trivial
    · trivial
  · trivial

omit [DecidableEq Tr] [DecidableEq Sec] in
theorem askAll_kSrvRecv (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W) :
    AskAll NoApp (kSrvRecv (Hs := Hs) A a0 s x X) := by
  unfold kSrvRecv
  split
  · split
    · refine askAll_ltProg _ _ _ fun l s₁ => ?_
      refine askAll_askShare _ _ (noApp_src _ _) trivial fun Y => ?_
      intro sg
      refine askAll_hsSecrets _ _ _ _ _ trivial fun _ => ?_
      exact fun _ _ => trivial
    · trivial
  · trivial

/-- **The activations other than the completing ones ask no step of an application name.** -/
theorem askAll_kAdv_rest (f : Bool) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec)
    (hcl : ∀ sid pid Y sg sf, e ≠ .cliRecv sid pid Y sg sf)
    (hf : ∀ sid pid cfin, e ≠ .srvFin sid pid cfin) :
    AskAll NoApp (kAdv (Hs := Hs) A a0 f s e) := by
  cases e with
  | idle => trivial
  | poll => trivial
  | pub pid =>
    simp only [kAdv]
    exact askAll_ltProg _ _ _ fun _ _ => trivial
  | corrupt pid =>
    simp only [kAdv]
    split_ifs
    · trivial
    · exact askAll_ltProg _ _ _ fun _ _ => trivial
  | hello sid pid => exact askAll_kHello _ _
  | srvRecv sid pid X => exact askAll_kSrvRecv A a0 _ _ _
  | cliRecv sid pid Y sg sf => exact absurd rfl (hcl sid pid Y sg sf)
  | srvFin sid pid cfin => exact absurd rfl (hf sid pid cfin)
  | kdf z => trivial

theorem askAll_hsStep (f : Bool) (s : KRSt W Tr VK SK Sec) (e : TOEv W Tr Sig Sec)
    (hcl : ∀ sid pid Y sg sf, e ≠ .inr (.cliRecv sid pid Y sg sf))
    (hf : ∀ sid pid cfin, e ≠ .inr (.srvFin sid pid cfin)) :
    AskAll NoApp (hsStep (Hs := Hs) A a0 f s e) := by
  rcases e with h | e
  · trivial
  · exact AskAll.bind _ _ _ (askAll_kAdv_rest A a0 f s e
      (fun a b c d g h => hcl a b c d g (by rw [h])) (fun a b c h => hf a b c (by rw [h])))
      fun _ => trivial

end AskAllSec


section NoOrphanFrame

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec)

/-- The `done` values and the keys of the sessions persist from `s` to `s'`. -/
def KeepsKeyed (s s' : KRSt W Tr VK SK Sec) : Prop :=
  (∀ z d, s.done z = some d → s'.done z = some d) ∧
    ∀ z kk, keyOf s.st z = some kk → keyOf s'.st z = some kk

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] in
theorem keepsKeyed_of_tame {s s' : KRSt W Tr VK SK Sec} (h : Tame s s') : KeepsKeyed s s' :=
  ⟨fun z d hd => by rw [h.done]; exact hd,
    fun z kk hk => by simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, h.recs]; exact hk⟩

omit [DecidableEq W] [DecidableEq Hs] in
/-- **The activations other than the completing ones keep the completed sessions.** -/
theorem allRet_kAdv_keeps (a0 : Tr) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec)
    (hcl : ∀ sid pid Y sg sf, e ≠ .cliRecv sid pid Y sg sf)
    (hf : ∀ sid pid cfin, e ≠ .srvFin sid pid cfin) :
    AllRet (fun r => KeepsKeyed s r.1) (kAdv (Hs := Hs) A a0 true s e) := by
  by_cases hc : ∃ pid, e = .corrupt pid
  · obtain ⟨pid, rfl⟩ := hc
    by_cases hp : kPending s pid = true
    · simp only [kAdv, hp, ↓reduceIte]
      exact ⟨fun _ _ h => h, fun _ _ h => h⟩
    · have hp' : kPending s pid = false := by simpa using hp
      exact allOK_mono' _ _ _ _ (kCorrupt_out A a0 true s pid hp') fun r hr =>
        ⟨fun z d hd => by rw [hr.done]; exact hd,
          fun z kk hk => by simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hr.recs]; exact hk⟩
  by_cases hs : ∃ sid pid X, e = .srvRecv sid pid X
  · obtain ⟨sid, pid, X, rfl⟩ := hs
    exact allOK_mono' _ _ _ _ (kSrvRecv_out A a0 s (sid, pid) X) fun r hr =>
      keepsKeyed_of_tame hr.tame
  push Not at hc hs
  exact allOK_mono' _ _ _ _ (kAdv_rest A a0 true s e hc hs hcl hf) fun r hr =>
    keepsKeyed_of_tame hr.1.toTame

omit [DecidableEq W] [DecidableEq Hs] in
theorem allRet_hsStep_keeps (a0 : Tr) (s : KRSt W Tr VK SK Sec) (e : TOEv W Tr Sig Sec)
    (hcl : ∀ sid pid Y sg sf, e ≠ .inr (.cliRecv sid pid Y sg sf))
    (hf : ∀ sid pid cfin, e ≠ .inr (.srvFin sid pid cfin)) :
    AllRet (fun r => KeepsKeyed s r.1) (hsStep (Hs := Hs) A a0 true s e) := by
  rcases e with h | e
  · cases h with
    | newSession sid pid peer role =>
      change KeepsKeyed s (kHon s (.newSession sid pid peer role)).2
      simp only [kHon]
      split_ifs with hn
      · refine ⟨fun _ _ h => h, fun z kk hk => ?_⟩
        rw [keyOf_addSession_ne s.st (sid, pid) z peer role (Option.isNone_iff_eq_none.mp hn)]
        exact hk
      · exact ⟨fun _ _ h => h, fun _ _ h => h⟩
    | getKey sid pid => exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  · exact allOK_bind _ _ _ _ _ (allRet_kAdv_keeps A a0 s e
      (fun a b c d g h => hcl a b c d g (by rw [h])) (fun a b c h => hf a b c (by rw [h])))
      fun a ha => ha

variable [Fintype Sec] [Nonempty Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **`NoOrphan` over the events other than the completing ones**: these events ask no extract
or expand step of an application name, so the tables of the application names are unchanged;
an ended latch stays ended, recorded keys stay recorded, and the completed sessions keep their
`done` values and keys. -/
theorem noOrphan_frame (a0 a1 : Tr)
    (σ : KRSt W Tr VK SK Sec × (ksCopy π).State)
    (hS : SplitInv (tlsInst π) appKeyNames σ.2) (hJ : NoOrphan A π a1 σ)
    (e : TOEv W Tr Sig Sec)
    (hcl : ∀ sid pid Y sg sf, e ≠ .inr (.cliRecv sid pid Y sg sf))
    (hf : ∀ sid pid cfin, e ≠ .inr (.srvFin sid pid cfin)) :
    ∀ x ∈ (OstOver A a0 (ksCopy π) true () σ e).support, NoOrphan A π a1 x.2 := by
  intro x hx
  unfold OstOver at hx
  rw [PMF.mem_support_map_iff] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  have hAsk := askAll_hsStep (Hs := Hs) A a0 true σ.1 e hcl hf
  have hT : ∀ m ∈ appKeyNames,
      (w.2.2.2.2 (.key m)).2.tab = (σ.2.2.2.2 (.key m)).2.tab := fun m hm =>
    run_inv_usesOnce _ (nuL m) (fun s => (s.2.2.2 (.key m)).2.tab = (σ.2.2.2.2 (.key m)).2.tab)
      (fun s q hq hs z hz => (ksCopy_tab_off π m hm s q hq z hz).trans hs) _
      ((hAsk.mono (fun q hq => hq m hm)).usesOnce A (nuL m)) σ.2 rfl w hw
  have hL : σ.2.2.2.1.isSome = true → w.2.2.2.1.isSome = true := fun h =>
    OracleAdv.run_support_inv _ (fun s => s.2.2.1.isSome = true)
      (fun s d x hs hx => ksCopy_latch_mono π s d hs x hx) _ σ.2 h w hw
  have hP : KCtx π (fun g k => TabKey π σ.2 g k) w.2 :=
    OracleAdv.run_support_inv _ (KCtx π (fun g k => TabKey π σ.2 g k))
      (fun s d x hs hx => KCtx.step π (splitFacts π) hs hx) _ σ.2 ⟨hS, fun _ _ h => h⟩ w hw
  have hH : KeepsKeyed σ.1 w.1.1 :=
    support_run_toAdv A _ _ _ (allRet_hsStep_keeps A a0 σ.1 e hcl hf) σ.2 w hw
  intro g kb hg hk
  have hk0 : tabOf π σ.2 g = some kb := by
    have := congrFun (hT g.name hg) g
    change (w.2.2.2.2 (.key g.name)).2.tab g = some kb at hk
    change (σ.2.2.2.2 (.key g.name)).2.tab g = some kb
    rw [← this]
    exact hk
  rcases hJ g kb hg hk0 with h | h | ⟨z, d, kk, hd, hkk, ha⟩
  · exact Or.inl (hL h)
  · exact Or.inr (Or.inl (h.persist hP.2))
  · refine Or.inr (Or.inr ⟨z, d, kk, hH.1 z d hd, hH.2 z kk hkk, ?_⟩)
    rcases ha with h | h | h | ⟨cf, hc, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨cf, hc.persist hP.2, h⟩))

end NoOrphanFrame


section NoOrphanBound

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The bound with the invariant `NoOrphan`**: `splitGapKS_le_of_tab` at `J` the absence of
orphan application handles on the left. `noOrphan_init` and
`noOrphan_frame` discharge the initial state and the events other than `cliRecv` and `srvFin`;
at these two events the table statements and `NoOrphan` after the step remain. -/
theorem splitGapKS_le_of_noOrphan (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (hExp : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) kf y x q) ∨
          ((σ.1.done x = none → (r.1.1.done x).isSome →
              ∀ d kL kR, r.1.1.done x = some d →
                KeysAt4 A (sodhOf G π0) (sodhOf G π0).F.a0 d kL r.2 →
                KeysAt4 A (sodhOf G π0) (sodhOf G π0).F.a0 d kR q.2 → kL = kR) ∧
            NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 (r.1.1, r.2)))
    (hFresh : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          ((σ.1.done x = none → (r.1.1.done x).isSome →
              ∀ d kL kR rr r', y.1.1.st.recs x = some rr → y.2.recs x = some r' →
                RecLink rr r' → r.1.1.done x = some d → keyOf r.1.1.st x = some kL →
                keyOf q.1.1.st x = some kR →
                kL = if (q.1.1.done (x.1, rr.peer)).all (· = d) then newKeyVal y.2 x r' kR w
                  else w) ∧
            NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 (r.1.1, r.2)))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds :=
  splitGapKS_le_of_tab A G π0 hT hu
    (fun σ _ => NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ)
    (noOrphan_init A (sodhOf G π0) _)
    (fun σ _ e hR hJ hcl hf x _ _ _ _ _ =>
      noOrphan_frame A (sodhOf G π0) _ _ σ hR.tabL.1 hJ e hcl hf x ‹_›)
    hExp hFresh Z

end NoOrphanBound


section TabRelTRT

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [Fintype Sec] [Nonempty Sec] in
/-- **The tables of `TRT`-related states**: the same handles with the same honesty, equal
dishonest values, and equal entries outside the application names. -/
theorem trt_tabOf {g g' : (ksCopy π).State} (hg : TRT π g g') (h : KHd W Tr) :
    (tabOf π g' h).map Prod.snd = (tabOf π g h).map Prod.snd ∧
      (∀ k, tabOf π g h = some (k, false) → tabOf π g' h = some (k, false)) ∧
      (h.name ∉ appKeyNames → tabOf π g' h = tabOf π g h) := by
  have := hg.2.2.2 (.key h.name)
  dsimp only [TRIc] at this
  split_ifs at this with hm
  · exact ⟨this.2.hon h, this.2.dis h, fun hn => absurd hm hn⟩
  · have e : tabOf π g' h = tabOf π g h := by
      change (g'.2.2.2 (.key h.name)).2.tab h = (g.2.2.2 (.key h.name)).2.tab h
      rw [this]
    exact ⟨by rw [e], fun k hk => by rw [e]; exact hk, fun _ => e⟩

/-- A key recorded on both sides of `TRT` is one key when it is dishonest on the left. -/
theorem tabKey_eq_of_trt {g g' : (ksCopy π).State} (hg : TRT π g g') {h : KHd W Tr} {k k' : Sec}
    (h1 : TabKey π g h k) (h2 : TabKey π g' h k') (hH : tabOf π g h = some (k, true) → k = k') :
    k = k' := by
  obtain ⟨b, hb⟩ := h1
  cases b
  · exact TabKey.unique π ⟨false, (trt_tabOf π hg h).2.1 k hb⟩ h2
  · exact hH hb

omit [Fintype Sec] [Nonempty Sec] in
/-- The client Finished value of `ChtAt` passes along `TRT`: the handle of CHT is no
application handle. -/
theorem chtAt_of_trt {g g' : (ksCopy π).State} (hg : TRT π g g') {d : KHd W Tr × Tr} {cf : Sec}
    (h : ChtAt A π g d cf) : ChtAt A π g' d cf := by
  obtain ⟨t1, vk, sg, sf, cht, e1, ⟨b, hb⟩, e3⟩ := h
  refine ⟨t1, vk, sg, sf, cht, e1, ⟨b, ?_⟩, e3⟩
  rw [(trt_tabOf π hg _).2.2 (by simp [appKeyNames, GH.name])]
  exact hb

/-- **The keys of a completion on the two sides of `TRT`** are equal when every honest entry of
the left table at the handles of the completion has the same value on the right: the dishonest
entries agree by `TRT`, and the RM handle is one handle by `ChtAt.unique`. -/
theorem keysAt4_eq_of_trt (hT : TLSSquareGDH.TrInj A.toTrOps) {a0 : Tr}
    {g g' : (ksCopy π).State} (hg : TRT π g g') {d : KHd W Tr × Tr}
    (hH : ∀ h k, AppHdlOf A π g a0 d h → tabOf π g h = some (k, true) → TabKey π g' h k)
    {kL kR : TKey Sec} (h1 : KeysAt4 A π a0 d kL g) (h2 : KeysAt4 A π a0 d kR g') : kL = kR := by
  obtain ⟨⟨c1, c2, c3⟩, cf, hc, c4⟩ := h1
  obtain ⟨⟨e1, e2, e3⟩, cf', hc', e4⟩ := h2
  have hcf : cf = cf' := ChtAt.unique hT (chtAt_of_trt A π hg hc) hc'
  rw [← hcf] at e4
  have p : ∀ h k k', AppHdlOf A π g a0 d h → TabKey π g h k → TabKey π g' h k' → k = k' :=
    fun h k k' ha hk hk' =>
      tabKey_eq_of_trt π hg hk hk' fun hb => TabKey.unique π (hH h k ha hb) hk'
  obtain ⟨k1, k2, k3, k4⟩ := kL
  obtain ⟨l1, l2, l3, l4⟩ := kR
  simp only at c1 c2 c3 c4 e1 e2 e3 e4
  rw [p _ _ _ (Or.inl rfl) c1 e1, p _ _ _ (Or.inr (Or.inl rfl)) c2 e2,
    p _ _ _ (Or.inr (Or.inr (Or.inl rfl))) c3 e3,
    p _ _ _ (Or.inr (Or.inr (Or.inr ⟨cf, hc, rfl⟩))) c4 e4]

end TabRelTRT


section PatchValGen

/-- **A registration of the split key package** changes the table only at its handle, and only
when the handle has no entry. -/
theorem splitStep_set_tab {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L]
    [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]
    (u₁ u₂ : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool) (evl : Bool)
    (p : CatCrypt.Crypto.TLS.KeySchedule.Pat) (σ : KPSt N L SH W A Hs Sec) (h' : GH N SH A)
    (hon : Bool) (k : Sec)
    (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hz : z ∈ (splitStep (SQ := SQ) u₁ u₂ f dom evl p σ (.set h' hon k)).support) :
    (∀ h, h ≠ h' → z.2.tab h = σ.tab h) ∧ (σ.tab h' ≠ none → z.2.tab h' = σ.tab h') := by
  simp only [splitStep, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
  obtain ⟨v', -, r, hr, rfl⟩ := hz
  have hc := keyStep_cases u₁ f dom true evl p σ _ r hr
  have hr1 : ∀ h, h ≠ h' → r.2.tab h = σ.tab h := by
    intro h hh
    rcases hc with ⟨ht, -⟩ | ⟨h0, hon0, k0, k', he, -, -, ht, -, -⟩
    · rw [ht]
    · obtain ⟨rfl, -, -⟩ := CQ.set.inj he
      rw [ht, Function.update_of_ne hh]
  refine ⟨fun h hh => ?_, fun hn => ?_⟩
  · split_ifs
    · simp only [reTab, Function.update_of_ne hh]
      exact hr1 h hh
    · exact hr1 h hh
  · have hn' : (σ.tab h').isNone = false := by
      cases hh : σ.tab h' with
      | none => exact absurd hh hn
      | some _ => rfl
    simp only [hn', Bool.false_eq_true, ↓reduceIte]
    rcases hc with ⟨ht, -⟩ | ⟨h0, hon0, k0, k', he, h00, -, -, -, -⟩
    · rw [ht]
    · obtain ⟨rfl, -, -⟩ := CQ.set.inj he
      exact absurd h00 hn

end PatchValGen


section PatchVal

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A registration at the coordinate of a name** changes its table only at the registered
handle, and only when that handle has no entry. -/
theorem isumOracle_set_tab (m : KSName) (s : isumState (KCmp π)) (h' : KHd W Tr) (hon : Bool)
    (k0 : Sec) :
    ∀ z ∈ (isumOracle (KCmp π) s ⟨.key m, .set h' hon k0⟩).support,
      (∀ h, h ≠ h' → (z.2 (.key m)).2.tab h = (s (.key m)).2.tab h) ∧
        ((s (.key m)).2.tab h' ≠ none → (z.2 (.key m)).2.tab h' = (s (.key m)).2.tab h') := by
  intro z hz
  rw [isumOracle, PMF.mem_support_map_iff] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  simp only [Function.update_self]
  rw [lazyStep, PMF.mem_support_bind_iff] at hr
  obtain ⟨k, -, hr⟩ := hr
  rw [PMF.mem_support_map_iff] at hr
  obtain ⟨r', hr', rfl⟩ := hr
  simp only [KCmp, compF, kpF] at hr'
  split_ifs at hr' with hsp
  · exact splitStep_set_tab _ _ _ _ _ _ _ _ _ _ _ hr'
  · rcases keyStep_cases _ _ _ _ _ _ _ _ _ hr' with
      ⟨ht, -⟩ | ⟨h0, hon0, k1, k', he, h00, -, ht, -, -⟩
    · exact ⟨fun h _ => by rw [ht], fun _ => by rw [ht]⟩
    · obtain ⟨rfl, -, -⟩ := CQ.set.inj he
      exact ⟨fun h hh => by rw [ht, Function.update_of_ne hh], fun hn => absurd h00 hn⟩

/-- **One step of the oracle with fixed table values** keeps the entries of the table of an
application name, and a new honest entry at a name with a fixed value holds that value. -/
theorem ovI_patch_step (p : KSName → Option Sec) (m : KSName) (s : isumState (KCmp π))
    (d : KQ W Tr Hs Sec) :
    ∀ z ∈ (ovI π p s d).support, ∀ h,
      (∀ x, (s (.key m)).2.tab h = some x → (z.2 (.key m)).2.tab h = some x) ∧
      (∀ v k, p m = some v → (s (.key m)).2.tab h = none →
        (z.2 (.key m)).2.tab h = some (k, true) → k = v) := by
  intro z hz h
  have hoff : nuI m d = false → (z.2 (.key m)).2.tab = (s (.key m)).2.tab := by
    intro hd
    rcases d with ⟨i, c⟩
    rcases i with _ | n | n <;> cases c <;>
      first
      | exact isumOracle_tab_off π m s _ hd z hz
      | skip
    all_goals
      rename_i h₁ hon₁ k₁
      simp only [ovI] at hz
      split at hz
      · rw [PMF.mem_support_map_iff] at hz
        obtain ⟨x, hx, rfl⟩ := hz
        have hn : n ≠ m := by simpa [nuI] using hd
        have hne : (Ix.key m : Ix KSName) ≠ Ix.key n := fun e => hn (Ix.key.inj e).symm
        exact (congrArg (fun y => y.2.tab) (Function.update_of_ne hne _ x.2)).trans
          (isumOracle_tab_off π m s _ hd x hx)
      · exact isumOracle_tab_off π m s _ hd z hz
  by_cases hd : nuI m d = false
  · have e := hoff hd
    refine ⟨fun x hx => by rw [e]; exact hx, fun v k _ hn hk => ?_⟩
    rw [e, hn] at hk
    exact absurd hk (by simp)
  have hd' : ∃ h' hon k0, d = ⟨.key m, .set h' hon k0⟩ := by
    rcases d with ⟨i, c⟩
    rcases i with _ | n | n <;> cases c <;> simp [nuI] at hd
    subst hd
    exact ⟨_, _, _, rfl⟩
  obtain ⟨h', hon, k0, rfl⟩ := hd'
  simp only [ovI] at hz
  split at hz
  · rename_i v hpv
    rw [PMF.mem_support_map_iff] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨h1, h2⟩ := isumOracle_set_tab π m s h' hon k0 x hx
    simp only [Function.update_self]
    by_cases hh : h = h'
    · subst hh
      by_cases hn : (s (.key m)).2.tab h = none
      · simp only [hn, Option.isNone_none, ↓reduceIte, reTab, Function.update_self]
        refine ⟨fun x hx => by simp at hx, fun v' k hv _ hk => ?_⟩
        rw [hpv] at hv
        cases hv
        cases hX : (x.2 (.key m)).2.tab h with
        | none => rw [hX] at hk; exact absurd hk (by simp)
        | some y =>
          rw [hX] at hk
          simp only [Option.map_some] at hk
          split_ifs at hk <;> simp_all
      · have hns : ((s (.key m)).2.tab h).isNone = false := by
          cases e : (s (.key m)).2.tab h with
          | none => exact absurd e hn
          | some _ => rfl
        simp only [hns, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun y hy => by rw [h2 hn]; exact hy, fun _ _ _ h0 => absurd h0 hn⟩
    · have e1 : ∀ X : KPSt KSName String (ℕ × W) W Tr Hs Sec,
          (if ((s (.key m)).2.tab h').isNone then reTab h' v X else X).tab h = X.tab h := by
        intro X
        split_ifs
        · simp only [reTab, Function.update_of_ne hh]
        · rfl
      rw [e1, h1 h hh]
      exact ⟨fun y hy => hy, fun _ _ _ hn hk => by rw [hn] at hk; exact absurd hk (by simp)⟩
  · rename_i hpn
    obtain ⟨h1, h2⟩ := isumOracle_set_tab π m s h' hon k0 z hz
    refine ⟨fun y hy => ?_, fun v _ hv => absurd hv (by simp [hpn])⟩
    by_cases hh : h = h'
    · subst hh
      rw [h2 (by simp [hy])]
      exact hy
    · rw [h1 h hh]
      exact hy

end PatchVal


section PatchRun

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The patched values of a run**: in a run against the oracle with fixed table values `p`,
a handle with no entry at the start that holds an honest entry at the end holds the fixed value
of its name. -/
theorem run_ovTop_patch (p : KSName → Option Sec) {β : Type}
    (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) β) (s0 : (ksCopy π).State) :
    ∀ z ∈ (OracleAdv.run (ovTop π p) P s0).support, ∀ g k v, p g.name = some v →
      tabOf π s0 g = none → tabOf π z.2 g = some (k, true) → k = v := by
  let M' : isumState (KCmp π) → Prop := fun is => ∀ g k v, p g.name = some v →
    tabOf π s0 g = none → (is (.key g.name)).2.tab g = some (k, true) → k = v
  have h0 : ∀ (s : isumState (KCmp π)) (d : KQ W Tr Hs Sec), (fun _ => false) d = false →
      M' s → ∀ z ∈ (ovI π p s d).support, M' z.2 := by
    intro s d _ hs z hz g k v hv hn hk
    obtain ⟨hst, hnew⟩ := ovI_patch_step π p g.name s d z hz g
    cases e : (s (.key g.name)).2.tab g with
    | none => exact hnew v k hv e hk
    | some x =>
      rw [hst x e] at hk
      rw [hk] at e
      exact hs g k v hv hn e
  have h1 := simOracle_inv_usesOnce
    (CatCrypt.GameLang.latchProt (Q := KQ W Tr Hs Sec) endA deadA).impl
    (ovI π p) (fun _ => false) (fun _ => false) M' (fun u q => usesOnce_false _) h0
  have h2 := simOracle_inv_usesOnce (layer (tlsInst π) allN).impl _ (fun _ => false)
    (fun _ => false) (fun s : Option Bool × isumState (KCmp π) => M' s.2)
    (fun u q => usesOnce_false _) h1
  have h3 := simOracle_inv_usesOnce (outL (tlsInst π)).impl _ (fun _ => false) (fun _ => false)
    (fun s : Unit × (Option Bool × isumState (KCmp π)) => M' s.2.2)
    (fun u q => usesOnce_false _) h2
  intro z hz
  refine OracleAdv.run_support_inv (ovTop π p) (fun s => M' s.2.2.2)
    (fun s d x hs hx => h3 s d rfl hs x hx) P s0 ?_ z hz
  intro g k v _ hn hk
  change tabOf π s0 g = some (k, true) at hk
  rw [hn] at hk
  exact absurd hk (by simp)

/-- **New honest handles agree**: two runs with the same fixed values from `TRT`-related
states that end in `TRT`-related states hold the same key at a handle of a name with a fixed
value that has no entry at the start and an honest entry at the end. -/
theorem patch_new_agree (p : KSName → Option Sec) {g0 g0' g g' : (ksCopy π).State}
    (hL : ∀ h k v, p h.name = some v → tabOf π g0 h = none → tabOf π g h = some (k, true) →
      k = v)
    (hR : ∀ h k v, p h.name = some v → tabOf π g0' h = none → tabOf π g' h = some (k, true) →
      k = v)
    (h0 : TRT π g0 g0') (h1 : TRT π g g') (h : KHd W Tr) (k v : Sec) (hv : p h.name = some v)
    (hn : tabOf π g0 h = none) (hk : tabOf π g h = some (k, true)) : TabKey π g' h k := by
  have e1 := (trt_tabOf π h1 h).1
  rw [hk] at e1
  have e0 := (trt_tabOf π h0 h).1
  rw [hn] at e0
  have hn' : tabOf π g0' h = none := by
    cases e : tabOf π g0' h with
    | none => rfl
    | some _ => rw [e] at e0; exact absurd e0 (by simp)
  cases e : tabOf π g' h with
  | none => rw [e] at e1; exact absurd e1 (by simp)
  | some y =>
    rw [e] at e1
    obtain ⟨k', b⟩ := y
    simp only [Option.map_some, Option.some.injEq] at e1
    subst e1
    refine ⟨true, ?_⟩
    rw [e, hL h k v hv hn hk, ← hR h k' v hv hn' e]

end PatchRun


section ExposedOld

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)

omit [Fintype Sec] [Nonempty Sec] in
/-- The handles of the application keys of a completion are at application names, all of which
have a fixed value under `pOf w`. -/
theorem appHdlOf_pOf (π : Par (ℕ × W) Unit W W Tr Hs Sec) {st : (ksCopy π).State} {a0 : Tr}
    {d : KHd W Tr × Tr} {h : KHd W Tr} (ha : AppHdlOf A π st a0 d h) (w : TKey Sec) :
    ∃ v, pOf w h.name = some v := by
  rcases ha with rfl | rfl | rfl | ⟨cf, -, rfl⟩ <;> simp [appHdl, pOf, GH.name]

/-- **The exposed table clause from the old handles**: for two runs with the fixed values `pOf w`
from `TRT`-related states that end in `TRT`-related states, the keys of a completion agree
on the two sides when the honest left entries at its handles that were present at the start
agree on the right. The new handles hold `pOf w` on both sides by `run_ovTop_patch`. -/
theorem keysAt4_eq_of_old (π : Par (ℕ × W) Unit W W Tr Hs Sec)
    (hT : TLSSquareGDH.TrInj A.toTrOps) (a0 : Tr) (w : TKey Sec) {β β' : Type}
    (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) β)
    (P' : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) β') (s0 s0' : (ksCopy π).State)
    (h0 : TRT π s0 s0') (r : β × (ksCopy π).State) (q : β' × (ksCopy π).State)
    (hr : r ∈ (OracleAdv.run (ovTop π (pOf w)) P s0).support)
    (hq : q ∈ (OracleAdv.run (ovTop π (pOf w)) P' s0').support) (hg : TRT π r.2 q.2)
    (d : KHd W Tr × Tr)
    (hOld : ∀ h k, AppHdlOf A π r.2 a0 d h → tabOf π s0 h ≠ none →
      tabOf π r.2 h = some (k, true) → TabKey π q.2 h k)
    (kL kR : TKey Sec) (h1 : KeysAt4 A π a0 d kL r.2) (h2 : KeysAt4 A π a0 d kR q.2) :
    kL = kR := by
  refine keysAt4_eq_of_trt A π hT hg (fun h k ha hk => ?_) h1 h2
  by_cases hn : tabOf π s0 h = none
  · obtain ⟨v, hv⟩ := appHdlOf_pOf A π ha w
    exact patch_new_agree π (pOf w) (run_ovTop_patch π (pOf w) P s0 r hr)
      (run_ovTop_patch π (pOf w) P' s0' q hq) h0 hg h k v hv hn hk
  · exact hOld h k ha hn hk

end ExposedOld


section NoOrphanBoundOld

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The bound with the invariant `NoOrphan`, exposed case at the old handles**: as
`splitGapKS_le_of_noOrphan`, where the exposed table clause is required only at the honest
entries of the handles of a completion that were present before the step; the new handles hold
the fixed values `pOf w` on both sides (`keysAt4_eq_of_old`). -/
theorem splitGapKS_le_of_noOrphan_old (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (hExp : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) kf y x q) ∨
          ((σ.1.done x = none → (r.1.1.done x).isSome →
              ∀ d, r.1.1.done x = some d → ∀ h k,
                AppHdlOf A (sodhOf G π0) r.2 (sodhOf G π0).F.a0 d h →
                tabOf (sodhOf G π0) σ.2 h ≠ none → tabOf (sodhOf G π0) r.2 h = some (k, true) →
                TabKey (sodhOf G π0) q.2 h k) ∧
            NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 (r.1.1, r.2)))
    (hFresh : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          ((σ.1.done x = none → (r.1.1.done x).isSome →
              ∀ d kL kR rr r', y.1.1.st.recs x = some rr → y.2.recs x = some r' →
                RecLink rr r' → r.1.1.done x = some d → keyOf r.1.1.st x = some kL →
                keyOf q.1.1.st x = some kR →
                kL = if (q.1.1.done (x.1, rr.peer)).all (· = d) then newKeyVal y.2 x r' kR w
                  else w) ∧
            NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 (r.1.1, r.2)))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  refine splitGapKS_le_of_noOrphan A G π0 hT hu ?_ hFresh Z
  intro σ y e x hR hJ he hx w kf r q hr hq hs ho hg
  rcases hExp σ y e x hR hJ he hx w kf r q hr hq hs ho hg with hc | ⟨hk, hj⟩
  · exact Or.inl hc
  · exact Or.inr ⟨fun h0 h1 d kL kR hdx hL hR' =>
      keysAt4_eq_of_old A (sodhOf G π0) hT _ w _ _ σ.2 y.1.2.1.2 hR.game r q hr hq hg d
        (hk h0 h1 d hdx) kL kR hL hR', hj⟩

end NoOrphanBoundOld


section OldKeyed

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)

/-- **The handles of a completion carry its keys on both sides of `TRT`**: at a handle of the
application keys of `d`, two states with the keys `kk` of `d` hold the same key. -/
theorem keysAt4_appHdl (π : Par (ℕ × W) Unit W W Tr Hs Sec) (hT : TLSSquareGDH.TrInj A.toTrOps)
    {a0 : Tr} {st st' : (ksCopy π).State} (hg : TRT π st st') {d : KHd W Tr × Tr}
    {kk : TKey Sec} (h1 : KeysAt4 A π a0 d kk st) (h2 : KeysAt4 A π a0 d kk st')
    {h : KHd W Tr} (ha : AppHdlOf A π st a0 d h) : ∃ c, TabKey π st h c ∧ TabKey π st' h c := by
  obtain ⟨⟨c1, c2, c3⟩, cf, hc, c4⟩ := h1
  obtain ⟨⟨e1, e2, e3⟩, cf', hc', e4⟩ := h2
  rcases ha with rfl | rfl | rfl | ⟨cf0, hc0, rfl⟩
  · exact ⟨_, c1, e1⟩
  · exact ⟨_, c2, e2⟩
  · exact ⟨_, c3, e3⟩
  · have u1 : cf0 = cf := ChtAt.unique hT hc0 hc
    have u2 : cf0 = cf' := ChtAt.unique hT (chtAt_of_trt A π hg hc0) hc'
    subst u1
    subst u2
    exact ⟨_, c4, e4⟩

/-- **Recorded keys persist along a run with fixed table values.** -/
theorem run_tabKey_persist (π : Par (ℕ × W) Unit W W Tr Hs Sec) (hu : ∀ v, v ∈ π.u.support)
    (w : TKey Sec) {β : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) β)
    (s : (ksCopy π).State) (hs : SplitInv (tlsInst π) appKeyNames s)
    (z : β × (ksCopy π).State) (hz : z ∈ (OracleAdv.run (ovTop π (pOf w)) P s).support) :
    ∀ g k, TabKey π s g k → TabKey π z.2 g k :=
  (OracleAdv.run_support_inv _ (KCtx π (fun g k => TabKey π s g k))
    (fun _ _ _ hs hx => KCtx.step π (splitFacts π) hs hx) P s ⟨hs, fun _ _ h => h⟩ z
    (run_ovTop_pOf_support π hu w P s hz)).2

variable {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **An old handle of a keyed session agrees on the two sides** when the simulator holds the
same key for that session as the real handshake: the left table holds the component of the key
at the handle by `AppTab4` on the left, the right table by `AppTab4` on the right, and both
persist along the two runs. -/
theorem old_keyed_agree (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    {σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State}
    {y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)} (hR : KRel A G π0 σ y)
    (w : TKey Sec) {β β' : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) β)
    (P' : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) β')
    (r : β × (ksCopy (sodhOf G π0)).State) (q : β' × (ksCopy (sodhOf G π0)).State)
    (hr : r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w)) P σ.2).support)
    (hq : q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w)) P' y.1.2.1.2).support)
    {z : Inst} {d' : KHd W Tr × Tr} {kk : TKey Sec} {h : KHd W Tr} {k : Sec}
    (hd : σ.1.done z = some d') (hkk : keyOf σ.1.st z = some kk)
    (hkR : keyOf y.1.1.st z = some kk)
    (ha : AppHdlOf A (sodhOf G π0) σ.2 (sodhOf G π0).F.a0 d' h)
    (hk : tabOf (sodhOf G π0) r.2 h = some (k, true)) : TabKey (sodhOf G π0) q.2 h k := by
  have hu' : ∀ v, v ∈ (sodhOf G π0).u.support := fun v => by rw [hu]; simp
  have hdR : y.1.1.done z = some d' := by
    have e : y.1.1.done = σ.1.done := by simpa using hR.hs.done
    rw [e]
    exact hd
  obtain ⟨c, hc1, hc2⟩ := keysAt4_appHdl A (sodhOf G π0) hT hR.game
    (hR.tabL.2.1 z d' kk hd hkk) (hR.tabR.2.1 z d' kk hdR hkR) ha
  have hc1' := run_tabKey_persist (sodhOf G π0) hu' w P σ.2 hR.tabL.1 r hr h c hc1
  have hc2' := run_tabKey_persist (sodhOf G π0) hu' w P' y.1.2.1.2 hR.tabR.1 q hq h c hc2
  rw [TabKey.unique (sodhOf G π0) ⟨true, hk⟩ hc1']
  exact hc2'

end OldKeyed


section NoOrphanLink

/-- The handles of the application keys of a completion are at application names. -/
theorem appHdlOf_name {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr]
    [DecidableEq Hs] [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec)
    (π : Par (ℕ × W) Unit W W Tr Hs Sec) {st : (ksCopy π).State} {a0 : Tr}
    {d : KHd W Tr × Tr} {h : KHd W Tr} (ha : AppHdlOf A π st a0 d h) :
    h.name ∈ appKeyNames := by
  rcases ha with rfl | rfl | rfl | ⟨cf, -, rfl⟩ <;> simp [appHdl, appKeyNames, GH.name]

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The bound with the invariant `NoOrphan`, exposed case in terms of the handshake
states**: as `splitGapKS_le_of_noOrphan_old`, where the clause at the old handles of the
completion `d` of `x` is replaced by three statements: the latch of the copy has not ended, no
handle of `d` is dead before the step, and a session `z` that completed with a key `kk` at a
handle shared with `d` holds the same key `kk` in the simulated handshake. -/
theorem splitGapKS_le_of_noOrphan_link (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (hExp : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) kf y x q) ∨
          ((σ.1.done x = none → ∀ d, r.1.1.done x = some d →
              σ.2.2.2.1.isSome = false ∧
              (∀ h, AppHdlOf A (sodhOf G π0) r.2 (sodhOf G π0).F.a0 d h →
                ¬ DeadAt A (sodhOf G π0) (sodhOf G π0).F.a0 σ.2 h) ∧
              ∀ z d' kk h, σ.1.done z = some d' → keyOf σ.1.st z = some kk →
                AppHdlOf A (sodhOf G π0) σ.2 (sodhOf G π0).F.a0 d' h →
                AppHdlOf A (sodhOf G π0) r.2 (sodhOf G π0).F.a0 d h →
                keyOf y.1.1.st z = some kk) ∧
            NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 (r.1.1, r.2)))
    (hFresh : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          ((σ.1.done x = none → (r.1.1.done x).isSome →
              ∀ d kL kR rr r', y.1.1.st.recs x = some rr → y.2.recs x = some r' →
                RecLink rr r' → r.1.1.done x = some d → keyOf r.1.1.st x = some kL →
                keyOf q.1.1.st x = some kR →
                kL = if (q.1.1.done (x.1, rr.peer)).all (· = d) then newKeyVal y.2 x r' kR w
                  else w) ∧
            NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 (r.1.1, r.2)))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  refine splitGapKS_le_of_noOrphan_old A G π0 hT hu ?_ hFresh Z
  intro σ y e x hR hJ he hx w kf r q hr hq hs ho hg
  rcases hExp σ y e x hR hJ he hx w kf r q hr hq hs ho hg with hc | ⟨hk, hj⟩
  · exact Or.inl hc
  refine Or.inr ⟨fun h0 _ d hd h k ha hn hkt => ?_, hj⟩
  obtain ⟨hl, hdead, hlink⟩ := hk h0 d hd
  obtain ⟨kb, hkb⟩ := Option.ne_none_iff_exists'.mp hn
  rcases hJ h kb (appHdlOf_name A _ ha) hkb with hl' | hdd | ⟨z, d', kk, hz, hkk, ha'⟩
  · rw [hl] at hl'
    exact absurd hl' (by simp)
  · exact absurd hdd (hdead h ha)
  · exact old_keyed_agree A G π0 hT hu hR w _ _ r q hr hq hz hkk (hlink z d' kk h hz hkk ha' ha)
      ha' hkt

end NoOrphanLink


section DeadLatch

variable {N L SH SQ SA W A Hs Sec : Type}

/-- An answer of an ended game or a refusal. -/
def DeadAns (a : HA N SH SA A Hs Sec) : Prop := a.2 = .refuse ∨ a.2 = .abort ∨ a.2 = .win

/-- A program of a layer that ends at once with a refusal, or whose first query ends it with its
answer when that answer is dead. -/
def DeadFirst (P : Pg N L SH SQ SA W A Hs Sec) : Prop :=
  (∃ a, DeadAns a ∧ P = .ret ((), a)) ∨
    ∃ q k, P = .query q k ∧ ∀ a, DeadAns a → k a = .ret ((), a)

theorem deadFirst_refuse : DeadFirst (refuse : Pg N L SH SQ SA W A Hs Sec) :=
  Or.inl ⟨_, Or.inl rfl, rfl⟩

theorem deadFirst_fwd (q : HQ N L SH SQ W A Hs Sec) :
    DeadFirst (fwd q : Pg N L SH SQ SA W A Hs Sec) :=
  Or.inr ⟨q, _, rfl, fun _ _ => rfl⟩

theorem deadFirst_hasK (h : GH N SH A) (k : Pg N L SH SQ SA W A Hs Sec) : DeadFirst (hasK h k) := by
  refine Or.inr ⟨_, _, rfl, fun a ha => ?_⟩
  rcases ha with e | e | e <;> simp [e]

theorem deadFirst_getK (h : GH N SH A) (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) :
    DeadFirst (getK h k) := by
  refine Or.inr ⟨_, _, rfl, fun a ha => ?_⟩
  rcases ha with e | e | e <;> simp [e]

theorem deadFirst_evalK (h : GH N SH A) (x : DIn L W Hs)
    (k : Sec → Bool → Pg N L SH SQ SA W A Hs Sec) : DeadFirst (evalK h x k) := by
  refine Or.inr ⟨_, _, rfl, fun a ha => ?_⟩
  rcases ha with e | e | e <;> simp [e]

variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec]

theorem deadFirst_doXtr (I : KDInst N L SH SQ SA W A Hs Sec) (n : N) (h₁ h₂ : GH N SH A) :
    DeadFirst (doXtr I n h₁ h₂) := by
  unfold doXtr
  split
  · split_ifs
    · exact deadFirst_evalK _ _ _
    · exact deadFirst_refuse
  · split_ifs
    · exact deadFirst_evalK _ _ _
    · exact deadFirst_refuse
  · split
    · split_ifs
      · exact deadFirst_getK _ _
      · exact deadFirst_refuse
    · exact deadFirst_refuse
  · exact deadFirst_refuse

theorem deadFirst_doXpd (I : KDInst N L SH SQ SA W A Hs Sec) (n : N) (h : GH N SH A) (a : A) :
    DeadFirst (doXpd I n h a) := by
  unfold doXpd
  split
  · split_ifs
    · exact deadFirst_hasK _ _
    · exact deadFirst_refuse
  · split_ifs
    · exact deadFirst_hasK _ _
    · exact deadFirst_refuse
  · exact deadFirst_refuse

theorem deadFirst_layer (I : KDInst N L SH SQ SA W A Hs Sec) (S : N → Bool)
    (q : HQ N L SH SQ W A Hs Sec) : DeadFirst ((layer I S).step () q) := by
  rcases q with ⟨i, c⟩
  rcases i with _ | n | n <;> cases c <;> simp only [layer] <;>
    first
    | exact deadFirst_fwd _
    | exact deadFirst_refuse
    | (split_ifs
       all_goals first
         | exact deadFirst_doXtr _ _ _ _
         | exact deadFirst_doXpd _ _ _ _
         | exact deadFirst_fwd _
         | exact deadFirst_refuse)

theorem deadFirst_outL (I : KDInst N L SH SQ SA W A Hs Sec) (q : HQ N L SH SQ W A Hs Sec) :
    DeadFirst ((outL I).step () q) := by
  rcases q with ⟨i, c⟩
  rcases i with _ | n | n <;> cases c <;> simp only [outL] <;>
    first
    | exact deadFirst_fwd _
    | exact deadFirst_refuse
    | (split
       all_goals first
         | exact deadFirst_fwd _
         | exact deadFirst_refuse
         | (split_ifs
            all_goals first
              | exact deadFirst_fwd _
              | exact deadFirst_refuse))
    | (split_ifs
       all_goals first
         | exact deadFirst_fwd _
         | exact deadFirst_refuse)

end DeadLatch


section DeadLatchRun

variable {N L SH SQ SA W A Hs Sec : Type}

theorem run_deadFirst {U : Type} (O : U → HQ N L SH SQ W A Hs Sec → PMF (HA N SH SA A Hs Sec × U))
    (M : U → Prop) (hO : ∀ u q, M u → ∀ z ∈ (O u q).support, DeadAns z.1 ∧ M z.2)
    (P : Pg N L SH SQ SA W A Hs Sec) (hP : DeadFirst P) (u : U) (hu : M u) :
    ∀ y ∈ (OracleAdv.run O P u).support, DeadAns y.1.2 ∧ M y.2 := by
  intro y hy
  rcases hP with ⟨a, ha, rfl⟩ | ⟨q, k, rfl, hk⟩
  · rw [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨ha, hu⟩
  · rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    obtain ⟨h1, h2⟩ := hO u q hu x hx
    rw [hk x.1 h1, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨h1, h2⟩

theorem simOracle_deadFirst {U : Type}
    (P : OProt Unit (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) (HQ N L SH SQ W A Hs Sec)
      (HA N SH SA A Hs Sec))
    (hP : ∀ q, DeadFirst (P.step () q))
    (O : U → HQ N L SH SQ W A Hs Sec → PMF (HA N SH SA A Hs Sec × U))
    (M : U → Prop) (hO : ∀ u q, M u → ∀ z ∈ (O u q).support, DeadAns z.1 ∧ M z.2) :
    ∀ s q, M s.2 → ∀ z ∈ (OracleAdv.simOracle P.impl O s q).support, DeadAns z.1 ∧ M z.2.2 := by
  rintro ⟨⟨⟩, u⟩ q hs z hz
  simp only [OracleAdv.simOracle, OProt.impl, PMF.support_map, Set.mem_image] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  rcases hP q with ⟨a, ha, hPa⟩ | ⟨q', k, hPq, hk⟩
  · rw [hPa] at hy
    simp only [OracleAdv.bind, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨ha, hs⟩
  · rw [hPq] at hy
    simp only [OracleAdv.bind, OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    obtain ⟨h1, h2⟩ := hO _ _ hs x hx
    rw [hk x.1 h1] at hy
    simp only [OracleAdv.bind, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨h1, h2⟩

end DeadLatchRun


section DeadLatchKS

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]

/-- **An ended latch answers dead**: every answer of the oracle with fixed table values at a
state whose latch has ended is a refusal or the end of the game, and the latch stays ended. -/
theorem ovTop_dead (π : Par (ℕ × W) Unit W W Tr Hs Sec) (p : KSName → Option Sec) (b : Bool) :
    ∀ (s : (ksCopy π).State) (q : KQ W Tr Hs Sec), s.2.2.1 = some b →
      ∀ z ∈ (ovTop π p s q).support, DeadAns z.1 ∧ z.2.2.2.1 = some b := by
  unfold ovTop
  have h1 : ∀ (u : Option Bool × isumState (KCmp π)) (q : KQ W Tr Hs Sec), u.1 = some b →
      ∀ z ∈ (OracleAdv.simOracle (CatCrypt.GameLang.latchProt (Q := KQ W Tr Hs Sec) endA
        deadA).impl (ovI π p) u q).support, DeadAns z.1 ∧ z.2.1 = some b := by
    rintro ⟨l, is⟩ q hl z hz
    simp only at hl
    subst hl
    rw [CatCrypt.GameLang.simOracle_latch_some, PMF.mem_support_pure_iff] at hz
    subst hz
    refine ⟨?_, rfl⟩
    cases b <;> simp [deadA, DeadAns]
  have h2 := simOracle_deadFirst (layer (tlsInst π) allN) (deadFirst_layer _ _) _
    (fun u : Option Bool × isumState (KCmp π) => u.1 = some b) h1
  exact simOracle_deadFirst (outL (tlsInst π)) (deadFirst_outL _) _
    (fun u : Unit × (Option Bool × isumState (KCmp π)) => u.2.1 = some b) h2

/-- The results of a program whose every continuation at a dead answer satisfies `φ`. -/
def DeadRet {α : Type} (φ : α → Prop) : HProg W Tr Hs VK SK Sig Sec α → Prop
  | .ret a => φ a
  | .ask _ k => ∀ a, DeadAns a → DeadRet φ (k a)
  | .keygen _ k => ∀ l, DeadRet φ (k l)
  | .sign _ _ _ k => ∀ s, DeadRet φ (k s)
  | .fin _ _ _ _ k => ∀ v, DeadRet φ (k v)

theorem run_toAdv_deadRet (A : KSAlg W Tr VK SK Sig Sec) {S : Type}
    (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S)) (M : S → Prop)
    (hO : ∀ u q, M u → ∀ z ∈ (O u q).support, DeadAns z.1 ∧ M z.2) {α : Type} (φ : α → Prop)
    (P : HProg W Tr Hs VK SK Sig Sec α) (hP : DeadRet φ P) (s : S) (hs : M s) :
    ∀ z ∈ (OracleAdv.run O (P.toAdv A) s).support, φ z.1 := by
  induction P generalizing s with
  | ret a =>
    intro z hz
    simp only [HProg.toAdv, OracleAdv.run_ret, PMF.mem_support_pure_iff] at hz
    subst hz
    exact hP
  | ask q k ih =>
    intro z hz
    simp only [HProg.toAdv, OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨x, hx, hz⟩ := hz
    obtain ⟨h1, h2⟩ := hO s q hs x hx
    exact ih x.1 (hP x.1 h1) x.2 h2 z hz
  | keygen pid k ih =>
    intro z hz
    simp only [HProg.toAdv, OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨l, -, hz⟩ := hz
    exact ih l (hP l) s hs z hz
  | sign pid sk t k ih =>
    intro z hz
    simp only [HProg.toAdv, OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨l, -, hz⟩ := hz
    exact ih l (hP l) s hs z hz
  | fin hh key hon t k ih =>
    intro z hz
    simp only [HProg.toAdv] at hz
    exact ih _ (hP _) s hs z hz

theorem deadRet_askHdl {α : Type} {φ : α → Prop} (q : KQ W Tr Hs Sec)
    (fail : HProg W Tr Hs VK SK Sig Sec α) (k : KHd W Tr → HProg W Tr Hs VK SK Sig Sec α)
    (hf : DeadRet φ fail) : DeadRet φ (askHdl q fail k) := by
  intro a ha
  rcases ha with e | e | e <;> simp only [e] <;> exact hf

variable (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

theorem deadRet_kAdv_deliv (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec) (x : Inst)
    (he : DelivEv e x) :
    DeadRet (fun r => r.1.done = s.done) (kAdv (Hs := Hs) A a0 true s e) := by
  rcases he with ⟨Y, sg, sf, rfl⟩ | ⟨cfin, rfl⟩
  · simp only [kAdv, kCliRecv]
    split
    · split_ifs
      · unfold ltProg
        split
        · exact deadRet_askHdl _ _ _ rfl
        · exact fun l => deadRet_askHdl _ _ _ rfl
      · rfl
    · rfl
  · simp only [kAdv, kSrvFin]
    split
    · split_ifs
      · exact deadRet_askHdl _ _ _ rfl
      · rfl
    · rfl

/-- **No completion after the end of the latch**: a delivery against the oracle with fixed table
values from a state of the copy whose latch has ended keeps the `done` values. -/
theorem deliv_latch_done (π : Par (ℕ × W) Unit W W Tr Hs Sec) (p : KSName → Option Sec)
    (s : KRSt W Tr VK SK Sec) (st : (ksCopy π).State) (hl : st.2.2.1.isSome = true)
    (e : TEv W Tr Sig Sec) (x : Inst) (he : DelivEv e x) :
    ∀ z ∈ (OracleAdv.run (ovTop π p) ((kAdv (Hs := Hs) A a0 true s e).toAdv A) st).support,
      z.1.1.done = s.done := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hl
  exact run_toAdv_deadRet A (ovTop π p) (fun u => u.2.2.1 = some b)
    (fun u q hu z hz => ovTop_dead π p b u q hu z hz) _ _ (deadRet_kAdv_deliv A a0 s e x he)
    st hb

end DeadLatchKS


section NoOrphanRes

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The bound with the invariant `NoOrphan`, residue of the exposed case**: as
`splitGapKS_le_of_noOrphan_link` without the statement on the latch, which
`deliv_latch_done` discharges: after the end of the latch no delivery completes. -/
theorem splitGapKS_le_of_noOrphan_res (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (hExp : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) kf y x q) ∨
          ((σ.1.done x = none → ∀ d, r.1.1.done x = some d →
              (∀ h, AppHdlOf A (sodhOf G π0) r.2 (sodhOf G π0).F.a0 d h →
                ¬ DeadAt A (sodhOf G π0) (sodhOf G π0).F.a0 σ.2 h) ∧
              ∀ z d' kk h, σ.1.done z = some d' → keyOf σ.1.st z = some kk →
                AppHdlOf A (sodhOf G π0) σ.2 (sodhOf G π0).F.a0 d' h →
                AppHdlOf A (sodhOf G π0) r.2 (sodhOf G π0).F.a0 d h →
                keyOf y.1.1.st z = some kk) ∧
            NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 (r.1.1, r.2)))
    (hFresh : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          ((σ.1.done x = none → (r.1.1.done x).isSome →
              ∀ d kL kR rr r', y.1.1.st.recs x = some rr → y.2.recs x = some r' →
                RecLink rr r' → r.1.1.done x = some d → keyOf r.1.1.st x = some kL →
                keyOf q.1.1.st x = some kR →
                kL = if (q.1.1.done (x.1, rr.peer)).all (· = d) then newKeyVal y.2 x r' kR w
                  else w) ∧
            NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 (r.1.1, r.2)))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  refine splitGapKS_le_of_noOrphan_link A G π0 hT hu ?_ hFresh Z
  intro σ y e x hR hJ he hx w kf r q hr hq hs ho hg
  rcases hExp σ y e x hR hJ he hx w kf r q hr hq hs ho hg with hc | ⟨hk, hj⟩
  · exact Or.inl hc
  refine Or.inr ⟨fun h0 d hd => ⟨?_, hk h0 d hd⟩, hj⟩
  cases hl : σ.2.2.2.1.isSome
  · rfl
  · have e1 := deliv_latch_done A _ (sodhOf G π0) (pOf w) σ.1 σ.2 hl e x he r hr
    rw [e1, h0] at hd
    exact absurd hd (by simp)

end NoOrphanRes


section AppHdlUnique

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)

/-- **A handle of the application keys determines its completion.** -/
theorem appHdlOf_unique (π : Par (ℕ × W) Unit W W Tr Hs Sec) (hT : TLSSquareGDH.TrInj A.toTrOps)
    {st : (ksCopy π).State} {a0 : Tr} {d d' : KHd W Tr × Tr} {h : KHd W Tr}
    (h1 : AppHdlOf A π st a0 d h) (h2 : AppHdlOf A π st a0 d' h) : d = d' := by
  obtain ⟨d1, d2⟩ := d
  obtain ⟨d1', d2'⟩ := d'
  rcases h1 with rfl | rfl | rfl | ⟨cf, -, rfl⟩ <;>
    rcases h2 with e | e | e | ⟨cf', -, e⟩
  all_goals first
    | exact (appHdl_inj a0 _ _ _).mp e
    | (simp [appHdl] at e; done)
    | skip
  obtain ⟨e1, e2⟩ := Prod.mk.inj ((appHdl_inj a0 _ _ _).mp e)
  have e3 := (hT.2.2.2.2 _ _ _ _ e2).1
  simp only at e1 e3
  rw [e1, e3]

/-- `AppHdlOf` persists along a growing table. -/
theorem AppHdlOf.persist {π : Par (ℕ × W) Unit W W Tr Hs Sec} {st st' : (ksCopy π).State}
    {a0 : Tr} {d : KHd W Tr × Tr} {h : KHd W Tr} (ha : AppHdlOf A π st a0 d h)
    (hp : ∀ g k, TabKey π st g k → TabKey π st' g k) : AppHdlOf A π st' a0 d h := by
  rcases ha with e | e | e | ⟨cf, hc, e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inr (Or.inr ⟨cf, hc.persist hp, e⟩))

end AppHdlUnique


section NoOrphanRes2

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The bound with the invariant `NoOrphan`: the residue of the exposed case** at the
completion `d` of `x` is that no handle of `d` is dead before the step, and that every session
of the real handshake that completed at `d` with a key `kk` holds `kk` in the simulated
handshake. A handle of the application keys determines its completion (`appHdlOf_unique`),
which reduces the statement of `splitGapKS_le_of_noOrphan_res` to this one. -/
theorem splitGapKS_le_of_noOrphan_res2 (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (hExp : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) kf y x q) ∨
          ((σ.1.done x = none → ∀ d, r.1.1.done x = some d →
              (∀ h, AppHdlOf A (sodhOf G π0) r.2 (sodhOf G π0).F.a0 d h →
                ¬ DeadAt A (sodhOf G π0) (sodhOf G π0).F.a0 σ.2 h) ∧
              ∀ z kk, σ.1.done z = some d → keyOf σ.1.st z = some kk →
                keyOf y.1.1.st z = some kk) ∧
            NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 (r.1.1, r.2)))
    (hFresh : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          ((σ.1.done x = none → (r.1.1.done x).isSome →
              ∀ d kL kR rr r', y.1.1.st.recs x = some rr → y.2.recs x = some r' →
                RecLink rr r' → r.1.1.done x = some d → keyOf r.1.1.st x = some kL →
                keyOf q.1.1.st x = some kR →
                kL = if (q.1.1.done (x.1, rr.peer)).all (· = d) then newKeyVal y.2 x r' kR w
                  else w) ∧
            NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 (r.1.1, r.2)))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  have hu' : ∀ v, v ∈ (sodhOf G π0).u.support := fun v => by rw [hu]; simp
  refine splitGapKS_le_of_noOrphan_res A G π0 hT hu ?_ hFresh Z
  intro σ y e x hR hJ he hx w kf r q hr hq hs ho hg
  rcases hExp σ y e x hR hJ he hx w kf r q hr hq hs ho hg with hc | ⟨hk, hj⟩
  · exact Or.inl hc
  refine Or.inr ⟨fun h0 d hd => ⟨(hk h0 d hd).1, fun z d' kk h hz hkk ha' ha => ?_⟩, hj⟩
  have hp := run_tabKey_persist (sodhOf G π0) hu' w _ σ.2 hR.tabL.1 r hr
  obtain rfl := appHdlOf_unique A _ hT (AppHdlOf.persist A ha' hp) ha
  exact (hk h0 d' hd).2 z kk hz hkk

end NoOrphanRes2


section ExposedPartner

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [Fintype Sec] [Nonempty Sec] in
/-- **A session that completed at the value at which an exposed session completes has the same
key in the copy and in the functionality.** Let the copy of the simulator complete the exposed
session `x` at `d` and let `z` have completed at `d` before. The functionality status of `z`
is not `fresh` (`RecLink.keyed`); at `compromised` the two keys agree (`RecLink.compromised`);
`completed` is excluded: `z` is the partner of `x` (`done_eq_partner` after the step),
`Link.pend` leaves neither party corrupt, so `x` is exposed by its compromised copy record, a
server compromised by `impersonate`, and its client `z` clashes with it (`imp_clash`). -/
theorem exposed_partner_key (hT : TLSSquareGDH.TrInj A.toTrOps)
    {y : KSimSt π VK SK Sig × St (TKey Sec)} (hW : World A y.1.1 y.2)
    {e : TEv W Tr Sig Sec} {x : Inst} (he : DelivEv e x) {rr : Rec (TKey Sec)}
    (hrr : y.1.1.st.recs x = some rr) (hx : Exposed y.1.1.st x rr)
    (p' : KSName → Option Sec)
    {q : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × (ksCopy π).State}
    (hq : q ∈ (OracleAdv.run (ovTop π p')
      ((kAdv (Hs := Hs) A π.F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support)
    (h0 : y.1.1.done x = none) {d : KHd W Tr × Tr} (hdq : q.1.1.done x = some d)
    {z : Inst} {kk : TKey Sec} (hz : y.1.1.done z = some d) (hkk : keyOf y.2 z = some kk) :
    keyOf y.1.1.st z = some kk := by
  obtain ⟨hI, hL, hIc⟩ := hW
  have hI' : DoneInv A q.1.1 :=
    support_run_toAdv A _ _ _ (kAdv_doneInv A _ true y.1.1 hI e) _ q hq
  have hco := run_deliv_compOut A (ovTop π p') _ y.1.1 e x he _ q hq
  rcases hco with ⟨ht, -⟩ | ⟨s₁, k, h, tr, r, ht, -, hq1, hr, hkr, -, hsrv⟩
  · rw [ht.done, h0] at hdq
    exact absurd hdq (by simp)
  rw [hrr] at hr
  obtain rfl := Option.some.inj hr
  have hzx : z ≠ x := by
    rintro rfl
    rw [h0] at hz
    exact absurd hz (by simp)
  obtain ⟨e1, -, -, e4, -⟩ := kSetKey_recs s₁ x rr (by rw [ht.recs]; exact hrr) k h tr
  have hd : d = (h, tr) := by
    rw [hq1, e4] at hdq
    simpa using hdq.symm
  subst hd
  -- the records of `z`
  have hz' : ∃ rz', y.2.recs z = some rz' ∧ rz'.key = some kk := by
    unfold CatCrypt.Crypto.UCTransparent.FAKE.keyOf at hkk
    cases e5 : y.2.recs z with
    | none => rw [e5] at hkk; exact absurd hkk (by simp)
    | some rz' => rw [e5] at hkk; exact ⟨rz', rfl, hkk⟩
  obtain ⟨rz', hrz', hkz'⟩ := hz'
  obtain ⟨rz, hrz, hl⟩ := optLink_some' (hL.recs z) hrz'
  have hkey : keyOf y.1.1.st z = rz.key := by
    simp [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hrz]
  rw [hkey]
  rcases hst : rz'.status with _ | _ | _
  · exact absurd hst (hl.keyed (by rw [hkz']; rfl))
  · rw [← hkz', hl.compromised hst]
  exfalso
  -- `z` is the partner of `x`
  have hrzq : q.1.1.st.recs z = some rz := by
    rw [hq1, e1, Function.update_of_ne hzx, ht.recs]
    exact hrz
  have hrxq : q.1.1.st.recs x = some { rr with key := some k } := by
    rw [hq1, e1, Function.update_self]
  have hdzq : q.1.1.done z = some (h, tr) := by
    rw [hq1, e4, Function.update_of_ne hzx, ht.done]
    exact hz
  rcases done_eq_partner A hT q.1.1 hI' hrxq hrzq (by rw [hq1, e4]; simp) hdzq with
    hxz | ⟨p1, p2, p3, p4⟩
  · exact hzx hxz.symm
  simp only at p3 p4
  have hxe : ((z.1, rz.peer) : Inst) = x := by rw [p1, p2]
  have hnone : (keyOf y.1.1.st (z.1, rz.peer)).isNone := by
    rw [hxe]
    simp [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hrr, hkr]
  obtain ⟨c1, c2⟩ := hL.pend z rz rz' hrz hrz' hst hnone
  have hcomp : rr.status = .compromised := by
    rcases hx with h1 | h1 | h1
    · rw [← p2, c2] at h1
      exact absurd h1 (by simp)
    · rw [p3, c1] at h1
      exact absurd h1 (by simp)
    · exact h1
  obtain ⟨rx', -, hlx⟩ := optLink_some (hL.recs x) hrr
  have hresp : rr.role = .responder := hlx.copyComp hcomp
  have hinit : rz.role = .initiator := role_ne _ _ p4 hresp
  obtain ⟨qs, hqs, -, htr⟩ := hsrv hresp
  obtain ⟨r0, hr0, X, Y, vk, sg, sf, hform⟩ := hI.1 x qs hqs
  rw [hrr] at hr0
  obtain rfl := Option.some.inj hr0
  simp only [cliSrv, hresp, reduceCtorEq, ↓reduceIte] at hform
  obtain ⟨pe, Y', vk', sg', sf', hpe, htz⟩ := hL.cli z rz (h, tr) hrz hinit hz
  exact imp_clash A hT hIc hrr hcomp hqs hform hpe (htz.symm.trans htr) p1 p3.symm

end ExposedPartner


section NoOrphanRes3

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The bound with the invariant `NoOrphan`: the exposed case reduced to the dead handles.**
As `splitGapKS_le_of_noOrphan_res2`, where the statement on the keys of the sessions that
completed at the completion of `x` is discharged by `exposed_partner_key`. -/
theorem splitGapKS_le_of_noOrphan_res3 (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (hExp : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) kf y x q) ∨
          ((σ.1.done x = none → ∀ d, r.1.1.done x = some d →
              ∀ h, AppHdlOf A (sodhOf G π0) r.2 (sodhOf G π0).F.a0 d h →
                ¬ DeadAt A (sodhOf G π0) (sodhOf G π0).F.a0 σ.2 h) ∧
            NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 (r.1.1, r.2)))
    (hFresh : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          ((σ.1.done x = none → (r.1.1.done x).isSome →
              ∀ d kL kR rr r', y.1.1.st.recs x = some rr → y.2.recs x = some r' →
                RecLink rr r' → r.1.1.done x = some d → keyOf r.1.1.st x = some kL →
                keyOf q.1.1.st x = some kR →
                kL = if (q.1.1.done (x.1, rr.peer)).all (· = d) then newKeyVal y.2 x r' kR w
                  else w) ∧
            NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 (r.1.1, r.2)))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  refine splitGapKS_le_of_noOrphan_res2 A G π0 hT hu ?_ hFresh Z
  intro σ y e x hR hJ he hx w kf r q hr hq hs ho hg
  rcases hExp σ y e x hR hJ he hx w kf r q hr hq hs ho hg with hc | ⟨hk, hj⟩
  · exact Or.inl hc
  refine Or.inr ⟨fun h0 d hd => ⟨hk h0 d hd, fun z kk hz hkk => ?_⟩, hj⟩
  have hdone : y.1.1.done = σ.1.done := by simpa using hR.hs.done
  have hdq : q.1.1.done = r.1.1.done := by simpa using hs.done
  obtain ⟨rr, hrr, hxe⟩ := hx
  refine exposed_partner_key A (sodhOf G π0) hT hR.world he hrr hxe (pOf w) hq
    (by rw [hdone]; exact h0) (by rw [hdq]; exact hd) (by rw [hdone]; exact hz) ?_
  rw [← hR.key]
  exact hkk

end NoOrphanRes3


section AppDeriv

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A recorded handle of an application name passed the checks of the layer**: the support
invariant of the copy records that every derived handle in a table passed the check of its
expand step and has a label. -/
theorem tabKey_app_derivOK {st : (ksCopy π).State} (hS : SplitInv (tlsInst π) appKeyNames st)
    {n : KSName} (hn : n ∈ appKeyNames) {h : KHd W Tr} {t : Tr} {k : Sec}
    (hk : TabKey π st (.xpd n h t) k) :
    (tlsInst π).chk n h t = true ∧ (π.lab n).isSome := by
  obtain ⟨b, hb⟩ := hk
  have hrc : (hubAns (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)).rc st.2.2
      (.xpd n h t) := by
    change (st.2.2.2 (.key n)).2.tab (.xpd n h t) ≠ none
    change (st.2.2.2 (.key n)).2.tab (.xpd n h t) = some (k, b) at hb
    rw [hb]
    simp
  have hD := (hS.2 _ hrc).1
  simp only [appKeyNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;>
    simp only [DerivOK, tlsInst, tlsGraph, tlsKind] at hD <;>
    obtain ⟨-, h2, l, hl⟩ := hD <;>
    exact ⟨h2, by rw [hl]; rfl⟩

end AppDeriv


section GetsOut

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A read answered by a key is a read of an output name.** -/
theorem ovTop_get_out (p : KSName → Option Sec) (s : (ksCopy π).State) (n : KSName)
    (g : KHd W Tr) :
    ∀ z ∈ (ovTop π p s ⟨.key n, .get g⟩).support, (∃ k hon, z.1.2 = .key k hon) →
      π.O n = true := by
  intro z hz hk
  by_contra hO
  have hq : (outL (tlsInst π)).step () (⟨.key n, .get g⟩ : KQ W Tr Hs Sec) = refuse := by
    simp [outL, tlsInst, tlsGraph, hO]
  unfold ovTop at hz
  obtain ⟨x, hx, rfl⟩ := (mem_simOracle_impl _ _ _ _ _).mp hz
  rw [hq] at hx
  obtain ⟨k, hon, hk⟩ := hk
  simp only [refuse] at hx
  erw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx
  rw [hx] at hk
  cases hk

/-- The name of a read query. -/
def getName? : KQ W Tr Hs Sec → Option KSName
  | ⟨.key n, .get _⟩ => some n
  | _ => none

/-- An answer that is a key. -/
def isKeyA (a : KA W Tr Hs Sec) : Bool :=
  match a.2 with
  | .key _ _ => true
  | _ => false

/-- **Every return satisfies `φ` or follows a read at the name `n` answered by a key.** -/
def NeedGet {α : Type} (φ : α → Prop) (n : KSName) : HProg W Tr Hs VK SK Sig Sec α → Prop
  | .ret a => φ a
  | .ask q k => ∀ a, (getName? q = some n ∧ isKeyA a = true) ∨ NeedGet φ n (k a)
  | .keygen _ k => ∀ l, NeedGet φ n (k l)
  | .sign _ _ _ k => ∀ s, NeedGet φ n (k s)
  | .fin _ _ _ _ k => ∀ v, NeedGet φ n (k v)

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] in
theorem run_needGet (A : KSAlg W Tr VK SK Sig Sec) {S : Type}
    (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S)) (n : KSName) (Out : Prop)
    (hO : ∀ s q, ∀ z ∈ (O s q).support, getName? q = some n → isKeyA z.1 = true → Out)
    {α : Type} (φ : α → Prop) (P : HProg W Tr Hs VK SK Sig Sec α)
    (hP : NeedGet φ n P) (s : S) :
    ∀ z ∈ (OracleAdv.run O (P.toAdv A) s).support, φ z.1 ∨ Out := by
  induction P generalizing s with
  | ret a =>
    intro z hz
    simp only [HProg.toAdv, OracleAdv.run_ret, PMF.mem_support_pure_iff] at hz
    subst hz
    exact Or.inl hP
  | ask q k ih =>
    intro z hz
    simp only [HProg.toAdv, OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨x, hx, hz⟩ := hz
    rcases hP x.1 with ⟨h1, h2⟩ | h
    · exact Or.inr (hO s q x hx h1 h2)
    · exact ih x.1 h x.2 z hz
  | keygen pid k ih =>
    intro z hz
    simp only [HProg.toAdv, OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨l, -, hz⟩ := hz
    exact ih l (hP l) s z hz
  | sign pid sk t k ih =>
    intro z hz
    simp only [HProg.toAdv, OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨l, -, hz⟩ := hz
    exact ih l (hP l) s z hz
  | fin hh key hon t k ih =>
    intro z hz
    simp only [HProg.toAdv] at hz
    exact ih _ (hP _) s z hz

variable {α : Type} {φ : α → Prop} {n : KSName}

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] in
theorem needGet_askHdl (q : KQ W Tr Hs Sec) {fail : HProg W Tr Hs VK SK Sig Sec α}
    {k : KHd W Tr → HProg W Tr Hs VK SK Sig Sec α} (hf : NeedGet φ n fail)
    (hk : ∀ h, NeedGet φ n (k h)) : NeedGet φ n (askHdl q fail k) := by
  intro a
  right
  obtain ⟨i, b⟩ := a
  cases b <;> first | exact hk _ | exact hf

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] in
theorem needGet_askKey (q : KQ W Tr Hs Sec) {fail : HProg W Tr Hs VK SK Sig Sec α}
    {k : Sec → Bool → HProg W Tr Hs VK SK Sig Sec α} (hf : NeedGet φ n fail)
    (hk : ∀ v b, NeedGet φ n (k v b)) : NeedGet φ n (askKey q fail k) := by
  intro a
  right
  obtain ⟨i, b⟩ := a
  cases b <;> first | exact hk _ _ | exact hf

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] in
theorem needGet_askKey_at (g : KHd W Tr) {fail : HProg W Tr Hs VK SK Sig Sec α}
    (k : Sec → Bool → HProg W Tr Hs VK SK Sig Sec α) (hf : NeedGet φ n fail) :
    NeedGet φ n (askKey ⟨.key n, .get g⟩ fail k) := by
  intro a
  obtain ⟨i, b⟩ := a
  cases b with
  | key v hon => exact Or.inl ⟨rfl, rfl⟩
  | _ => exact Or.inr hf

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] in
theorem needGet_appKeys (hn : n ∈ appKeyNames) (a0 : Tr) (hHS : KHd W Tr) (tSF tCF : Tr)
    {fail : HProg W Tr Hs VK SK Sig Sec α} (k : TKey Sec → HProg W Tr Hs VK SK Sig Sec α)
    (hf : NeedGet φ n fail) : NeedGet φ n (appKeys a0 hHS tSF tCF fail k) := by
  unfold appKeys
  refine needGet_askHdl _ hf fun _ => needGet_askHdl _ hf fun _ => needGet_askHdl _ hf fun _ =>
    needGet_askHdl _ hf fun _ => needGet_askHdl _ hf fun _ => needGet_askHdl _ hf fun _ => ?_
  simp only [appKeyNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact needGet_askKey_at _ _ hf
  · exact needGet_askKey _ hf fun _ _ => needGet_askKey_at _ _ hf
  · exact needGet_askKey _ hf fun _ _ => needGet_askKey _ hf fun _ _ => needGet_askKey_at _ _ hf
  · exact needGet_askKey _ hf fun _ _ => needGet_askKey _ hf fun _ _ =>
      needGet_askKey _ hf fun _ _ => needGet_askKey_at _ _ hf

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] in
theorem needGet_hsSecrets (a0 : Tr) (sh : ℕ × W) (t1 : Tr)
    {fail : HProg W Tr Hs VK SK Sig Sec α} {k : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α}
    (hf : NeedGet φ n fail) (hk : ∀ h, NeedGet φ n (k h)) :
    NeedGet φ n (hsSecrets a0 sh t1 fail k) := by
  unfold hsSecrets
  exact needGet_askHdl _ hf fun _ => needGet_askHdl _ hf fun _ => needGet_askHdl _ hf fun _ =>
    needGet_askHdl _ hf fun _ => needGet_askHdl _ hf fun _ => needGet_askKey _ hf fun _ _ =>
    needGet_askKey _ hf fun _ _ => hk _

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] in
theorem needGet_ltProg (s : KRSt W Tr VK SK Sec) (pid : PartyId)
    {k : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec α}
    (hk : ∀ l s₁, s₁.done = s.done → s₁.st = s.st → NeedGet φ n (k l s₁)) :
    NeedGet φ n (ltProg s pid k) := by
  unfold ltProg
  split
  · exact hk _ _ rfl rfl
  · exact fun l => hk _ _ rfl rfl

omit [Fintype Sec] [Nonempty Sec] in
/-- **A completion at a delivery follows the reads of the four application names**: every
return of the activation at a delivery to `x` leaves `done x` unchanged, or the activation read
`n` with a key answer. -/
theorem kAdv_needGet (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr) (s : KRSt W Tr VK SK Sec)
    {e : TEv W Tr Sig Sec} {x : Inst} (he : DelivEv e x) (hn : n ∈ appKeyNames) :
    NeedGet (fun a : KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec => a.1.done x = s.done x) n
      (kAdv (Hs := Hs) A a0 true s e) := by
  rcases he with ⟨Y, sg, sf, rfl⟩ | ⟨cfin, rfl⟩
  · simp only [kAdv, kCliRecv]
    split
    · split
      · refine needGet_ltProg _ _ fun l s₁ h1 _ => ?_
        have h1' : ∀ o, NeedGet (fun a : KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec =>
            a.1.done x = s.done x) n (HProg.ret (s₁, o) : HProg W Tr Hs VK SK Sig Sec _) := fun o => by
          show s₁.done x = s.done x
          rw [h1]
        refine needGet_hsSecrets _ _ _ (h1' _) fun hk => fun sv => ?_
        dsimp only
        split
        · exact fun cf => needGet_appKeys hn _ _ _ _ _ (h1' _)
        · exact h1' _
      · rfl
    · rfl
  · simp only [kAdv, kSrvFin]
    split
    · split
      · exact needGet_appKeys hn _ _ _ _ _ rfl
      · rfl
    · rfl

end GetsOut


section DelivNoDead

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- A read answered by a key at the name of the query is a read of an output name. -/
theorem ovTop_getName_out (p : KSName → Option Sec) (n : KSName) :
    ∀ s q, ∀ z ∈ (ovTop π p s q).support, getName? q = some n → isKeyA z.1 = true →
      π.O n = true := by
  intro s q z hz hq hk
  obtain ⟨i, c⟩ := q
  cases i <;> cases c <;> simp only [getName?, reduceCtorEq, Option.some.injEq] at hq
  subst hq
  refine ovTop_get_out π p s _ _ z hz ?_
  unfold isKeyA at hk
  split at hk
  · exact ⟨_, _, by assumption⟩
  · exact absurd hk (by simp)

/-- **A completion at a delivery reads the four application names**: they are output names. -/
theorem deliv_out (p : KSName → Option Sec) (a0 : Tr) (s : KRSt W Tr VK SK Sec)
    {e : TEv W Tr Sig Sec} {x : Inst} (he : DelivEv e x) (st : (ksCopy π).State)
    {r} (hr : r ∈ (OracleAdv.run (ovTop π p) ((kAdv (Hs := Hs) A a0 true s e).toAdv A) st).support)
    (hne : r.1.1.done x ≠ s.done x) : ∀ n ∈ appKeyNames, π.O n = true := fun n hn =>
  (run_needGet A (ovTop π p) n _ (ovTop_getName_out π p n) _ _ (kAdv_needGet A a0 s he hn) st r
    hr).resolve_left hne

/-- **The handles of a new completion are not dead** in the state before the activation: the
completion passed the four expand steps and the four reads. -/
theorem deliv_not_dead (hT : TLSSquareGDH.TrInj A.toTrOps) (hu : ∀ v, v ∈ π.u.support)
    (w : TKey Sec) {σ : KRSt W Tr VK SK Sec × (ksCopy π).State}
    (hK : KeyTab4 A π π.F.a0 σ.1 σ.2) {e : TEv W Tr Sig Sec} {x : Inst} (he : DelivEv e x)
    {r} (hr : r ∈ (OracleAdv.run (ovTop π (pOf w))
      ((kAdv (Hs := Hs) A π.F.a0 true σ.1 e).toAdv A) σ.2).support)
    (h0 : σ.1.done x = none) {d : KHd W Tr × Tr} (hd : r.1.1.done x = some d) {h : KHd W Tr}
    (ha : AppHdlOf A π r.2 π.F.a0 d h) : ¬ DeadAt A π π.F.a0 σ.2 h := by
  have hr' := run_ovTop_pOf_support π hu w _ σ.2 hr
  have hK' : KeyTab4 A π π.F.a0 r.1.1 r.2 := keyTab4_kAdv A (splitFacts π) σ.1 σ.2 hK e r hr'
  have hO := deliv_out A π (pOf w) π.F.a0 σ.1 he σ.2 hr (by rw [hd, h0]; simp)
  have hkey : ∃ k, keyOf r.1.1.st x = some k := by
    rcases run_deliv_compOut A (ovTop π (pOf w)) _ σ.1 e x he _ r hr with
      ⟨ht, -⟩ | ⟨s₁, k, hh, tr, rr, ht, -, hq1, hrr, -, -, -⟩
    · rw [ht.done, h0] at hd
      exact absurd hd (by simp)
    · obtain ⟨e1, -⟩ := kSetKey_recs s₁ x rr (by rw [ht.recs]; exact hrr) k hh tr
      refine ⟨k, ?_⟩
      rw [hq1]
      simp [FAKE.keyOf, e1]
  obtain ⟨k, hk⟩ := hkey
  obtain ⟨⟨t1, t2, t3⟩, cf, hc, t4⟩ := hK'.2.1 x d k hd hk
  have hp := run_tabKey_persist π hu w _ σ.2 hK.1 r hr
  rintro ⟨d', ha', hf⟩
  obtain rfl := appHdlOf_unique A π hT ha (AppHdlOf.persist A ha' hp)
  rcases hf with ⟨n, hn, hn'⟩ | ⟨cf', hc', hn'⟩
  · have hn4 : n ∈ appKeyNames := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl <;> simp [appKeyNames]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact hn' ⟨(tabKey_app_derivOK π hK'.1 hn4 t1).1, (tabKey_app_derivOK π hK'.1 hn4 t1).2,
        hO _ hn4⟩
    · exact hn' ⟨(tabKey_app_derivOK π hK'.1 hn4 t2).1, (tabKey_app_derivOK π hK'.1 hn4 t2).2,
        hO _ hn4⟩
    · exact hn' ⟨(tabKey_app_derivOK π hK'.1 hn4 t3).1, (tabKey_app_derivOK π hK'.1 hn4 t3).2,
        hO _ hn4⟩
  · obtain rfl := ChtAt.unique hT (hc'.persist hp) hc
    have hn4 : KSName.RM ∈ appKeyNames := by simp [appKeyNames]
    exact hn' ⟨(tabKey_app_derivOK π hK'.1 hn4 t4).1, (tabKey_app_derivOK π hK'.1 hn4 t4).2,
      hO _ hn4⟩

end DelivNoDead


section NoOrphanRes4

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)


/-- **The bound with the exposed clause discharged**: `deliv_not_dead` proves that no handle of a
new completion is dead in the state before the activation, so the exposed branch asks only for
the absence of orphans after the step. -/
theorem splitGapKS_le_of_noOrphan_res4 (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (hExp : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) kf y x q) ∨
          NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 (r.1.1, r.2))
    (hFresh : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          ((σ.1.done x = none → (r.1.1.done x).isSome →
              ∀ d kL kR rr r', y.1.1.st.recs x = some rr → y.2.recs x = some r' →
                RecLink rr r' → r.1.1.done x = some d → keyOf r.1.1.st x = some kL →
                keyOf q.1.1.st x = some kR →
                kL = if (q.1.1.done (x.1, rr.peer)).all (· = d) then newKeyVal y.2 x r' kR w
                  else w) ∧
            NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 (r.1.1, r.2)))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  have hu' : ∀ v, v ∈ (sodhOf G π0).u.support := fun v => by rw [hu]; simp
  refine splitGapKS_le_of_noOrphan_res3 A G π0 hT hu ?_ hFresh Z
  intro σ y e x hR hJ he hx w kf r q hr hq hs ho hg
  rcases hExp σ y e x hR hJ he hx w kf r q hr hq hs ho hg with hc | hj
  · exact Or.inl hc
  exact Or.inr ⟨fun h0 d hd h ha =>
    deliv_not_dead A (sodhOf G π0) hT hu' w hR.tabL he hr h0 hd ha, hj⟩

end NoOrphanRes4


section NoOrphanRes5

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)


/-- **The bound from the two residues stated separately**: `hNo`, the absence of orphan handles
after a delivery on the left side alone, and `hKey`, the key of a fresh completion on the left
table. -/
theorem splitGapKS_le_of_noOrphan_res5 (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (hNo : ∀ (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State) (e : TEv W Tr Sig Sec)
      (x : Inst), KeyTab4 A (sodhOf G π0) (sodhOf G π0).F.a0 σ.1 σ.2 →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      ∀ w r, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 (r.1.1, r.2))
    (hKey : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          (σ.1.done x = none → (r.1.1.done x).isSome →
              ∀ d kL kR rr r', y.1.1.st.recs x = some rr → y.2.recs x = some r' →
                RecLink rr r' → r.1.1.done x = some d → keyOf r.1.1.st x = some kL →
                keyOf q.1.1.st x = some kR →
                kL = if (q.1.1.done (x.1, rr.peer)).all (· = d) then newKeyVal y.2 x r' kR w
                  else w))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  refine splitGapKS_le_of_noOrphan_res4 A G π0 hT hu ?_ ?_ Z
  · intro σ y e x hR hJ he _ w kf r q hr _ _ _ _
    exact Or.inr (hNo σ e x hR.tabL hJ he w r hr)
  · intro σ y e x hR hJ he hx w r q hr hq hs ho hg
    rcases hKey σ y e x hR hJ he hx w r q hr hq hs ho hg with hc | hk
    · exact Or.inl hc
    · exact Or.inr ⟨hk, hNo σ e x hR.tabL hJ he w r hr⟩

end NoOrphanRes5


section XpdLiveGen

/-- **A registration of a key package answers its handle or ends the game.** -/
theorem keyStep_set_ans {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L]
    [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]
    (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool) (ideal evl : Bool)
    (p : CatCrypt.Crypto.TLS.KeySchedule.Pat) (σ : KPSt N L SH W A Hs Sec) (h' : GH N SH A)
    (hon : Bool) (k : Sec) (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hz : z ∈ (keyStep (SQ := SQ) u f dom ideal evl p σ (.set h' hon k)).support) :
    z.1 = .hdl h' ∨ z.1 = .win ∨ z.1 = .abort := by
  simp only [keyStep] at hz
  split at hz
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl rfl
  · rw [PMF.mem_support_map_iff] at hz
    obtain ⟨k', -, rfl⟩ := hz
    unfold regK
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)

/-- **A registration of a split key package answers its handle or ends the game.** -/
theorem splitStep_set_ans {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L]
    [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]
    (u₁ u₂ : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool) (evl : Bool)
    (p : CatCrypt.Crypto.TLS.KeySchedule.Pat) (σ : KPSt N L SH W A Hs Sec) (h' : GH N SH A)
    (hon : Bool) (k : Sec) (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hz : z ∈ (splitStep (SQ := SQ) u₁ u₂ f dom evl p σ (.set h' hon k)).support) :
    z.1 = .hdl h' ∨ z.1 = .win ∨ z.1 = .abort := by
  simp only [splitStep, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
  obtain ⟨v', -, r, hr, rfl⟩ := hz
  exact keyStep_set_ans u₁ f dom true evl p σ h' hon k r hr

end XpdLiveGen

section XpdLive

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The oracle of the hub of the copy: the latch over the indexed sum. -/
local notation "𝕙" => hubOrc (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)

/-- **A live registration answers its handle or ends the game.** -/
theorem hubOrc_set_live (s : isumState (KCmp π)) (g : KHd W Tr) (hon : Bool) (v : Sec) :
    ∀ y ∈ (𝕙 (none, s) ⟨.key g.name, .set g hon v⟩).support,
      y.1.2 = .hdl g ∨ y.2.1.isSome := by
  intro y hy
  rcases hubOrc_cases (tlsInst π) _ _ none s _ y hy with ⟨-, x, hx, rfl⟩ | ⟨b, hb, -⟩
  · obtain ⟨r, hr, h1, -⟩ := isum_key_step (tlsInst π) _ _ s g.name _ hx
    have hans : r.1 = .hdl g ∨ r.1 = .win ∨ r.1 = .abort := by
      simp only [kpOrc, compF, kpF] at hr
      split_ifs at hr
      · exact splitStep_set_ans _ _ _ _ _ _ _ _ _ _ _ hr
      · exact keyStep_set_ans _ _ _ _ _ _ _ _ _ _ _ hr
    rw [h1]
    rcases hans with e | e | e
    · exact Or.inl e
    · right
      simp [endA, e]
    · right
      simp [endA, e]
  · cases hb

/-- **A live hash answers a digest or ends the game.** -/
theorem hubOrc_hash_live (s : isumState (KCmp π)) (a : Tr) :
    ∀ y ∈ (𝕙 (none, s) ⟨.hash, .hash a⟩).support,
      (∃ d, y.1.2 = .dig d) ∨ y.2.1.isSome := by
  intro y hy
  rcases hubOrc_cases (tlsInst π) _ _ none s _ y hy with ⟨-, x, hx, rfl⟩ | ⟨b, hb, -⟩
  · obtain ⟨r, hr, h1, -⟩ := isum_hash_step (tlsInst π) _ _ s _ hx
    rw [h1]
    simp only [compF, comp, hashPkg] at hr
    split at hr
    · rw [PMF.support_pure] at hr
      have hr' : r = _ := hr
      subst hr'
      right
      simp [endA]
    · rw [PMF.support_pure] at hr
      have hr' : r = _ := hr
      subst hr'
      exact Or.inl ⟨_, rfl⟩
  · cases hb

/-- **A live expand step at a fresh or recorded handle answers its handle or ends the game**,
when the step passes the check of the layer, the name has a label and the parent is recorded. -/
theorem ksCopy_xpd_live {st : (ksCopy π).State} (hl : st.2.2.1 = none) {n p : KSName} {l : String}
    (hk : (tlsInst π).G.kind n = .xpd p) (hlab : (tlsInst π).G.lab n = some l) (h : KHd W Tr)
    (a : Tr) (hn : h.name = p) (hc : (tlsInst π).chk n h a = true)
    (hrc : (hubAns (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)).rc st.2.2 h) :
    ∀ z ∈ ((ksCopy π).oracle () st ⟨.key n, .xpd h a⟩).support,
      z.1.2 = .hdl (.xpd n h a) ∨ z.2.2.2.1.isSome := by
  intro z hz
  let H := hubAns (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)
  obtain ⟨w, hw, h1, h2⟩ := ksOracle_fwd (I := tlsInst π) (orc := 𝕙)
    (q := ⟨.key n, .xpd h a⟩) rfl st hz
  have hl' : (layer (tlsInst π) allN).step () (⟨.key n, .xpd h a⟩ : KQ W Tr Hs Sec) =
      doXpd (tlsInst π) n h a := by simp [layer, allN]
  rw [hl'] at hw
  rw [h1, h2]
  unfold doXpd at hw
  simp only [hk] at hw
  rw [ite_eq_left ⟨hn, hc⟩] at hw
  unfold hasK at hw
  rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hw
  obtain ⟨y1, hy1, hw⟩ := hw
  have e1 : y1.1.2 = .hdl h := H.has_ans st.2.2 h hl hrc y1 hy1
  have hl1 : y1.2.1 = none := (H.live_end _ _ y1 hy1 (by simp [endA, e1])).2
  have hrc1 := H.mono_rc _ _ y1 hy1 h hrc
  split at hw
  swap
  · rename_i hne
    exact absurd e1 (hne _)
  unfold digK at hw
  rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hw
  obtain ⟨y2, hy2, hw⟩ := hw
  have hy2' : y2 ∈ (𝕙 (none, y1.2.2) ⟨.hash, .hash a⟩).support := by
    rw [show ((none, y1.2.2) : Option Bool × isumState (KCmp π)) = y1.2 from
      Prod.ext hl1.symm rfl]
    exact hy2
  have hd2 := hubOrc_hash_live π y1.2.2 a y2 hy2'
  split at hw
  swap
  · rename_i hne
    rcases hd2 with ⟨d, e2⟩ | hlat
    · exact absurd e2 (hne d)
    · rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hw
      subst hw
      exact Or.inr hlat
  rename_i d e2
  have hl2 : y2.2.1 = none := (H.live_end _ _ y2 hy2 (by simp [endA, e2])).2
  have hrc2 := H.mono_rc _ _ y2 hy2 h hrc1
  simp only [hlab] at hw
  unfold evalK at hw
  rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hw
  obtain ⟨y3, hy3, hw⟩ := hw
  obtain ⟨k3, hon3, e3⟩ := H.eval_ans y2.2 h _ (by rw [hn]; exact dom_xpd hk hlab d) hl2 hrc2
    y3 hy3
  have hl3 : y3.2.1 = none := (H.live_end _ _ y3 hy3 (by simp [endA, e3])).2
  split at hw
  swap
  · rename_i hne
    exact absurd e3 (hne _ _)
  rename_i v3 b3 _
  unfold setK at hw
  rw [mem_run_fwd] at hw
  obtain ⟨y4, hy4, rfl⟩ := hw
  have hy4' : y4 ∈ (𝕙 (none, y3.2.2) ⟨.key (GH.xpd n h a).name, .set (.xpd n h a) b3 v3⟩).support := by
    rw [show ((none, y3.2.2) : Option Bool × isumState (KCmp π)) = y3.2 from
      Prod.ext hl3.symm rfl]
    exact hy4
  exact hubOrc_set_live π y3.2.2 _ _ _ y4 hy4'

end XpdLive



section NewEntries

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The oracle of the hub of the copy: the latch over the indexed sum. -/
local notation "𝕙" => hubOrc (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)

/-- **A run of a layer program records new entries only at its registrations.** -/
theorem run_setsIn_rc {S : KHd W Tr → Prop} {β : Type}
    (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) β) (hP : SetsIn S P)
    (s : Option Bool × isumState (KCmp π)) :
    ∀ w ∈ (OracleAdv.run 𝕙 P s).support, ∀ g,
      (hubAns (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)).rc w.2 g →
      (hubAns (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)).rc s g ∨ S g := by
  induction P generalizing s with
  | ret a =>
    intro w hw g hg
    simp only [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hw
    subst hw
    exact Or.inl hg
  | @rand γ μ k ih =>
    intro w hw g hg
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hw
    obtain ⟨x, -, hw⟩ := hw
    exact ih x (hP x) s w hw g hg
  | query q k ih =>
    intro w hw g hg
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hw
    obtain ⟨y, hy, hw⟩ := hw
    rcases ih y.1 (hP.2 y.1) y.2 w hw g hg with h | h
    · rcases (hubAns (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)).new_rc s q y hy g h
        with h' | ⟨hon, v, rfl⟩
      · exact Or.inl h'
      · exact Or.inr (hP.1 g hon v rfl)
    · exact Or.inr h

/-- **The new entries of the application tables** of `st` over the base state `σ0` are in `D`. -/
def NewSub (σ0 : (ksCopy π).State) (D : KHd W Tr → Prop) (st : (ksCopy π).State) : Prop :=
  ∀ g, g.name ∈ appKeyNames → tabOf π st g ≠ none → tabOf π σ0 g = none → D g

variable {π}

theorem NewSub.mono {σ0 st : (ksCopy π).State} {D D' : KHd W Tr → Prop} (h : NewSub π σ0 D st)
    (hD : ∀ g, D g → D' g) : NewSub π σ0 D' st := fun g hg h1 h2 => hD g (h g hg h1 h2)

variable (π)

theorem newSub_base (σ0 : (ksCopy π).State) : NewSub π σ0 (fun _ => False) σ0 :=
  fun _ _ h1 h2 => h1 h2

/-- A query off the expand and extract steps of the application names keeps their tables. -/
theorem newSub_off {σ0 st : (ksCopy π).State} {D : KHd W Tr → Prop} (hN : NewSub π σ0 D st)
    (q : KQ W Tr Hs Sec) (hq : ∀ m ∈ appKeyNames, nuL m q = false) :
    ∀ z ∈ ((ksCopy π).oracle () st q).support, NewSub π σ0 D z.2 := by
  intro z hz g hg hne h0
  refine hN g hg ?_ h0
  have e := congrFun (ksCopy_tab_off π g.name hg st q (hq _ hg) z hz) g
  change (z.2.2.2.2 (.key g.name)).2.tab g ≠ none at hne
  change (st.2.2.2 (.key g.name)).2.tab g ≠ none
  rw [← e]
  exact hne

/-- An expand step records a new entry only at the handle of its derivation. -/
theorem newSub_xpd {σ0 st : (ksCopy π).State} {D : KHd W Tr → Prop} (hN : NewSub π σ0 D st)
    (n : KSName) (h : KHd W Tr) (t : Tr) :
    ∀ z ∈ ((ksCopy π).oracle () st ⟨.key n, .xpd h t⟩).support,
      NewSub π σ0 (fun g => D g ∨ g = .xpd n h t) z.2 := by
  intro z hz g hg hne h0
  obtain ⟨w, hw, -, h2⟩ := ksOracle_fwd (I := tlsInst π) (orc := 𝕙)
    (q := ⟨.key n, .xpd h t⟩) rfl st hz
  have hl' : (layer (tlsInst π) allN).step () (⟨.key n, .xpd h t⟩ : KQ W Tr Hs Sec) =
      doXpd (tlsInst π) n h t := by simp [layer, allN]
  rw [hl'] at hw
  have hrc : (hubAns (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)).rc w.2 g := by
    change (w.2.2 (.key g.name)).2.tab g ≠ none
    rw [← h2]
    exact hne
  rcases run_setsIn_rc π _ (doXpd_setsIn (tlsInst π) n h t) _ w hw g hrc with e | e
  · exact Or.inl (hN g hg e h0)
  · exact Or.inr e

end NewEntries


section AppKeysTrack

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The four handles of the application keys of an attempt at `d` with the client Finished
transcript `tCF`. -/
def D4 (a0 : Tr) (d : KHd W Tr × Tr) (tCF : Tr) (g : KHd W Tr) : Prop :=
  g = appHdl a0 .CAT d ∨ g = appHdl a0 .SAT d ∨ g = appHdl a0 .EAM d ∨
    g = .xpd .RM (asHdl a0 d) tCF

/-- **A failed attempt at `d`**: the game has ended, or one of the four expand steps or reads
fails by `AppOK`. -/
def BadAt (a0 : Tr) (d : KHd W Tr × Tr) (tCF : Tr) (st : (ksCopy π).State) : Prop :=
  st.2.2.1.isSome ∨ (∃ n ∈ [KSName.CAT, .SAT, .EAM], ¬ AppOK π n (asHdl a0 d) d.2) ∨
    ¬ AppOK π .RM (asHdl a0 d) tCF

theorem nuL_off_xpd {n : KSName} (hn : n ∉ appKeyNames) (h : KHd W Tr) (t : Tr) :
    ∀ m ∈ appKeyNames, nuL m (⟨.key n, .xpd h t⟩ : KQ W Tr Hs Sec) = false := by
  intro m hm
  simp only [nuL, decide_eq_false_iff_not]
  rintro rfl
  exact hn hm

theorem nuL_off_xtr {n : KSName} (hn : n ∉ appKeyNames) (h₁ h₂ : KHd W Tr) :
    ∀ m ∈ appKeyNames, nuL m (⟨.key n, .xtr h₁ h₂⟩ : KQ W Tr Hs Sec) = false := by
  intro m hm
  simp only [nuL, decide_eq_false_iff_not]
  rintro rfl
  exact hn hm

theorem nuL_off_get (n : KSName) (g : KHd W Tr) :
    ∀ m ∈ appKeyNames, nuL m (⟨.key n, .get g⟩ : KQ W Tr Hs Sec) = false := fun _ _ => rfl

theorem runPost_askHdl_z {S α : Type} (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))
    (q : KQ W Tr Hs Sec) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : KHd W Tr → HProg W Tr Hs VK SK Sig Sec α) (st : S) (Q : α × S → Prop)
    (hfail : ∀ z ∈ (O st q).support, (∀ g, z.1.2 ≠ .hdl g) → RunPost A O fail z.2 Q)
    (hk : ∀ z ∈ (O st q).support, ∀ d, z.1.2 = .hdl d → RunPost A O (k d) z.2 Q) :
    RunPost A O (askHdl q fail k) st Q := by
  unfold askHdl
  refine runPost_ask A O q _ st Q fun r hr => ?_
  split
  · rename_i d hd
    exact hk r hr d hd
  · rename_i hne
    exact hfail r hr hne

theorem runPost_askKey_z {S α : Type} (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))
    (q : KQ W Tr Hs Sec) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : Sec → Bool → HProg W Tr Hs VK SK Sig Sec α) (st : S) (Q : α × S → Prop)
    (hfail : ∀ z ∈ (O st q).support, (∀ v b, z.1.2 ≠ .key v b) → RunPost A O fail z.2 Q)
    (hk : ∀ z ∈ (O st q).support, ∀ v b, z.1.2 = .key v b → RunPost A O (k v b) z.2 Q) :
    RunPost A O (askKey q fail k) st Q := by
  unfold askKey
  refine runPost_ask A O q _ st Q fun r hr => ?_
  split
  · rename_i v b hv
    exact hk r hr v b hv
  · rename_i hne
    exact hfail r hr hne

omit [Fintype Sec] [Nonempty Sec] in
theorem appKind {n : KSName} (hn : n ∈ appKeyNames) : (tlsInst π).G.kind n = .xpd .AS := by
  simp only [appKeyNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl <;> rfl

/-- **A failed expand step at an application name**: the game has ended or the step fails by
`AppOK`. -/
theorem appXpd_fail {st : (ksCopy π).State} {n : KSName} (hn : n ∈ appKeyNames) (h : KHd W Tr)
    (t : Tr) (hh : h.name = .AS)
    (hrc : (hubAns (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)).rc st.2.2 h)
    {z} (hz : z ∈ ((ksCopy π).oracle () st ⟨.key n, .xpd h t⟩).support)
    (hne : ∀ g, z.1.2 ≠ .hdl g) : z.2.2.2.1.isSome ∨ ¬ AppOK π n h t := by
  by_cases hl : st.2.2.1.isSome = true
  · exact Or.inl (ksCopy_latch_mono π st _ hl z hz)
  have hl' : st.2.2.1 = none := by simpa using hl
  by_cases hok : AppOK π n h t
  · obtain ⟨hc, hlab, -⟩ := hok
    obtain ⟨l, hl2⟩ := Option.isSome_iff_exists.mp hlab
    rcases ksCopy_xpd_live π hl' (appKind π hn) (l := l) (by exact hl2) h t hh hc hrc z hz with
      e | e
    · exact absurd e (hne _)
    · exact Or.inl e
  · exact Or.inr hok

/-- **A failed read at an application name**: the game has ended or the name is no output
name. -/
theorem appGet_fail {st : (ksCopy π).State} (hs : SplitInv (tlsInst π) appKeyNames st)
    (g : KHd W Tr)
    (hrc : (hubAns (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)).rc st.2.2 g)
    {z} (hz : z ∈ ((ksCopy π).oracle () st ⟨.key g.name, .get g⟩).support)
    (hne : ∀ v b, z.1.2 ≠ .key v b) : z.2.2.2.1.isSome ∨ π.O g.name = false := by
  by_cases hl : st.2.2.1.isSome = true
  · exact Or.inl (ksCopy_latch_mono π st _ hl z hz)
  have hl' : st.2.2.1 = none := by simpa using hl
  by_cases hO : π.O g.name = true
  · obtain ⟨-, -, v, b, e⟩ := gksSplit_get (tlsInst π) appKeyNames hs hl' g.name hO g rfl hrc hz
    exact absurd e (hne v b)
  · exact Or.inr (by simpa using hO)

local notation "𝕳" => hubAns (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)

theorem rc_step {st : (ksCopy π).State} (hs : SplitInv (tlsInst π) appKeyNames st)
    {q : KQ W Tr Hs Sec} {z} (hz : z ∈ ((ksCopy π).oracle () st q).support) {g : KHd W Tr}
    (h : (𝕳).rc st.2.2 g) : (𝕳).rc z.2.2.2 g :=
  (ksOracle_inv 𝕳 hs hz).2.1 g h

/-- **The ten queries of `appKeys` with the new entries of the application tables**: the new
entries are among the four handles of the attempt; a failure leaves no new entry or a failed
attempt (`BadAt`); after the ten answers the keys are recorded at the handles. -/
theorem appKeys_track (hF : SplitFacts π) (σ0 : (ksCopy π).State) (a0 : Tr) (hHS : KHd W Tr)
    (tSF tCF : Tr) {α : Type} (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : TKey Sec → HProg W Tr Hs VK SK Sig Sec α) (Q : α × (ksCopy π).State → Prop)
    (T : KHd W Tr → Sec → Prop) (st : (ksCopy π).State) (hC : KCtx π T st)
    (hN : NewSub π σ0 (fun _ => False) st)
    (hfail : ∀ st', KCtx π T st' → NewSub π σ0 (D4 a0 (hHS, tSF) tCF) st' →
      (NewSub π σ0 (fun _ => False) st' ∨ BadAt π a0 (hHS, tSF) tCF st') →
      RunPost A ((ksCopy π).oracle ()) fail st' Q)
    (hk : ∀ st' kk, KCtx π T st' → NewSub π σ0 (D4 a0 (hHS, tSF) tCF) st' →
      KeysAt π a0 (hHS, tSF) kk st' → TabKey π st' (appHdl a0 .RM (hHS, tCF)) kk.2.2.2 →
      RunPost A ((ksCopy π).oracle ()) (k kk) st' Q) :
    RunPost A ((ksCopy π).oracle ()) (appKeys a0 hHS tSF tCF fail k) st Q := by
  have nF : ∀ st', NewSub π σ0 (fun _ => False) st' →
      NewSub π σ0 (D4 a0 (hHS, tSF) tCF) st' := fun st' h => h.mono fun _ h => h.elim
  have hCAT : KSName.CAT ∈ appKeyNames := by simp [appKeyNames]
  have hSAT : KSName.SAT ∈ appKeyNames := by simp [appKeyNames]
  have hEAM : KSName.EAM ∈ appKeyNames := by simp [appKeyNames]
  have hRM : KSName.RM ∈ appKeyNames := by simp [appKeyNames]
  unfold appKeys
  -- the handshake salt
  refine runPost_askHdl_z A _ _ _ _ _ Q (fun z hz _ => ?_) fun z1 hz1 d1 hd1 => ?_
  · have N := newSub_off π hN _ (nuL_off_xpd (by simp [appKeyNames]) _ _) z hz
    exact hfail z.2 (hC.step π hF hz) (nF _ N) (Or.inl N)
  obtain rfl := (gksSplit_xpd (tlsInst π) appKeyNames hC.1 .HSalt hHS a0 hz1).2 d1 hd1
  have hC1 := hC.step π hF hz1
  have N1 := newSub_off π hN _ (nuL_off_xpd (by simp [appKeyNames]) _ _) z1 hz1
  -- the master secret
  refine runPost_askHdl_z A _ _ _ _ _ Q (fun z hz _ => ?_) fun z2 hz2 d2 hd2 => ?_
  · have N := newSub_off π N1 _ (nuL_off_xtr (by simp [appKeyNames]) _ _) z hz
    exact hfail z.2 (hC1.step π hF hz) (nF _ N) (Or.inl N)
  have r2 := ((ksOracle_xtr 𝕳 hC1.1 .AS _ _ hz2).2.2 _ hd2).2
  obtain rfl := hF.xtr z1.2 _ hC1.1 z2 hz2 d2 hd2
  have hC2 := hC1.step π hF hz2
  have N2 := newSub_off π N1 _ (nuL_off_xtr (by simp [appKeyNames]) _ _) z2 hz2
  -- CATS
  refine runPost_askHdl_z A _ _ _ _ _ Q (fun z hz hne => ?_) fun z3 hz3 d3 hd3 => ?_
  · have N := newSub_xpd π N2 .CAT _ tSF z hz
    refine hfail z.2 (hC2.step π hF hz)
      (N.mono fun g h => by simp only [D4, appHdl, asHdl] at h ⊢; tauto) (Or.inr ?_)
    rcases appXpd_fail π hCAT _ tSF rfl r2 hz hne with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨.CAT, by simp, h⟩)
  have r3 := ((ksOracle_xpd 𝕳 hC2.1 .CAT _ tSF hz3).2.2 _ hd3).2
  obtain rfl := (gksSplit_xpd (tlsInst π) appKeyNames hC2.1 .CAT _ tSF hz3).2 d3 hd3
  have hC3 := hC2.step π hF hz3
  have N3 := newSub_xpd π N2 .CAT _ tSF z3 hz3
  have r2' := rc_step π hC2.1 hz3 r2
  -- SATS
  refine runPost_askHdl_z A _ _ _ _ _ Q (fun z hz hne => ?_) fun z4 hz4 d4 hd4 => ?_
  · have N := newSub_xpd π N3 .SAT _ tSF z hz
    refine hfail z.2 (hC3.step π hF hz)
      (N.mono fun g h => by simp only [D4, appHdl, asHdl] at h ⊢; tauto) (Or.inr ?_)
    rcases appXpd_fail π hSAT _ tSF rfl r2' hz hne with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨.SAT, by simp, h⟩)
  have r4 := ((ksOracle_xpd 𝕳 hC3.1 .SAT _ tSF hz4).2.2 _ hd4).2
  obtain rfl := (gksSplit_xpd (tlsInst π) appKeyNames hC3.1 .SAT _ tSF hz4).2 d4 hd4
  have hC4 := hC3.step π hF hz4
  have N4 := newSub_xpd π N3 .SAT _ tSF z4 hz4
  have r2'' := rc_step π hC3.1 hz4 r2'
  have r3' := rc_step π hC3.1 hz4 r3
  -- EMS
  refine runPost_askHdl_z A _ _ _ _ _ Q (fun z hz hne => ?_) fun z5 hz5 d5 hd5 => ?_
  · have N := newSub_xpd π N4 .EAM _ tSF z hz
    refine hfail z.2 (hC4.step π hF hz)
      (N.mono fun g h => by simp only [D4, appHdl, asHdl] at h ⊢; tauto) (Or.inr ?_)
    rcases appXpd_fail π hEAM _ tSF rfl r2'' hz hne with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨.EAM, by simp, h⟩)
  have r5 := ((ksOracle_xpd 𝕳 hC4.1 .EAM _ tSF hz5).2.2 _ hd5).2
  obtain rfl := (gksSplit_xpd (tlsInst π) appKeyNames hC4.1 .EAM _ tSF hz5).2 d5 hd5
  have hC5 := hC4.step π hF hz5
  have N5 := newSub_xpd π N4 .EAM _ tSF z5 hz5
  have r2₃ := rc_step π hC4.1 hz5 r2''
  have r3₂ := rc_step π hC4.1 hz5 r3'
  have r4' := rc_step π hC4.1 hz5 r4
  -- RMS
  refine runPost_askHdl_z A _ _ _ _ _ Q (fun z hz hne => ?_) fun z6 hz6 d6 hd6 => ?_
  · have N := newSub_xpd π N5 .RM _ tCF z hz
    refine hfail z.2 (hC5.step π hF hz)
      (N.mono fun g h => by simp only [D4, appHdl, asHdl] at h ⊢; tauto) (Or.inr ?_)
    rcases appXpd_fail π hRM _ tCF rfl r2₃ hz hne with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have r6 := ((ksOracle_xpd 𝕳 hC5.1 .RM _ tCF hz6).2.2 _ hd6).2
  obtain rfl := (gksSplit_xpd (tlsInst π) appKeyNames hC5.1 .RM _ tCF hz6).2 d6 hd6
  have hC6 := hC5.step π hF hz6
  have N6 : NewSub π σ0 (D4 a0 (hHS, tSF) tCF) z6.2 :=
    (newSub_xpd π N5 .RM _ tCF z6 hz6).mono fun g h => by
      simp only [D4, appHdl, asHdl] at h ⊢; tauto
  have c3 := rc_step π hC5.1 hz6 r3₂
  have c4 := rc_step π hC5.1 hz6 r4'
  have c5 := rc_step π hC5.1 hz6 r5
  -- the four reads
  refine runPost_askKey_z A _ _ _ _ _ Q (fun z hz hne => ?_) fun y1 hy1 v1 b1 hv1 => ?_
  · refine hfail z.2 (hC6.step π hF hz) (newSub_off π N6 _ (nuL_off_get _ _) z hz) (Or.inr ?_)
    rcases appGet_fail π hC6.1 _ c3 hz hne with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨.CAT, by simp, fun h' => Bool.false_ne_true (h.symm.trans h'.2.2)⟩)
  have t1 : TabKey π y1.2 (.xpd .CAT (.xtr .AS (.xpd .HSalt hHS a0) (.const .ZeroIKM)) tSF) v1 :=
    hF.get z6.2 _ hC6.1 y1 hy1 v1 b1 hv1
  have hE1 := (hC6.step π hF hy1).add π t1
  have M1 := newSub_off π N6 _ (nuL_off_get _ _) y1 hy1
  have c4' := rc_step π hC6.1 hy1 c4
  have c5' := rc_step π hC6.1 hy1 c5
  have c6' := rc_step π hC6.1 hy1 r6
  refine runPost_askKey_z A _ _ _ _ _ Q (fun z hz hne => ?_) fun y2 hy2 v2 b2 hv2 => ?_
  · refine hfail z.2 ((hE1.step π hF hz).mono π fun g k hg => Or.inl hg)
      (newSub_off π M1 _ (nuL_off_get _ _) z hz) (Or.inr ?_)
    rcases appGet_fail π hE1.1 _ c4' hz hne with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨.SAT, by simp, fun h' => Bool.false_ne_true (h.symm.trans h'.2.2)⟩)
  have t2 : TabKey π y2.2 (.xpd .SAT (.xtr .AS (.xpd .HSalt hHS a0) (.const .ZeroIKM)) tSF) v2 :=
    hF.get y1.2 _ hE1.1 y2 hy2 v2 b2 hv2
  have hE2 := (hE1.step π hF hy2).add π t2
  have M2 := newSub_off π M1 _ (nuL_off_get _ _) y2 hy2
  have c5'' := rc_step π hE1.1 hy2 c5'
  have c6'' := rc_step π hE1.1 hy2 c6'
  refine runPost_askKey_z A _ _ _ _ _ Q (fun z hz hne => ?_) fun y3 hy3 v3 b3 hv3 => ?_
  · refine hfail z.2 ((hE2.step π hF hz).mono π fun g k hg => Or.inl (Or.inl hg))
      (newSub_off π M2 _ (nuL_off_get _ _) z hz) (Or.inr ?_)
    rcases appGet_fail π hE2.1 _ c5'' hz hne with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨.EAM, by simp, fun h' => Bool.false_ne_true (h.symm.trans h'.2.2)⟩)
  have t3 : TabKey π y3.2 (.xpd .EAM (.xtr .AS (.xpd .HSalt hHS a0) (.const .ZeroIKM)) tSF) v3 :=
    hF.get y2.2 _ hE2.1 y3 hy3 v3 b3 hv3
  have hE3 := (hE2.step π hF hy3).add π t3
  have M3 := newSub_off π M2 _ (nuL_off_get _ _) y3 hy3
  have c6₃ := rc_step π hE2.1 hy3 c6''
  refine runPost_askKey_z A _ _ _ _ _ Q (fun z hz hne => ?_) fun y4 hy4 v4 b4 hv4 => ?_
  · refine hfail z.2 ((hE3.step π hF hz).mono π fun g k hg => Or.inl (Or.inl (Or.inl hg)))
      (newSub_off π M3 _ (nuL_off_get _ _) z hz) (Or.inr ?_)
    rcases appGet_fail π hE3.1 _ c6₃ hz hne with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr fun h' => Bool.false_ne_true (h.symm.trans h'.2.2))
  have t4 : TabKey π y4.2 (.xpd .RM (.xtr .AS (.xpd .HSalt hHS a0) (.const .ZeroIKM)) tCF) v4 :=
    hF.get y3.2 _ hE3.1 y4 hy4 v4 b4 hv4
  have hD4 := hE3.step π hF hy4
  exact hk y4.2 (v1, v2, v3, v4) (hD4.mono π fun g k hg => Or.inl (Or.inl (Or.inl hg)))
    (newSub_off π M3 _ (nuL_off_get _ _) y4 hy4)
    ⟨hD4.2 _ _ (Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩))),
      hD4.2 _ _ (Or.inl (Or.inr ⟨rfl, rfl⟩)), hD4.2 _ _ (Or.inr ⟨rfl, rfl⟩)⟩ t4

end AppKeysTrack


section DelivNewOK

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The new entries of the application tables after an activation are not orphans**: each is
dead, or the game has ended, or it is a handle of a recorded completion with a key. -/
def NewOK (a0 : Tr) (σ0 : (ksCopy π).State) (z : KRSt W Tr VK SK Sec × (ksCopy π).State) :
    Prop :=
  ∀ g, g.name ∈ appKeyNames → tabOf π z.2 g ≠ none → tabOf π σ0 g = none →
    z.2.2.2.1.isSome ∨ DeadAt A π a0 z.2 g ∨
      ∃ y d kk, z.1.done y = some d ∧ keyOf z.1.st y = some kk ∧ AppHdlOf A π z.2 a0 d g

variable {A π}

omit [Fintype Sec] [Nonempty Sec] in
theorem newOK_none {a0 : Tr} {σ0 st : (ksCopy π).State} (hN : NewSub π σ0 (fun _ => False) st)
    (s' : KRSt W Tr VK SK Sec) : NewOK A π a0 σ0 (s', st) :=
  fun g hg h1 h2 => (hN g hg h1 h2).elim

omit [Fintype Sec] [Nonempty Sec] in
theorem d4_appHdl {a0 : Tr} {st : (ksCopy π).State} {d : KHd W Tr × Tr} {tCF : Tr} {cf : Sec}
    {g : KHd W Tr} (hD : D4 a0 d tCF g) (hc : ChtAt A π st d cf) (ht : tCF = A.trCF d.2 cf) :
    AppHdlOf A π st a0 d g := by
  rcases hD with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · subst ht
    exact Or.inr (Or.inr (Or.inr ⟨cf, hc, h⟩))

omit [Fintype Sec] [Nonempty Sec] in
theorem newOK_bad {a0 : Tr} {σ0 st : (ksCopy π).State} {d : KHd W Tr × Tr} {tCF : Tr}
    {cf : Sec} (hN : NewSub π σ0 (D4 a0 d tCF) st) (hc : ChtAt A π st d cf)
    (ht : tCF = A.trCF d.2 cf)
    (hB : NewSub π σ0 (fun _ => False) st ∨ BadAt π a0 d tCF st) (s' : KRSt W Tr VK SK Sec) :
    NewOK A π a0 σ0 (s', st) := by
  intro g hg h1 h2
  rcases hB with hB | hB
  · exact (hB g hg h1 h2).elim
  have ha := d4_appHdl (hN g hg h1 h2) hc ht
  rcases hB with hl | hB | hB
  · exact Or.inl hl
  · exact Or.inr (Or.inl ⟨d, ha, Or.inl hB⟩)
  · subst ht
    exact Or.inr (Or.inl ⟨d, ha, Or.inr ⟨cf, hc, hB⟩⟩)

omit [Fintype Sec] [Nonempty Sec] in
theorem newOK_succ {a0 : Tr} {σ0 st : (ksCopy π).State} {d : KHd W Tr × Tr} {tCF : Tr}
    {cf : Sec} (hN : NewSub π σ0 (D4 a0 d tCF) st) (hc : ChtAt A π st d cf)
    (ht : tCF = A.trCF d.2 cf) (s' : KRSt W Tr VK SK Sec) (y : Inst) {kk : TKey Sec}
    (hd : s'.done y = some d) (hk : keyOf s'.st y = some kk) : NewOK A π a0 σ0 (s', st) :=
  fun g hg h1 h2 => Or.inr (Or.inr ⟨y, d, kk, hd, hk, d4_appHdl (hN g hg h1 h2) hc ht⟩)

omit [Fintype Sec] [Nonempty Sec] in
theorem kSetKey_done_key (s : KRSt W Tr VK SK Sec) (x : Inst) (r : Rec (TKey Sec))
    (hr : s.st.recs x = some r) (k : TKey Sec) (h : KHd W Tr) (t : Tr) :
    (kSetKey s x k h t).done x = some (h, t) ∧ keyOf (kSetKey s x k h t).st x = some k := by
  obtain ⟨e1, -, -, e4, -⟩ := kSetKey_recs s x r hr k h t
  refine ⟨by rw [e4]; simp, ?_⟩
  simp [FAKE.keyOf, e1]

variable (A π)

theorem runPost_hsSecrets_new (hF : SplitFacts π) {T : KHd W Tr → Sec → Prop}
    {σ0 st : (ksCopy π).State} (hC : KCtx π T st) (hN : NewSub π σ0 (fun _ => False) st)
    {α : Type} (a0 : Tr) (sh : ℕ × W) (t1 : Tr) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α) (Q : α × (ksCopy π).State → Prop)
    (hfail : ∀ st', KCtx π T st' → NewSub π σ0 (fun _ => False) st' →
      RunPost A ((ksCopy π).oracle ()) fail st' Q)
    (hk : ∀ st' hk', KCtx π T st' → NewSub π σ0 (fun _ => False) st' →
      hk'.hC = .xpd .CHT hk'.hs t1 → TabKey π st' hk'.hC hk'.cht →
      RunPost A ((ksCopy π).oracle ()) (k hk') st' Q) :
    RunPost A ((ksCopy π).oracle ()) (hsSecrets a0 sh t1 fail k) st Q := by
  unfold hsSecrets
  refine runPost_askHdl_z A _ _ _ _ _ Q (fun z hz _ => hfail z.2 (hC.step π hF hz)
    (newSub_off π hN _ (nuL_off_xtr (by simp [appKeyNames]) _ _) z hz)) fun z1 hz1 d1 _ => ?_
  have hC1 := hC.step π hF hz1
  have N1 := newSub_off π hN _ (nuL_off_xtr (by simp [appKeyNames]) _ _) z1 hz1
  refine runPost_askHdl_z A _ _ _ _ _ Q (fun z hz _ => hfail z.2 (hC1.step π hF hz)
    (newSub_off π N1 _ (nuL_off_xpd (by simp [appKeyNames]) _ _) z hz)) fun z2 hz2 d2 _ => ?_
  have hC2 := hC1.step π hF hz2
  have N2 := newSub_off π N1 _ (nuL_off_xpd (by simp [appKeyNames]) _ _) z2 hz2
  refine runPost_askHdl_z A _ _ _ _ _ Q (fun z hz _ => hfail z.2 (hC2.step π hF hz)
    (newSub_off π N2 _ (nuL_off_xtr (by simp [appKeyNames]) _ _) z hz)) fun z3 hz3 d3 _ => ?_
  have hC3 := hC2.step π hF hz3
  have N3 := newSub_off π N2 _ (nuL_off_xtr (by simp [appKeyNames]) _ _) z3 hz3
  refine runPost_askHdl_z A _ _ _ _ _ Q (fun z hz _ => hfail z.2 (hC3.step π hF hz)
    (newSub_off π N3 _ (nuL_off_xpd (by simp [appKeyNames]) _ _) z hz)) fun z4 hz4 d4 hd4 => ?_
  obtain rfl := (gksSplit_xpd (tlsInst π) appKeyNames hC3.1 .CHT d3 t1 hz4).2 d4 hd4
  have hC4 := hC3.step π hF hz4
  have N4 := newSub_off π N3 _ (nuL_off_xpd (by simp [appKeyNames]) _ _) z4 hz4
  refine runPost_askHdl_z A _ _ _ _ _ Q (fun z hz _ => hfail z.2 (hC4.step π hF hz)
    (newSub_off π N4 _ (nuL_off_xpd (by simp [appKeyNames]) _ _) z hz)) fun z5 hz5 d5 _ => ?_
  have hC5 := hC4.step π hF hz5
  have N5 := newSub_off π N4 _ (nuL_off_xpd (by simp [appKeyNames]) _ _) z5 hz5
  refine runPost_askKey_z A _ _ _ _ _ Q (fun z hz _ => hfail z.2 (hC5.step π hF hz)
    (newSub_off π N5 _ (nuL_off_get _ _) z hz)) fun z6 hz6 v6 b6 hv6 => ?_
  have t6 : TabKey π z6.2 (.xpd .CHT d3 t1) v6 := hF.get z5.2 _ hC5.1 z6 hz6 v6 b6 hv6
  have hE6 := (hC5.step π hF hz6).add π t6
  have N6 := newSub_off π N5 _ (nuL_off_get _ _) z6 hz6
  refine runPost_askKey_z A _ _ _ _ _ Q (fun z hz _ => hfail z.2
    ((hE6.step π hF hz).mono π fun g k hg => Or.inl hg)
    (newSub_off π N6 _ (nuL_off_get _ _) z hz)) fun z7 hz7 v7 b7 hv7 => ?_
  have hC7 := hE6.step π hF hz7
  exact hk z7.2 _ (hC7.mono π fun g k hg => Or.inl hg) (newSub_off π N6 _ (nuL_off_get _ _) z7 hz7)
    rfl (hC7.2 _ _ (Or.inr ⟨rfl, rfl⟩))

theorem kSrvFin_newOK (hF : SplitFacts π) (a0 : Tr) (s : KRSt W Tr VK SK Sec)
    (st : (ksCopy π).State) (hK : KeyTab4 A π a0 s st) (x : Inst) (cfin : Sec) :
    RunPost A ((ksCopy π).oracle ()) (kSrvFin (Hs := Hs) A a0 s x cfin) st
      (fun z => NewOK A π a0 st (z.1.1, z.2)) := by
  unfold kSrvFin
  rcases hr : s.st.recs x with _ | r
  · exact runPost_ret A _ _ _ _ (newOK_none (newSub_base π st) _)
  rcases hs : s.srv x with _ | q
  · exact runPost_ret A _ _ _ _ (newOK_none (newSub_base π st) _)
  simp only
  split_ifs with hg
  · refine appKeys_track A π hF st a0 q.2.1 q.1 (A.trCF q.1 q.2.2) _ _ _
      (fun g k => TabKey π st g k) st ⟨hK.1, fun _ _ h => h⟩ (newSub_base π st)
      (fun st' hC' hN' hB => runPost_ret A _ _ _ _
        (newOK_bad hN' ((hK.2.2 x q hs).persist hC'.2) rfl hB _))
      (fun st' kk hC' hN' _ _ => runPost_ret A _ _ _ _ ?_)
    obtain ⟨e1, e2⟩ := kSetKey_done_key s x r hr kk q.2.1 q.1
    exact newOK_succ hN' ((hK.2.2 x q hs).persist hC'.2) rfl _ x e1 e2
  · exact runPost_ret A _ _ _ _ (newOK_none (newSub_base π st) _)

theorem kCliRecv_newOK (hF : SplitFacts π) (a0 : Tr) (f : Bool) (s : KRSt W Tr VK SK Sec)
    (st : (ksCopy π).State) (hK : KeyTab4 A π a0 s st) (x : Inst) (Y : W) (sg : Sig) (sf : Sec) :
    RunPost A ((ksCopy π).oracle ()) (kCliRecv (Hs := Hs) A a0 f s x Y sg sf) st
      (fun z => NewOK A π a0 st (z.1.1, z.2)) := by
  unfold kCliRecv
  rcases hr : s.st.recs x with _ | r
  · exact runPost_ret A _ _ _ _ (newOK_none (newSub_base π st) _)
  rcases he : s.eph x with _ | pe
  · exact runPost_ret A _ _ _ _ (newOK_none (newSub_base π st) _)
  simp only
  split_ifs with hg
  · refine runPost_ltProg A _ s r.peer _ st _ fun l s₁ hl hst hlog hsrv heph hcnt hdone => ?_
    refine runPost_hsSecrets_new A π hF (T := fun g k => TabKey π st g k) ⟨hK.1, fun _ _ h => h⟩
      (newSub_base π st) _ _ _ _ _ _ (fun st' _ hN' => runPost_ret A _ _ _ _ (newOK_none hN' _))
      fun st' hk' hC' hN' hhC hcht => ?_
    refine runPost_fin A _ _ _ _ _ _ _ _ ?_
    split_ifs with hv
    · refine runPost_fin A _ _ _ _ _ _ _ _ ?_
      refine appKeys_track A π hF st a0 hk'.hs _ _ _ _ _
        (fun g k => TabKey π st g k ∨ (g = hk'.hC ∧ k = hk'.cht)) st' (hC'.add π hcht) hN'
        (fun st'' hC'' hN'' hB => runPost_ret A _ _ _ _ (newOK_bad hN''
          ⟨_, l.1, sg, sf, hk'.cht, rfl, hhC ▸ hC''.2 _ _ (Or.inr ⟨rfl, rfl⟩), rfl⟩ rfl hB _))
        (fun st'' kk hC'' hN'' _ _ => runPost_ret A _ _ _ _ ?_)
      obtain ⟨e1, e2⟩ := kSetKey_done_key s₁ x r (by rw [hst]; exact hr) kk hk'.hs _
      exact newOK_succ hN''
        ⟨_, l.1, sg, sf, hk'.cht, rfl, hhC ▸ hC''.2 _ _ (Or.inr ⟨rfl, rfl⟩), rfl⟩ rfl _ x e1 e2
    · exact runPost_ret A _ _ _ _ (newOK_none hN' _)
  · exact runPost_ret A _ _ _ _ (newOK_none (newSub_base π st) _)

end DelivNewOK


section DelivNoOrphan

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A delivery leaves no orphan handle** in the application tables of the left run: new
entries are dead, end the game, or belong to the completion; old entries keep their reason. -/
theorem deliv_noOrphan (hu : ∀ v, v ∈ π.u.support) (w : TKey Sec)
    {σ : KRSt W Tr VK SK Sec × (ksCopy π).State} (hK : KeyTab4 A π π.F.a0 σ.1 σ.2)
    (hJ : NoOrphan A π π.F.a0 σ) {e : TEv W Tr Sig Sec} {x : Inst} (he : DelivEv e x)
    {r} (hr : r ∈ (OracleAdv.run (ovTop π (pOf w))
      ((kAdv (Hs := Hs) A π.F.a0 true σ.1 e).toAdv A) σ.2).support) :
    NoOrphan A π π.F.a0 (r.1.1, r.2) := by
  have hr' := run_ovTop_pOf_support π hu w _ σ.2 hr
  have hNew : NewOK A π π.F.a0 σ.2 (r.1.1, r.2) := by
    rcases he with ⟨Y, sg, sf, rfl⟩ | ⟨cfin, rfl⟩
    · exact kCliRecv_newOK A π (splitFacts π) _ true σ.1 σ.2 hK (x.1, x.2) Y sg sf r hr'
    · exact kSrvFin_newOK A π (splitFacts π) _ σ.1 σ.2 hK (x.1, x.2) cfin r hr'
  intro g kb hg hk
  by_cases h0 : tabOf π σ.2 g = none
  · exact hNew g hg (by rw [hk]; simp) h0
  obtain ⟨kb', hkb'⟩ := Option.ne_none_iff_exists'.mp h0
  have hp := run_tabKey_persist π hu w _ σ.2 hK.1 r hr
  rcases hJ g kb' hg hkb' with hl | hd | ⟨y, d, kk, h1, h2, h3⟩
  · exact Or.inl (OracleAdv.run_support_inv _ (fun s => s.2.2.1.isSome = true)
      (fun s d x hs hx => ksCopy_latch_mono π s d hs x hx) _ σ.2 hl r hr')
  · exact Or.inr (Or.inl (hd.persist hp))
  rcases run_deliv_compOut A (ovTop π (pOf w)) _ σ.1 e x he _ r hr with
      ⟨ht, -⟩ | ⟨s₁, k, hh, tr, rr, ht, -, hq1, hrr, hkr, -, -⟩
  · refine Or.inr (Or.inr ⟨y, d, kk, by rw [ht.done]; exact h1, ?_, AppHdlOf.persist A h3 hp⟩)
    simp only [FAKE.keyOf, ht.recs]
    simpa only [FAKE.keyOf] using h2
  · have hyx : y ≠ x := by
      rintro rfl
      simp [FAKE.keyOf, hrr, hkr] at h2
    obtain ⟨e1, -, -, e4, -⟩ := kSetKey_recs s₁ x rr (by rw [ht.recs]; exact hrr) k hh tr
    refine Or.inr (Or.inr ⟨y, d, kk, ?_, ?_, AppHdlOf.persist A h3 hp⟩)
    · rw [hq1, e4, Function.update_of_ne hyx, ht.done]
      exact h1
    · rw [hq1]
      simp only [FAKE.keyOf, e1, Function.update_of_ne hyx, ht.recs]
      simpa only [FAKE.keyOf] using h2

end DelivNoOrphan


section NoOrphanRes6

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The bound with the single residue `hKey`**: `deliv_noOrphan` discharges `hNo`. -/
theorem splitGapKS_le_of_noOrphan_res6 (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (hKey : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          (σ.1.done x = none → (r.1.1.done x).isSome →
              ∀ d kL kR rr r', y.1.1.st.recs x = some rr → y.2.recs x = some r' →
                RecLink rr r' → r.1.1.done x = some d → keyOf r.1.1.st x = some kL →
                keyOf q.1.1.st x = some kR →
                kL = if (q.1.1.done (x.1, rr.peer)).all (· = d) then newKeyVal y.2 x r' kR w
                  else w))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  have hu' : ∀ v, v ∈ (sodhOf G π0).u.support := fun v => by rw [hu]; simp
  exact splitGapKS_le_of_noOrphan_res5 A G π0 hT hu
    (fun σ e x hK hJ he w r hr => deliv_noOrphan A (sodhOf G π0) hu' w hK hJ he hr) hKey Z

end NoOrphanRes6


section FreshPartner

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

omit [Fintype Sec] [Nonempty Sec] in
/-- The exposure of the functionality record of a session agrees with that of the copy record
of a session without key. -/
theorem exposed_link {s : KRSt W Tr VK SK Sec} {t : St (TKey Sec)} (hL : Link A s t) {x : Inst}
    {rr r' : Rec (TKey Sec)} (hl : RecLink rr r') (hk : rr.key = none) :
    Exposed t x r' ↔ Exposed s.st x rr := by
  unfold Exposed
  rw [hL.corrupt, hl.peer, hl.status (by simp [hk])]

/-- **The key that the functionality gives a fresh session at a completion of its partner**: when
a session `z` completed before at the completion `d` of `x`, it is the partner of `x`, it holds a
key in the functionality, and that key is the key `newKeyVal` gives `x`. -/
theorem fresh_partner_key (hT : TLSSquareGDH.TrInj A.toTrOps)
    {y : KSimSt π VK SK Sig × St (TKey Sec)} (hW : World A y.1.1 y.2)
    {e : TEv W Tr Sig Sec} {x : Inst} (he : DelivEv e x) {rr r' : Rec (TKey Sec)}
    (hrr : y.1.1.st.recs x = some rr) (hx : ¬ Exposed y.1.1.st x rr)
    (hr' : y.2.recs x = some r') (hl : RecLink rr r')
    (p' : KSName → Option Sec)
    {q : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × (ksCopy π).State}
    (hq : q ∈ (OracleAdv.run (ovTop π p')
      ((kAdv (Hs := Hs) A π.F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support)
    (h0 : y.1.1.done x = none) {d : KHd W Tr × Tr} (hdq : q.1.1.done x = some d)
    {z : Inst} (hz : y.1.1.done z = some d) (kR kf : TKey Sec) :
    z = (x.1, rr.peer) ∧ ∃ kk, keyOf y.2 z = some kk ∧ newKeyVal y.2 x r' kR kf = kk := by
  obtain ⟨hI, hL, hIc⟩ := hW
  have hI' : DoneInv A q.1.1 :=
    support_run_toAdv A _ _ _ (kAdv_doneInv A _ true y.1.1 hI e) _ q hq
  rcases run_deliv_compOut A (ovTop π p') _ y.1.1 e x he _ q hq with
    ⟨ht, -⟩ | ⟨s₁, k, h, tr, r0, ht, -, hq1, hr0, hkr, hini, -⟩
  · rw [ht.done, h0] at hdq
    exact absurd hdq (by simp)
  rw [hrr] at hr0
  obtain rfl := Option.some.inj hr0
  have hzx : z ≠ x := by
    rintro rfl
    rw [h0] at hz
    exact absurd hz (by simp)
  obtain ⟨e1, -, -, e4, -⟩ := kSetKey_recs s₁ x rr (by rw [ht.recs]; exact hrr) k h tr
  have hd : d = (h, tr) := by
    rw [hq1, e4] at hdq
    simpa using hdq.symm
  subst hd
  obtain ⟨rz, hrz, -⟩ := hI.2 z _ hz
  have hrzq : q.1.1.st.recs z = some rz := by
    rw [hq1, e1, Function.update_of_ne hzx, ht.recs]
    exact hrz
  have hrxq : q.1.1.st.recs x = some { rr with key := some k } := by
    rw [hq1, e1, Function.update_self]
  have hdzq : q.1.1.done z = some (h, tr) := by
    rw [hq1, e4, Function.update_of_ne hzx, ht.done]
    exact hz
  rcases done_eq_partner A hT q.1.1 hI' hrxq hrzq (by rw [hq1, e4]; simp) hdzq with
    hxz | ⟨p1, p2, p3, p4⟩
  · exact absurd hxz.symm hzx
  simp only at p3 p4
  have hzeq : z = (x.1, rr.peer) := Prod.ext p1 p3.symm
  refine ⟨hzeq, ?_⟩
  obtain ⟨rz', hrz', hlz⟩ := optLink_some (hL.recs z) hrz
  have hks : rz.key.isSome := by
    have := hL.doneKey z
    rw [hz] at this
    simpa [FAKE.keyOf, hrz] using this.symm
  have hks' : rz'.key.isSome := by
    have e := hlz.keyNone
    rw [Option.isNone_eq_false_iff.mpr hks] at e
    exact Option.isNone_eq_false_iff.mp e
  obtain ⟨kk, hkk⟩ := Option.isSome_iff_exists.mp hks'
  refine ⟨kk, by simp [FAKE.keyOf, hrz', hkk], ?_⟩
  have hxF : ¬ Exposed y.2 x r' := fun h' => hx ((exposed_link A hL hl hkr).mp h')
  rcases hst : rz'.status with _ | _ | _
  · exact absurd hst (hlz.keyed (by rw [hkk]; rfl))
  · exfalso
    rcases hL.cert z rz rz' hrz hrz' hst with c | c | c
    · exact hx (Or.inr (Or.inl (by rw [p3]; exact c)))
    · exact hx (Or.inl (by rw [← p2]; exact c))
    · have hresp : rz.role = .responder := hlz.copyComp c
      have hinit : rr.role = .initiator := role_ne _ _ p4.symm hresp
      obtain ⟨qs, hqs, hdqs⟩ := hL.doneSrv z rz _ hrz hresp hz
      obtain ⟨r0, hr0, X, Y, vk, sg, sf, hform⟩ := hI.1 z qs hqs
      rw [hrz] at hr0
      obtain rfl := Option.some.inj hr0
      simp only [cliSrv, hresp, reduceCtorEq, ↓reduceIte] at hform
      obtain ⟨pe, Y', vk', sg', sf', hpe, htx⟩ := hini hinit
      have htr : tr = qs.1 := (Prod.mk.inj hdqs).2
      exact imp_clash A hT hIc hrz c hqs hform hpe (htx.symm.trans htr) p1.symm p2.symm
  · unfold newKeyVal
    rw [ite_eq_right hxF, hl.peer, ← hzeq, hrz']
    have hP : Partner x r' rz' := ⟨by rw [hlz.peer, p2], by rw [hlz.role, hl.role]; exact p4, hst⟩
    simp [hP, hkk]

end FreshPartner


section FreshKeyGen

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- A delivery at `x` keeps the completion values of the other sessions. -/
theorem deliv_done_ne (p : KSName → Option Sec) {s : KRSt W Tr VK SK Sec} {st : (ksCopy π).State}
    {e : TEv W Tr Sig Sec} {x : Inst} (he : DelivEv e x)
    {r : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × (ksCopy π).State}
    (hr : r ∈ (OracleAdv.run (ovTop π p)
      ((kAdv (Hs := Hs) A π.F.a0 true s e).toAdv A) st).support) {z : Inst} (hz : z ≠ x) :
    r.1.1.done z = s.done z := by
  rcases run_deliv_compOut A (ovTop π p) _ s e x he st r hr with
    ⟨ht, -⟩ | ⟨s₁, k, h, tr, rr, ht, -, hq1, hrr, -, -, -⟩
  · rw [ht.done]
  · obtain ⟨-, -, -, e4, -⟩ := kSetKey_recs s₁ x rr (by rw [ht.recs]; exact hrr) k h tr
    rw [hq1, e4, Function.update_of_ne hz, ht.done]

omit [Fintype Sec] [Nonempty Sec] in
/-- **The functionality key of a fresh session without a completed partner** is the fresh
value: when the session `(x.1, rr.peer)` is `x` itself or has not completed, `newKeyVal` gives
`x` the fresh value. -/
theorem newKeyVal_noDone {s : KRSt W Tr VK SK Sec} {t : St (TKey Sec)} (hL : Link A s t)
    {x : Inst} {rr r' : Rec (TKey Sec)} (hl : RecLink rr r') (hk : rr.key = none)
    (hx : ¬ Exposed s.st x rr) (hd : (x.1, rr.peer) = x ∨ s.done (x.1, rr.peer) = none)
    (hr' : t.recs x = some r') (kR kf : TKey Sec) : newKeyVal t x r' kR kf = kf := by
  unfold newKeyVal
  rw [ite_eq_right (fun h' => hx ((exposed_link A hL hl hk).mp h')), hl.peer]
  rcases hd with hd | hd
  · rw [hd, hr']
    simp [Partner]
  · cases hp : t.recs (x.1, rr.peer) with
    | none => rfl
    | some p =>
      obtain ⟨pc, hpc, hlp⟩ := optLink_some' (hL.recs _) hp
      have e := hL.doneKey (x.1, rr.peer)
      rw [hd] at e
      have e2 : pc.key.isNone = true := by
        cases h2 : pc.key with
        | none => rfl
        | some _ => simp [FAKE.keyOf, hpc, h2] at e
      rw [← hlp.keyNone] at e2
      have hkn : p.key = none := Option.isNone_iff_eq_none.mp e2
      simp only
      split_ifs <;> simp [hkn]

/-- The keys at the four handles of a completion are unique. -/
theorem keysAt4_unique (hT : TLSSquareGDH.TrInj A.toTrOps) {a0 : Tr} {st : (ksCopy π).State}
    {d : KHd W Tr × Tr} {k1 k2 : TKey Sec} (h1 : KeysAt4 A π a0 d k1 st)
    (h2 : KeysAt4 A π a0 d k2 st) : k1 = k2 :=
  keysAt4_eq_of_trt A π hT (TRT_refl π st) (fun _ _ _ hk => ⟨true, hk⟩) h1 h2

end FreshKeyGen


section FreshKey

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The key clause at a fresh completion from the honesty of its new entries.** For a fresh
session `x` that completes at `d`, the real key of `x` is the key of its partner in the
functionality when a session completed at `d` before, and the table values `w` otherwise, once
every entry at a handle of `d` that the step adds is honest when no session completed at `d`
before. A session that completed at `d` before is the partner of `x` by `fresh_partner_key` and
holds the four keys of `d` in the table. Otherwise no handle of `d` has an entry before the step,
by `NoOrphan`, `deliv_latch_done`, `deliv_not_dead` and `appHdlOf_unique`, and the new honest
entries hold the values `pOf w` by `run_ovTop_patch`. -/
theorem key_fresh_of_hon (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    {σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State}
    {y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)} (hR : KRel A G π0 σ y)
    (hJ : NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ)
    {e : TEv W Tr Sig Sec} {x : Inst} (he : DelivEv e x)
    (hx : ¬ ∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) (w : TKey Sec)
    {r q : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × (ksCopy (sodhOf G π0)).State}
    (hr : r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
      ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support)
    (hq : q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
      ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support)
    (hs : StEq (eraseSt r.1.1) (eraseSt q.1.1))
    (hHon : σ.1.done x = none → ∀ d, r.1.1.done x = some d → (∀ z, σ.1.done z ≠ some d) →
      ∀ g k b, AppHdlOf A (sodhOf G π0) r.2 (sodhOf G π0).F.a0 d g →
        tabOf (sodhOf G π0) σ.2 g = none → tabOf (sodhOf G π0) r.2 g = some (k, b) → b = true) :
    σ.1.done x = none → (r.1.1.done x).isSome →
      ∀ d kL kR rr r', y.1.1.st.recs x = some rr → y.2.recs x = some r' →
        RecLink rr r' → r.1.1.done x = some d → keyOf r.1.1.st x = some kL →
        keyOf q.1.1.st x = some kR →
        kL = if (q.1.1.done (x.1, rr.peer)).all (· = d) then newKeyVal y.2 x r' kR w
          else w := by
  intro h0 h1 d kL kR rr r' hrr hr' hl hdL hkL hkR
  have hu' : ∀ v, v ∈ (sodhOf G π0).u.support := fun v => by rw [hu]; simp
  have hdone : y.1.1.done = σ.1.done := by simpa using hR.hs.done
  have hdq : q.1.1.done = r.1.1.done := by simpa using hs.done
  have hx0 : ¬ Exposed y.1.1.st x rr := fun h => hx ⟨rr, hrr, h⟩
  have hy0 : y.1.1.done x = none := by rw [hdone]; exact h0
  obtain ⟨_, _, _, _, rr0, _, _, _, _, _, hrr0, hkn, _⟩ :=
    deliv_complete_data A G π0 hR he _ _ hr hq hs h0 h1
  rw [hrr] at hrr0
  obtain rfl := Option.some.inj hrr0
  have hr2 := run_ovTop_pOf_support (sodhOf G π0) hu' w _ σ.2 hr
  have hKr := keyTab4_kAdv A (splitFacts (sodhOf G π0)) σ.1 σ.2 hR.tabL e r hr2
  have hK4 := hKr.2.1 x d kL hdL hkL
  have hpers := run_tabKey_persist (sodhOf G π0) hu' w _ σ.2 hR.tabL.1 r hr
  by_cases hP : ∃ z, σ.1.done z = some d
  · obtain ⟨z, hz⟩ := hP
    have hzy : y.1.1.done z = some d := by rw [hdone]; exact hz
    obtain ⟨hzeq, kk, hkkF, hnk⟩ := fresh_partner_key A (sodhOf G π0) hT hR.world he hrr hx0
      hr' hl (fun _ => none) hq hy0 (by rw [hdq]; exact hdL) hzy kR w
    have hkσ : keyOf σ.1.st z = some kk := by rw [hR.key]; exact hkkF
    have hK4z := (hR.tabL.2.1 z d kk hz hkσ).persist hpers
    have hzx : z ≠ x := fun e' => by rw [e', h0] at hz; exact absurd hz (by simp)
    have hdz : q.1.1.done (x.1, rr.peer) = some d := by
      rw [← hzeq, deliv_done_ne A (sodhOf G π0) _ he hq hzx]
      exact hzy
    rw [hdz]
    simp only [Option.all_some, decide_true, ↓reduceIte]
    rw [hnk]
    exact keysAt4_unique A (sodhOf G π0) hT hK4 hK4z
  · have hP' : ∀ z, σ.1.done z ≠ some d := fun z hz => hP ⟨z, hz⟩
    have hnew : ∀ g, AppHdlOf A (sodhOf G π0) r.2 (sodhOf G π0).F.a0 d g →
        tabOf (sodhOf G π0) σ.2 g = none := by
      intro g hg
      cases hb : tabOf (sodhOf G π0) σ.2 g with
      | none => rfl
      | some kb =>
        exfalso
        rcases hJ g kb (appHdlOf_name A _ hg) hb with hl0 | hd0 | ⟨z, d', kk, hz, -, hz'⟩
        · have := deliv_latch_done A _ (sodhOf G π0) (pOf w) σ.1 σ.2 hl0 e x he r hr
          rw [this, h0] at h1
          exact absurd h1 (by simp)
        · exact deliv_not_dead A (sodhOf G π0) hT hu' w hR.tabL he hr h0 hdL hg hd0
        · have e' := appHdlOf_unique A (sodhOf G π0) hT (hz'.persist A hpers) hg
          exact hP' z (e' ▸ hz)
    have hval : ∀ g k, AppHdlOf A (sodhOf G π0) r.2 (sodhOf G π0).F.a0 d g →
        TabKey (sodhOf G π0) r.2 g k → pOf w g.name = some k := by
      rintro g k hg ⟨b, hb⟩
      have hb' := hHon h0 d hdL hP' g k b hg (hnew g hg) hb
      subst hb'
      obtain ⟨v, hv⟩ := appHdlOf_pOf A _ hg w
      rw [hv, run_ovTop_patch (sodhOf G π0) (pOf w) _ σ.2 r hr g k v hv (hnew g hg) hb]
    have hkw : kL = w := by
      obtain ⟨⟨c1, c2, c3⟩, cf, hc, c4⟩ := hK4
      have e1 := hval _ _ (Or.inl rfl) c1
      have e2 := hval _ _ (Or.inr (Or.inl rfl)) c2
      have e3 := hval _ _ (Or.inr (Or.inr (Or.inl rfl))) c3
      have e4 := hval _ _ (Or.inr (Or.inr (Or.inr ⟨cf, hc, rfl⟩))) c4
      obtain ⟨w1, w2, w3, w4⟩ := w
      obtain ⟨k1, k2, k3, k4⟩ := kL
      simp [pOf, appHdl, GH.name] at e1 e2 e3 e4
      simp [e1, e2, e3, e4]
    rw [hkw]
    by_cases hzx : (x.1, rr.peer) = x
    · rw [hzx, hdq, hdL]
      simp only [Option.all_some, decide_true, ↓reduceIte]
      exact (newKeyVal_noDone A hR.world.2.1 hl hkn hx0 (Or.inl hzx) hr' kR w).symm
    · rw [deliv_done_ne A (sodhOf G π0) _ he hq hzx]
      cases hd' : y.1.1.done (x.1, rr.peer) with
      | none =>
        simp only [Option.all_none, ↓reduceIte]
        exact (newKeyVal_noDone A hR.world.2.1 hl hkn hx0 (Or.inr hd') hr' kR w).symm
      | some d' =>
        have hne : d' ≠ d := fun e' => hP' _ (by rw [← hdone, hd', e'])
        simp [hne]

end FreshKey


section NoOrphanRes7

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The bound with the honesty of the new entries of a fresh completion**: as
`splitGapKS_le_of_noOrphan_res6`, where the key clause at a fresh completion is discharged by
`key_fresh_of_hon`. The remaining statement: when a fresh session `x` completes at `d` and no
session completed at `d` before, every entry that the step adds at a handle of `d` is honest. -/
theorem splitGapKS_le_of_noOrphan_res7 (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (hHon : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → DelivEv e x →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        σ.1.done x = none → ∀ d, r.1.1.done x = some d → (∀ z, σ.1.done z ≠ some d) →
        ∀ g k b, AppHdlOf A (sodhOf G π0) r.2 (sodhOf G π0).F.a0 d g →
          tabOf (sodhOf G π0) σ.2 g = none → tabOf (sodhOf G π0) r.2 g = some (k, b) → b = true)
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds :=
  splitGapKS_le_of_noOrphan_res6 A G π0 hT hu
    (fun σ y e x hR hJ he hx w r q hr hq hs _ _ => Or.inr
      (key_fresh_of_hon A G π0 hT hu hR hJ he hx w hr hq hs (hHon σ y e x hR hJ he hx w r hr)))
    Z

end NoOrphanRes7


section InvBound

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The key clause at an exposed completion**, from `KRel` and `NoOrphan`: the composition of
`keysAt4_eq_of_old`, `deliv_latch_done`, `deliv_not_dead`, `appHdlOf_unique`,
`exposed_partner_key` and `old_keyed_agree`. -/
theorem key_exposed_clause (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    {σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State}
    {y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)} (hR : KRel A G π0 σ y)
    (hJ : NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ)
    {e : TEv W Tr Sig Sec} {x : Inst} (he : DelivEv e x)
    (hx : ∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) (w : TKey Sec)
    {r q : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × (ksCopy (sodhOf G π0)).State}
    (hr : r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
      ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support)
    (hq : q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
      ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support)
    (hs : StEq (eraseSt r.1.1) (eraseSt q.1.1)) (hg : TRT (sodhOf G π0) r.2 q.2) :
    σ.1.done x = none → (r.1.1.done x).isSome →
      ∀ d kL kR, r.1.1.done x = some d →
        KeysAt4 A (sodhOf G π0) (sodhOf G π0).F.a0 d kL r.2 →
        KeysAt4 A (sodhOf G π0) (sodhOf G π0).F.a0 d kR q.2 → kL = kR := by
  intro h0 _ d kL kR hd hL hR'
  have hu' : ∀ v, v ∈ (sodhOf G π0).u.support := fun v => by rw [hu]; simp
  have hdone : y.1.1.done = σ.1.done := by simpa using hR.hs.done
  have hdq : q.1.1.done = r.1.1.done := by simpa using hs.done
  have hp := run_tabKey_persist (sodhOf G π0) hu' w _ σ.2 hR.tabL.1 r hr
  refine keysAt4_eq_of_old A (sodhOf G π0) hT _ w _ _ σ.2 y.1.2.1.2 hR.game r q hr hq hg d
    (fun h k ha hn hkt => ?_) kL kR hL hR'
  obtain ⟨kb, hkb⟩ := Option.ne_none_iff_exists'.mp hn
  rcases hJ h kb (appHdlOf_name A _ ha) hkb with hl' | hdd | ⟨z, d', kk, hz, hkk, ha'⟩
  · have e1 := deliv_latch_done A _ (sodhOf G π0) (pOf w) σ.1 σ.2 hl' e x he r hr
    rw [e1, h0] at hd
    exact absurd hd (by simp)
  · exact absurd hdd (deliv_not_dead A (sodhOf G π0) hT hu' w hR.tabL he hr h0 hd ha)
  · obtain rfl := appHdlOf_unique A _ hT (AppHdlOf.persist A ha' hp) ha
    obtain ⟨rr, hrr, hxe⟩ := hx
    have hlink : keyOf y.1.1.st z = some kk :=
      exposed_partner_key A (sodhOf G π0) hT hR.world he hrr hxe (pOf w) hq
        (by rw [hdone]; exact h0) (by rw [hdq]; exact hd) (by rw [hdone]; exact hz)
        (by rw [← hR.key]; exact hkk)
    exact old_keyed_agree A G π0 hT hu hR w _ _ r q hr hq hz hkk hlink ha' hkt

/-- **The bound with an added invariant `J'`**: `splitGapKS_le_of_tab` at the invariant
`NoOrphan ∧ J'`. The key clauses and `NoOrphan` are discharged by `key_exposed_clause`,
`key_fresh_of_hon` and `deliv_noOrphan`; what remains is that `J'` holds initially and is kept by
every step without a collision, and the honesty of the new entries of a fresh completion under
`J'`. -/
theorem splitGapKS_le_of_inv (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (J' : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State →
      KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec) → Prop)
    (hJ0 : J' (kInit, (ksCopy (sodhOf G π0)).init) (simInitW A (sodhOf G π0)))
    (hJframe : ∀ σ y (e : TOEv W Tr Sig Sec), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → J' σ y →
      (∀ sid pid Y sg sf, e ≠ .inr (.cliRecv sid pid Y sg sf)) →
      (∀ sid pid cfin, e ≠ .inr (.srvFin sid pid cfin)) →
      ∀ x, x ∈ (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e).support →
        ∀ z, z ∈ (simOrc A (sodhOf G π0) y e).support → ¬ CollKS2 A G π0 y e z →
        KCore G π0 x.2 z.2 → J' x.2 z.2)
    (hJExp : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → J' σ y → DelivEv e x →
      (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) kf y x q) ∨
          J' (r.1.1, r.2) (delivNext (sodhOf G π0) kf y x q).2)
    (hJFresh : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → J' σ y → DelivEv e x →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          J' (r.1.1, r.2) (delivNext (sodhOf G π0) w y x q).2)
    (hHon : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → J' σ y → DelivEv e x →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        σ.1.done x = none → ∀ d, r.1.1.done x = some d → (∀ z, σ.1.done z ≠ some d) →
        ∀ g k b, AppHdlOf A (sodhOf G π0) r.2 (sodhOf G π0).F.a0 d g →
          tabOf (sodhOf G π0) σ.2 g = none → tabOf (sodhOf G π0) r.2 g = some (k, b) → b = true)
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  have hu' : ∀ v, v ∈ (sodhOf G π0).u.support := fun v => by rw [hu]; simp
  refine splitGapKS_le_of_tab A G π0 hT hu
    (fun σ y => NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ ∧ J' σ y)
    ⟨noOrphan_init A (sodhOf G π0) _, hJ0⟩
    (fun σ y e hR hJ hcl hf x z hx hz hc hk =>
      ⟨noOrphan_frame A (sodhOf G π0) _ _ σ hR.tabL.1 hJ.1 e hcl hf x hx,
        hJframe σ y e hR hJ.1 hJ.2 hcl hf x hx z hz hc hk⟩)
    (fun σ y e x hR hJ he hx w kf r q hr hq hs ho hg => ?_)
    (fun σ y e x hR hJ he hx w r q hr hq hs ho hg => ?_) Z
  · rcases hJExp σ y e x hR hJ.1 hJ.2 he hx w kf r q hr hq hs ho hg with hc | hj
    · exact Or.inl hc
    · exact Or.inr ⟨key_exposed_clause A G π0 hT hu hR hJ.1 he hx w hr hq hs hg,
        deliv_noOrphan A (sodhOf G π0) hu' w hR.tabL hJ.1 he hr, hj⟩
  · rcases hJFresh σ y e x hR hJ.1 hJ.2 he hx w r q hr hq hs ho hg with hc | hj
    · exact Or.inl hc
    · exact Or.inr ⟨key_fresh_of_hon A G π0 hT hu hR hJ.1 he hx w hr hq hs
          (hHon σ y e x hR hJ.1 hJ.2 he hx w r hr),
        deliv_noOrphan A (sodhOf G π0) hu' w hR.tabL hJ.1 he hr, hj⟩

end InvBound


section FlagStep

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]

/-- A registration stores its entry with its honesty, or leaves the state. -/
theorem regK_state (p : CatCrypt.Crypto.TLS.KeySchedule.Pat) (σ : KPSt N L SH W A Hs Sec)
    (h : GH N SH A) (hon : Bool) (k : Sec) :
    (regK (SA := SA) p σ h hon k).2 = σ ∨
      (regK (SA := SA) p σ h hon k).2.tab = Function.update σ.tab h (some (k, hon)) := by
  unfold regK
  split
  · exact Or.inr rfl
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- **The entries of a key package under one query**: a recorded entry stays as it is, a new
entry is the target of a registration and carries its honesty, and an evaluation answers the
honesty of the entry of its handle. -/
theorem keyStep_flag (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (p : CatCrypt.Crypto.TLS.KeySchedule.Pat) (σ : KPSt N L SH W A Hs Sec)
    (c : CQ N L SH SQ W A Hs Sec) :
    ∀ r ∈ (keyStep (SA := SA) u f dom ideal evl p σ c).support,
      (∀ h, σ.tab h ≠ none → r.2.tab h = σ.tab h) ∧
      (∀ h e, σ.tab h = none → r.2.tab h = some e → ∃ hon k, c = .set h hon k ∧ e.2 = hon) ∧
      (∀ h x v hon, c = .eval h x → r.1 = .key v hon → ∃ k, σ.tab h = some (k, hon)) := by
  intro r hr
  cases c
  case set h hon k =>
    simp only [keyStep] at hr
    split at hr
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact ⟨fun _ _ => rfl, fun h' e h0 h1 => by simp [h0] at h1, fun _ _ _ _ hc => by cases hc⟩
    · rename_i he
      rw [PMF.mem_support_map_iff] at hr
      obtain ⟨k', -, rfl⟩ := hr
      refine ⟨fun h' hn => ?_, fun h' e h0 h1 => ?_, fun _ _ _ _ hc => by cases hc⟩
      · rcases regK_state p σ h hon k' with e | e
        · rw [e]
        · have hne : h' ≠ h := fun hh => hn (hh ▸ he)
          rw [e, Function.update_of_ne hne]
      · rcases regK_state p σ h hon k' with e' | e'
        · rw [e', h0] at h1
          exact absurd h1 (by simp)
        · by_cases hh : h' = h
          · subst hh
            rw [e', Function.update_self] at h1
            exact ⟨hon, k, rfl, by rw [← Option.some.inj h1]⟩
          · rw [e', Function.update_of_ne hh, h0] at h1
            exact absurd h1 (by simp)
  case get h =>
    simp only [keyStep] at hr
    split at hr <;>
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact ⟨fun _ _ => rfl, fun h' e h0 h1 => by simp [h0] at h1, fun _ _ _ _ hc => by cases hc⟩
  case has h =>
    simp only [keyStep] at hr
    split at hr <;>
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact ⟨fun _ _ => rfl, fun h' e h0 h1 => by simp [h0] at h1, fun _ _ _ _ hc => by cases hc⟩
  case eval h x =>
    simp only [keyStep] at hr
    split at hr
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact ⟨fun _ _ => rfl, fun h' e h0 h1 => by simp [h0] at h1, fun _ _ _ _ _ ha => by cases ha⟩
    · rename_i yv hy
      split_ifs at hr with hd hev
      · split at hr
        · rw [PMF.support_pure, Set.mem_singleton_iff] at hr
          subst hr
          refine ⟨fun _ _ => rfl, fun h' e h0 h1 => by simp [h0] at h1, ?_⟩
          rintro h' x' v hon hc ha
          cases hc
          cases ha
          refine ⟨yv.1, ?_⟩
          rw [hy]
          have : yv.2 = true := by simp at hev; exact hev.2
          rw [← this]
        · rw [PMF.mem_support_map_iff] at hr
          obtain ⟨v, -, rfl⟩ := hr
          refine ⟨fun _ _ => rfl, fun h' e h0 h1 => by simp [h0] at h1, ?_⟩
          rintro h' x' v' hon hc ha
          cases hc
          cases ha
          refine ⟨yv.1, ?_⟩
          rw [hy]
          have : yv.2 = true := by simp at hev; exact hev.2
          rw [← this]
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hr
        subst hr
        refine ⟨fun _ _ => rfl, fun h' e h0 h1 => by simp [h0] at h1, ?_⟩
        rintro h' x' v hon hc ha
        cases hc
        cases ha
        exact ⟨yv.1, hy⟩
      · rw [PMF.support_pure, Set.mem_singleton_iff] at hr
        subst hr
        exact ⟨fun _ _ => rfl, fun h' e h0 h1 => by simp [h0] at h1, fun _ _ _ _ _ ha => by cases ha⟩
  all_goals
    simp only [keyStep, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨fun _ _ => rfl, fun h' e h0 h1 => by simp [h0] at h1, fun _ _ _ _ hc => by cases hc⟩

end FlagStep


section FlagSplit

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]

/-- **`keyStep_flag` for the split key package**: the second sample replaces the value of a new
honest entry and keeps its honesty. -/
theorem splitStep_flag (u₁ u₂ : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (evl : Bool) (p : CatCrypt.Crypto.TLS.KeySchedule.Pat) (σ : KPSt N L SH W A Hs Sec)
    (c : CQ N L SH SQ W A Hs Sec) :
    ∀ r ∈ (splitStep (SA := SA) u₁ u₂ f dom evl p σ c).support,
      (∀ h, σ.tab h ≠ none → r.2.tab h = σ.tab h) ∧
      (∀ h e, σ.tab h = none → r.2.tab h = some e → ∃ hon k, c = .set h hon k ∧ e.2 = hon) ∧
      (∀ h x v hon, c = .eval h x → r.1 = .key v hon → ∃ k, σ.tab h = some (k, hon)) := by
  intro r hr
  cases c
  case set h hon k =>
    simp only [splitStep, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
    obtain ⟨v, -, r0, hr0, rfl⟩ := hr
    obtain ⟨a1, a2, -⟩ := keyStep_flag u₁ f dom true evl p σ _ r0 hr0
    by_cases hn : (σ.tab h).isNone = true
    · rw [ite_eq_left hn]
      refine ⟨fun h' hh => ?_, fun h' e h0 h1 => ?_, fun _ _ _ _ hc => by cases hc⟩
      · have hne : h' ≠ h := fun e => hh (by rw [e]; exact Option.isNone_iff_eq_none.mp hn)
        simp only [reTab, Function.update_of_ne hne]
        exact a1 h' hh
      · by_cases hh : h' = h
        · subst hh
          simp only [reTab, Function.update_self] at h1
          cases e0 : r0.2.tab h' with
          | none => rw [e0] at h1; exact absurd h1 (by simp)
          | some e1 =>
            rw [e0] at h1
            obtain ⟨hon', k', hc, he1⟩ := a2 h' e1 h0 e0
            refine ⟨hon', k', hc, ?_⟩
            obtain ⟨k1, b1⟩ := e1
            simp only [Option.map_some] at h1
            rw [← he1, ← Option.some.inj h1]
            cases b1 <;> rfl
        · simp only [reTab, Function.update_of_ne hh] at h1
          exact a2 h' e h0 h1
    · rw [ite_eq_right hn]
      exact ⟨a1, a2, fun _ _ _ _ hc => by cases hc⟩
  all_goals
    simp only [splitStep] at hr
    exact keyStep_flag u₁ f dom true evl p σ _ r hr

end FlagSplit


section FlagHub

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

local notation "𝕙" => hubOrc (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)

/-- `keyStep_flag` for the key package of a name of the copy. -/
theorem kp_flag (m : KSName) (σ : KPSt KSName String (ℕ × W) W Tr Hs Sec)
    (c : CQ KSName String (ℕ × W) Unit W Tr Hs Sec) :
    ∀ r ∈ ((KCmp π (.key m)).oracle () σ c).support,
      (∀ h, σ.tab h ≠ none → r.2.tab h = σ.tab h) ∧
      (∀ h e, σ.tab h = none → r.2.tab h = some e → ∃ hon k, c = .set h hon k ∧ e.2 = hon) ∧
      (∀ h x v hon, c = .eval h x → r.1 = .key v hon → ∃ k, σ.tab h = some (k, hon)) := by
  intro r hr
  simp only [KCmp, compF, kpF] at hr
  split_ifs at hr
  · exact splitStep_flag _ _ _ _ _ _ _ _ r hr
  · exact keyStep_flag _ _ _ _ _ _ _ _ r hr

/-- **The entries of the tables under one query of the indexed sum**: a recorded entry stays, a
new entry is the target of a registration with its honesty, and an evaluation answers the
honesty of the entry of its handle. -/
theorem isum_flag (s : isumState (KCmp π)) (d : KQ W Tr Hs Sec) :
    ∀ z ∈ (isumOracle (KCmp π) s d).support,
      (∀ g : KHd W Tr, (s (.key g.name)).2.tab g ≠ none →
        (z.2 (.key g.name)).2.tab g = (s (.key g.name)).2.tab g) ∧
      (∀ (g : KHd W Tr) e, (s (.key g.name)).2.tab g = none →
        (z.2 (.key g.name)).2.tab g = some e →
        ∃ hon k, d = ⟨.key g.name, .set g hon k⟩ ∧ e.2 = hon) ∧
      (∀ (g : KHd W Tr) x v hon, d = ⟨.key g.name, .eval g x⟩ → z.1.2 = .key v hon →
        ∃ k, (s (.key g.name)).2.tab g = some (k, hon)) := by
  intro z hz
  rw [isumOracle, PMF.mem_support_map_iff] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  rcases d with ⟨i, c⟩
  refine ⟨fun g hg => ?_, fun g e h0 h1 => ?_, fun g x v hon hd ha => ?_⟩
  · by_cases hi : i = .key g.name
    · subst hi
      rw [lazyStep, PMF.mem_support_bind_iff] at hr
      obtain ⟨k, -, hr⟩ := hr
      rw [PMF.mem_support_map_iff] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      simp only [Function.update_self]
      exact (kp_flag π g.name _ c r' hr').1 g hg
    · simp only [Function.update_of_ne (Ne.symm hi)]
  · by_cases hi : i = .key g.name
    · subst hi
      rw [lazyStep, PMF.mem_support_bind_iff] at hr
      obtain ⟨k, -, hr⟩ := hr
      rw [PMF.mem_support_map_iff] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      simp only [Function.update_self] at h1
      obtain ⟨hon, k, hc, he⟩ := (kp_flag π g.name _ c r' hr').2.1 g e h0 h1
      exact ⟨hon, k, by rw [hc], he⟩
    · simp only [Function.update_of_ne (Ne.symm hi)] at h1
      rw [h0] at h1
      exact absurd h1 (by simp)
  · cases hd
    rw [lazyStep, PMF.mem_support_bind_iff] at hr
    obtain ⟨k, -, hr⟩ := hr
    rw [PMF.mem_support_map_iff] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    exact (kp_flag π g.name _ _ r' hr').2.2 g x v hon rfl ha

/-- **`isum_flag` for the hub of the copy**: the latch keeps the state. -/
theorem hubOrc_flag (s : Option Bool × isumState (KCmp π)) (d : KQ W Tr Hs Sec) :
    ∀ y ∈ (𝕙 s d).support,
      (∀ g : KHd W Tr, (s.2 (.key g.name)).2.tab g ≠ none →
        (y.2.2 (.key g.name)).2.tab g = (s.2 (.key g.name)).2.tab g) ∧
      (∀ (g : KHd W Tr) e, (s.2 (.key g.name)).2.tab g = none →
        (y.2.2 (.key g.name)).2.tab g = some e →
        ∃ hon k, d = ⟨.key g.name, .set g hon k⟩ ∧ e.2 = hon) ∧
      (∀ (g : KHd W Tr) x v hon, d = ⟨.key g.name, .eval g x⟩ → y.1.2 = .key v hon →
        ∃ k, (s.2 (.key g.name)).2.tab g = some (k, hon)) := by
  intro y hy
  obtain ⟨o, s⟩ := s
  rcases hubOrc_cases (tlsInst π) _ _ o s d y hy with ⟨-, x, hx, rfl⟩ | ⟨b, -, rfl⟩
  · exact isum_flag π s d x hx
  · refine ⟨fun _ _ => rfl, fun g e h0 h1 => by simp only at h1; rw [h0] at h1; exact absurd h1 (by simp),
      fun g x v hon _ ha => ?_⟩
    cases b <;> simp [deadA] at ha

end FlagHub


section FlagInv

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

local notation "𝕙" => hubOrc (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)

/-- The entry of the handle `g` in a state of the hub of the copy. -/
abbrev hTab (s : Option Bool × isumState (KCmp π)) (g : KHd W Tr) : Option (Sec × Bool) :=
  (s.2 (.key g.name)).2.tab g

/-- **The parent of a handle carries the honesty `b`**: the parent of an expand handle, and the
salt of an extract handle of a name that extracts from a salt. -/
def ParF (s : Option Bool × isumState (KCmp π)) (g : KHd W Tr) (b : Bool) : Prop :=
  (∀ n h a, g = .xpd n h a → ∃ k', hTab π s h = some (k', b)) ∧
  (∀ n h₁ h₂ s' i, g = .xtr n h₁ h₂ → (tlsInst π).G.kind n = .xtr s' i .salt →
    ∃ k', hTab π s h₁ = some (k', b))

/-- **Honesty is inherited**: every entry at an expand handle, or at an extract handle of a name
that extracts from a salt, has the honesty of the entry of its parent. -/
def FInv (s : Option Bool × isumState (KCmp π)) : Prop :=
  ∀ g k b, hTab π s g = some (k, b) → ParF π s g b

theorem ParF.mono {s s' : Option Bool × isumState (KCmp π)}
    (hp : ∀ g, hTab π s g ≠ none → hTab π s' g = hTab π s g) {g : KHd W Tr} {b : Bool}
    (h : ParF π s g b) : ParF π s' g b := by
  refine ⟨fun n h' a he => ?_, fun n h₁ h₂ s'' i he hk => ?_⟩
  · obtain ⟨k', hk'⟩ := h.1 n h' a he
    exact ⟨k', by rw [hp h' (by rw [hk']; simp), hk']⟩
  · obtain ⟨k', hk'⟩ := h.2 n h₁ h₂ s'' i he hk
    exact ⟨k', by rw [hp h₁ (by rw [hk']; simp), hk']⟩

/-- **`FInv` under one query of the hub** whose registration, if it is one, has a parent with
its honesty. -/
theorem hub_finv (s : Option Bool × isumState (KCmp π)) (q : KQ W Tr Hs Sec) (hs : FInv π s)
    (hJ : ∀ (g : KHd W Tr) hon v, q = ⟨.key g.name, .set g hon v⟩ → ParF π s g hon) :
    ∀ y ∈ (𝕙 s q).support, FInv π y.2 := by
  intro y hy g k b hk
  obtain ⟨c1, c2, -⟩ := hubOrc_flag π s q y hy
  by_cases h0 : hTab π s g = none
  · obtain ⟨hon, k0, hq, he⟩ := c2 g (k, b) h0 hk
    simp only at he
    subst he
    exact (hJ g b k0 hq).mono π c1
  · have e := c1 g h0
    change (y.2.2 (.key g.name)).2.tab g = some (k, b) at hk
    rw [e] at hk
    exact (hs g k b hk).mono π c1

/-- A forwarded query keeps `FInv` when its registration, if it is one, has a parent with its
honesty. -/
theorem fwd_finv (q : KQ W Tr Hs Sec) (s : Option Bool × isumState (KCmp π)) (hs : FInv π s)
    (hJ : ∀ (g : KHd W Tr) hon v, q = ⟨.key g.name, .set g hon v⟩ → ParF π s g hon) :
    ∀ w ∈ (OracleAdv.run 𝕙 (fwd q : Pg KSName String (ℕ × W) Unit W W Tr Hs Sec) s).support,
      FInv π w.2 := by
  intro w hw
  rw [mem_run_fwd] at hw
  obtain ⟨x, hx, rfl⟩ := hw
  exact hub_finv π s q hs hJ x hx

theorem refuse_finv (s : Option Bool × isumState (KCmp π)) (hs : FInv π s) :
    ∀ w ∈ (OracleAdv.run 𝕙 (refuse : Pg KSName String (ℕ × W) Unit W W Tr Hs Sec) s).support,
      FInv π w.2 := by
  intro w hw
  rw [refuse, OracleAdv.run_ret, PMF.mem_support_pure_iff] at hw
  subst hw
  exact hs

end FlagInv


section FlagLayer

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

local notation "𝕙" => hubOrc (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)

/-- The registration of an expand handle after an evaluation at its parent that answered the
honesty `hon` has a parent with that honesty. -/
theorem parF_xpd_eval {s₂ : Option Bool × isumState (KCmp π)} {n : KSName} {h : KHd W Tr} {a : Tr}
    {x : DIn String W Hs} {y₃ : KA W Tr Hs Sec × (Option Bool × isumState (KCmp π))}
    (h3 : y₃ ∈ (𝕙 s₂ ⟨.key h.name, .eval h x⟩).support) {v : Sec} {hon : Bool}
    (hv : y₃.1.2 = .key v hon) : ParF π y₃.2 (.xpd n h a) hon := by
  obtain ⟨c1, -, c3⟩ := hubOrc_flag π s₂ _ y₃ h3
  obtain ⟨k, hk⟩ := c3 h x v hon rfl hv
  refine ⟨fun n' h' a' he => ?_, fun _ _ _ _ _ he => by cases he⟩
  cases he
  exact ⟨k, by rw [hTab, c1 h (by rw [hk]; simp), hk]⟩

/-- **The expand step keeps `FInv`.** -/
theorem doXpd_finv (n : KSName) (h : KHd W Tr) (a : Tr) (s : Option Bool × isumState (KCmp π))
    (hs : FInv π s) :
    ∀ w ∈ (OracleAdv.run 𝕙 (doXpd (tlsInst π) n h a) s).support, FInv π w.2 := by
  intro w hy
  unfold doXpd at hy
  split at hy
  · split at hy
    · obtain ⟨y₁, h1, hy1⟩ := mem_run_hasK 𝕙 h _ s hy
      have hs1 := hub_finv π s _ hs (by intros; simp_all) y₁ h1
      rcases hy1 with ⟨-, -, hy2⟩ | ⟨-, rfl⟩
      · obtain ⟨y₂, h2, hy2'⟩ := mem_run_digK 𝕙 a _ y₁.2 hy2
        have hs2 := hub_finv π y₁.2 _ hs1 (by intros; simp_all) y₂ h2
        rcases hy2' with ⟨d, -, hy3⟩ | ⟨-, rfl⟩
        · split at hy3
          · obtain ⟨y₃, h3, hy3'⟩ := mem_run_evalK 𝕙 h _ _ y₂.2 hy3
            have hs3 := hub_finv π y₂.2 _ hs2 (by intros; simp_all) y₃ h3
            rcases hy3' with ⟨v, hon, hv, hy4⟩ | ⟨-, rfl⟩
            · obtain ⟨y₄, h4, rfl⟩ := mem_run_setK 𝕙 _ hon v y₃.2 hy4
              refine hub_finv π y₃.2 _ hs3 (fun g hon' v' hq => ?_) y₄ h4
              simp only [Sigma.mk.injEq, heq_eq_eq, CQ.set.injEq] at hq
              obtain ⟨-, rfl, rfl, -⟩ := hq
              exact parF_xpd_eval π h3 hv
            · exact hs3
          · exact refuse_finv π _ hs2 w hy3
        · exact hs2
      · exact hs1
    · exact refuse_finv π _ hs w hy
  · split at hy
    · obtain ⟨y₁, h1, hy1⟩ := mem_run_hasK 𝕙 h _ s hy
      have hs1 := hub_finv π s _ hs (by intros; simp_all) y₁ h1
      rcases hy1 with ⟨-, -, hy2⟩ | ⟨-, rfl⟩
      · obtain ⟨y₂, h2, hy2'⟩ := mem_run_digK 𝕙 a _ y₁.2 hy2
        have hs2 := hub_finv π y₁.2 _ hs1 (by intros; simp_all) y₂ h2
        rcases hy2' with ⟨d, -, hy3⟩ | ⟨-, rfl⟩
        · obtain ⟨y₃, h3, hy3'⟩ := mem_run_evalK 𝕙 h _ _ y₂.2 hy3
          have hs3 := hub_finv π y₂.2 _ hs2 (by intros; simp_all) y₃ h3
          rcases hy3' with ⟨v, hon, hv, hy4⟩ | ⟨-, rfl⟩
          · obtain ⟨y₄, h4, rfl⟩ := mem_run_setK 𝕙 _ hon v y₃.2 hy4
            refine hub_finv π y₃.2 _ hs3 (fun g hon' v' hq => ?_) y₄ h4
            simp only [Sigma.mk.injEq, heq_eq_eq, CQ.set.injEq] at hq
            obtain ⟨-, rfl, rfl, -⟩ := hq
            exact parF_xpd_eval π h3 hv
          · exact hs3
        · exact hs2
      · exact hs1
    · exact refuse_finv π _ hs w hy
  · exact refuse_finv π _ hs w hy

end FlagLayer


section FlagLayerX

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

local notation "𝕙" => hubOrc (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)

/-- **The extract step keeps `FInv`.** -/
theorem doXtr_finv (n : KSName) (h₁ h₂ : KHd W Tr) (s : Option Bool × isumState (KCmp π))
    (hs : FInv π s) :
    ∀ w ∈ (OracleAdv.run 𝕙 (doXtr (tlsInst π) n h₁ h₂) s).support, FInv π w.2 := by
  intro w hy
  unfold doXtr at hy
  split at hy
  · rename_i s' i hk
    split at hy
    · obtain ⟨y₃, h3, hy3'⟩ := mem_run_evalK 𝕙 h₂ _ _ s hy
      have hs3 := hub_finv π s _ hs (by intros; simp_all) y₃ h3
      rcases hy3' with ⟨v, hon, hv, hy4⟩ | ⟨-, rfl⟩
      · obtain ⟨y₄, h4, rfl⟩ := mem_run_setK 𝕙 _ hon v y₃.2 hy4
        refine hub_finv π y₃.2 _ hs3 (fun g hon' v' hq => ?_) y₄ h4
        simp only [Sigma.mk.injEq, heq_eq_eq, CQ.set.injEq] at hq
        obtain ⟨-, rfl, rfl, -⟩ := hq
        refine ⟨fun _ _ _ he => (by cases he), fun n' _ _ s'' i' he hk' => ?_⟩
        cases he
        rw [hk] at hk'
        cases hk'
      · exact hs3
    · exact refuse_finv π _ hs w hy
  · rename_i s' i hk
    split at hy
    · obtain ⟨y₃, h3, hy3'⟩ := mem_run_evalK 𝕙 h₁ _ _ s hy
      have hs3 := hub_finv π s _ hs (by intros; simp_all) y₃ h3
      rcases hy3' with ⟨v, hon, hv, hy4⟩ | ⟨-, rfl⟩
      · obtain ⟨y₄, h4, rfl⟩ := mem_run_setK 𝕙 _ hon v y₃.2 hy4
        refine hub_finv π y₃.2 _ hs3 (fun g hon' v' hq => ?_) y₄ h4
        simp only [Sigma.mk.injEq, heq_eq_eq, CQ.set.injEq] at hq
        obtain ⟨-, rfl, rfl, -⟩ := hq
        obtain ⟨c1, -, c3⟩ := hubOrc_flag π s _ y₃ h3
        obtain ⟨k, hk3⟩ := c3 h₁ _ v hon rfl hv
        refine ⟨fun _ _ _ he => (by cases he), fun n' h₁' h₂' s'' i' he _ => ?_⟩
        cases he
        exact ⟨k, by rw [hTab, c1 h₁ (by rw [hk3]; simp), hk3]⟩
      · exact hs3
    · exact refuse_finv π _ hs w hy
  · rename_i s' i hk
    split at hy
    · rename_i m sh
      split at hy
      · obtain ⟨y₁, h1, hy1⟩ := mem_run_getK 𝕙 h₁ _ s hy
        have hs1 := hub_finv π s _ hs (by intros; simp_all) y₁ h1
        rcases hy1 with ⟨salt, hon₁, -, hy2⟩ | ⟨-, rfl⟩
        · rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy2
          obtain ⟨y₂, h2, hy3⟩ := hy2
          have hs2 := hub_finv π y₁.2 _ hs1 (by intros; simp_all) y₂ h2
          split at hy3
          · rename_i v _
            obtain ⟨y₄, h4, rfl⟩ := mem_run_setK 𝕙 _ _ _ y₂.2 hy3
            refine hub_finv π y₂.2 _ hs2 (fun g hon' v' hq => ?_) y₄ h4
            simp only [Sigma.mk.injEq, heq_eq_eq, CQ.set.injEq] at hq
            obtain ⟨-, rfl, rfl, -⟩ := hq
            refine ⟨fun _ _ _ he => (by cases he), fun n' _ _ s'' i' he hk' => ?_⟩
            cases he
            rw [hk] at hk'
            cases hk'
          · exact refuse_finv π _ hs2 w hy3
        · exact hs1
      · exact refuse_finv π _ hs w hy
    · exact refuse_finv π _ hs w hy
  · exact refuse_finv π _ hs w hy

end FlagLayerX


section FlagStepCopy

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec)

local notation "𝕙" => hubOrc (tlsInst π) (cfgIdeal (tlsInst π)) (inList appKeyNames)

/-- **The layer keeps `FInv`** on a query whose registration, if it is one, is at a base
handle. -/
theorem layer_finv (q : KQ W Tr Hs Sec)
    (hb : ∀ (g : KHd W Tr) hon v, q = ⟨.key g.name, .set g hon v⟩ → ∃ m j, g = .base m j)
    (s : Option Bool × isumState (KCmp π)) (hs : FInv π s) :
    ∀ w ∈ (OracleAdv.run 𝕙 ((layer (tlsInst π) allN).step () q) s).support, FInv π w.2 := by
  have hJ : ∀ (g : KHd W Tr) hon v, q = ⟨.key g.name, .set g hon v⟩ → ParF π s g hon := by
    intro g hon v hq
    obtain ⟨m, j, rfl⟩ := hb g hon v hq
    exact ⟨fun _ _ _ he => (by cases he), fun _ _ _ _ _ he _ => (by cases he)⟩
  intro w hw
  obtain ⟨i, c⟩ := q
  rcases i with _ | n | n <;>
    rcases c with ⟨h, hon, v⟩ | h | h | ⟨h, x⟩ | ⟨h₁, h₂⟩ | ⟨h, a⟩ | a | sq | ⟨sh, salt⟩
  all_goals first
    | exact fwd_finv π _ s hs hJ w hw
    | skip
  · have hl : (layer (tlsInst π) allN).step () (⟨.key n, .set h hon v⟩ : KQ W Tr Hs Sec) =
        if allN n && (tlsInst π).G.derived n then refuse else fwd ⟨.key n, .set h hon v⟩ := rfl
    rw [hl] at hw
    split at hw
    · exact refuse_finv π s hs w hw
    · exact fwd_finv π _ s hs hJ w hw
  · have hl : (layer (tlsInst π) allN).step () (⟨.key n, .xtr h₁ h₂⟩ : KQ W Tr Hs Sec) =
        doXtr (tlsInst π) n h₁ h₂ := by simp [layer, allN]
    rw [hl] at hw
    exact doXtr_finv π n h₁ h₂ s hs w hw
  · have hl : (layer (tlsInst π) allN).step () (⟨.key n, .xpd h a⟩ : KQ W Tr Hs Sec) =
        doXpd (tlsInst π) n h a := by simp [layer, allN]
    rw [hl] at hw
    exact doXpd_finv π n h a s hs w hw

/-- **`FInv` under one query of the copy.** -/
theorem ksCopy_finv (st : (ksCopy π).State) (hs : FInv π st.2.2) (q : KQ W Tr Hs Sec) :
    ∀ z ∈ ((ksCopy π).oracle () st q).support, FInv π z.2.2.2 := by
  intro z hz
  rcases outL_step_cases (I := tlsInst π) q with hq | ⟨hq, hb⟩
  · rw [ksOracle_refuse (I := tlsInst π) (orc := 𝕙) hq st hz]
    exact hs
  · obtain ⟨w, hw, -, h2⟩ := ksOracle_fwd (I := tlsInst π) (orc := 𝕙) hq st hz
    rw [h2]
    exact layer_finv π q hb st.2.2 hs w hw

end FlagStepCopy


section FlagRun

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- `FInv` holds at the initial state of the copy: the only initial entries are at constant
handles. -/
theorem finv_init : FInv π (ksCopy π).init.2.2 := by
  intro g k b hk
  change (kpInit ((tlsInst π).zeroOf g.name)).tab g = some (k, b) at hk
  refine ⟨fun n h a he => ?_, fun n h₁ h₂ s' i he _ => ?_⟩ <;> subst he <;>
    simp only [kpInit, KDInst.zeroOf] at hk <;> exfalso <;> split at hk <;> simp at hk

/-- **`FInv` along a run of the copy.** -/
theorem run_finv {β : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) β)
    (st : (ksCopy π).State) (hs : FInv π st.2.2) :
    ∀ z ∈ (OracleAdv.run ((ksCopy π).oracle ()) P st).support, FInv π z.2.2.2 :=
  OracleAdv.run_support_inv _ (fun s => FInv π s.2.2) (fun s q x hs hx => ksCopy_finv π s hs q x hx)
    P st hs

/-- **The honesty of an application entry is the honesty of the handshake secret**: under
`FInv`, an entry at a handle of the application keys of a completion `d` has the honesty of the
entry at `d.1`, through the master secret and the salt of the handshake secret. -/
theorem appHdl_flag {st : (ksCopy π).State} (hF : FInv π st.2.2) {a0 : Tr}
    {d : KHd W Tr × Tr} {g : KHd W Tr} (ha : AppHdlOf A π st a0 d g) {k : Sec} {b : Bool}
    (hk : tabOf π st g = some (k, b)) : ∃ k', tabOf π st d.1 = some (k', b) := by
  have hpar : ∀ (n : KSName) (t : Tr), tabOf π st (.xpd n (asHdl a0 d) t) = some (k, b) →
      ∃ k', tabOf π st d.1 = some (k', b) := by
    intro n t hk'
    obtain ⟨k1, h1⟩ := (hF _ _ _ hk').1 n (asHdl a0 d) t rfl
    obtain ⟨k2, h2⟩ := (hF _ _ _ h1).2 .AS _ _ .HSalt .ZeroIKM rfl rfl
    obtain ⟨k3, h3⟩ := (hF _ _ _ h2).1 .HSalt d.1 a0 rfl
    exact ⟨k3, h3⟩
  rcases ha with rfl | rfl | rfl | ⟨cf, -, rfl⟩
  · exact hpar _ _ hk
  · exact hpar _ _ hk
  · exact hpar _ _ hk
  · exact hpar _ _ hk

end FlagRun


section HSBound

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The bound from the honesty of the handshake secret**: `splitGapKS_le_of_inv` at the
invariant `FInv ∧ J''`. `FInv` holds initially (`finv_init`) and along every run of the copy
(`run_finv`); by `appHdl_flag` an application entry of a completion `d` has the honesty of the
entry at `d.1`. What remains is that `J''` holds initially and is kept, and that a fresh
completion with no earlier completion at `d` has an honest entry at `d.1`. -/
theorem splitGapKS_le_of_hs (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (J : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State →
      KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec) → Prop)
    (hJ0 : J (kInit, (ksCopy (sodhOf G π0)).init) (simInitW A (sodhOf G π0)))
    (hJframe : ∀ σ y (e : TOEv W Tr Sig Sec), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 → J σ y →
      (∀ sid pid Y sg sf, e ≠ .inr (.cliRecv sid pid Y sg sf)) →
      (∀ sid pid cfin, e ≠ .inr (.srvFin sid pid cfin)) →
      ∀ x, x ∈ (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e).support →
        ∀ z, z ∈ (simOrc A (sodhOf G π0) y e).support → ¬ CollKS2 A G π0 y e z →
        KCore G π0 x.2 z.2 → J x.2 z.2)
    (hJExp : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 → J σ y →
      DelivEv e x → (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) kf y x q) ∨
          J (r.1.1, r.2) (delivNext (sodhOf G π0) kf y x q).2)
    (hJFresh : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 → J σ y →
      DelivEv e x → ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          J (r.1.1, r.2) (delivNext (sodhOf G π0) w y x q).2)
    (hHS : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 → J σ y →
      DelivEv e x → ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        σ.1.done x = none → ∀ d, r.1.1.done x = some d → (∀ z, σ.1.done z ≠ some d) →
        ∀ k b, tabOf (sodhOf G π0) r.2 d.1 = some (k, b) → b = true)
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  have hu' : ∀ v, v ∈ (sodhOf G π0).u.support := fun v => by rw [hu]; simp
  have hFr : ∀ (w : TKey Sec) {β : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) β)
      (st : (ksCopy (sodhOf G π0)).State), FInv (sodhOf G π0) st.2.2 →
      ∀ r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w)) P st).support,
        FInv (sodhOf G π0) r.2.2.2 := fun w _ P st hs r hr =>
    run_finv (sodhOf G π0) P st hs r (run_ovTop_pOf_support (sodhOf G π0) hu' w P st hr)
  refine splitGapKS_le_of_inv A G π0 hT hu
    (fun σ y => FInv (sodhOf G π0) σ.2.2.2 ∧ J σ y) ⟨finv_init (sodhOf G π0), hJ0⟩
    (fun σ y e hR hJn hJ hcl hf x hx z hz hc hk => ⟨?_, hJframe σ y e hR hJn hJ.1 hJ.2 hcl hf x hx
      z hz hc hk⟩)
    (fun σ y e x hR hJn hJ he hx w kf r q hr hq hs ho hg =>
      (hJExp σ y e x hR hJn hJ.1 hJ.2 he hx w kf r q hr hq hs ho hg).imp id
        fun hj => ⟨hFr w _ σ.2 hJ.1 r hr, hj⟩)
    (fun σ y e x hR hJn hJ he hx w r q hr hq hs ho hg =>
      (hJFresh σ y e x hR hJn hJ.1 hJ.2 he hx w r q hr hq hs ho hg).imp id
        fun hj => ⟨hFr w _ σ.2 hJ.1 r hr, hj⟩)
    (fun σ y e x hR hJn hJ he hx w r hr h0 d hd hP g k b hg _ hk => by
      obtain ⟨k', hk'⟩ := appHdl_flag A (sodhOf G π0) (hFr w _ σ.2 hJ.1 r hr) hg hk
      exact hHS σ y e x hR hJn hJ.1 hJ.2 he hx w r hr h0 d hd hP k' b hk')
    Z
  unfold OstOver at hx
  rw [PMF.mem_support_map_iff] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  exact run_finv (sodhOf G π0) _ σ.2 hJ.1 w hw

end HSBound


section SourceFlag

open CatCrypt.Crypto.TLS.KeySchedule (sodhStep SodhSt sortH)

variable {Sc W Sec : Type} [Field Sc] [Fintype Sc] [DecidableEq W] [DecidableEq Sec]

/-- The honesty flag of an answer of the source, if it answers a value. -/
def flagOfAns : W ⊕ Option ((ℕ × W) × Sec × Bool) → Option Bool
  | .inr (some (_, _, b)) => some b
  | _ => none

/-- **The source answers an honest value at two generated shares**: the extract at the handle
`(a, Y)`, where `a` indexes a generated exponent and `Y` is a generated share, is answered with
the honesty flag `true`, in the real and in the ideal game. -/
theorem sodh_flag_honest (G : DHGroup Sc W) (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool)
    (σ : SodhSt Sc W Sec) {a : ℕ} {Y : W} {e : Sc} {j : ℕ} (ha : σ.1[a]? = some e)
    (hf : σ.1.findIdx? (fun y => decide (G.pub y = Y)) = some j) (salt : Sec) :
    (sodhStep G xhs u b σ (.inr ((a, Y), salt))).map (fun p => flagOfAns p.1) =
      PMF.pure (some true) := by
  cases b
  · simp only [sodhStep, ha, hf, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
    rfl
  · unfold sodhStep
    simp only [ha, hf, ite_true]
    rcases σ.2.2 (sortH G (a, Y) e j, salt) with _ | v
    · simp only [PMF.map_comp, Function.comp_def]
      exact PMF.map_const _ _
    · simp only [PMF.pure_map]
      rfl

end SourceFlag


section SrvBound

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)

/-- **Entries persist along a run with fixed table values**, value and honesty. -/
theorem run_tab_persist (π : Par (ℕ × W) Unit W W Tr Hs Sec) (hu : ∀ v, v ∈ π.u.support)
    (w : TKey Sec) {β : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) β)
    (s : (ksCopy π).State) (z : β × (ksCopy π).State)
    (hz : z ∈ (OracleAdv.run (ovTop π (pOf w)) P s).support) :
    ∀ g x, tabOf π s g = some x → tabOf π z.2 g = some x := fun g x hx =>
  OracleAdv.run_support_inv _ (fun st => tabOf π st g = some x)
    (fun _ q y hs hy => gksSplit_persist (I := tlsInst π) appKeyNames q g.name g x hs hy) P s hx z
    (run_ovTop_pOf_support π hu w P s hz)

variable {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The bound with the server clause split off**: `splitGapKS_le_of_hs`, where the honesty
of the handshake secret at a fresh completion is discharged at a responder by `hSrv` (a server
entry of a session that is not exposed has an honest entry at its handshake secret, under
`J`) through `CompOut` and `run_tab_persist`; at an initiator `hCli` remains. -/
theorem splitGapKS_le_of_srv (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (J : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State →
      KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec) → Prop)
    (hJ0 : J (kInit, (ksCopy (sodhOf G π0)).init) (simInitW A (sodhOf G π0)))
    (hJframe : ∀ σ y (e : TOEv W Tr Sig Sec), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 → J σ y →
      (∀ sid pid Y sg sf, e ≠ .inr (.cliRecv sid pid Y sg sf)) →
      (∀ sid pid cfin, e ≠ .inr (.srvFin sid pid cfin)) →
      ∀ x, x ∈ (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e).support →
        ∀ z, z ∈ (simOrc A (sodhOf G π0) y e).support → ¬ CollKS2 A G π0 y e z →
        KCore G π0 x.2 z.2 → J x.2 z.2)
    (hJExp : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 → J σ y →
      DelivEv e x → (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) kf y x q) ∨
          J (r.1.1, r.2) (delivNext (sodhOf G π0) kf y x q).2)
    (hJFresh : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 → J σ y →
      DelivEv e x → ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          J (r.1.1, r.2) (delivNext (sodhOf G π0) w y x q).2)
    (hSrv : ∀ σ y, J σ y → ∀ (x : Inst) (q : Tr × KHd W Tr × Sec), σ.1.srv x = some q →
      σ.1.done x = none → (∀ ry, y.1.1.st.recs x = some ry → ¬ Exposed y.1.1.st x ry) →
      ∃ k, tabOf (sodhOf G π0) σ.2 q.2.1 = some (k, true))
    (hCli : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 → J σ y →
      DelivEv e x → ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        σ.1.done x = none → ∀ d, r.1.1.done x = some d → (∀ z, σ.1.done z ≠ some d) →
        ∀ rx, σ.1.st.recs x = some rx → rx.role = .initiator →
        ∃ k, tabOf (sodhOf G π0) r.2 d.1 = some (k, true))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  have hu' : ∀ v, v ∈ (sodhOf G π0).u.support := fun v => by rw [hu]; simp
  refine splitGapKS_le_of_hs A G π0 hT hu J hJ0 hJframe hJExp hJFresh
    (fun σ y e x hR hJn hF hJ he hx w r hr h0 d hd hP k b hk => ?_) Z
  rcases run_deliv_compOut A (ovTop (sodhOf G π0) (pOf w)) _ σ.1 e x he σ.2 r hr with
    ⟨ht, -⟩ | ⟨s₁, k', h, tr, r0, ht, -, hq1, hr0, -, -, hsrv⟩
  · rw [ht.done, h0] at hd
    exact absurd hd (by simp)
  have hd' : d = (h, tr) := by
    rw [hq1, (kSetKey_recs s₁ x r0 (by rw [ht.recs]; exact hr0) k' h tr).2.2.2.1] at hd
    simpa using hd.symm
  subst hd'
  have hfin : ∀ k0, tabOf (sodhOf G π0) r.2 h = some (k0, true) → b = true := fun k0 hk0 => by
    have e' := hk0.symm.trans hk
    simp only [Option.some.injEq, Prod.mk.injEq] at e'
    exact e'.2.symm
  by_cases hi : r0.role = .initiator
  · obtain ⟨k0, hk0⟩ := hCli σ y e x hR hJn hF hJ he hx w r hr h0 _ hd hP r0 hr0 hi
    exact hfin k0 hk0
  · have hresp : r0.role = .responder := by
      cases h' : r0.role
      · exact absurd h' hi
      · rfl
    obtain ⟨q, hq, hh, -⟩ := hsrv hresp
    obtain ⟨k0, hk0⟩ := hSrv σ y hJ x q hq h0 (fun ry hry hex => hx ⟨ry, hry, hex⟩)
    have hk1 := run_tab_persist (sodhOf G π0) hu' w _ σ.2 r hr _ _ hk0
    rw [← hh] at hk1
    exact hfin k0 hk1

end SrvBound


section SourceFlagHub

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

open CatCrypt.Crypto.TLS.KeySchedule (sodhStep SodhSt sortH)

/-- **The extract of the source in the indexed sum is honest at two generated shares**: an answer
`.srcX (some v)` to the extract at `(a, Y)`, where `a` indexes a generated exponent of the source
and `Y` is a generated share, carries the honesty flag `true`. -/
theorem isum_srcXtr_flag
    (s : isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)))
    (m : KSName) (a : ℕ) (Y : W) (salt : Sec) {e : Sc} {j : ℕ}
    (ha : (s (.src m)).2.2.1[a]? = some e)
    (hf : (s (.src m)).2.2.1.findIdx? (fun y => decide (G.pub y = Y)) = some j)
    {x : (Σ _ : Ix KSName, CA KSName (ℕ × W) W Tr Hs Sec) ×
      isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames))}
    (hx : x ∈ (isumOracle (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)) s
      ⟨.src m, .srcXtr (a, Y) salt⟩).support)
    {v : (ℕ × W) × Sec × Bool} (hv : x.1.2 = .srcX (some v)) : v.2.2 = true := by
  unfold isumOracle lazyStep at hx
  rw [PMF.support_map] at hx
  obtain ⟨r', hr', rfl⟩ := hx
  rw [PMF.mem_support_bind_iff] at hr'
  obtain ⟨k, -, hr'⟩ := hr'
  rw [PMF.support_map] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  obtain ⟨x', hx', hre⟩ :=
    (mem_simOracle_impl (srcAdapt (N := KSName) (L := String) (SH := ℕ × W) (SQ := Unit)
      (SA := W) (W := W) (A := Tr) (Hs := Hs) (Sec := Sec))
      ((((IS G π0).src m).game ((cfgIdeal (IS G π0)).s m)).oracle k) _ _ r).mp hr
  subst hre
  simp only [srcAdapt] at hx'
  rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx'
  obtain ⟨y, hy, hx'⟩ := hx'
  have hy' : y ∈ (sodhStep G (π0.F.xhs) π0.u ((cfgIdeal (IS G π0)).s m) (s (.src m)).2.2
      (Sum.inr ((a, Y), salt))).support := hy
  have hmem : flagOfAns y.1 ∈ ((sodhStep G (π0.F.xhs) π0.u ((cfgIdeal (IS G π0)).s m)
      (s (.src m)).2.2 (Sum.inr ((a, Y), salt))).map (fun p => flagOfAns p.1)).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨y, hy', rfl⟩
  rw [sodh_flag_honest G π0.F.xhs π0.u _ _ ha hf salt, PMF.support_pure,
    Set.mem_singleton_iff] at hmem
  rcases hyy : y.1 with a' | r0 <;> rw [hyy] at hx' hmem
  · simp [flagOfAns] at hmem
  · erw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx'
    subst hx'
    simp only at hv
    cases hv
    simpa [flagOfAns] using hmem

end SourceFlagHub


section HSHon

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

local notation "𝕙" => hubOrc (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)

/-- **The handshake secret at two generated shares is honest**: in a run of the extract step of
`HS` at a salt `h₁` and the source handle `(a, Y)`, where `a` indexes a generated exponent and
`Y` is a generated share, every entry that the step adds is honest. -/
theorem doXtr_HS_hon (s : Option Bool × isumState (KCmp (sodhOf G π0))) (h₁ : KHd W Tr)
    (a : ℕ) (Y : W) {e : Sc} {j : ℕ} (ha : (srcI G π0 s.2)[a]? = some e)
    (hf : (srcI G π0 s.2).findIdx? (fun y => decide (G.pub y = Y)) = some j) :
    ∀ w ∈ (OracleAdv.run 𝕙 (doXtr (IS G π0) .HS h₁ (.src .KEM (a, Y))) s).support,
      ∀ g k b, hTab (sodhOf G π0) s g = none → hTab (sodhOf G π0) w.2 g = some (k, b) →
        b = true := by
  intro w hy g k b h0 hk
  have hkind : (IS G π0).G.kind .HS = .xtr .ESalt .KEM .src := rfl
  unfold doXtr at hy
  simp only [hkind] at hy
  split at hy
  · obtain ⟨y₁, h1, hy1⟩ := mem_run_getK 𝕙 h₁ _ s hy
    have n1 : hTab (sodhOf G π0) y₁.2 g = none := by
      by_contra hne
      obtain ⟨e1, he1⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨_, _, hq, _⟩ := (hubOrc_flag (sodhOf G π0) s _ y₁ h1).2.1 g e1 h0 he1
      simp at hq
    have hI1 : srcI G π0 y₁.2.2 = srcI G π0 s.2 := by
      rcases hubOrc_srcI G π0 s.1 s.2 _ y₁ h1 with h | ⟨hq, -⟩
      · exact h
      · simp at hq
    rcases hy1 with ⟨salt, hon₁, -, hy2⟩ | ⟨-, rfl⟩
    · rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy2
      obtain ⟨y₂, h2, hy3⟩ := hy2
      have n2 : hTab (sodhOf G π0) y₂.2 g = none := by
        by_contra hne
        obtain ⟨e1, he1⟩ := Option.ne_none_iff_exists'.mp hne
        obtain ⟨_, _, hq, _⟩ := (hubOrc_flag (sodhOf G π0) y₁.2 _ y₂ h2).2.1 g e1 n1 he1
        simp at hq
      split at hy3
      · rename_i v hv
        obtain ⟨y₄, h4, rfl⟩ := mem_run_setK 𝕙 _ _ _ y₂.2 hy3
        obtain ⟨hon, k0, hq, hb⟩ := (hubOrc_flag (sodhOf G π0) y₂.2 _ y₄ h4).2.1 g (k, b) n2 hk
        simp only [Sigma.mk.injEq, heq_eq_eq, CQ.set.injEq] at hq
        obtain ⟨-, -, rfl, -⟩ := hq
        simp only at hb
        subst hb
        have hv2 : v.2.2 = true := by
          obtain ⟨o, t⟩ := y₁.2
          rcases hubOrc_cases (IS G π0) _ _ y₁.2.1 y₁.2.2 _ y₂ h2 with ⟨-, x, hx, rfl⟩ | ⟨b', -, rfl⟩
          · rw [← hI1] at ha hf
            exact isum_srcXtr_flag G π0 y₁.2.2 .KEM a Y salt ha hf hx hv
          · cases b' <;> simp [deadA] at hv
        rw [hv2, Bool.or_true]
      · rw [refuse, OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy3
        subst hy3
        rw [n2] at hk
        exact absurd hk (by simp)
    · rw [n1] at hk
      exact absurd hk (by simp)
  · rw [refuse, OracleAdv.run_ret, PMF.mem_support_pure_iff] at hy
    subst hy
    rw [h0] at hk
    exact absurd hk (by simp)

end HSHon


section HSHonCopy

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **`doXtr_HS_hon` for a query of the copy**: the extract of `HS` at a source handle of a
generated exponent and a generated share adds only honest entries. -/
theorem ksCopy_HS_hon (st : (ksCopy (sodhOf G π0)).State) (h₁ : KHd W Tr) (a : ℕ) (Y : W)
    {e : Sc} {j : ℕ} (ha : (srcL G π0 st)[a]? = some e)
    (hf : (srcL G π0 st).findIdx? (fun y => decide (G.pub y = Y)) = some j) :
    ∀ z ∈ ((ksCopy (sodhOf G π0)).oracle () st ⟨.key .HS, .xtr h₁ (.src .KEM (a, Y))⟩).support,
      ∀ g k b, tabOf (sodhOf G π0) st g = none → tabOf (sodhOf G π0) z.2 g = some (k, b) →
        b = true := by
  intro z hz g k b h0 hk
  obtain ⟨w, hw, -, h2⟩ := ksOracle_fwd (I := IS G π0)
    (orc := hubOrc (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames))
    (q := ⟨.key .HS, .xtr h₁ (.src .KEM (a, Y))⟩) rfl st hz
  have hl : (layer (IS G π0) allN).step ()
      (⟨.key .HS, .xtr h₁ (.src .KEM (a, Y))⟩ : KQ W Tr Hs Sec) =
      doXtr (IS G π0) .HS h₁ (.src .KEM (a, Y)) := by simp [layer, allN]
  rw [hl] at hw
  have hk' : hTab (sodhOf G π0) w.2 g = some (k, b) := by
    change (z.2.2.2.2 (.key g.name)).2.tab g = some (k, b) at hk
    rw [h2] at hk
    exact hk
  exact doXtr_HS_hon G π0 st.2.2 h₁ a Y ha hf w hw g k b h0 hk'

end HSHonCopy



section TLogSrc

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

open CatCrypt.Crypto.TLS.KeySchedule (sodhStep SodhSt sortH dhRep)

/-- **A dishonest answer of the source is a logged handle**: an extract answered with the flag
`false` returns a handle of the log of the next state. -/
theorem sodhStep_dis_logged (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool)
    (σ : SodhSt Sc W Sec) (x : (ℕ × W) × Sec) :
    ∀ z ∈ (sodhStep G xhs u b σ (Sum.inr x)).support, ∀ v : (ℕ × W) × Sec × Bool,
      z.1 = Sum.inr (some v) → v.2.2 = false → v.1 ∈ z.2.2.1.map Prod.fst := by
  intro z hz v hzv hf
  rcases h1 : σ.1[x.1.1]? with _ | e
  · simp only [sodhStep, h1, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp at hzv
  · rcases h2 : σ.1.findIdx? (fun y => decide (G.pub y = x.1.2)) with _ | j
    · simp only [sodhStep, h1, h2, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp only [Sum.inr.injEq, Option.some.injEq] at hzv
      subst hzv
      show (dhRep σ.2.1 x.1 (G.exp x.1.2 e)).1 ∈
        (dhRep σ.2.1 x.1 (G.exp x.1.2 e)).2.map Prod.fst
      unfold dhRep
      split
      · rename_i p hp
        exact List.mem_map.2 ⟨p, List.mem_of_find?_eq_some hp, rfl⟩
      · simp
    · cases b
      · simp only [sodhStep, h1, h2, Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        simp only [Sum.inr.injEq, Option.some.injEq] at hzv
        subst hzv
        simp at hf
      · rcases h3 : σ.2.2 (sortH G x.1 e j, x.2) with _ | w
        · simp only [sodhStep, h1, h2, h3, ↓reduceIte, PMF.support_map, Set.mem_image] at hz
          obtain ⟨w, -, rfl⟩ := hz
          simp only [Sum.inr.injEq, Option.some.injEq] at hzv
          subst hzv
          simp at hf
        · simp only [sodhStep, h1, h2, h3, ↓reduceIte, PMF.support_pure,
            Set.mem_singleton_iff] at hz
          subst hz
          simp only [Sum.inr.injEq, Option.some.injEq] at hzv
          subst hzv
          simp at hf

/-- **A dishonest extract of the indexed sum returns a logged handle.** -/
theorem isum_srcXtr_logged
    (s : isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)))
    (m : KSName) (sh : ℕ × W) (salt : Sec)
    {x : (Σ _ : Ix KSName, CA KSName (ℕ × W) W Tr Hs Sec) ×
      isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames))}
    (hx : x ∈ (isumOracle (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)) s
      ⟨.src m, .srcXtr sh salt⟩).support)
    {v : (ℕ × W) × Sec × Bool} (hv : x.1.2 = .srcX (some v)) (hf : v.2.2 = false) :
    v.1 ∈ ((x.2 (.src m)).2.2.2.1).map Prod.fst := by
  unfold isumOracle lazyStep at hx
  rw [PMF.support_map] at hx
  obtain ⟨r', hr', rfl⟩ := hx
  rw [PMF.mem_support_bind_iff] at hr'
  obtain ⟨k, -, hr'⟩ := hr'
  rw [PMF.support_map] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  obtain ⟨x', hx', hre⟩ :=
    (mem_simOracle_impl (srcAdapt (N := KSName) (L := String) (SH := ℕ × W) (SQ := Unit)
      (SA := W) (W := W) (A := Tr) (Hs := Hs) (Sec := Sec))
      ((((IS G π0).src m).game ((cfgIdeal (IS G π0)).s m)).oracle k) _ _ r).mp hr
  subst hre
  simp only [srcAdapt] at hx'
  rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx'
  obtain ⟨y, hy, hx'⟩ := hx'
  have hy' : y ∈ (sodhStep G (π0.F.xhs) π0.u ((cfgIdeal (IS G π0)).s m) (s (.src m)).2.2
      (Sum.inr (sh, salt))).support := hy
  rcases hyy : y.1 with a' | r0 <;> rw [hyy] at hx'
  · erw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx'
    subst hx'
    simp at hv
  · erw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx'
    subst hx'
    simp only at hv
    cases hv
    have := sodhStep_dis_logged G π0.F.xhs π0.u _ _ _ y hy' v (by rw [hyy]) hf
    simpa using this

end TLogSrc


section TLog

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

local notation "𝕙" => hubOrc (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)

/-- **A dishonest handshake secret sits at a logged representative**: every entry with the flag
`false` at an extract handle of `HS` from a source handle `r` has `r` in the log of
dishonest handles of the source. -/
def TLog (s : Option Bool × isumState (KCmp (sodhOf G π0))) : Prop :=
  ∀ (h₁ : KHd W Tr) (r : ℕ × W) (k : Sec),
    hTab (sodhOf G π0) s (.xtr .HS h₁ (.src .KEM r)) = some (k, false) →
      r ∈ (dhI G π0 s.2).map Prod.fst

/-- **`TLog` under one query of the hub** whose registration, if it is a dishonest one at an
extract handle of `HS`, is at a logged representative. -/
theorem hub_tlog (s : Option Bool × isumState (KCmp (sodhOf G π0))) (q : KQ W Tr Hs Sec)
    (hs : TLog G π0 s)
    (hJ : ∀ h₁ r k, q = ⟨.key .HS, .set (.xtr .HS h₁ (.src .KEM r)) false k⟩ →
      r ∈ (dhI G π0 s.2).map Prod.fst) :
    ∀ y ∈ (𝕙 s q).support, TLog G π0 y.2 := by
  intro y hy h₁ r k hk
  obtain ⟨c1, c2, -⟩ := hubOrc_flag (sodhOf G π0) s q y hy
  obtain ⟨l, hl, -, -⟩ := hubOrc_dhL G π0 s.1 s.2 q y hy
  have mono : r ∈ (dhI G π0 s.2).map Prod.fst → r ∈ (dhI G π0 y.2.2).map Prod.fst := by
    intro h
    rw [hl, List.map_append]
    exact List.mem_append_left _ h
  by_cases h0 : hTab (sodhOf G π0) s (.xtr .HS h₁ (.src .KEM r)) = none
  · obtain ⟨hon, k0, hq, he⟩ := c2 _ (k, false) h0 hk
    simp only at he
    subst he
    exact mono (hJ h₁ r k0 hq)
  · have e : hTab (sodhOf G π0) y.2 (.xtr .HS h₁ (.src .KEM r)) =
        hTab (sodhOf G π0) s (.xtr .HS h₁ (.src .KEM r)) := c1 _ h0
    rw [e] at hk
    exact mono (hs h₁ r k hk)

theorem fwd_tlog (q : KQ W Tr Hs Sec) (s : Option Bool × isumState (KCmp (sodhOf G π0)))
    (hs : TLog G π0 s)
    (hJ : ∀ h₁ r k, q = ⟨.key .HS, .set (.xtr .HS h₁ (.src .KEM r)) false k⟩ →
      r ∈ (dhI G π0 s.2).map Prod.fst) :
    ∀ w ∈ (OracleAdv.run 𝕙 (fwd q : Pg KSName String (ℕ × W) Unit W W Tr Hs Sec) s).support,
      TLog G π0 w.2 := by
  intro w hw
  rw [mem_run_fwd] at hw
  obtain ⟨x, hx, rfl⟩ := hw
  exact hub_tlog G π0 s q hs hJ x hx

theorem refuse_tlog (s : Option Bool × isumState (KCmp (sodhOf G π0))) (hs : TLog G π0 s) :
    ∀ w ∈ (OracleAdv.run 𝕙 (refuse : Pg KSName String (ℕ × W) Unit W W Tr Hs Sec) s).support,
      TLog G π0 w.2 := by
  intro w hw
  rw [refuse, OracleAdv.run_ret, PMF.mem_support_pure_iff] at hw
  subst hw
  exact hs

/-- **The expand step keeps `TLog`**: it registers only at expand handles. -/
theorem doXpd_tlog (n : KSName) (h : KHd W Tr) (a : Tr)
    (s : Option Bool × isumState (KCmp (sodhOf G π0))) (hs : TLog G π0 s) :
    ∀ w ∈ (OracleAdv.run 𝕙 (doXpd (IS G π0) n h a) s).support, TLog G π0 w.2 := by
  intro w hy
  unfold doXpd at hy
  split at hy
  · split at hy
    · obtain ⟨y₁, h1, hy1⟩ := mem_run_hasK 𝕙 h _ s hy
      have hs1 := hub_tlog G π0 s _ hs (fun _ _ _ hq => by simp at hq) y₁ h1
      rcases hy1 with ⟨-, -, hy2⟩ | ⟨-, rfl⟩
      · obtain ⟨y₂, h2, hy2'⟩ := mem_run_digK 𝕙 a _ y₁.2 hy2
        have hs2 := hub_tlog G π0 y₁.2 _ hs1 (fun _ _ _ hq => by simp at hq) y₂ h2
        rcases hy2' with ⟨d, -, hy3⟩ | ⟨-, rfl⟩
        · split at hy3
          · obtain ⟨y₃, h3, hy3'⟩ := mem_run_evalK 𝕙 h _ _ y₂.2 hy3
            have hs3 := hub_tlog G π0 y₂.2 _ hs2 (fun _ _ _ hq => by simp at hq) y₃ h3
            rcases hy3' with ⟨v, hon, hv, hy4⟩ | ⟨-, rfl⟩
            · obtain ⟨y₄, h4, rfl⟩ := mem_run_setK 𝕙 _ hon v y₃.2 hy4
              exact hub_tlog G π0 y₃.2 _ hs3 (fun _ _ _ hq => by simp at hq) y₄ h4
            · exact hs3
          · exact refuse_tlog G π0 _ hs2 w hy3
        · exact hs2
      · exact hs1
    · exact refuse_tlog G π0 _ hs w hy
  · split at hy
    · obtain ⟨y₁, h1, hy1⟩ := mem_run_hasK 𝕙 h _ s hy
      have hs1 := hub_tlog G π0 s _ hs (fun _ _ _ hq => by simp at hq) y₁ h1
      rcases hy1 with ⟨-, -, hy2⟩ | ⟨-, rfl⟩
      · obtain ⟨y₂, h2, hy2'⟩ := mem_run_digK 𝕙 a _ y₁.2 hy2
        have hs2 := hub_tlog G π0 y₁.2 _ hs1 (fun _ _ _ hq => by simp at hq) y₂ h2
        rcases hy2' with ⟨d, -, hy3⟩ | ⟨-, rfl⟩
        · obtain ⟨y₃, h3, hy3'⟩ := mem_run_evalK 𝕙 h _ _ y₂.2 hy3
          have hs3 := hub_tlog G π0 y₂.2 _ hs2 (fun _ _ _ hq => by simp at hq) y₃ h3
          rcases hy3' with ⟨v, hon, hv, hy4⟩ | ⟨-, rfl⟩
          · obtain ⟨y₄, h4, rfl⟩ := mem_run_setK 𝕙 _ hon v y₃.2 hy4
            exact hub_tlog G π0 y₃.2 _ hs3 (fun _ _ _ hq => by simp at hq) y₄ h4
          · exact hs3
        · exact hs2
      · exact hs1
    · exact refuse_tlog G π0 _ hs w hy
  · exact refuse_tlog G π0 _ hs w hy

/-- **The extract step keeps `TLog`**: an extract of `HS` that registers with the flag
`false` got a dishonest answer of the source, whose handle the source logged. -/
theorem doXtr_tlog (n : KSName) (h₁ h₂ : KHd W Tr)
    (s : Option Bool × isumState (KCmp (sodhOf G π0))) (hs : TLog G π0 s) :
    ∀ w ∈ (OracleAdv.run 𝕙 (doXtr (IS G π0) n h₁ h₂) s).support, TLog G π0 w.2 := by
  have hHS : (IS G π0).G.kind .HS = .xtr .ESalt .KEM .src := rfl
  intro w hy
  unfold doXtr at hy
  split at hy
  · rename_i s' i hk
    split at hy
    · obtain ⟨y₃, h3, hy3'⟩ := mem_run_evalK 𝕙 h₂ _ _ s hy
      have hs3 := hub_tlog G π0 s _ hs (fun _ _ _ hq => by simp at hq) y₃ h3
      rcases hy3' with ⟨v, hon, hv, hy4⟩ | ⟨-, rfl⟩
      · obtain ⟨y₄, h4, rfl⟩ := mem_run_setK 𝕙 _ hon v y₃.2 hy4
        refine hub_tlog G π0 y₃.2 _ hs3 (fun h₁' r k' hq => ?_) y₄ h4
        simp only [Sigma.mk.injEq, heq_eq_eq, CQ.set.injEq, GH.xtr.injEq] at hq
        obtain ⟨⟨rfl, -, -⟩, -, -⟩ := hq
        rw [hHS] at hk
        cases hk
      · exact hs3
    · exact refuse_tlog G π0 _ hs w hy
  · rename_i s' i hk
    split at hy
    · obtain ⟨y₃, h3, hy3'⟩ := mem_run_evalK 𝕙 h₁ _ _ s hy
      have hs3 := hub_tlog G π0 s _ hs (fun _ _ _ hq => by simp at hq) y₃ h3
      rcases hy3' with ⟨v, hon, hv, hy4⟩ | ⟨-, rfl⟩
      · obtain ⟨y₄, h4, rfl⟩ := mem_run_setK 𝕙 _ hon v y₃.2 hy4
        refine hub_tlog G π0 y₃.2 _ hs3 (fun h₁' r k' hq => ?_) y₄ h4
        simp only [Sigma.mk.injEq, heq_eq_eq, CQ.set.injEq, GH.xtr.injEq] at hq
        obtain ⟨⟨rfl, -, -⟩, -, -⟩ := hq
        rw [hHS] at hk
        cases hk
      · exact hs3
    · exact refuse_tlog G π0 _ hs w hy
  · rename_i s' i hk
    split at hy
    · rename_i m sh
      split at hy
      · obtain ⟨y₁, h1, hy1⟩ := mem_run_getK 𝕙 h₁ _ s hy
        have hs1 := hub_tlog G π0 s _ hs (fun _ _ _ hq => by simp at hq) y₁ h1
        rcases hy1 with ⟨salt, hon₁, -, hy2⟩ | ⟨-, rfl⟩
        · rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy2
          obtain ⟨y₂, h2, hy3⟩ := hy2
          have hs2 := hub_tlog G π0 y₁.2 _ hs1 (fun _ _ _ hq => by simp at hq) y₂ h2
          split at hy3
          · rename_i v hv
            obtain ⟨y₄, h4, rfl⟩ := mem_run_setK 𝕙 _ _ _ y₂.2 hy3
            refine hub_tlog G π0 y₂.2 _ hs2 (fun h₁' r k' hq => ?_) y₄ h4
            simp only [Sigma.mk.injEq, heq_eq_eq, CQ.set.injEq, GH.xtr.injEq,
              GH.src.injEq] at hq
            obtain ⟨-, ⟨-, -, rfl, rfl⟩, hfl, -⟩ := hq
            have hv2 : v.2.2 = false := (Bool.or_eq_false_iff.1 hfl).2
            rcases hubOrc_cases (IS G π0) _ _ y₁.2.1 y₁.2.2 _ y₂ h2 with
              ⟨-, x, hx, rfl⟩ | ⟨b', -, rfl⟩
            · exact isum_srcXtr_logged G π0 y₁.2.2 _ sh salt hx hv hv2
            · cases b' <;> simp [deadA] at hv
          · exact refuse_tlog G π0 _ hs2 w hy3
        · exact hs1
      · exact refuse_tlog G π0 _ hs w hy
    · exact refuse_tlog G π0 _ hs w hy
  · exact refuse_tlog G π0 _ hs w hy

/-- **The layer keeps `TLog`** on a query whose registration, if it is one, is at a base
handle. -/
theorem layer_tlog (q : KQ W Tr Hs Sec)
    (hb : ∀ (g : KHd W Tr) hon v, q = ⟨.key g.name, .set g hon v⟩ → ∃ m j, g = .base m j)
    (s : Option Bool × isumState (KCmp (sodhOf G π0))) (hs : TLog G π0 s) :
    ∀ w ∈ (OracleAdv.run 𝕙 ((layer (IS G π0) allN).step () q) s).support, TLog G π0 w.2 := by
  have hJ : ∀ h₁ r k, q = ⟨.key .HS, .set (.xtr .HS h₁ (.src .KEM r)) false k⟩ →
      r ∈ (dhI G π0 s.2).map Prod.fst := by
    intro h₁ r k hq
    obtain ⟨m, j, hm⟩ := hb (.xtr .HS h₁ (.src .KEM r)) false k hq
    cases hm
  intro w hw
  obtain ⟨i, c⟩ := q
  rcases i with _ | n | n <;>
    rcases c with ⟨h, hon, v⟩ | h | h | ⟨h, x⟩ | ⟨h₁, h₂⟩ | ⟨h, a⟩ | a | sq | ⟨sh, salt⟩
  all_goals first
    | exact fwd_tlog G π0 _ s hs hJ w hw
    | skip
  · have hl : (layer (IS G π0) allN).step () (⟨.key n, .set h hon v⟩ : KQ W Tr Hs Sec) =
        if allN n && (IS G π0).G.derived n then refuse else fwd ⟨.key n, .set h hon v⟩ := rfl
    rw [hl] at hw
    split at hw
    · exact refuse_tlog G π0 s hs w hw
    · exact fwd_tlog G π0 _ s hs hJ w hw
  · have hl : (layer (IS G π0) allN).step () (⟨.key n, .xtr h₁ h₂⟩ : KQ W Tr Hs Sec) =
        doXtr (IS G π0) n h₁ h₂ := by simp [layer, allN]
    rw [hl] at hw
    exact doXtr_tlog G π0 n h₁ h₂ s hs w hw
  · have hl : (layer (IS G π0) allN).step () (⟨.key n, .xpd h a⟩ : KQ W Tr Hs Sec) =
        doXpd (IS G π0) n h a := by simp [layer, allN]
    rw [hl] at hw
    exact doXpd_tlog G π0 n h a s hs w hw

/-- **`TLog` under one query of the copy.** -/
theorem ksCopy_tlog (st : (ksCopy (sodhOf G π0)).State) (hs : TLog G π0 st.2.2)
    (q : KQ W Tr Hs Sec) :
    ∀ z ∈ ((ksCopy (sodhOf G π0)).oracle () st q).support, TLog G π0 z.2.2.2 := by
  intro z hz
  rcases outL_step_cases (I := IS G π0) q with hq | ⟨hq, hb⟩
  · rw [ksOracle_refuse (I := IS G π0) (orc := 𝕙) hq st hz]
    exact hs
  · obtain ⟨w, hw, -, h2⟩ := ksOracle_fwd (I := IS G π0) (orc := 𝕙) hq st hz
    rw [h2]
    exact layer_tlog G π0 q hb st.2.2 hs w hw

/-- `TLog` holds at the initial state of the copy: the only initial entries are at constant
handles. -/
theorem tlog_init : TLog G π0 (ksCopy (sodhOf G π0)).init.2.2 := by
  intro h₁ r k hk
  change (kpInit ((IS G π0).zeroOf KSName.HS)).tab _ = some (k, false) at hk
  simp only [kpInit, KDInst.zeroOf] at hk
  exfalso
  split at hk <;> simp at hk

/-- **`TLog` along a run of the copy.** -/
theorem run_tlog {β : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) β)
    (st : (ksCopy (sodhOf G π0)).State) (hs : TLog G π0 st.2.2) :
    ∀ z ∈ (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ()) P st).support, TLog G π0 z.2.2.2 :=
  OracleAdv.run_support_inv _ (fun s => TLog G π0 s.2.2)
    (fun s q x hs hx => ksCopy_tlog G π0 s hs q x hx) P st hs

end TLog


section XLast

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

/-- **After an extract of a source handle a program asks no own query of the source**: every
draw of an exponent precedes every extract that may log a dishonest handle. -/
def XLast {α : Type} : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α → Prop
  | .ret _ => True
  | .rand _ k => ∀ x, XLast (k x)
  | .query q k => (xtrQ q = 0 → ∀ a, XLast (k a)) ∧
      (xtrQ q ≠ 0 → ∀ a, (k a).IsQueryBoundBy ownC 0)

theorem xlast_of_own0 {α : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α)
    (hP : P.IsQueryBoundBy ownC 0) : XLast P := by
  induction P with
  | ret a => trivial
  | rand p k ih => exact fun x => ih x (hP x)
  | query d k ih =>
    obtain ⟨-, hk⟩ := hP
    exact ⟨fun _ a => ih a ((hk a).mono (by omega)), fun _ a => (hk a).mono (by omega)⟩

theorem xlast_of_xtr0 {α : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α)
    (hP : P.IsQueryBoundBy xtrQ 0) : XLast P := by
  induction P with
  | ret a => trivial
  | rand p k ih => exact fun x => ih x (hP x)
  | query d k ih =>
    obtain ⟨hd, hk⟩ := hP
    exact ⟨fun _ a => ih a ((hk a).mono (by omega)), fun h => absurd (by omega) h⟩

theorem ltProg_xlast (s : KRSt W Tr VK SK Sec) (pid : PartyId)
    (k : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec
      (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec))
    (h : ∀ l s', XLast ((k l s').toAdv A)) : XLast ((ltProg s pid k).toAdv A) := by
  unfold ltProg
  split
  · exact h _ _
  · exact fun l => h _ _

/-- **A server draws its exponent before its extract.** -/
theorem kSrvRecv_xlast (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W) :
    XLast ((kSrvRecv (Hs := Hs) A a0 s x X).toAdv A) := by
  unfold kSrvRecv
  split
  · split
    · refine ltProg_xlast A s _ _ fun l s₁ => ?_
      refine ⟨fun _ a => xlast_of_own0 _ ?_, fun h => absurd (by simp [xtrQ]) h⟩
      beta_reduce
      split
      · refine sign_isQueryBoundBy A _ _ _ _ fun sg => ?_
        refine hsSecrets_own A a0 _ _ _ _ (n := 0) trivial fun hk => ?_
        exact fin_isQueryBoundBy A _ _ _ _ _ (fin_isQueryBoundBy A _ _ _ _ _ trivial)
      · trivial
    · trivial
  · trivial

/-- **Every activation of the adversary port draws before it extracts.** -/
theorem kAdv_xlast (filt : Bool) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec) :
    XLast ((kAdv (Hs := Hs) A a0 filt s e).toAdv A) := by
  cases e with
  | idle => trivial
  | poll => trivial
  | pub pid =>
    simp only [kAdv]
    exact ltProg_xlast A s _ _ fun _ _ => trivial
  | corrupt pid =>
    simp only [kAdv]
    split
    · trivial
    · exact ltProg_xlast A s _ _ fun _ _ => trivial
  | hello sid pid => exact xlast_of_xtr0 _ (kHello_xtr A s _)
  | srvRecv sid pid X => exact kSrvRecv_xlast A a0 s _ X
  | cliRecv sid pid Y sg sf => exact xlast_of_own0 _ (kCliRecv_own A a0 filt s _ Y sg sf)
  | srvFin sid pid cfin => exact xlast_of_own0 _ (kSrvFin_own A a0 s _ cfin)
  | kdf _ => trivial

end XLast


section DhDisj

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **No logged peer share is a generated share**: the peer share of every dishonest handle of
the source is the share of no generated exponent. -/
def DhDisj (st : (ksCopy (sodhOf G π0)).State) : Prop :=
  ∀ p ∈ dhLog G π0 st, p.1.2 ∉ (srcL G π0 st).map G.pub

theorem not_mem_map_pub_of_findIdx {L : List Sc} {Y : W}
    (h : L.findIdx? (fun w => decide (G.pub w = Y)) = none) : Y ∉ L.map G.pub := by
  intro hm
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hm
  rw [List.findIdx?_eq_none_iff] at h
  simpa using h w hw

/-- `run_dhL_fresh` without the count of extracts. -/
theorem run_dhL_fresh' {α : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α)
    (hO : P.IsQueryBoundBy ownC 0) (st : (ksCopy (sodhOf G π0)).State) :
    ∀ z ∈ (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ()) P st).support,
      ∃ l, dhLog G π0 z.2 = dhLog G π0 st ++ l ∧
        ∀ p ∈ l, (srcL G π0 st).findIdx? (fun w => decide (G.pub w = p.1.2)) = none := by
  induction P generalizing st with
  | ret a =>
    intro z hz
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hz
    subst hz
    exact ⟨[], by simp, by simp⟩
  | rand p k ih =>
    intro z hz
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨b, -, hz⟩ := hz
    exact ih b (hO b) st z hz
  | query d k ih =>
    intro z hz
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨hd0, hk0⟩ := hO
    obtain ⟨l1, h1, -, hf1⟩ := ksCopy_dhL_fresh G π0 st d y hy
    have hs : srcL G π0 y.2 = srcL G π0 st := by
      rcases ksCopy_srcL G π0 st d y hy with h | ⟨rfl, -⟩
      · exact h
      · have : ownC (⟨.src .KEM, .srcOwn ()⟩ : KQ W Tr Hs Sec) = 1 := rfl
        omega
    obtain ⟨l2, h2, hf2⟩ := ih y.1 ((hk0 y.1).mono (by omega)) y.2 z hz
    refine ⟨l1 ++ l2, by rw [h2, h1, List.append_assoc], fun p hp => ?_⟩
    rcases List.mem_append.1 hp with hp1 | hp2
    · exact hf1 p hp1
    · rw [← hs]
      exact hf2 p hp2

/-- **A program that draws before it extracts logs only handles whose peer shares are none of
the generated shares at its end.** -/
theorem run_xlast_fresh {α : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α)
    (hX : XLast P) (st : (ksCopy (sodhOf G π0)).State) :
    ∀ z ∈ (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ()) P st).support,
      ∃ l, dhLog G π0 z.2 = dhLog G π0 st ++ l ∧
        ∀ p ∈ l, p.1.2 ∉ (srcL G π0 z.2).map G.pub := by
  induction P generalizing st with
  | ret a =>
    intro z hz
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hz
    subst hz
    exact ⟨[], by simp, by simp⟩
  | rand p k ih =>
    intro z hz
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨b, -, hz⟩ := hz
    exact ih b (hX b) st z hz
  | query d k ih =>
    intro z hz
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    by_cases h0 : xtrQ d = 0
    · obtain ⟨l1, h1, hl1⟩ := ksCopy_dhL G π0 st d y hy
      have hl1' : l1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hl1'
      obtain ⟨l2, h2, hf2⟩ := ih y.1 (hX.1 h0 y.1) y.2 z hz
      exact ⟨l2, by rw [h2, h1, List.append_nil], hf2⟩
    · have hO := hX.2 h0 y.1
      obtain ⟨l1, h1, -, hf1⟩ := ksCopy_dhL_fresh G π0 st d y hy
      obtain ⟨l2, h2, hf2⟩ := run_dhL_fresh' G π0 _ hO y.2 z hz
      · have hs1 : srcL G π0 y.2 = srcL G π0 st := by
          rcases ksCopy_srcL G π0 st d y hy with h | ⟨rfl, -⟩
          · exact h
          · exact absurd (by simp [xtrQ]) h0
        have hs2 : srcL G π0 z.2 = srcL G π0 y.2 := by
          obtain ⟨l3, hl3, hlen3⟩ := run_srcL_le G π0 _ 0 hO y.2 z hz
          have : l3 = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hl3, this, List.append_nil]
        refine ⟨l1 ++ l2, by rw [h2, h1, List.append_assoc], fun p hp => ?_⟩
        rw [hs2, hs1]
        rcases List.mem_append.1 hp with hp1 | hp2
        · exact not_mem_map_pub_of_findIdx G (hf1 p hp1)
        · rw [← hs1]
          exact not_mem_map_pub_of_findIdx G (hf2 p hp2)

end DhDisj


section DhDisjStep

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

theorem runKS_xlast_fresh {α : Type} (g : KGSt (sodhOf G π0))
    (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α) (hX : XLast P) :
    ∀ z ∈ (runKS (sodhOf G π0) g P).support,
      ∃ l, dhLog G π0 z.2.2 = dhLog G π0 g.2 ++ l ∧
        ∀ p ∈ l, p.1.2 ∉ (srcL G π0 z.2.2).map G.pub := by
  intro z hz
  unfold runKS at hz
  rcases g with ⟨_ | k, g⟩
  · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
    obtain ⟨k, -, y, hy, rfl⟩ := hz
    exact run_xlast_fresh G π0 P hX g y hy
  · simp only [PMF.mem_support_map_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact run_xlast_fresh G π0 P hX g y hy

/-- **A step of the core of the simulator logs only handles whose peer shares are none of the
generated shares after the step.** -/
theorem simCoreKS_xfresh (y : KSimSt (sodhOf G π0) VK SK Sig) (e : TOEv W Tr Sig Sec) :
    ∀ r ∈ (simCoreKS A (sodhOf G π0) y e).support,
      ∃ l, dhLog G π0 r.1.2.1.2 = dhLog G π0 y.2.1.2 ++ l ∧
        ∀ p ∈ l, p.1.2 ∉ (srcL G π0 r.1.2.1.2).map G.pub := by
  intro r hr
  rcases e with h | e
  · simp only [simCoreKS, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨[], by simp, by simp⟩
  · cases e with
    | corrupt pid =>
      by_cases hp : kPending y.1 pid = true
      · simp only [simCoreKS, hp, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hr
        subst hr
        exact ⟨[], by simp, by simp⟩
      · simp only [simCoreKS, hp, Bool.false_eq_true, ↓reduceIte, PMF.support_map,
          Set.mem_image] at hr
        obtain ⟨p, hp1, rfl⟩ := hr
        exact runKS_xlast_fresh G π0 y.2.1 _ (kAdv_xlast A _ true y.1 _) p hp1
    | srvRecv sid pid X =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      obtain ⟨l, hl, hf⟩ := runKS_xlast_fresh G π0 y.2.1 _ (kSrvRecv_xlast A _ y.1 _ X) p hp1
      by_cases hc : (kImpersonated y.1 (sid, pid) X && (p.1.1.srv (sid, pid)).isSome) = true
      · simp only [hc, ↓reduceIte]
        exact ⟨l, hl, hf⟩
      · simp only [hc, ↓reduceIte]
        exact ⟨l, hl, hf⟩
    | cliRecv sid pid Y sg sf =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact runKS_xlast_fresh G π0 y.2.1 _
        (xlast_of_own0 _ (kCliRecv_own A _ true y.1 _ Y sg sf)) p hp1
    | srvFin sid pid cfin =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact runKS_xlast_fresh G π0 y.2.1 _ (xlast_of_own0 _ (kSrvFin_own A _ y.1 _ cfin)) p hp1
    | _ =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact runKS_xlast_fresh G π0 y.2.1 _ (kAdv_xlast A _ true y.1 _) p hp1

/-- **`DhDisj` is kept outside the collision**: a step of the simulated world without
`CollKS2` draws no share that is a logged peer share, and logs no handle whose peer share is a
generated share. -/
theorem collKS2_step_dhDisj (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec))
    (hy : DhDisj G π0 y.1.2.1.2) (e : TOEv W Tr Sig Sec)
    (x : TOOut W VK SK Sig Sec × (KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)))
    (hx : x ∈ (simOrc A (sodhOf G π0) y e).support) (hc : ¬ CollKS2 A G π0 y e x) :
    DhDisj G π0 x.2.1.2.1.2 := by
  obtain ⟨r, hr, -, h2⟩ := simOrc_core A G π0 y e x hx
  obtain ⟨ls, hls, -⟩ := simCoreKS_srcL A G π0 y.1 e r hr
  obtain ⟨l, hl, hf⟩ := simCoreKS_xfresh A G π0 y.1 e r hr
  have hls' : srcL G π0 x.2.1.2.1.2 = srcL G π0 y.1.2.1.2 ++ ls :=
    (congrArg (srcL G π0) h2).trans hls
  intro p hp
  rw [h2] at hp ⊢
  rw [hl] at hp
  rcases List.mem_append.1 hp with hp1 | hp2
  · rw [hls, List.map_append]
    intro hm
    rcases List.mem_append.1 hm with hm1 | hm2
    · exact hy p hp1 hm1
    · obtain ⟨a, ha, hpa⟩ := List.mem_map.1 hm2
      exact (not_collKS2_new_share A G π0 y e x hc ls hls' a ha).2
        (hpa ▸ List.mem_map.2 ⟨p, hp1, rfl⟩)
  · exact hf p hp2

theorem dhDisj_init : DhDisj G π0 (ksCopy (sodhOf G π0)).init := by
  intro p hp
  change p ∈ ([] : List ((ℕ × W) × W)) at hp
  cases hp

end DhDisjStep


section HSHonest

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **An extract of `HS` at a generated peer share is not dishonest**: under `TLog` and
`DhDisj`, an entry at `.xtr HS h₁ (.src KEM r)` whose peer share `r.2` is a generated share
has the flag `true`. -/
theorem hs_flag_of_gen (st : (ksCopy (sodhOf G π0)).State) (hT : TLog G π0 st.2.2)
    (hD : DhDisj G π0 st) (h₁ : KHd W Tr) (r : ℕ × W) (hr : r.2 ∈ (srcL G π0 st).map G.pub)
    {k : Sec} {b : Bool} (hk : tabOf (sodhOf G π0) st (.xtr .HS h₁ (.src .KEM r)) = some (k, b)) :
    b = true := by
  cases b
  · exfalso
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hT h₁ r k hk)
    exact hD p hp hr
  · rfl

end HSHonest


section TLogBound

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- `DhDisj` depends on the source component only, which `TRT` keeps equal. -/
theorem dhDisj_trt {g g' : (ksCopy (sodhOf G π0)).State} (h : TRT (sodhOf G π0) g g') :
    DhDisj G π0 g ↔ DhDisj G π0 g' := by
  have e : g.2.2.2 (.src .KEM) = g'.2.2.2 (.src .KEM) := h.2.2.2 (.src .KEM)
  unfold DhDisj dhLog srcL
  rw [e]

/-- **A run with no own query of the source keeps `DhDisj`.** -/
theorem run_own0_dhDisj {α : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α)
    (hO : P.IsQueryBoundBy ownC 0) (st : (ksCopy (sodhOf G π0)).State)
    (hd : DhDisj G π0 st) :
    ∀ z ∈ (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ()) P st).support, DhDisj G π0 z.2 := by
  intro z hz
  obtain ⟨l, hl, hf⟩ := run_xlast_fresh G π0 P (xlast_of_own0 P hO) st z hz
  obtain ⟨l2, hl2, hlen⟩ := run_srcL_le G π0 P 0 hO st z hz
  have h0 : l2 = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst h0
  rw [List.append_nil] at hl2
  intro p hp
  rw [hl] at hp
  rcases List.mem_append.1 hp with h1 | h2
  · rw [hl2]
    exact hd p h1
  · exact hf p h2

/-- A completing activation asks no own query of the source. -/
theorem deliv_own0 (a0 : Tr) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec) (x : Inst)
    (he : DelivEv e x) : ((kAdv (Hs := Hs) A a0 true s e).toAdv A).IsQueryBoundBy ownC 0 := by
  rcases he with ⟨Y, sg, sf, rfl⟩ | ⟨cfin, rfl⟩
  · exact kCliRecv_own A a0 true s _ Y sg sf
  · exact kSrvFin_own A a0 s _ cfin

/-- **The bound with `TLog` and `DhDisj` carried in the invariant**: as
`splitGapKS_le_of_srv`, with the invariant `TLog ∧ DhDisj ∧ J` on the left state, so that
every obligation receives `TLog` and `DhDisj` of the left state. `TLog` holds initially
(`tlog_init`) and along every run of the copy (`run_tlog`); `DhDisj` holds initially
(`dhDisj_init`), is kept by a step of the simulated world without `CollKS2`
(`collKS2_step_dhDisj`) and moved to the left state by `TRT` (`dhDisj_trt`), and is kept by
the completing activations, which draw no exponent (`run_own0_dhDisj`). -/
theorem splitGapKS_le_of_tlog (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (J : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State →
      KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec) → Prop)
    (hJ0 : J (kInit, (ksCopy (sodhOf G π0)).init) (simInitW A (sodhOf G π0)))
    (hJframe : ∀ σ y (e : TOEv W Tr Sig Sec), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 →
      TLog G π0 σ.2.2.2 → DhDisj G π0 σ.2 → J σ y →
      (∀ sid pid Y sg sf, e ≠ .inr (.cliRecv sid pid Y sg sf)) →
      (∀ sid pid cfin, e ≠ .inr (.srvFin sid pid cfin)) →
      ∀ x, x ∈ (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e).support →
        ∀ z, z ∈ (simOrc A (sodhOf G π0) y e).support → ¬ CollKS2 A G π0 y e z →
        KCore G π0 x.2 z.2 → J x.2 z.2)
    (hJExp : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 →
      TLog G π0 σ.2.2.2 → DhDisj G π0 σ.2 → J σ y →
      DelivEv e x → (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) kf y x q) ∨
          J (r.1.1, r.2) (delivNext (sodhOf G π0) kf y x q).2)
    (hJFresh : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 →
      TLog G π0 σ.2.2.2 → DhDisj G π0 σ.2 → J σ y →
      DelivEv e x → ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          J (r.1.1, r.2) (delivNext (sodhOf G π0) w y x q).2)
    (hSrv : ∀ σ y, TLog G π0 σ.2.2.2 → DhDisj G π0 σ.2 → J σ y →
      ∀ (x : Inst) (q : Tr × KHd W Tr × Sec), σ.1.srv x = some q →
      σ.1.done x = none → (∀ ry, y.1.1.st.recs x = some ry → ¬ Exposed y.1.1.st x ry) →
      ∃ k, tabOf (sodhOf G π0) σ.2 q.2.1 = some (k, true))
    (hCli : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 →
      TLog G π0 σ.2.2.2 → DhDisj G π0 σ.2 → J σ y →
      DelivEv e x → ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        σ.1.done x = none → ∀ d, r.1.1.done x = some d → (∀ z, σ.1.done z ≠ some d) →
        ∀ rx, σ.1.st.recs x = some rx → rx.role = .initiator →
        ∃ k, tabOf (sodhOf G π0) r.2 d.1 = some (k, true))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  have hu' : ∀ v, v ∈ (sodhOf G π0).u.support := fun v => by rw [hu]; simp
  have hD : ∀ (w : TKey Sec) (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
      (e : TEv W Tr Sig Sec) (x : Inst), DelivEv e x →
      DhDisj G π0 σ.2 →
      ∀ r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support,
        TLog G π0 σ.2.2.2 → TLog G π0 r.2.2.2 ∧ DhDisj G π0 r.2 := by
    intro w σ e x he hd r hr ht
    have hr' := run_ovTop_pOf_support (sodhOf G π0) hu' w _ σ.2 hr
    exact ⟨run_tlog G π0 _ σ.2 ht r hr',
      run_own0_dhDisj G π0 _ (deliv_own0 A _ σ.1 e x he) σ.2 hd r hr'⟩
  refine splitGapKS_le_of_srv A G π0 hT hu
    (fun σ y => TLog G π0 σ.2.2.2 ∧ DhDisj G π0 σ.2 ∧ J σ y)
    ⟨tlog_init G π0, dhDisj_init G π0, hJ0⟩
    (fun σ y e hR hJn hF hJ hcl hf x hx z hz hc hk => ⟨?_, ?_,
      hJframe σ y e hR hJn hF hJ.1 hJ.2.1 hJ.2.2 hcl hf x hx z hz hc hk⟩)
    (fun σ y e x hR hJn hF hJ he hx w kf r q hr hq hs ho hg =>
      (hJExp σ y e x hR hJn hF hJ.1 hJ.2.1 hJ.2.2 he hx w kf r q hr hq hs ho hg).imp id
        fun hj => ⟨(hD w σ e x he hJ.2.1 r hr hJ.1).1, (hD w σ e x he hJ.2.1 r hr hJ.1).2, hj⟩)
    (fun σ y e x hR hJn hF hJ he hx w r q hr hq hs ho hg =>
      (hJFresh σ y e x hR hJn hF hJ.1 hJ.2.1 hJ.2.2 he hx w r q hr hq hs ho hg).imp id
        fun hj => ⟨(hD w σ e x he hJ.2.1 r hr hJ.1).1, (hD w σ e x he hJ.2.1 r hr hJ.1).2, hj⟩)
    (fun σ y hJ x q hq h0 hx => hSrv σ y hJ.1 hJ.2.1 hJ.2.2 x q hq h0 hx)
    (fun σ y e x hR hJn hF hJ he hx w r hr h0 d hd hP rx hrx hi =>
      hCli σ y e x hR hJn hF hJ.1 hJ.2.1 hJ.2.2 he hx w r hr h0 d hd hP rx hrx hi) Z
  · unfold OstOver at hx
    rw [PMF.mem_support_map_iff] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact run_tlog G π0 _ σ.2 hJ.1 w hw
  · have hy : DhDisj G π0 y.1.2.1.2 := (dhDisj_trt G π0 hR.game).1 hJ.2.1
    exact (dhDisj_trt G π0 hk.game).2 (collKS2_step_dhDisj A G π0 y hy e z hz hc)

end TLogBound


section SrcGen

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

open CatCrypt.Crypto.TLS.KeySchedule (sodhStep SodhSt sortH dhRep)

/-- **The source answers a generated representative at a generated peer share**: when the peer
share of the handle is the share of a generated exponent, the answered representative has a
generated share. -/
theorem sodhStep_rep_gen (xhs : Sec → W → Sec) (u : PMF Sec) (b : Bool)
    (σ : SodhSt Sc W Sec) (x : (ℕ × W) × Sec) (hx : x.1.2 ∈ σ.1.map G.pub) :
    ∀ z ∈ (sodhStep G xhs u b σ (Sum.inr x)).support, ∀ v : (ℕ × W) × Sec × Bool,
      z.1 = Sum.inr (some v) → v.1.2 ∈ σ.1.map G.pub := by
  intro z hz v hzv
  rcases h1 : σ.1[x.1.1]? with _ | e
  · simp only [sodhStep, h1, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp at hzv
  · have he : G.pub e ∈ σ.1.map G.pub :=
      List.mem_map.2 ⟨e, List.mem_of_getElem? h1, rfl⟩
    have hrep : ∀ j, (sortH G x.1 e j).2 ∈ σ.1.map G.pub := fun j => by
      unfold sortH
      split
      · exact hx
      · exact he
    rcases h2 : σ.1.findIdx? (fun y => decide (G.pub y = x.1.2)) with _ | j
    · exfalso
      exact not_mem_map_pub_of_findIdx G h2 hx
    · cases b
      · simp only [sodhStep, h1, h2, Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
          Set.mem_singleton_iff] at hz
        subst hz
        simp only [Sum.inr.injEq, Option.some.injEq] at hzv
        subst hzv
        exact hrep j
      · rcases h3 : σ.2.2 (sortH G x.1 e j, x.2) with _ | w
        · simp only [sodhStep, h1, h2, h3, ↓reduceIte, PMF.support_map, Set.mem_image] at hz
          obtain ⟨w, -, rfl⟩ := hz
          simp only [Sum.inr.injEq, Option.some.injEq] at hzv
          subst hzv
          exact hrep j
        · simp only [sodhStep, h1, h2, h3, ↓reduceIte, PMF.support_pure,
            Set.mem_singleton_iff] at hz
          subst hz
          simp only [Sum.inr.injEq, Option.some.injEq] at hzv
          subst hzv
          exact hrep j

/-- **An extract of the indexed sum at a generated peer share answers a generated
representative.** -/
theorem isum_srcXtr_gen
    (s : isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)))
    (m : KSName) (sh : ℕ × W) (salt : Sec)
    (hsh : sh.2 ∈ ((s (.src m)).2.2.1).map G.pub)
    {x : (Σ _ : Ix KSName, CA KSName (ℕ × W) W Tr Hs Sec) ×
      isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames))}
    (hx : x ∈ (isumOracle (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)) s
      ⟨.src m, .srcXtr sh salt⟩).support)
    {v : (ℕ × W) × Sec × Bool} (hv : x.1.2 = .srcX (some v)) :
    v.1.2 ∈ ((s (.src m)).2.2.1).map G.pub := by
  unfold isumOracle lazyStep at hx
  rw [PMF.support_map] at hx
  obtain ⟨r', hr', rfl⟩ := hx
  rw [PMF.mem_support_bind_iff] at hr'
  obtain ⟨k, -, hr'⟩ := hr'
  rw [PMF.support_map] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  obtain ⟨x', hx', hre⟩ :=
    (mem_simOracle_impl (srcAdapt (N := KSName) (L := String) (SH := ℕ × W) (SQ := Unit)
      (SA := W) (W := W) (A := Tr) (Hs := Hs) (Sec := Sec))
      ((((IS G π0).src m).game ((cfgIdeal (IS G π0)).s m)).oracle k) _ _ r).mp hr
  subst hre
  simp only [srcAdapt] at hx'
  rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx'
  obtain ⟨y, hy, hx'⟩ := hx'
  have hy' : y ∈ (sodhStep G (π0.F.xhs) π0.u ((cfgIdeal (IS G π0)).s m) (s (.src m)).2.2
      (Sum.inr (sh, salt))).support := hy
  rcases hyy : y.1 with a' | r0 <;> rw [hyy] at hx'
  · erw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx'
    subst hx'
    simp at hv
  · erw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx'
    subst hx'
    simp only at hv
    cases hv
    exact sodhStep_rep_gen G π0.F.xhs π0.u _ _ _ hsh y hy' v (by rw [hyy])

end SrcGen


section XtrHSGen

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

local notation "𝕙" => hubOrc (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)

theorem refuse_nohdl (s : Option Bool × isumState (KCmp (sodhOf G π0))) (g : KHd W Tr) :
    ∀ w ∈ (OracleAdv.run 𝕙 (refuse : Pg KSName String (ℕ × W) Unit W W Tr Hs Sec) s).support,
      w.1.2.2 ≠ .hdl g := by
  intro w hw
  rw [refuse, OracleAdv.run_ret, PMF.mem_support_pure_iff] at hw
  subst hw
  simp

/-- **The extract of `HS` at a generated peer share answers a handle at a generated
representative**, with an entry in the table of `HS`. -/
theorem doXtr_HS_gen (h₁ : KHd W Tr) (sh : ℕ × W)
    (s : Option Bool × isumState (KCmp (sodhOf G π0)))
    (hsh : sh.2 ∈ (srcI G π0 s.2).map G.pub) :
    ∀ w ∈ (OracleAdv.run 𝕙 (doXtr (IS G π0) .HS h₁ (.src .KEM sh)) s).support,
      ∀ g, w.1.2.2 = .hdl g → ∃ r, g = .xtr .HS h₁ (.src .KEM r) ∧
        hTab (sodhOf G π0) w.2 g ≠ none ∧ r.2 ∈ (srcI G π0 s.2).map G.pub := by
  have hHS : (IS G π0).G.kind .HS = .xtr .ESalt .KEM .src := rfl
  intro w hy g hg
  unfold doXtr at hy
  split at hy
  · rename_i s' i hk
    rw [hHS] at hk
    cases hk
  · rename_i s' i hk
    rw [hHS] at hk
    cases hk
  · rename_i s' i hk
    rw [hHS] at hk
    simp only [NodeKind.xtr.injEq] at hk
    obtain ⟨rfl, rfl, -⟩ := hk
    simp only at hy
    split at hy
    · obtain ⟨y₁, h1, hy1⟩ := mem_run_getK 𝕙 h₁ _ s hy
      rcases hy1 with ⟨salt, hon₁, -, hy2⟩ | ⟨-, rfl⟩
      · rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy2
        obtain ⟨y₂, h2, hy3⟩ := hy2
        split at hy3
        · rename_i v hv
          obtain ⟨y₄, h4, rfl⟩ := mem_run_setK 𝕙 _ _ _ y₂.2 hy3
          have hsrc1 : srcI G π0 y₁.2.2 = srcI G π0 s.2 := by
            rcases hubOrc_srcI G π0 s.1 s.2 _ y₁ h1 with h | ⟨hq, -⟩
            · exact h
            · simp at hq
          rcases hubOrc_cases (IS G π0) _ _ y₁.2.1 y₁.2.2 _ y₂ h2 with
            ⟨-, x, hx, rfl⟩ | ⟨b', -, rfl⟩
          · have hgen := isum_srcXtr_gen G π0 y₁.2.2 .KEM sh salt
              (by rw [← hsrc1] at hsh; exact hsh) hx hv
            rcases (hubAns (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)).hdl_form _ _ y₄ h4 g hg with ⟨hon', v', hset⟩ | hhas
            · simp only [CQ.set.injEq] at hset
              obtain ⟨rfl, -, -⟩ := hset
              refine ⟨v.1, rfl, (hubAns (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)).set_rc _ _ _ _ y₄ h4 hg, ?_⟩
              rw [← hsrc1]
              exact hgen
            · cases hhas
          · cases b' <;> simp [deadA] at hv
        · exact absurd hg (refuse_nohdl G π0 _ g w hy3)
      · rcases (hubAns (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)).hdl_form _ _ y₁ h1 g hg with ⟨_, _, h⟩ | h <;> cases h
    · exact absurd hg (refuse_nohdl G π0 _ g w hy)
  · exact absurd hg (refuse_nohdl G π0 _ g w hy)

end XtrHSGen


section XtrHSCopy

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

local notation "𝕙" => hubOrc (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)

/-- **The copy answers the extract of `HS` at a generated peer share with a handle at a
generated representative**, recorded in the table. -/
theorem ksCopy_HS_gen (st : (ksCopy (sodhOf G π0)).State) (h₁ : KHd W Tr) (sh : ℕ × W)
    (hsh : sh.2 ∈ (srcL G π0 st).map G.pub)
    {z : KA W Tr Hs Sec × (ksCopy (sodhOf G π0)).State}
    (hz : z ∈ ((ksCopy (sodhOf G π0)).oracle () st
      ⟨.key .HS, .xtr h₁ (.src .KEM sh)⟩).support) (g : KHd W Tr) (hg : z.1.2 = .hdl g) :
    ∃ r, g = .xtr .HS h₁ (.src .KEM r) ∧ tabOf (sodhOf G π0) z.2 g ≠ none ∧
      r.2 ∈ (srcL G π0 st).map G.pub := by
  obtain ⟨w, hw, h1, h2⟩ := ksOracle_fwd (I := IS G π0) (orc := 𝕙)
    (q := ⟨.key .HS, .xtr h₁ (.src .KEM sh)⟩) rfl st hz
  have hl : (layer (IS G π0) allN).step ()
      (⟨.key .HS, .xtr h₁ (.src .KEM sh)⟩ : KQ W Tr Hs Sec) =
        doXtr (IS G π0) .HS h₁ (.src .KEM sh) := by simp [layer, allN]
  rw [hl] at hw
  obtain ⟨r, hr, ht, hs⟩ := doXtr_HS_gen G π0 h₁ sh st.2.2 hsh w hw g (h1 ▸ hg)
  refine ⟨r, hr, ?_, hs⟩
  change hTab (sodhOf G π0) z.2.2.2 g ≠ none
  rw [h2]
  exact ht

end XtrHSCopy


section SrvHS

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- A postcondition may assume a state predicate that every step of the oracle keeps. -/
theorem runPost_keep {S α : Type} (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))
    (K : S → Prop) (hK : ∀ st q, K st → ∀ z ∈ (O st q).support, K z.2)
    (P : HProg W Tr Hs VK SK Sig Sec α) (st : S) (hst : K st) (Q : α × S → Prop)
    (h : RunPost A O P st (fun z => K z.2 → Q z)) : RunPost A O P st Q := fun z hz =>
  h z hz (OracleAdv.run_support_inv O K (fun s q x hs hx => hK s q hs x hx) _ st hst z hz)

theorem srcL_mem_step {Y : W} {st : (ksCopy (sodhOf G π0)).State}
    (h : Y ∈ (srcL G π0 st).map G.pub) (q : KQ W Tr Hs Sec)
    {z : KA W Tr Hs Sec × (ksCopy (sodhOf G π0)).State}
    (hz : z ∈ ((ksCopy (sodhOf G π0)).oracle () st q).support) :
    Y ∈ (srcL G π0 z.2).map G.pub := by
  rcases ksCopy_srcL G π0 st q z hz with e | ⟨-, a, e, -⟩
  · rw [e]
    exact h
  · rw [e, List.map_append]
    exact List.mem_append_left _ h

/-- **The handshake secret of a server at a generated client share** is recorded at a handle
`.xtr HS h₁ (.src KEM r)` whose representative `r` has a generated share: for every new
`srv` entry of the session `x` after a run of `kSrvRecv` on `X`, when `X` is a
generated share. -/
theorem kSrvRecv_srvHS (a0 : Tr) (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W)
    (st : (ksCopy (sodhOf G π0)).State) (hX : X ∈ (srcL G π0 st).map G.pub) :
    RunPost A ((ksCopy (sodhOf G π0)).oracle ()) (kSrvRecv (Hs := Hs) A a0 s x X) st
      (fun z => ∀ q, z.1.1.srv x = some q → s.srv x = some q ∨
        ∃ r kb, (∃ h₁, q.2.1 = .xtr .HS h₁ (.src .KEM r)) ∧
          tabOf (sodhOf G π0) z.2 q.2.1 = some kb ∧ r.2 ∈ (srcL G π0 z.2).map G.pub) := by
  unfold kSrvRecv
  rcases hr : s.st.recs x with _ | r
  · exact runPost_ret A _ _ _ _ (fun q hq => Or.inl hq)
  simp only
  split_ifs with hg
  · refine runPost_ltProg A _ s x.2 _ st _ fun l s₁ hl hst hlog hsrv heph hcnt hdone => ?_
    unfold askShare
    refine runPost_ask A _ _ _ st _ fun z0 hz0 => ?_
    have hX0 := srcL_mem_step G π0 hX _ hz0
    split
    · rename_i Y hY
      refine runPost_sign A _ _ _ _ _ z0.2 _ fun sg _ => ?_
      unfold hsSecrets
      refine runPost_askHdl_z A _ _ _ _ z0.2 _ ?_
        fun z1 hz1 d1 hd1 => ?_
      · exact fun _ _ _ => runPost_ret A _ _ _ _ (fun q hq => Or.inl (by rw [← hsrv]; exact hq))
      have hX1 := srcL_mem_step G π0 hX0 _ hz1
      refine runPost_askHdl_z A _ _ _ _ z1.2 _ ?_
        fun z2 hz2 d2 hd2 => ?_
      · exact fun _ _ _ => runPost_ret A _ _ _ _ (fun q hq => Or.inl (by rw [← hsrv]; exact hq))
      have hX2 := srcL_mem_step G π0 hX1 _ hz2
      refine runPost_askHdl_z A _ _ _ _ z2.2 _ ?_
        fun z3 hz3 d3 hd3 => ?_
      · exact fun _ _ _ => runPost_ret A _ _ _ _ (fun q hq => Or.inl (by rw [← hsrv]; exact hq))
      obtain ⟨r', hd3', htab, hgen⟩ := ksCopy_HS_gen G π0 z2.2 d2 (s₁.cnt, X) hX2 hz3 d3 hd3
      obtain ⟨kb, hkb⟩ := Option.ne_none_iff_exists'.1 htab
      refine runPost_keep A _ (fun st' => tabOf (sodhOf G π0) st' d3 = some kb ∧
          r'.2 ∈ (srcL G π0 st').map G.pub)
        (fun st' q hK z hz => ⟨gksSplit_persist (I := tlsInst (sodhOf G π0)) appKeyNames q
          d3.name d3 kb hK.1 hz, srcL_mem_step G π0 hK.2 q hz⟩) _ z3.2
        ⟨hkb, srcL_mem_step G π0 hgen _ hz3⟩ _ ?_
      refine runPost_askHdl_z A _ _ _ _ z3.2 _ ?_ fun z4 hz4 d4 hd4 => ?_
      · exact fun _ _ _ => runPost_ret A _ _ _ _ (fun _ q hq => Or.inl (by rw [← hsrv]; exact hq))
      refine runPost_askHdl_z A _ _ _ _ z4.2 _ ?_ fun z5 hz5 d5 hd5 => ?_
      · exact fun _ _ _ => runPost_ret A _ _ _ _ (fun _ q hq => Or.inl (by rw [← hsrv]; exact hq))
      refine runPost_askKey_z A _ _ _ _ z5.2 _ ?_ fun z6 hz6 v6 b6 hv6 => ?_
      · exact fun _ _ _ => runPost_ret A _ _ _ _ (fun _ q hq => Or.inl (by rw [← hsrv]; exact hq))
      refine runPost_askKey_z A _ _ _ _ z6.2 _ ?_ fun z7 hz7 v7 b7 hv7 => ?_
      · exact fun _ _ _ => runPost_ret A _ _ _ _ (fun _ q hq => Or.inl (by rw [← hsrv]; exact hq))
      refine runPost_fin A _ _ _ _ _ _ z7.2 _ (runPost_fin A _ _ _ _ _ _ z7.2 _
        (runPost_ret A _ _ _ _ fun hK q hq => ?_))
      simp only [Function.update_self, Option.some.injEq] at hq
      subst hq
      exact Or.inr ⟨r', kb, ⟨d2, hd3'⟩, hK.1, hK.2⟩
    · exact runPost_ret A _ _ _ _ (fun q hq => Or.inl (by rw [← hsrv]; exact hq))
  · exact runPost_ret A _ _ _ _ (fun q hq => Or.inl hq)

end SrvHS


section SrvHon

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A server that receives a generated client share holds an honest handshake secret**: after
a run of `kSrvRecv` on a generated share `X`, at an outcome where `TLog` and `DhDisj`
hold, every new `srv` entry of the session has an entry with the flag `true` at its handle. -/
theorem kSrvRecv_srvHon (a0 : Tr) (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W)
    (st : (ksCopy (sodhOf G π0)).State) (hX : X ∈ (srcL G π0 st).map G.pub)
    (z : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × (ksCopy (sodhOf G π0)).State)
    (hz : z ∈ (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ())
      ((kSrvRecv (Hs := Hs) A a0 s x X).toAdv A) st).support)
    (hT : TLog G π0 z.2.2.2) (hD : DhDisj G π0 z.2) :
    ∀ q, z.1.1.srv x = some q → s.srv x = some q ∨
      ∃ k, tabOf (sodhOf G π0) z.2 q.2.1 = some (k, true) := by
  intro q hq
  rcases kSrvRecv_srvHS A G π0 a0 s x X st hX z hz q hq with h | ⟨r, ⟨k, b⟩, ⟨h₁, hh⟩, hk, hr⟩
  · exact Or.inl h
  · refine Or.inr ⟨k, ?_⟩
    rw [hh] at hk ⊢
    rw [hs_flag_of_gen G π0 z.2 hT hD h₁ r hr hk] at hk
    exact hk

end SrvHon


section EphGen

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

open CatCrypt.Crypto.TLS.KeySchedule (sodhStep SodhSt)

/-- **A share answered by an own query of the source is generated**: it is the share of an
exponent in the list after the step. -/
theorem isum_srcOwn_gen
    (s : isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)))
    (m : KSName)
    {x : (Σ _ : Ix KSName, CA KSName (ℕ × W) W Tr Hs Sec) ×
      isumState (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames))}
    (hx : x ∈ (isumOracle (compF (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)) s
      ⟨.src m, .srcOwn ()⟩).support)
    {X : W} (hv : x.1.2 = .srcA X) :
    X ∈ ((x.2 (.src m)).2.2.1).map G.pub := by
  unfold isumOracle lazyStep at hx
  rw [PMF.support_map] at hx
  obtain ⟨r', hr', rfl⟩ := hx
  rw [PMF.mem_support_bind_iff] at hr'
  obtain ⟨k, -, hr'⟩ := hr'
  rw [PMF.support_map] at hr'
  obtain ⟨r, hr, rfl⟩ := hr'
  obtain ⟨x', hx', hre⟩ :=
    (mem_simOracle_impl (srcAdapt (N := KSName) (L := String) (SH := ℕ × W) (SQ := Unit)
      (SA := W) (W := W) (A := Tr) (Hs := Hs) (Sec := Sec))
      ((((IS G π0).src m).game ((cfgIdeal (IS G π0)).s m)).oracle k) _ _ r).mp hr
  subst hre
  simp only [srcAdapt] at hx'
  rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx'
  obtain ⟨y, hy, hx'⟩ := hx'
  have hy' : y ∈ (sodhStep G (π0.F.xhs) π0.u ((cfgIdeal (IS G π0)).s m) (s (.src m)).2.2
      (Sum.inl ())).support := hy
  simp only [sodhStep, PMF.support_map, Set.mem_image] at hy'
  obtain ⟨e, -, rfl⟩ := hy'
  erw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx'
  subst hx'
  simp only at hv
  cases hv
  simp

end EphGen


section EphCopy

variable {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

local notation "𝕙" => hubOrc (IS G π0) (cfgIdeal (IS G π0)) (inList appKeyNames)

/-- **A share answered by the copy to an own query of the source is generated.** -/
theorem ksCopy_srcOwn_gen (st : (ksCopy (sodhOf G π0)).State)
    {z : KA W Tr Hs Sec × (ksCopy (sodhOf G π0)).State}
    (hz : z ∈ ((ksCopy (sodhOf G π0)).oracle () st ⟨.src .KEM, .srcOwn ()⟩).support)
    {X : W} (hX : z.1.2 = .srcA X) : X ∈ (srcL G π0 z.2).map G.pub := by
  obtain ⟨w, hw, h1, h2⟩ := ksOracle_fwd (I := IS G π0) (orc := 𝕙)
    (q := ⟨.src .KEM, .srcOwn ()⟩) rfl st hz
  have hl : (layer (IS G π0) allN).step ()
      (⟨.src .KEM, .srcOwn ()⟩ : KQ W Tr Hs Sec) = fwd ⟨.src .KEM, .srcOwn ()⟩ := rfl
  rw [hl, mem_run_fwd] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  rw [h1] at hX
  change X ∈ (srcI G π0 z.2.2.2.2).map G.pub
  rw [h2]
  rcases hubOrc_cases (IS G π0) _ _ st.2.2.1 st.2.2.2 _ y hy with ⟨-, x, hx, rfl⟩ | ⟨b', -, rfl⟩
  · exact isum_srcOwn_gen G π0 st.2.2.2 .KEM hx hX
  · cases b' <;> simp [deadA] at hX

end EphCopy


section EphRun

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- A generated share stays generated along a run of the copy. -/
theorem run_srcL_mem {α : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α)
    (st : (ksCopy (sodhOf G π0)).State) {Y : W} (hY : Y ∈ (srcL G π0 st).map G.pub) :
    ∀ z ∈ (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ()) P st).support,
      Y ∈ (srcL G π0 z.2).map G.pub :=
  OracleAdv.run_support_inv _ (fun s => Y ∈ (srcL G π0 s).map G.pub)
    (fun s q x hs hx => srcL_mem_step G π0 hs q hx) P st hY

/-- **A share that a `hello` records is generated.** -/
theorem kHello_eph (s : KRSt W Tr VK SK Sec) (x : Inst) (st : (ksCopy (sodhOf G π0)).State) :
    RunPost A ((ksCopy (sodhOf G π0)).oracle ()) (kHello (Hs := Hs) (Sig := Sig) s x) st
      (fun z => ∀ c p, z.1.1.eph c = some p → s.eph c = some p ∨
        p.2 ∈ (srcL G π0 z.2).map G.pub) := by
  unfold kHello
  rcases hr : s.st.recs x with _ | r
  · exact runPost_ret A _ _ _ _ (fun c p h => Or.inl h)
  simp only
  split_ifs with hrole
  · rcases he : s.eph x with _ | p0
    · simp only
      unfold askShare
      refine runPost_ask A _ _ _ st _ fun z0 hz0 => ?_
      split
      · rename_i X hX
        refine runPost_ret A _ _ _ _ fun c p h => ?_
        by_cases hc : c = x
        · subst hc
          simp only [Function.update_self, Option.some.injEq] at h
          subst h
          exact Or.inr (ksCopy_srcOwn_gen G π0 st hz0 hX)
        · simp only [Function.update_of_ne hc] at h
          exact Or.inl h
      · exact runPost_ret A _ _ _ _ (fun c p h => Or.inl h)
    · exact runPost_ret A _ _ _ _ (fun c p h => Or.inl h)
  · exact runPost_ret A _ _ _ _ (fun c p h => Or.inl h)

/-- **A share that an activation records is old or generated.** -/
theorem kAdv_eph (a0 : Tr) (s : KRSt W Tr VK SK Sec) (st : (ksCopy (sodhOf G π0)).State)
    (e : TEv W Tr Sig Sec) :
    ∀ z ∈ (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ())
      ((kAdv (Hs := Hs) A a0 true s e).toAdv A) st).support,
      ∀ c p, z.1.1.eph c = some p → s.eph c = some p ∨ p.2 ∈ (srcL G π0 z.2).map G.pub := by
  intro z hz c p h
  have hK : ∀ φ : KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec → Prop,
      AllRet φ (kAdv (Hs := Hs) A a0 true s e) → φ z.1 := fun φ hφ =>
    runKS_support_allRet A (sodhOf G π0) φ (some (), st) _ hφ (z.1, (some (), z.2))
      (mem_runKS_some st _ z hz)
  have hEq : z.1.1.eph = s.eph → s.eph c = some p ∨ p.2 ∈ (srcL G π0 z.2).map G.pub :=
    fun he => Or.inl (he ▸ h)
  cases e with
  | hello sid pid => exact kHello_eph A G π0 s (sid, pid) st z hz c p h
  | corrupt pid =>
    by_cases hp : kPending s pid = true
    · have hz' := hz
      simp only [kAdv, hp, ↓reduceIte, HProg.toAdv, OracleAdv.run_ret, PMF.support_pure,
        Set.mem_singleton_iff] at hz'
      subst hz'
      exact Or.inl h
    · have hp' : kPending s pid = false := by simpa using hp
      exact hEq (hK _ (kCorrupt_out A a0 true s pid hp')).eph
  | srvRecv sid pid X => exact hEq (hK _ (kSrvRecv_out A a0 s (sid, pid) X)).eph
  | cliRecv sid pid Y sg sf =>
    rcases hK _ (kCliRecv_out A a0 true s (sid, pid) Y sg sf) with
      ⟨-, h'⟩ | ⟨s₁, k, hh, tr, r, ht, h0, hp2, -⟩
    · exact hEq h'
    · exact hEq (by rw [hp2, kSetKey_eph]; exact h0)
  | srvFin sid pid cfin =>
    rcases hK _ (kSrvFin_out A a0 s (sid, pid) cfin) with
      ⟨-, h'⟩ | ⟨s₁, k, hh, tr, r, ht, h0, hp2, -⟩
    · exact hEq h'
    · exact hEq (by rw [hp2, kSetKey_eph]; exact h0)
  | idle | poll | pub _ | kdf _ =>
    obtain ⟨ht, hn⟩ := hK _ (kAdv_rest A a0 true s _ (by simp) (by simp) (by simp) (by simp))
    rcases hs : s.eph c with _ | p'
    · obtain ⟨_, _, hab, -⟩ := hn c p hs h
      cases hab
    · have h2 := ht.eph c p' hs
      rw [h, Option.some.injEq] at h2
      subst h2
      exact Or.inl rfl

/-- **Every recorded share is generated** along an activation, from a state where it holds. -/
theorem kAdv_jeph (a0 : Tr) (s : KRSt W Tr VK SK Sec) (st : (ksCopy (sodhOf G π0)).State)
    (e : TEv W Tr Sig Sec)
    (hJ : ∀ c p, s.eph c = some p → p.2 ∈ (srcL G π0 st).map G.pub) :
    ∀ z ∈ (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ())
      ((kAdv (Hs := Hs) A a0 true s e).toAdv A) st).support,
      ∀ c p, z.1.1.eph c = some p → p.2 ∈ (srcL G π0 z.2).map G.pub := by
  intro z hz c p h
  rcases kAdv_eph A G π0 a0 s st e z hz c p h with h' | h'
  · exact run_srcL_mem G π0 _ st (hJ c p h') z hz
  · exact h'

end EphRun


section Expo

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The session `c` has a record and is exposed. -/
def ExpoAt (t : St (TKey Sec)) (c : Inst) : Prop :=
  ∃ ry, t.recs c = some ry ∧ Exposed t c ry

theorem expoAt_mono {t t' : St (TKey Sec)}
    (hr : ∀ c r, t.recs c = some r → ∃ r', t'.recs c = some r' ∧ r'.peer = r.peer ∧
      (r.status = .compromised → r'.status = .compromised))
    (hc : ∀ p, t.corrupt p = true → t'.corrupt p = true) {c : Inst} (h : ExpoAt t c) :
    ExpoAt t' c := by
  obtain ⟨ry, hry, hex⟩ := h
  obtain ⟨r', hr', hp, hs⟩ := hr c ry hry
  refine ⟨r', hr', ?_⟩
  rcases hex with h1 | h2 | h3
  · exact Or.inl (hc _ h1)
  · exact Or.inr (Or.inl (hp ▸ hc _ h2))
  · exact Or.inr (Or.inr (hs h3))

theorem expoAt_eq {t t' : St (TKey Sec)} (hr : t'.recs = t.recs) (hc : t'.corrupt = t.corrupt)
    {c : Inst} (h : ExpoAt t c) : ExpoAt t' c :=
  expoAt_mono (fun c r h => ⟨r, by rw [hr]; exact h, rfl, id⟩) (fun p h => by rw [hc]; exact h) h

theorem expoAt_addSession (t : St (TKey Sec)) (x : Inst) (peer : PartyId) (role : Role)
    {c : Inst} (h : ExpoAt t c) : ExpoAt (addSession t x peer role) c := by
  unfold addSession
  split
  · exact h
  · rename_i hx
    refine expoAt_mono (t := t) ?_ ?_ h
    · intro c' r hr
      have hne : c' ≠ x := fun he => by subst he; simp [hr] at hx
      exact ⟨r, by simp only [Function.update_of_ne hne]; exact hr, rfl, id⟩
    · intro p hp
      exact hp

theorem expoAt_impStepOf (f : Rec (TKey Sec) → Bool) (t : St (TKey Sec)) (x : Inst)
    {c : Inst} (h : ExpoAt t c) : ExpoAt (impStepOf f t x) c := by
  unfold impStepOf
  split
  · rename_i r hr
    split
    · unfold impStep
      rw [hr]
      simp only
      split
      · refine expoAt_mono (t := t) ?_ ?_ h
        swap
        · intro p hp
          exact hp
        intro c' r' hr'
        by_cases hc : c' = x
        · subst hc
          rw [hr] at hr'
          cases hr'
          exact ⟨⟨r.peer, r.role, .compromised, r.key⟩, by simp [setRec], rfl, fun _ => rfl⟩
        · exact ⟨r', by simp [setRec, Function.update_of_ne hc, hr'], rfl, id⟩
      · exact h
    · exact h
  · exact h

theorem expoAt_kHon (s : KRSt W Tr VK SK Sec) (h : HEv) {c : Inst} (hc : ExpoAt s.st c) :
    ExpoAt (kHon s h).2.st c := by
  cases h with
  | newSession sid pid peer role =>
    simp only [kHon]
    split
    · exact expoAt_addSession _ _ _ _ hc
    · exact hc
  | getKey sid pid => exact hc

/-- **Exposure persists over a step of the core of the simulator** at an event that completes
no session. -/
theorem simCoreKS_expo (y : KSimSt π VK SK Sig) (e : TOEv W Tr Sig Sec)
    (hcl : ∀ sid pid Y sg sf, e ≠ .inr (.cliRecv sid pid Y sg sf))
    (hf : ∀ sid pid cfin, e ≠ .inr (.srvFin sid pid cfin)) :
    ∀ r ∈ (simCoreKS A π y e).support, ∀ c, ExpoAt y.1.st c → ExpoAt r.1.1.st c := by
  intro r hr c hc
  rcases e with h | e
  · simp only [simCoreKS, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact expoAt_kHon y.1 h hc
  · cases e with
    | corrupt pid =>
      by_cases hp : kPending y.1 pid = true
      · simp only [simCoreKS, hp, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hr
        subst hr
        exact hc
      · have hp' : kPending y.1 pid = false := by simpa using hp
        simp only [simCoreKS, hp, Bool.false_eq_true, ↓reduceIte, PMF.support_map,
          Set.mem_image] at hr
        obtain ⟨q, hp1, rfl⟩ := hr
        have ho := runKS_support_allRet A π (fun r => CorruptRel y.1 r.1 pid) y.2.1 _
          (kCorrupt_out A π.F.a0 true y.1 pid hp') q hp1
        refine expoAt_mono (fun c' r' hr' => ⟨r', by rw [ho.recs]; exact hr', rfl, id⟩)
          (fun p h => ?_) hc
        rw [ho.corrupt]
        by_cases hpp : p = pid
        · subst hpp
          simp
        · rw [Function.update_of_ne hpp]
          exact h
    | srvRecv sid pid X =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨q, hp1, rfl⟩ := hr
      have ho := runKS_support_allRet A π (fun r => SrvOut A y.1 r.1 (sid, pid) X) y.2.1 _
        (kSrvRecv_out A π.F.a0 y.1 (sid, pid) X) q hp1
      have h1 := expoAt_eq ho.tame.recs ho.tame.corrupt hc
      split
      · exact expoAt_impStepOf _ _ _ h1
      · exact h1
    | cliRecv sid pid Y sg sf => exact absurd rfl (hcl sid pid Y sg sf)
    | srvFin sid pid cfin => exact absurd rfl (hf sid pid cfin)
    | _ =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨q, hp1, rfl⟩ := hr
      have ho := runKS_support_allRet A π _ y.2.1 _
        (kAdv_rest A π.F.a0 true y.1 _ (by simp) (by simp) (by simp) (by simp)) q hp1
      exact expoAt_eq ho.1.recs ho.1.corrupt hc

end Expo


section ExpoImp

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A server that the simulator records on a share of no client session is exposed** after
`srvRecv`: the simulator impersonates it, which compromises a fresh session, and a session of
the copy that is not fresh is compromised. -/
theorem simCoreKS_srvRecv_expo (y : KSimSt π VK SK Sig) (t : St (TKey Sec))
    (hL : Link A y.1 t) (sid : SessionId) (pid : PartyId) (X : W)
    (hsrv0 : y.1.srv (sid, pid) = none) (hdone : y.1.done (sid, pid) = none)
    (hX : ∀ c p, y.1.eph c = some p → p.2 ≠ X) :
    ∀ r ∈ (simCoreKS A π y (.inr (.srvRecv sid pid X))).support,
      (r.1.1.srv (sid, pid)).isSome → ExpoAt r.1.1.st (sid, pid) := by
  intro r hr hsrv1
  simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
  obtain ⟨p, hp1, rfl⟩ := hr
  have ho := runKS_support_allRet A π (fun r => SrvOut A y.1 r.1 (sid, pid) X) y.2.1 _
    (kSrvRecv_out A π.F.a0 y.1 (sid, pid) X) p hp1
  have hsrvp : (p.1.1.srv (sid, pid)).isSome = true := by
    split at hsrv1 <;> exact hsrv1
  obtain ⟨ry, hry, hrole⟩ : ∃ ry, y.1.st.recs (sid, pid) = some ry ∧ ry.role = .responder := by
    rcases ho.tame.srv (sid, pid) with h | ⟨-, ry, hry, hrole⟩
    · rw [h, hsrv0] at hsrvp
      exact absurd hsrvp (by simp)
    · exact ⟨ry, hry, hrole⟩
  have hkey : ry.key = none := by
    have h1 := hL.doneKey (sid, pid)
    rw [hdone] at h1
    simp only [Option.isSome_none, CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hry,
      Option.bind_some] at h1
    cases hk : ry.key
    · rfl
    · rw [hk] at h1
      simp at h1
  have hcs : ry.status ≠ .completed := by
    obtain ⟨ry', -, hl⟩ := optLink_some (hL.recs (sid, pid)) hry
    exact hl.copyStatus
  have himp : kImpersonated y.1 (sid, pid) X = true := by
    unfold kImpersonated
    rw [hry]
    simp only [decide_eq_true_eq]
    refine ⟨hrole, by simp [hkey], by simp [hsrv0], fun h => ?_⟩
    rcases he : y.1.eph ((sid, pid).1, ry.peer) with _ | pe
    · rw [he] at h
      cases h
    · rw [he] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact hX _ pe he h
  rw [ite_eq_left (by simp [himp, hsrvp])]
  have hry' : p.1.1.st.recs (sid, pid) = some ry := by rw [ho.tame.recs]; exact hry
  show ExpoAt (impStepOf srvImp p.1.1.st (sid, pid)) (sid, pid)
  unfold impStepOf
  rw [hry']
  simp only [srvImp, hrole, decide_true, ↓reduceIte]
  unfold impStep
  rw [hry']
  simp only
  split
  · exact ⟨⟨ry.peer, ry.role, .compromised, ry.key⟩, by simp [setRec], Or.inr (Or.inr rfl)⟩
  · rename_i hn
    refine ⟨ry, hry', Or.inr (Or.inr ?_)⟩
    cases hs : ry.status
    · exact absurd ⟨hs, by simp [hkey]⟩ hn
    · rfl
    · exact absurd hs hcs

end ExpoImp


section SrvFrame

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

theorem kHon_done (s : KRSt W Tr VK SK Sec) (h : HEv) : (kHon s h).2.done = s.done := by
  cases h with
  | newSession sid pid peer role =>
    by_cases hh : (s.st.recs (sid, pid)).isNone = true <;> simp [kHon, hh]
  | getKey sid pid => rfl

/-- Entries persist along a run of the copy. -/
theorem run_tab_keep {β : Type} (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) β)
    (st : (ksCopy (sodhOf G π0)).State) (g : KHd W Tr) (kb : Sec × Bool)
    (h : tabOf (sodhOf G π0) st g = some kb) :
    ∀ z ∈ (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ()) P st).support,
      tabOf (sodhOf G π0) z.2 g = some kb :=
  OracleAdv.run_support_inv _ (fun s => tabOf (sodhOf G π0) s g = some kb)
    (fun _ q y hs hy => gksSplit_persist (I := tlsInst (sodhOf G π0)) appKeyNames q g.name g kb
      hs hy) P st h

/-- **An activation that completes no session** keeps `done`, and changes `srv` only at
`srvRecv`, where a new entry at a generated client share is honest. -/
theorem kAdv_frame_srv (a0 : Tr) (s : KRSt W Tr VK SK Sec) (st : (ksCopy (sodhOf G π0)).State)
    (e : TEv W Tr Sig Sec)
    (hcl : ∀ sid pid Y sg sf, e ≠ .cliRecv sid pid Y sg sf)
    (hf : ∀ sid pid cfin, e ≠ .srvFin sid pid cfin) :
    ∀ z ∈ (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ())
      ((kAdv (Hs := Hs) A a0 true s e).toAdv A) st).support,
      z.1.1.done = s.done ∧ ∀ c q, z.1.1.srv c = some q → s.srv c = some q ∨
        ∃ sid pid X, e = .srvRecv sid pid X ∧ c = (sid, pid) ∧ s.srv c = none ∧
          (X ∈ (srcL G π0 st).map G.pub → TLog G π0 z.2.2.2 → DhDisj G π0 z.2 →
            ∃ k, tabOf (sodhOf G π0) z.2 q.2.1 = some (k, true)) := by
  intro z hz
  have hK : ∀ φ : KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec → Prop,
      AllRet φ (kAdv (Hs := Hs) A a0 true s e) → φ z.1 := fun φ hφ =>
    runKS_support_allRet A (sodhOf G π0) φ (some (), st) _ hφ (z.1, (some (), z.2))
      (mem_runKS_some st _ z hz)
  cases e with
  | corrupt pid =>
    by_cases hp : kPending s pid = true
    · have hz' := hz
      simp only [kAdv, hp, ↓reduceIte, HProg.toAdv, OracleAdv.run_ret, PMF.support_pure,
        Set.mem_singleton_iff] at hz'
      subst hz'
      exact ⟨rfl, fun c q h => Or.inl h⟩
    · have hp' : kPending s pid = false := by simpa using hp
      have ho := hK _ (kCorrupt_out A a0 true s pid hp')
      exact ⟨ho.done, fun c q h => Or.inl (by rw [← ho.srv]; exact h)⟩
  | srvRecv sid pid X =>
    have ho := hK _ (kSrvRecv_out A a0 s (sid, pid) X)
    refine ⟨ho.tame.done, fun c q h => ?_⟩
    by_cases hc : c = (sid, pid)
    · subst hc
      rcases ho.new q h with h' | ⟨h0, -⟩
      · exact Or.inl h'
      · refine Or.inr ⟨sid, pid, X, rfl, rfl, h0, fun hX hT hD => ?_⟩
        rcases kSrvRecv_srvHon A G π0 a0 s (sid, pid) X st hX z hz hT hD q h with h' | h'
        · rw [h0] at h'
          cases h'
        · exact h'
    · exact Or.inl (by rw [← ho.other c hc]; exact h)
  | cliRecv sid pid Y sg sf => exact absurd rfl (hcl sid pid Y sg sf)
  | srvFin sid pid cfin => exact absurd rfl (hf sid pid cfin)
  | _ =>
    obtain ⟨ht, -⟩ := hK _ (kAdv_rest A a0 true s _ (by simp) (by simp) (by simp) (by simp))
    exact ⟨ht.done, fun c q h => Or.inl (by rw [← ht.srvEq]; exact h)⟩

end SrvFrame


section JSrvFrame

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **Every recorded client share is generated.** -/
def JEph (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State) : Prop :=
  ∀ c p, σ.1.eph c = some p → p.2 ∈ (srcL G π0 σ.2).map G.pub

/-- **A recorded server without a key holds an honest handshake secret or is exposed** in the
copy of the simulator. -/
def JSrv (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) : Prop :=
  ∀ c (q : Tr × KHd W Tr × Sec), σ.1.srv c = some q → σ.1.done c = none →
    (∃ k, tabOf (sodhOf G π0) σ.2 q.2.1 = some (k, true)) ∨ ExpoAt y.1.1.st c

theorem jEph_init : JEph G π0 ((kInit : KRSt W Tr VK SK Sec), (ksCopy (sodhOf G π0)).init) := by
  intro c p h
  simp [kInit] at h

theorem jSrv_init :
    JSrv G π0 ((kInit : KRSt W Tr VK SK Sec), (ksCopy (sodhOf G π0)).init)
      (simInitW A (sodhOf G π0)) := by
  intro c q h
  simp [kInit] at h

/-- **`JEph` and `JSrv` over a step that completes no session.** -/
theorem jEphSrv_frame (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (e : TOEv W Tr Sig Sec)
    (hR : KRel A G π0 σ y) (hE : JEph G π0 σ) (hS : JSrv G π0 σ y) (hT : TLog G π0 σ.2.2.2)
    (hD : DhDisj G π0 σ.2)
    (hcl : ∀ sid pid Y sg sf, e ≠ .inr (.cliRecv sid pid Y sg sf))
    (hf : ∀ sid pid cfin, e ≠ .inr (.srvFin sid pid cfin))
    (x : TOOut W VK SK Sig Sec × (KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State))
    (hx : x ∈ (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e).support)
    (z : TOOut W VK SK Sig Sec × (KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)))
    (hz : z ∈ (simOrc A (sodhOf G π0) y e).support) (hc : ¬ CollKS2 A G π0 y e z)
    (hk : KCore G π0 x.2 z.2) : JEph G π0 x.2 ∧ JSrv G π0 x.2 z.2 := by
  have hD' : DhDisj G π0 x.2.2 := (dhDisj_trt G π0 hk.game).2
    (collKS2_step_dhDisj A G π0 y ((dhDisj_trt G π0 hR.game).1 hD) e z hz hc)
  obtain ⟨r, hr, hz1, -⟩ := simOrc_core A G π0 y e z hz
  have hexp : ∀ c, ExpoAt y.1.1.st c → ExpoAt z.2.1.1.st c := fun c h => by
    rw [hz1]
    exact simCoreKS_expo A _ y.1 e hcl hf r hr c h
  have hzs : z.2.1.1.srv = x.2.1.srv := hk.hs.srv
  unfold OstOver at hx
  rw [PMF.mem_support_map_iff] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  have hT' : TLog G π0 w.2.2.2 := run_tlog G π0 _ σ.2 hT w hw
  rcases e with h | e'
  · simp only [hsStep, HProg.toAdv, OracleAdv.run_ret, PMF.support_pure,
      Set.mem_singleton_iff] at hw
    subst hw
    refine ⟨fun c p hp => hE c p (by rw [← kHon_eph σ.1 h]; exact hp), fun c q hq hd => ?_⟩
    rcases hS c q (by rw [← kHon_srv σ.1 h]; exact hq) (by rw [← kHon_done σ.1 h]; exact hd)
      with h' | h'
    · exact Or.inl h'
    · exact Or.inr (hexp c h')
  · simp only [hsStep] at hw
    rw [run_toAdv_bind] at hw
    simp only [PMF.mem_support_bind_iff, HProg.toAdv, OracleAdv.run_ret, PMF.support_pure,
      Set.mem_singleton_iff] at hw
    obtain ⟨r', hr', rfl⟩ := hw
    have hcl' : ∀ sid pid Y sg sf, e' ≠ .cliRecv sid pid Y sg sf :=
      fun a b c d f h => hcl a b c d f (by rw [h])
    have hf' : ∀ sid pid cfin, e' ≠ .srvFin sid pid cfin :=
      fun a b c h => hf a b c (by rw [h])
    refine ⟨kAdv_jeph A G π0 _ σ.1 σ.2 e' hE r' hr', fun c q hq hd => ?_⟩
    obtain ⟨hdn, hsv⟩ := kAdv_frame_srv A G π0 _ σ.1 σ.2 e' hcl' hf' r' hr'
    have hd0 : σ.1.done c = none := by rw [← hdn]; exact hd
    rcases hsv c q hq with hold | ⟨sid, pid, X, rfl, rfl, h0, hon⟩
    · rcases hS c q hold hd0 with ⟨k, hk'⟩ | h'
      · exact Or.inl ⟨k, run_tab_keep G π0 _ σ.2 _ _ hk' r' hr'⟩
      · exact Or.inr (hexp c h')
    · by_cases hX : X ∈ (srcL G π0 σ.2).map G.pub
      · exact Or.inl (hon hX hT' hD')
      · refine Or.inr ?_
        rw [hz1]
        have hsy : y.1.1.srv = σ.1.srv := hR.hs.srv
        have hdy : y.1.1.done = σ.1.done := hR.hs.done
        have hey : y.1.1.eph = σ.1.eph := hR.hs.eph
        refine simCoreKS_srvRecv_expo A _ y.1 y.2 hR.world.2.1 sid pid X
          (by rw [hsy]; exact h0) (by rw [hdy]; exact hd0) (fun c p hp hpX => ?_) r hr ?_
        · rw [hey] at hp
          exact hX (hpX ▸ hE c p hp)
        · rw [← hz1, hzs]
          simp only at hq ⊢
          rw [hq]
          rfl

end JSrvFrame


section JSrvDeliv

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

theorem expoAt_kSetKey (s : KRSt W Tr VK SK Sec) (x : Inst) (k : TKey Sec) (h : KHd W Tr)
    (t : Tr) {c : Inst} (hc : ExpoAt s.st c) : ExpoAt (kSetKey s x k h t).st c := by
  unfold kSetKey
  simp only
  split
  · rename_i r hr
    refine expoAt_mono (t := s.st) ?_ ?_ hc
    swap
    · intro p hp
      exact hp
    intro c' r' hr'
    by_cases hcx : c' = x
    · subst hcx
      rw [hr] at hr'
      cases hr'
      exact ⟨{ r with key := some k }, by simp [setRec], rfl, id⟩
    · exact ⟨r', by simp [setRec, Function.update_of_ne hcx, hr'], rfl, id⟩
  · exact hc

theorem compOut_expo {s s' : KRSt W Tr VK SK Sec} {x : Inst} (h : CompOut A s s' x) {c : Inst}
    (hc : ExpoAt s.st c) : ExpoAt s'.st c := by
  rcases h with ⟨ht, -⟩ | ⟨s₁, k, hh, tr, r, ht, -, rfl, -⟩
  · exact expoAt_eq ht.recs ht.corrupt hc
  · exact expoAt_kSetKey _ _ _ _ _ (expoAt_eq ht.recs ht.corrupt hc)

theorem compOut_srv {s s' : KRSt W Tr VK SK Sec} {x : Inst} (h : CompOut A s s' x) :
    s'.srv = s.srv := by
  rcases h with ⟨ht, -⟩ | ⟨s₁, k, hh, tr, r, ht, -, rfl, -⟩
  · exact ht.srvEq
  · rw [kSetKey_srv]
    exact ht.srvEq

theorem compOut_done {s s' : KRSt W Tr VK SK Sec} {x : Inst} (h : CompOut A s s' x) (c : Inst)
    (hc : s'.done c = none) : s.done c = none := by
  rcases h with ⟨ht, -⟩ | ⟨s₁, k, hh, tr, r, ht, -, rfl, -⟩
  · rw [← ht.done]
    exact hc
  · by_cases hcx : c = x
    · subst hcx
      simp [kSetKey] at hc
    · simp only [kSetKey, Function.update_of_ne hcx] at hc
      rw [← ht.done]
      exact hc

theorem deliv_compOut (a0 : Tr) (s : KRSt W Tr VK SK Sec) (st : (ksCopy (sodhOf G π0)).State)
    (e : TEv W Tr Sig Sec) (x : Inst) (he : DelivEv e x) :
    ∀ z ∈ (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ())
      ((kAdv (Hs := Hs) A a0 true s e).toAdv A) st).support, CompOut A s z.1.1 x := by
  intro z hz
  have hK : ∀ φ : KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec → Prop,
      AllRet φ (kAdv (Hs := Hs) A a0 true s e) → φ z.1 := fun φ hφ =>
    runKS_support_allRet A (sodhOf G π0) φ (some (), st) _ hφ (z.1, (some (), z.2))
      (mem_runKS_some st _ z hz)
  rcases he with ⟨Y, sg, sf, rfl⟩ | ⟨cfin, rfl⟩
  · exact hK _ (kCliRecv_out A a0 true s x Y sg sf)
  · exact hK _ (kSrvFin_out A a0 s x cfin)

theorem delivNext_fst (kf : TKey Sec) (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec))
    (x : Inst)
    (q : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × (ksCopy (sodhOf G π0)).State) :
    (delivNext (sodhOf G π0) kf y x q).2.1.1 = q.1.1 := by
  unfold delivNext simWorldNext simDeliver
  split <;> split <;> (try split_ifs) <;> rfl

/-- **`JEph` and `JSrv` over a completing step.** -/
theorem jEphSrv_deliv (hu : ∀ v, v ∈ (sodhOf G π0).u.support)
    (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (y : KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec)) (e : TEv W Tr Sig Sec) (x : Inst)
    (hE : JEph G π0 σ) (hS : JSrv G π0 σ y) (he : DelivEv e x) (w kf : TKey Sec)
    (r q : (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) × (ksCopy (sodhOf G π0)).State)
    (hr : r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
      ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support)
    (hq : q ∈ (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ())
      ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support) :
    JEph G π0 (r.1.1, r.2) ∧ JSrv G π0 (r.1.1, r.2) (delivNext (sodhOf G π0) kf y x q).2 := by
  have hr' := run_ovTop_pOf_support (sodhOf G π0) hu w _ σ.2 hr
  have hco := deliv_compOut A G π0 _ σ.1 σ.2 e x he r hr'
  have hcy := deliv_compOut A G π0 _ y.1.1 y.1.2.1.2 e x he q hq
  refine ⟨kAdv_jeph A G π0 _ σ.1 σ.2 e hE r hr', fun c q' hq' hd => ?_⟩
  have hq0 : σ.1.srv c = some q' := by rw [← compOut_srv A hco]; exact hq'
  rcases hS c q' hq0 (compOut_done A hco c hd) with ⟨k, hk⟩ | h'
  · exact Or.inl ⟨k, run_tab_persist (sodhOf G π0) hu w _ σ.2 r hr _ _ hk⟩
  · refine Or.inr ?_
    rw [delivNext_fst]
    exact compOut_expo A hcy h'

end JSrvDeliv


section CliBound

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The bound with the honesty of servers discharged**: as `splitGapKS_le_of_tlog`, with the
invariant `JEph ∧ JSrv ∧ J`. `JEph` (every recorded client share is generated) and `JSrv`
(a recorded server without a key holds an honest handshake secret or is exposed in the copy of the
simulator) hold initially and are kept by every step (`jEphSrv_frame`, `jEphSrv_deliv`); the
obligation on servers follows from `JSrv`. What remains is that `J` holds initially and is
kept, and the honesty of a fresh completion of a client. -/
theorem splitGapKS_le_of_cli (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (J : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State →
      KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec) → Prop)
    (hJ0 : J (kInit, (ksCopy (sodhOf G π0)).init) (simInitW A (sodhOf G π0)))
    (hJframe : ∀ σ y (e : TOEv W Tr Sig Sec), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 →
      TLog G π0 σ.2.2.2 → DhDisj G π0 σ.2 → JEph G π0 σ → JSrv G π0 σ y → J σ y →
      (∀ sid pid Y sg sf, e ≠ .inr (.cliRecv sid pid Y sg sf)) →
      (∀ sid pid cfin, e ≠ .inr (.srvFin sid pid cfin)) →
      ∀ x, x ∈ (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e).support →
        ∀ z, z ∈ (simOrc A (sodhOf G π0) y e).support → ¬ CollKS2 A G π0 y e z →
        KCore G π0 x.2 z.2 → J x.2 z.2)
    (hJExp : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 →
      TLog G π0 σ.2.2.2 → DhDisj G π0 σ.2 → JEph G π0 σ → JSrv G π0 σ y → J σ y →
      DelivEv e x → (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) kf y x q) ∨
          J (r.1.1, r.2) (delivNext (sodhOf G π0) kf y x q).2)
    (hJFresh : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 →
      TLog G π0 σ.2.2.2 → DhDisj G π0 σ.2 → JEph G π0 σ → JSrv G π0 σ y → J σ y →
      DelivEv e x → ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          J (r.1.1, r.2) (delivNext (sodhOf G π0) w y x q).2)
    (hCli : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 →
      TLog G π0 σ.2.2.2 → DhDisj G π0 σ.2 → JEph G π0 σ → JSrv G π0 σ y → J σ y →
      DelivEv e x → ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        σ.1.done x = none → ∀ d, r.1.1.done x = some d → (∀ z, σ.1.done z ≠ some d) →
        ∀ rx, σ.1.st.recs x = some rx → rx.role = .initiator →
        ∃ k, tabOf (sodhOf G π0) r.2 d.1 = some (k, true))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  have hu' : ∀ v, v ∈ (sodhOf G π0).u.support := fun v => by rw [hu]; simp
  refine splitGapKS_le_of_tlog A G π0 hT hu
    (fun σ y => JEph G π0 σ ∧ JSrv G π0 σ y ∧ J σ y)
    ⟨jEph_init G π0, jSrv_init A G π0, hJ0⟩
    (fun σ y e hR hJn hF hT hD hJ hcl hf x hx z hz hc hk =>
      ⟨(jEphSrv_frame A G π0 σ y e hR hJ.1 hJ.2.1 hT hD hcl hf x hx z hz hc hk).1,
        (jEphSrv_frame A G π0 σ y e hR hJ.1 hJ.2.1 hT hD hcl hf x hx z hz hc hk).2,
        hJframe σ y e hR hJn hF hT hD hJ.1 hJ.2.1 hJ.2.2 hcl hf x hx z hz hc hk⟩)
    (fun σ y e x hR hJn hF hT hD hJ he hx w kf r q hr hq hs ho hg =>
      (hJExp σ y e x hR hJn hF hT hD hJ.1 hJ.2.1 hJ.2.2 he hx w kf r q hr hq hs ho hg).imp id
        fun hj => by
          have hq' := run_ovTop_pOf_support (sodhOf G π0) hu' w _ y.1.2.1.2 hq
          exact ⟨(jEphSrv_deliv A G π0 hu' σ y e x hJ.1 hJ.2.1 he w kf r q hr hq').1,
            (jEphSrv_deliv A G π0 hu' σ y e x hJ.1 hJ.2.1 he w kf r q hr hq').2, hj⟩)
    (fun σ y e x hR hJn hF hT hD hJ he hx w r q hr hq hs ho hg =>
      (hJFresh σ y e x hR hJn hF hT hD hJ.1 hJ.2.1 hJ.2.2 he hx w r q hr hq hs ho hg).imp id
        fun hj => by
          rw [ovTop_none] at hq
          exact ⟨(jEphSrv_deliv A G π0 hu' σ y e x hJ.1 hJ.2.1 he w w r q hr hq).1,
            (jEphSrv_deliv A G π0 hu' σ y e x hJ.1 hJ.2.1 he w w r q hr hq).2, hj⟩)
    (fun σ y hT hD hJ x q hq h0 hx =>
      (hJ.2.1 x q hq h0).resolve_right fun ⟨ry, hry, hex⟩ => hx ry hry hex)
    (fun σ y e x hR hJn hF hT hD hJ he hx w r hr h0 d hd hP rx hrx hi =>
      hCli σ y e x hR hJn hF hT hD hJ.1 hJ.2.1 hJ.2.2 he hx w r hr h0 d hd hP rx hrx hi) Z

end CliBound


section CliHS

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

theorem runPost_of_allRet {S α : Type} (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))
    (P : HProg W Tr Hs VK SK Sig Sec α) (st : S) (φ : α → Prop) (hP : AllRet φ P)
    (Q : α × S → Prop) (hQ : ∀ z, φ z.1 → Q z) : RunPost A O P st Q := fun z hz =>
  hQ z (support_run_toAdv A O φ P hP st z hz)

/-- **The handshake secret of a client at a generated server share** is recorded at a handle
`.xtr HS h₁ (.src KEM r)` whose representative `r` has a generated share: for every new
`done` value of the session `x` after a run of `kCliRecv` on `Y`, when `Y` is a
generated share. -/
theorem kCliRecv_cliHS (a0 : Tr) (s : KRSt W Tr VK SK Sec) (x : Inst) (Y : W) (sg : Sig)
    (sf : Sec) (st : (ksCopy (sodhOf G π0)).State) (hY : Y ∈ (srcL G π0 st).map G.pub) :
    RunPost A ((ksCopy (sodhOf G π0)).oracle ()) (kCliRecv (Hs := Hs) A a0 true s x Y sg sf) st
      (fun z => ∀ d, z.1.1.done x = some d → s.done x = some d ∨
        ∃ r kb, (∃ h₁, d.1 = .xtr .HS h₁ (.src .KEM r)) ∧
          tabOf (sodhOf G π0) z.2 d.1 = some kb ∧ r.2 ∈ (srcL G π0 z.2).map G.pub) := by
  unfold kCliRecv
  rcases hr : s.st.recs x with _ | r
  · exact runPost_ret A _ _ _ _ (fun d hd => Or.inl hd)
  rcases he : s.eph x with _ | p
  · exact runPost_ret A _ _ _ _ (fun d hd => Or.inl hd)
  simp only
  split_ifs with hg
  · refine runPost_ltProg A _ s r.peer _ st _ fun l s₁ hl hst hlog hsrv heph hcnt hdone => ?_
    unfold hsSecrets
    refine runPost_askHdl_z A _ _ _ _ st _ ?_ fun z1 hz1 d1 hd1 => ?_
    · exact fun _ _ _ => runPost_ret A _ _ _ _ (fun d hd => Or.inl (by rw [← hdone]; exact hd))
    have hY1 := srcL_mem_step G π0 hY _ hz1
    refine runPost_askHdl_z A _ _ _ _ z1.2 _ ?_ fun z2 hz2 d2 hd2 => ?_
    · exact fun _ _ _ => runPost_ret A _ _ _ _ (fun d hd => Or.inl (by rw [← hdone]; exact hd))
    have hY2 := srcL_mem_step G π0 hY1 _ hz2
    refine runPost_askHdl_z A _ _ _ _ z2.2 _ ?_ fun z3 hz3 d3 hd3 => ?_
    · exact fun _ _ _ => runPost_ret A _ _ _ _ (fun d hd => Or.inl (by rw [← hdone]; exact hd))
    obtain ⟨r', hd3', htab, hgen⟩ := ksCopy_HS_gen G π0 z2.2 d2 (p.1, Y) hY2 hz3 d3 hd3
    obtain ⟨kb, hkb⟩ := Option.ne_none_iff_exists'.1 htab
    refine runPost_keep A _ (fun st' => tabOf (sodhOf G π0) st' d3 = some kb ∧
        r'.2 ∈ (srcL G π0 st').map G.pub)
      (fun st' q hK z hz => ⟨gksSplit_persist (I := tlsInst (sodhOf G π0)) appKeyNames q
        d3.name d3 kb hK.1 hz, srcL_mem_step G π0 hK.2 q hz⟩) _ z3.2
      ⟨hkb, srcL_mem_step G π0 hgen _ hz3⟩ _ ?_
    refine runPost_of_allRet A _ _ z3.2
      (fun r => ∀ d, r.1.done x = some d → s.done x = some d ∨ d.1 = d3) ?_ _ ?_
    · refine allOK_askHdl _ _ _ (fun d hd => Or.inl (by rw [← hdone]; exact hd)) fun _ => ?_
      refine allOK_askHdl _ _ _ (fun d hd => Or.inl (by rw [← hdone]; exact hd)) fun _ => ?_
      refine allOK_askKey _ _ _ (fun d hd => Or.inl (by rw [← hdone]; exact hd)) fun _ _ => ?_
      refine allOK_askKey _ _ _ (fun d hd => Or.inl (by rw [← hdone]; exact hd)) fun _ _ => ?_
      intro sv
      beta_reduce
      split
      · intro cf
        refine allOK_appKeys _ _ _ _ _ _ (fun d hd => Or.inl (by rw [← hdone]; exact hd))
          fun k => ?_
        intro d hd
        simp only [kSetKey, Function.update_self, Option.some.injEq] at hd
        exact Or.inr (by rw [← hd])
      · exact fun d hd => Or.inl (by rw [← hdone]; exact hd)
    · intro z hz hK d hd
      rcases hz d hd with h | h
      · exact Or.inl h
      · exact Or.inr ⟨r', kb, ⟨d2, h ▸ hd3'⟩, h ▸ hK.1, hK.2⟩
  · exact runPost_ret A _ _ _ _ (fun d hd => Or.inl hd)

end CliHS


section ShareBound

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- A server Finished completes only a responder. -/
theorem kSrvFin_resp (a0 : Tr) (s : KRSt W Tr VK SK Sec) (x : Inst) (cfin : Sec) :
    AllRet (fun r => r.1.done x ≠ s.done x → ∃ rr, s.st.recs x = some rr ∧ rr.role = .responder)
      (kSrvFin (Hs := Hs) (Sig := Sig) A a0 s x cfin) := by
  unfold kSrvFin
  rcases hr : s.st.recs x with _ | r
  · exact fun h => absurd rfl h
  rcases hs : s.srv x with _ | q
  · exact fun h => absurd rfl h
  simp only
  split_ifs with hg
  · refine allOK_appKeys _ _ _ _ _ _ (fun h => absurd rfl h) fun k => ?_
    exact fun _ => ⟨r, rfl, hg.1⟩
  · exact fun h => absurd rfl h

/-- **The bound with the honesty of clients reduced to their server shares**: as
`splitGapKS_le_of_cli`, with the obligation on a fresh completion of a client replaced by the
statement that the server share `Y` it accepted is a generated share. The table entry of its
handshake secret is then honest (`kCliRecv_cliHS`, `hs_flag_of_gen`); a server Finished
completes no client (`kSrvFin_resp`). -/
theorem splitGapKS_le_of_share (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (J : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State →
      KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec) → Prop)
    (hJ0 : J (kInit, (ksCopy (sodhOf G π0)).init) (simInitW A (sodhOf G π0)))
    (hJframe : ∀ σ y (e : TOEv W Tr Sig Sec), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 →
      TLog G π0 σ.2.2.2 → DhDisj G π0 σ.2 → JEph G π0 σ → JSrv G π0 σ y → J σ y →
      (∀ sid pid Y sg sf, e ≠ .inr (.cliRecv sid pid Y sg sf)) →
      (∀ sid pid cfin, e ≠ .inr (.srvFin sid pid cfin)) →
      ∀ x, x ∈ (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e).support →
        ∀ z, z ∈ (simOrc A (sodhOf G π0) y e).support → ¬ CollKS2 A G π0 y e z →
        KCore G π0 x.2 z.2 → J x.2 z.2)
    (hJExp : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 →
      TLog G π0 σ.2.2.2 → DhDisj G π0 σ.2 → JEph G π0 σ → JSrv G π0 σ y → J σ y →
      DelivEv e x → (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) kf y x q) ∨
          J (r.1.1, r.2) (delivNext (sodhOf G π0) kf y x q).2)
    (hJFresh : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 →
      TLog G π0 σ.2.2.2 → DhDisj G π0 σ.2 → JEph G π0 σ → JSrv G π0 σ y → J σ y →
      DelivEv e x → ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          J (r.1.1, r.2) (delivNext (sodhOf G π0) w y x q).2)
    (hShare : ∀ σ y (x : Inst) (Y : W) (sg : Sig) (sf : Sec), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 →
      TLog G π0 σ.2.2.2 → DhDisj G π0 σ.2 → JEph G π0 σ → JSrv G π0 σ y → J σ y →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1
            (.cliRecv x.1 x.2 Y sg sf)).toAdv A) σ.2).support →
        σ.1.done x = none → ∀ d, r.1.1.done x = some d → (∀ z, σ.1.done z ≠ some d) →
        ∀ rx, σ.1.st.recs x = some rx → rx.role = .initiator →
        Y ∈ (srcL G π0 σ.2).map G.pub)
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  have hu' : ∀ v, v ∈ (sodhOf G π0).u.support := fun v => by rw [hu]; simp
  refine splitGapKS_le_of_cli A G π0 hT hu J hJ0 hJframe hJExp hJFresh
    (fun σ y e x hR hJn hF hT hD hE hS hJ he hx w r hr h0 d hd hP rx hrx hi => ?_) Z
  have hr' := run_ovTop_pOf_support (sodhOf G π0) hu' w _ σ.2 hr
  rcases he with ⟨Y, sg, sf, rfl⟩ | ⟨cfin, rfl⟩
  · have hYg := hShare σ y x Y sg sf hR hJn hF hT hD hE hS hJ hx w r hr h0 d hd hP rx hrx hi
    have hTr : TLog G π0 r.2.2.2 := run_tlog G π0 _ σ.2 hT r hr'
    have hDr : DhDisj G π0 r.2 :=
      run_own0_dhDisj G π0 _ (deliv_own0 A _ σ.1 _ x (Or.inl ⟨Y, sg, sf, rfl⟩)) σ.2 hD r hr'
    rcases kCliRecv_cliHS A G π0 _ σ.1 x Y sg sf σ.2 hYg r hr' d hd with
      hold | ⟨r0, ⟨k, b⟩, ⟨h₁, hh⟩, hk, hr0⟩
    · rw [h0] at hold
      cases hold
    · refine ⟨k, ?_⟩
      rw [hh] at hk ⊢
      rw [hs_flag_of_gen G π0 r.2 hTr hDr h₁ r0 hr0 hk] at hk
      exact hk
  · have ho := support_run_toAdv A ((ksCopy (sodhOf G π0)).oracle ()) _ _
      (kSrvFin_resp A (sodhOf G π0).F.a0 σ.1 x cfin) σ.2 r hr'
    obtain ⟨rr, hrr, hrole⟩ := ho (by rw [hd, h0]; simp)
    rw [hrx] at hrr
    cases hrr
    rw [hi] at hrole
    cases hrole

end ShareBound


section LogRest

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)

theorem kHon_log (s : KRSt W Tr VK SK Sec) (h : HEv) : (kHon s h).2.log = s.log := by
  cases h with
  | newSession sid pid peer role =>
    by_cases hh : (s.st.recs (sid, pid)).isNone = true <;> simp [kHon, hh]
  | getKey sid pid => rfl

/-- **An activation other than `srvRecv` keeps the signature logs.** -/
theorem kAdv_log_rest (a0 : Tr) (s : KRSt W Tr VK SK Sec) (e : TEv W Tr Sig Sec)
    (hs : ∀ sid pid X, e ≠ .srvRecv sid pid X) :
    AllRet (fun r => r.1.log = s.log) (kAdv (Hs := Hs) A a0 true s e) := by
  cases e with
  | idle => rfl
  | poll => rfl
  | kdf _ => rfl
  | pub pid =>
    simp only [kAdv]
    refine allOK_ltProg _ _ s pid fun l s₁ _ _ hlog _ _ _ _ _ => ?_
    exact hlog
  | corrupt pid =>
    simp only [kAdv]
    split
    · rfl
    · refine allOK_ltProg _ _ s pid fun l s₁ _ _ hlog _ _ _ _ _ => ?_
      exact hlog
  | srvRecv sid pid X => exact absurd rfl (hs sid pid X)
  | hello sid pid =>
    show AllRet _ (kHello s (sid, pid))
    unfold kHello
    split
    · split
      · split
        · rfl
        · exact allOK_askShare _ _ rfl fun X => rfl
      · rfl
    · rfl
  | cliRecv sid pid Y sg sf =>
    show AllRet _ (kCliRecv A a0 true s (sid, pid) Y sg sf)
    unfold kCliRecv
    split
    · split
      · refine allOK_ltProg _ _ s _ fun l s₁ _ _ hlog _ _ _ _ _ => ?_
        refine allOK_hsSecrets _ _ _ _ _ hlog fun hk => ?_
        intro sv
        beta_reduce
        split
        · intro cf
          exact allOK_appKeys _ _ _ _ _ _ hlog fun k => hlog
        · exact hlog
      · rfl
    · rfl
  | srvFin sid pid cfin =>
    show AllRet _ (kSrvFin A a0 s (sid, pid) cfin)
    unfold kSrvFin
    split
    · split
      · exact allOK_appKeys _ _ _ _ _ _ rfl fun k => rfl
      · rfl
    · rfl

end LogRest


section JLogSec

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A server signs only transcripts with its generated share.** -/
theorem kSrvRecv_log (a0 : Tr) (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W)
    (st : (ksCopy (sodhOf G π0)).State) :
    RunPost A ((ksCopy (sodhOf G π0)).oracle ()) (kSrvRecv (Hs := Hs) A a0 s x X) st
      (fun z => ∀ pid t, t ∈ z.1.1.log pid → t ∈ s.log pid ∨
        ∃ sid c X' Y vk, t = A.trCert (A.tr1 sid c pid X' Y) vk ∧
          Y ∈ (srcL G π0 z.2).map G.pub) := by
  unfold kSrvRecv
  rcases hr : s.st.recs x with _ | r
  · exact runPost_ret A _ _ _ _ (fun pid t h => Or.inl h)
  simp only
  split_ifs with hg
  · refine runPost_ltProg A _ s x.2 _ st _ fun l s₁ hl hst hlog hsrv heph hcnt hdone => ?_
    unfold askShare
    refine runPost_ask A _ _ _ st _ fun z0 hz0 => ?_
    split
    · rename_i Y hY
      have hYg := ksCopy_srcOwn_gen G π0 st hz0 hY
      refine runPost_keep A _ (fun st' => Y ∈ (srcL G π0 st').map G.pub)
        (fun st' q hK z hz => srcL_mem_step G π0 hK q hz) _ z0.2 hYg _ ?_
      refine runPost_of_allRet A _ _ z0.2 (fun r' => ∀ pid t, t ∈ r'.1.log pid →
          t ∈ s.log pid ∨ (pid = x.2 ∧ t = A.trCert (A.tr1 x.1 r.peer x.2 X Y) l.1)) ?_ _ ?_
      · refine ⟨trivial, fun sg => ?_⟩
        refine allOK_hsSecrets _ _ _ _ _ (fun pid t ht => Or.inl (by rw [← hlog]; exact ht))
          fun hk => ?_
        intro sf cf pid t ht
        by_cases hp : pid = x.2
        · subst hp
          simp only [Function.update_self, List.mem_cons] at ht
          rcases ht with h | h
          · exact Or.inr ⟨rfl, h⟩
          · exact Or.inl (by rw [← hlog]; exact h)
        · simp only [Function.update_of_ne hp] at ht
          exact Or.inl (by rw [← hlog]; exact ht)
      · intro z hz hK pid t ht
        rcases hz pid t ht with h | ⟨rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨x.1, r.peer, X, Y, l.1, h, hK⟩
    · exact runPost_ret A _ _ _ _ (fun pid t h => Or.inl (by rw [← hlog]; exact h))
  · exact runPost_ret A _ _ _ _ (fun pid t h => Or.inl h)

/-- **Every logged transcript carries a generated server share.** -/
def JLog (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State) : Prop :=
  ∀ pid t, t ∈ σ.1.log pid → ∃ sid c X Y vk, t = A.trCert (A.tr1 sid c pid X Y) vk ∧
    Y ∈ (srcL G π0 σ.2).map G.pub

theorem jLog_init : JLog A G π0 ((kInit : KRSt W Tr VK SK Sec), (ksCopy (sodhOf G π0)).init) := by
  intro pid t h
  simp [kInit] at h

theorem kAdv_jlog (a0 : Tr) (s : KRSt W Tr VK SK Sec) (st : (ksCopy (sodhOf G π0)).State)
    (e : TEv W Tr Sig Sec) (hJ : JLog A G π0 (s, st)) :
    ∀ z ∈ (OracleAdv.run ((ksCopy (sodhOf G π0)).oracle ())
      ((kAdv (Hs := Hs) A a0 true s e).toAdv A) st).support, JLog A G π0 (z.1.1, z.2) := by
  intro z hz pid t ht
  have hold : t ∈ s.log pid → ∃ sid c X Y vk, t = A.trCert (A.tr1 sid c pid X Y) vk ∧
      Y ∈ (srcL G π0 z.2).map G.pub := fun h => by
    obtain ⟨sid, c, X, Y, vk, h1, h2⟩ := hJ pid t h
    exact ⟨sid, c, X, Y, vk, h1, run_srcL_mem G π0 _ st h2 z hz⟩
  by_cases hs : ∃ sid pid' X, e = .srvRecv sid pid' X
  · obtain ⟨sid, pid', X, rfl⟩ := hs
    rcases kSrvRecv_log A G π0 a0 s (sid, pid') X st z hz pid t ht with h | h
    · exact hold h
    · exact h
  · push Not at hs
    have hl := support_run_toAdv A ((ksCopy (sodhOf G π0)).oracle ()) _ _
      (kAdv_log_rest A a0 s e hs) st z hz
    exact hold (by rw [← hl]; exact ht)

/-- **`JLog` over a step that completes no session.** -/
theorem jLog_frame (σ : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State)
    (e : TOEv W Tr Sig Sec) (hJ : JLog A G π0 σ)
    (x : TOOut W VK SK Sig Sec × (KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State))
    (hx : x ∈ (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e).support) :
    JLog A G π0 x.2 := by
  unfold OstOver at hx
  rw [PMF.mem_support_map_iff] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  rcases e with h | e'
  · simp only [hsStep, HProg.toAdv, OracleAdv.run_ret, PMF.support_pure,
      Set.mem_singleton_iff] at hw
    subst hw
    intro pid t ht
    exact hJ pid t (by rw [← kHon_log σ.1 h]; exact ht)
  · simp only [hsStep] at hw
    rw [run_toAdv_bind] at hw
    simp only [PMF.mem_support_bind_iff, HProg.toAdv, OracleAdv.run_ret, PMF.support_pure,
      Set.mem_singleton_iff] at hw
    obtain ⟨r', hr', rfl⟩ := hw
    exact kAdv_jlog A G π0 _ σ.1 σ.2 e' hJ r' hr'

end JLogSec


section LogBound

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **A filtered client completes only when its peer is corrupt or signed its transcript.** -/
theorem kCliRecv_check (a0 : Tr) (s : KRSt W Tr VK SK Sec) (x : Inst) (Y : W) (sg : Sig)
    (sf : Sec) :
    AllRet (fun r => r.1.done x ≠ s.done x → ∃ rr p vk, s.st.recs x = some rr ∧
        s.eph x = some p ∧ (s.st.corrupt rr.peer = true ∨
          A.trCert (A.tr1 x.1 x.2 rr.peer p.2 Y) vk ∈ s.log rr.peer))
      (kCliRecv (Hs := Hs) A a0 true s x Y sg sf) := by
  unfold kCliRecv
  rcases hr : s.st.recs x with _ | r
  · exact fun h => absurd rfl h
  rcases he : s.eph x with _ | p
  · exact fun h => absurd rfl h
  simp only
  split_ifs with hg
  · refine allOK_ltProg _ _ s _ fun l s₁ hl hst hlog hsrv heph hcnt hdone hlt => ?_
    refine allOK_hsSecrets _ _ _ _ _ (fun h => absurd (congrFun hdone x) h) fun hk => ?_
    intro sv
    beta_reduce
    split
    · rename_i hc
      intro cf
      refine allOK_appKeys _ _ _ _ _ _ (fun h => absurd (congrFun hdone x) h) fun k => ?_
      intro _
      refine ⟨r, p, l.1, rfl, rfl, ?_⟩
      have h3 := hc.2.2
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at h3
      rw [hst, hlog] at h3
      exact h3
    · exact fun h => absurd (congrFun hdone x) h
  · exact fun h => absurd rfl h

/-- **The bound with the honesty of clients discharged**: as `splitGapKS_le_of_share`, with the
invariant `JLog ∧ J`. `JLog` (every logged transcript carries a generated server share) holds
initially and is kept (`jLog_frame`, `kAdv_jlog`); a fresh client with an uncorrupted peer
accepts only a transcript its peer signed (`kCliRecv_check`), and the injectivity of the
transcripts gives that its server share is generated. -/
theorem splitGapKS_le_of_log (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (J : KRSt W Tr VK SK Sec × (ksCopy (sodhOf G π0)).State →
      KSimSt (sodhOf G π0) VK SK Sig × St (TKey Sec) → Prop)
    (hJ0 : J (kInit, (ksCopy (sodhOf G π0)).init) (simInitW A (sodhOf G π0)))
    (hJframe : ∀ σ y (e : TOEv W Tr Sig Sec), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 →
      TLog G π0 σ.2.2.2 → DhDisj G π0 σ.2 → JEph G π0 σ → JSrv G π0 σ y → JLog A G π0 σ → J σ y →
      (∀ sid pid Y sg sf, e ≠ .inr (.cliRecv sid pid Y sg sf)) →
      (∀ sid pid cfin, e ≠ .inr (.srvFin sid pid cfin)) →
      ∀ x, x ∈ (OstOver A (sodhOf G π0).F.a0 (ksCopy (sodhOf G π0)) true () σ e).support →
        ∀ z, z ∈ (simOrc A (sodhOf G π0) y e).support → ¬ CollKS2 A G π0 y e z →
        KCore G π0 x.2 z.2 → J x.2 z.2)
    (hJExp : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 →
      TLog G π0 σ.2.2.2 → DhDisj G π0 σ.2 → JEph G π0 σ → JSrv G π0 σ y → JLog A G π0 σ → J σ y →
      DelivEv e x → (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) kf y x q) ∨
          J (r.1.1, r.2) (delivNext (sodhOf G π0) kf y x q).2)
    (hJFresh : ∀ σ y (e : TEv W Tr Sig Sec) (x : Inst), KRel A G π0 σ y →
      NoOrphan A (sodhOf G π0) (sodhOf G π0).F.a0 σ → FInv (sodhOf G π0) σ.2.2.2 →
      TLog G π0 σ.2.2.2 → DhDisj G π0 σ.2 → JEph G π0 σ → JSrv G π0 σ y → JLog A G π0 σ → J σ y →
      DelivEv e x → ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q, r ∈ (OracleAdv.run (ovTop (sodhOf G π0) (pOf w))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true σ.1 e).toAdv A) σ.2).support →
        q ∈ (OracleAdv.run (ovTop (sodhOf G π0) (fun _ => none))
          ((kAdv (Hs := Hs) A (sodhOf G π0).F.a0 true y.1.1 e).toAdv A) y.1.2.1.2).support →
        StEq (eraseSt r.1.1) (eraseSt q.1.1) → r.1.2 = q.1.2 → TRT (sodhOf G π0) r.2 q.2 →
        CollKS2 A G π0 y (.inr e) (delivNext (sodhOf G π0) w y x q) ∨
          J (r.1.1, r.2) (delivNext (sodhOf G π0) w y x q).2)
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds := by
  have hu' : ∀ v, v ∈ (sodhOf G π0).u.support := fun v => by rw [hu]; simp
  refine splitGapKS_le_of_share A G π0 hT hu (fun σ y => JLog A G π0 σ ∧ J σ y)
    ⟨jLog_init A G π0, hJ0⟩
    (fun σ y e hR hJn hF hT' hD hE hS hJ hcl hf x hx z hz hc hk =>
      ⟨jLog_frame A G π0 σ e hJ.1 x hx,
        hJframe σ y e hR hJn hF hT' hD hE hS hJ.1 hJ.2 hcl hf x hx z hz hc hk⟩)
    (fun σ y e x hR hJn hF hT' hD hE hS hJ he hx w kf r q hr hq hs ho hg =>
      (hJExp σ y e x hR hJn hF hT' hD hE hS hJ.1 hJ.2 he hx w kf r q hr hq hs ho hg).imp id
        fun hj => ⟨kAdv_jlog A G π0 _ σ.1 σ.2 e hJ.1 r
          (run_ovTop_pOf_support (sodhOf G π0) hu' w _ σ.2 hr), hj⟩)
    (fun σ y e x hR hJn hF hT' hD hE hS hJ he hx w r q hr hq hs ho hg =>
      (hJFresh σ y e x hR hJn hF hT' hD hE hS hJ.1 hJ.2 he hx w r q hr hq hs ho hg).imp id
        fun hj => ⟨kAdv_jlog A G π0 _ σ.1 σ.2 e hJ.1 r
          (run_ovTop_pOf_support (sodhOf G π0) hu' w _ σ.2 hr), hj⟩)
    (fun σ y x Y sg sf hR hJn hF hT' hD hE hS hJ hx w r hr h0 d hd hP rx hrx hi => ?_) Z
  have hr' := run_ovTop_pOf_support (sodhOf G π0) hu' w _ σ.2 hr
  have ho := support_run_toAdv A ((ksCopy (sodhOf G π0)).oracle ()) _ _
    (kCliRecv_check A (sodhOf G π0).F.a0 σ.1 x Y sg sf) σ.2 r hr'
  obtain ⟨rr, p, vk, hrr, hp, hcm⟩ := ho (by rw [hd, h0]; simp)
  have hrecs := hR.hs.recs x
  have hcor : y.1.1.st.corrupt = σ.1.st.corrupt := hR.hs.corrupt
  rcases hy : y.1.1.st.recs x with _ | ry
  · simp [eraseSt, eraseT, hrr, hy, RecEq] at hrecs
  have hpeer : ry.peer = rr.peer := by
    simp only [eraseSt, eraseT, hrr, hy, Option.map_some, RecEq] at hrecs
    exact hrecs.1
  have hnc : σ.1.st.corrupt rr.peer ≠ true := fun h =>
    hx ⟨ry, hy, Or.inr (Or.inl (by rw [hcor, hpeer]; exact h))⟩
  have hmem : A.trCert (A.tr1 x.1 x.2 rr.peer p.2 Y) vk ∈ σ.1.log rr.peer := by
    rcases hcm with h | h
    · exact absurd h hnc
    · exact h
  obtain ⟨sid, c, X', Y', vk', heq, hY'⟩ := hJ.1 rr.peer _ hmem
  obtain ⟨htr, -⟩ := hT.2.1 _ _ _ _ heq
  obtain ⟨-, -, -, -, hYY⟩ := hT.1 _ _ _ _ _ _ _ _ _ _ htr
  rw [hYY]
  exact hY'

end LogBound


section KeyBound

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {Sc : Type} [Field Sc] [Fintype Sc] [Nonempty Sc] (G : DHGroup Sc W)
  (π0 : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The split gap of the handshake over the Diffie-Hellman key schedule** is at most
`tlsCollBound2 Sc n = 2n²/|Sc|` for an environment of `n` rounds, when the transcripts are
injective and the table values are uniform: `splitGapKS_le_of_log` with the invariant that
always holds. -/
theorem splitGapKS_le_tls (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    splitGapKS A (sodhOf G π0) Z ≤ tlsCollBound2 Sc Z.input.rounds :=
  splitGapKS_le_of_log A G π0 hT hu (fun _ _ => True) trivial
    (by intros; trivial) (by intros; exact Or.inr trivial) (by intros; exact Or.inr trivial) Z

/-- **The TLS 1.3 handshake over the Diffie-Hellman key schedule realizes `F_AKEImp … srvImp`
behind `tlsSimKS`**, with no hypothesis on the split gap. Ideal functionality:
`F_AKEImp (SPComp.sample (TKey Sec)) srvImp true`. Real world: `tlsRealKS A (sodhOf G π0)`.
For every environment `Z` the distance is at most `ksBound` of the reduction of `Z` against the
handshake, plus `sigGapKS`, plus `tlsKSVertBound2`, when the transcripts are injective, the
table values are uniform and the six traffic and resumption names are outputs. -/
theorem tlsKS_realizesSim_sodh (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (hO : ∀ n ∈ ([.CHT, .SHT, .CAT, .SAT, .EAM, .RM] : List KSName), (sodhOf G π0).O n = true) :
    RealizesSim (tlsRealKS A (sodhOf G π0)) (F_AKEImp (SPComp.sample (TKey Sec)) srvImp true)
      (tlsSimKS A (sodhOf G π0))
      (fun _ Z => ksBound (tlsInst (sodhOf G π0))
          ((hsKS (Hs := Hs) A (sodhOf G π0).F.a0 false).reduction Z) +
        (sigGapKS A (sodhOf G π0) Z + tlsKSVertBound2 A (sodhOf G π0) Sc Z)) :=
  tlsKS_realizesSim_of_splitGap2 A (sodhOf G π0) hO fun _ Z => splitGapKS_le_tls A G π0 hT hu Z

/-- **The end-to-end bound with the hit term at the expand functions**: `tlsKS_realizesSim_sodh`
at `tlsKSVertBoundPre`, for output names that are expanded names and a query bound `q` of the
hop reduction. -/
theorem tlsKS_realizesSim_sodh_pre (hT : TLSSquareGDH.TrInj A.toTrOps)
    (hu : (sodhOf G π0).u = PMF.uniformFintype Sec)
    (hO : ∀ n ∈ ([.CHT, .SHT, .CAT, .SAT, .EAM, .RM] : List KSName), (sodhOf G π0).O n = true)
    (hOx : ∀ n, (sodhOf G π0).O n = true → (tlsInst (sodhOf G π0)).G.isXpd n = true)
    (q : (ζ : Type) → Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ → ℕ)
    (hq : ∀ (ζ : Type) (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ),
      (hopRed (tlsInst (sodhOf G π0)) noN
        ((hsKS (Hs := Hs) A (sodhOf G π0).F.a0 true).reduction Z)).IsQueryBound (q ζ Z)) :
    RealizesSim (tlsRealKS A (sodhOf G π0)) (F_AKEImp (SPComp.sample (TKey Sec)) srvImp true)
      (tlsSimKS A (sodhOf G π0))
      (fun _ Z => ksBound (tlsInst (sodhOf G π0))
          ((hsKS (Hs := Hs) A (sodhOf G π0).F.a0 false).reduction Z) +
        (sigGapKS A (sodhOf G π0) Z + tlsKSVertBoundPre A (sodhOf G π0) Sc q Z)) :=
  tlsKS_realizesSim_of_splitGap_pre A (sodhOf G π0) hO hOx q hq fun _ Z =>
    splitGapKS_le_tls A G π0 hT hu Z

end KeyBound

end CatCrypt.Crypto.AKE.TLSSquareKSVert

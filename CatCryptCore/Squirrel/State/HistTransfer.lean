/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.Fresh

/-!
# Transfer of history formulas across an equivalence

A monitor of a system is a state that an observer updates from each event and output; the system
with the monitor outputs, beside its output, a bit of the monitor's state. An environment that runs
the monitor itself sees the same view, so a realization of two systems is a realization of the
systems with the monitor, at the environment that runs it.

The history of a protocol with cells is such a monitor: its entries are the events whose instance
was enabled, with the `exec` value and the output the system returned, and enabledness depends on
the dependencies and the history only. A local formula over the history that reads no name, such
as a correspondence between executed instances, is therefore observable: it holds in `P` with
error `δ + ε` when it holds in `Q` with `δ`, `P` and `Q` have the same dependencies and are
equivalent with bound `ε`, the bound taken at the environment that rebuilds the history.

## Main results

* `withMon`, `monStrat`, `monEnv` — the system with a monitor, and the strategy and the
  environment that run the monitor beside a strategy of the system with the monitor.
* `view_withMon`, `Indist.withMon` — the view of the system with a monitor is that of the
  system at the strategy that runs the monitor, and a realization carries over to the systems
  with the monitor.
* `histUpd`, `histBad`, `histEnv` — the history as a monitor, the bad bit of a formula over it,
  and the environment that rebuilds the history and keeps the bad flag.
* `SqProtoS.stepKS_histUpd`, `SqProtoS.view_withBad_hist` — the history after a step is the
  monitor's update at the output, and the system of the steps `stepKS` at a valuation exposing the
  bad bit of a formula that reads no name has the view of that system with the history monitor.
* `SqProtoS.prBad_stepSys_hist`, `SqProtoS.prBad_sysS_hist` — the bad event of a formula that
  reads no name, at a valuation and in the system of the package, is the acceptance probability of
  the environment `histEnv`.
* `SqHoldsHS.of_equiv` — transfer of a formula that reads no name across
  `Indist P.sysS Q.sysS`.
* `SqHoldsHS.forall`, `SqHoldsHS.and` — union bound over a finite family of formulas, and the
  conjunction of two formulas, with the sum of the errors.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

section Monitor

variable {τ υ ζ μ E O : Type}

/-- The system `S` with the monitor of initial state `m₀`, update `upd` from an event and an
output, and bit `b`: it outputs, beside its output, the bit of the updated monitor. -/
noncomputable def withMon (S : Sys τ E O) (m₀ : μ) (upd : μ → E → O → μ) (b : μ → Bool) :
    Sys (τ × μ) E (O × Bool) where
  init := (S.init, m₀)
  step tm e := SPComp.map (fun p => ((p.1, upd tm.2 e p.2), (p.2, b (upd tm.2 e p.2))))
    (S.step tm.1 e)

/-- The strategy `W` of the system with a monitor, run against the system without it: the
strategy keeps the monitor and the update of the pending event, and passes the bit of the
updated monitor to `W` with each output. -/
noncomputable def monStrat (W : Strat ζ E (O × Bool)) (m₀ : μ) (upd : μ → E → O → μ)
    (b : μ → Bool) : Strat (ζ × μ × (O → μ)) E O where
  rounds := W.rounds
  init := (W.init, m₀, fun _ => m₀)
  next zm := SPComp.map (fun a => ((a.1, zm.2.1, upd zm.2.1 a.2), a.2)) (W.next zm.1)
  obs zm o := SPComp.map (fun z => (z, zm.2.2 o, zm.2.2)) (W.obs zm.1 (o, b (zm.2.2 o)))
  next_noFail _ :=
    CatCrypt.Crypto.Assumptions.SPComp.bind_noFail (W.next_noFail _) fun _ =>
      SPComp.pure_noFail _
  obs_noFail _ _ :=
    CatCrypt.Crypto.Assumptions.SPComp.bind_noFail (W.obs_noFail _ _) fun _ =>
      SPComp.pure_noFail _

/-- The environment `W` of the system with a monitor, with the strategy `monStrat`: the same heap
and the distinguisher of `W` on its own state. -/
noncomputable def monEnv (W : Env (Strat ζ E (O × Bool)) ζ) (m₀ : μ) (upd : μ → E → O → μ)
    (b : μ → Bool) : Env (Strat (ζ × μ × (O → μ)) E O) (ζ × μ × (O → μ)) where
  input := monStrat W.input m₀ upd b
  heap := W.heap
  dist z := W.dist z.1

/-- The run against the system with a monitor is the run against the system with the strategy
that runs the monitor. -/
theorem loop_withMon (S : Sys τ E O) (m₀ : μ) (upd : μ → E → O → μ) (b : μ → Bool)
    (W : Strat ζ E (O × Bool)) {β : Type} :
    ∀ (n : ℕ) (z : ζ) (t : τ) (m : μ) (k : O → μ) (K : ζ → SPComp β),
      SPComp.bind (loop (withMon S m₀ upd b) (fun _ => false) W n (z, (t, m), false))
          (fun c => K c.1) =
        SPComp.bind (loop S (fun _ => false) (monStrat W m₀ upd b) n ((z, m, k), t, false))
          (fun c => K c.1.1) := by
  intro n
  induction n with
  | zero => intro z t m k K; simp [loop, SPComp.pure_bind]
  | succ n ih =>
    intro z t m k K
    have hs : ∀ tm e, (withMon S m₀ upd b).step tm e =
        SPComp.map (fun p => ((p.1, upd tm.2 e p.2), (p.2, b (upd tm.2 e p.2))))
          (S.step tm.1 e) := fun _ _ => rfl
    have hn : ∀ zm, (monStrat W m₀ upd b).next zm =
        SPComp.map (fun a => ((a.1, zm.2.1, upd zm.2.1 a.2), a.2)) (W.next zm.1) := fun _ => rfl
    have ho : ∀ zm o, (monStrat W m₀ upd b).obs zm o =
        SPComp.map (fun z => (z, zm.2.2 o, zm.2.2)) (W.obs zm.1 (o, b (zm.2.2 o))) :=
      fun _ _ => rfl
    simp only [loop, hs, hn, ho, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, Bool.or_false]
    congr 1; funext a; congr 1; funext p; congr 1; funext z'
    exact ih _ _ _ _ _

/-- **The view with a monitor.** The view of the system with a monitor is the view of the system
at the strategy that runs the monitor, read on the strategy's own state. -/
theorem view_withMon (S : Sys τ E O) (m₀ : μ) (upd : μ → E → O → μ) (b : μ → Bool)
    (W : Strat ζ E (O × Bool)) :
    view (withMon S m₀ upd b) W = SPComp.map Prod.fst (view S (monStrat W m₀ upd b)) := by
  unfold view run
  have h := loop_withMon S m₀ upd b W W.rounds W.init S.init m₀ (fun _ => m₀)
    (fun z => SPComp.pure z)
  simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  exact h

/-- **A realization with a monitor.** If `S` realizes `T` with bound `ε`, the systems with the
same monitor realize each other with the bound of `ε` at the environment that runs the
monitor. -/
theorem Indist.withMon {S : Sys τ E O} {T : Sys υ E O}
    {ε : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞} (h : Indist S T ε) (m₀ : μ)
    (upd : μ → E → O → μ) (b : μ → Bool) :
    Indist (withMon S m₀ upd b) (withMon T m₀ upd b) fun _ W => ε _ (monEnv W m₀ upd b) := by
  intro ζ W
  have hW := h _ (monEnv W m₀ upd b)
  unfold Env.gap at hW ⊢
  rw [view_withMon, view_withMon]
  simpa [monEnv, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind] using hW

end Monitor

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

open Classical in
/-- The history as a monitor at the dependencies `dep`: an event whose instance is enabled
appends the entry of its event with the `exec` value and the output of the system. -/
noncomputable def histUpd (dep : (a : A.Act) → A.Ix a → (b : A.Act) → A.Ix b → Bool)
    (h : SqHist F A) (e : SqEv F A) (o : SqOut F) : SqHist F A :=
  if (⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) ∉ h.map Entry.key ∧
      ∀ b j, dep e.act e.ix b j = true → (⟨b, j⟩ : (a : A.Act) × A.Ix a) ∈ h.map Entry.key then
    ⟨e.act, e.ix, e.inp, o.1, o.2⟩ :: h
  else h

/-- The bad bit of a local formula `φ` that reads no name: some entry of the history falsifies
`φ` with the history before it. -/
noncomputable def histBad (φ : SqHist F A → Entry A (SqMsg F) → Bool) (h : SqHist F A) : Bool :=
  h.any fun x => !φ (histBefore h x) x

/-- **The environment that rebuilds the history.** The environment `Z` that also keeps the
history, rebuilt from its events and the outputs at the dependencies `dep`, and the flag of the
formula `φ` over it, and outputs the flag. -/
noncomputable def histEnv (dep : (a : A.Act) → A.Ix a → (b : A.Act) → A.Ix b → Bool)
    (φ : SqHist F A → Entry A (SqMsg F) → Bool) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    Env (Strat ((ζ × Bool) × SqHist F A × (SqOut F → SqHist F A)) (SqEv F A) (SqOut F))
      ((ζ × Bool) × SqHist F A × (SqOut F → SqHist F A)) :=
  monEnv (flagEnv Z false) [] (histUpd dep) (histBad φ)

namespace SqProtoS

/-- The history after a step is the update of the history monitor at the output of the step. -/
theorem stepKS_histUpd (P : SqProtoS N F A C) (ν : NameVal N) (h : SqHist F A)
    (w : SqStore F C) (e : SqEv F A) :
    histUpd P.dep h e (P.stepKS ν (h, w) e).2 = (P.stepKS ν (h, w) e).1.1 := by
  unfold stepKS histUpd
  by_cases hE : P.Enabled h e.act e.ix
  · have hE' := hE
    simp only [Enabled] at hE'
    simp [hE, hE']
    grind
  · have hE' := hE
    simp only [Enabled] at hE'
    simp [hE]
    grind

/-- **The bad bit of a formula that reads no name is observable.** At every valuation `ν`, the
system of the steps `stepKS` of `P` that outputs the bad bit of a local formula `φ` reading no name
has the view of that system with the history monitor. -/
theorem view_withBad_hist (P : SqProtoS N F A C) (φ : SqHist F A → Entry A (SqMsg F) → Bool)
    (ν : NameVal N) {ζ : Type} (W : Strat ζ (SqEv F A) (SqOut F × Bool)) :
    view (withBad (P.stepSys ν) fun t => locBadH (fun _ => φ) (some ν, t.1)) W =
      view (withMon (P.stepSys ν) [] (histUpd P.dep) (histBad φ)) W := by
  refine view_eq_of_stepMap _ _ (fun t => (t, t.1)) rfl ?_ W
  rintro ⟨h, w⟩ e
  simp only [withBad, withMon, P.stepSys_step, SPComp.map_pure]
  simp [stepKS_histUpd, locBadH, histBad]

/-- At every valuation `ν`, the bad event of a local formula `φ` reading no name along the run of
the steps `stepKS` of `P` is the acceptance probability of the environment `histEnv` that
rebuilds the history. -/
theorem prBad_stepSys_hist (P : SqProtoS N F A C) (φ : SqHist F A → Entry A (SqMsg F) → Bool)
    (ν : NameVal N) {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad (P.stepSys ν) (fun t => locBadH (fun _ => φ) (some ν, t.1)) Z =
      prTrue (SPComp.bind (view (P.stepSys ν) (histEnv P.dep φ Z).input)
        (histEnv P.dep φ Z).dist) Z.heap := by
  rw [prBad_eq_flagEnv _ _ rfl, P.view_withBad_hist φ ν, view_withMon]
  simp only [histEnv, monEnv, flagEnv, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

/-- The bad event of a local formula `φ` reading no name along the run of the system of `P`, read
at the Squirrel states of the configurations, is the acceptance probability of the environment
`histEnv` that rebuilds the history. -/
theorem prBad_sysS_hist (P : SqProtoS N F A C) (φ : SqHist F A → Entry A (SqMsg F) → Bool)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad P.sysS (fun c => locBadH (fun _ => φ) ((P.absS c).1, (P.absS c).2.1)) Z =
      prTrue (SPComp.bind (view P.sysS (histEnv P.dep φ Z).input) (histEnv P.dep φ Z).dist)
        Z.heap := by
  rw [P.prBad_sysS_eq (fun s => locBadH (fun _ => φ) (s.1, s.2.1))
    (fun o => by cases o <;> rfl) Z]
  have hv : view P.sysS (histEnv P.dep φ Z).input = SPComp.bind (SPComp.sample (NameVal N))
      fun ν => view (P.stepSys ν) (histEnv P.dep φ Z).input := by
    rw [P.view_sysS]
    exact congrArg (SPComp.bind _) (funext fun ν => P.view_keyedS_stepSys ν _)
  rw [hv, SPComp.bind_assoc, prTrue_bind_sample]
  exact Finset.sum_congr rfl fun ν _ => by rw [P.prBad_stepSys_hist φ ν Z]

end SqProtoS

/-- **Transfer of a formula that reads no name.** Let `P` and `Q` have the same dependencies and
be equivalent with bound `ε`, and let the local formula `φ`, which reads the history only, hold
in `Q` with error `δ`. Then `φ` holds in `P` with error `δ` plus the bound `ε` at the environment
`histEnv` that rebuilds the history. -/
theorem SqHoldsHS.of_equiv {C' : CellSig} {P : SqProtoS N F A C} {Q : SqProtoS N F A C'}
    (hd : P.dep = Q.dep) (φ : SqHist F A → Entry A (SqMsg F) → Bool) {δ ε : SqBound F A}
    (hQ : SqHoldsHS Q (fun _ => φ) δ) (h : Indist P.sysS Q.sysS ε) :
    SqHoldsHS P (fun _ => φ) fun ζ Z => δ ζ Z + ε _ (histEnv P.dep φ Z) := by
  intro ζ Z
  have hg : absDiff
      (prTrue (SPComp.bind (view P.sysS (histEnv P.dep φ Z).input) (histEnv P.dep φ Z).dist)
        Z.heap)
      (prTrue (SPComp.bind (view Q.sysS (histEnv P.dep φ Z).input) (histEnv P.dep φ Z).dist)
        Z.heap) ≤ ε _ (histEnv P.dep φ Z) := h _ (histEnv P.dep φ Z)
  have hQ' := Q.prBad_sysS_hist φ Z
  rw [← hd] at hQ'
  have hP' := P.prBad_sysS_hist φ Z
  have hδ := hQ ζ Z
  rw [hP']
  rw [← hQ'] at hg
  exact (le_add_of_absDiff_le hg).trans (add_le_add hδ le_rfl)

/-- **Union bound for a universally quantified local formula over the history, with cells**:
`∀ j ∈ J, φ j` holds with the sum of the errors of the `φ j`. -/
theorem SqHoldsHS.forall {ι : Type} {P : SqProtoS N F A C} (J : Finset ι)
    {φ : ι → NameVal N → SqHist F A → Entry A (SqMsg F) → Bool} {δ : ι → SqBound F A}
    (h : ∀ j ∈ J, SqHoldsHS P (φ j) (δ j)) :
    SqHoldsHS P (fun ν pre x => decide (∀ j ∈ J, φ j ν pre x = true))
      fun ζ Z => ∑ j ∈ J, δ j ζ Z := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro ζ Z
    have hb : locBadH (F := F) (A := A)
        (fun ν pre x => decide (∀ j ∈ (∅ : Finset ι), φ j ν pre x = true)) =
          fun _ => false := by
      funext s; rcases s with ⟨_ | ν, hs⟩ <;> simp [locBadH]
    simp only [hb, prBad_false]
    exact zero_le
  | insert j J hj ih =>
    intro ζ Z
    simp only [Finset.sum_insert hj]
    have ih' := ih fun j' hj' => h j' (Finset.mem_insert_of_mem hj')
    refine le_trans (prBad_mono _ (bad' := fun c =>
      locBadH (φ j) ((P.absS c).1, (P.absS c).2.1) ||
      locBadH (fun ν pre x => decide (∀ j ∈ J, φ j ν pre x = true))
        ((P.absS c).1, (P.absS c).2.1)) (fun c hs => ?_) Z) ?_
    · generalize ((P.absS c).1, (P.absS c).2.1) = s at hs ⊢
      rcases s with ⟨_ | ν, hs'⟩
      · simp [locBadH] at hs
      · simp only [locBadH, List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          Bool.or_eq_true, decide_eq_false_iff_not, Finset.mem_insert] at hs ⊢
        obtain ⟨x, hx, hn⟩ := hs
        by_cases hjx : φ j ν (histBefore hs' x) x = true
        · refine Or.inr ⟨x, hx, fun hall => hn fun j' hj' => ?_⟩
          rcases hj' with rfl | hj'
          · exact hjx
          · exact hall j' hj'
        · exact Or.inl ⟨x, hx, by simpa using hjx⟩
    · exact le_trans (prBad_or_le _ _ _ Z)
        (add_le_add (h j (Finset.mem_insert_self _ _) ζ Z) (ih' ζ Z))

/-- **Conjunction of two local formulas over the history, with cells**: `φ ∧ ψ` holds with the
sum of the errors. -/
theorem SqHoldsHS.and {P : SqProtoS N F A C}
    {φ ψ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool} {δ ε : SqBound F A}
    (hφ : SqHoldsHS P φ δ) (hψ : SqHoldsHS P ψ ε) :
    SqHoldsHS P (fun ν pre x => φ ν pre x && ψ ν pre x) fun ζ Z => δ ζ Z + ε ζ Z := by
  intro ζ Z
  refine le_trans (prBad_mono _ (bad' := fun c =>
    locBadH φ ((P.absS c).1, (P.absS c).2.1) ||
    locBadH ψ ((P.absS c).1, (P.absS c).2.1)) (fun c hs => ?_) Z) ?_
  · generalize ((P.absS c).1, (P.absS c).2.1) = s at hs ⊢
    rcases s with ⟨_ | ν, hs'⟩
    · simp [locBadH] at hs
    · simp only [locBadH, List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        Bool.or_eq_true, Bool.and_eq_false_iff] at hs ⊢
      obtain ⟨x, hx, hn⟩ := hs
      rcases hn with hn | hn
      · exact Or.inl ⟨x, hx, hn⟩
      · exact Or.inr ⟨x, hx, hn⟩
  · exact le_trans (prBad_or_le _ _ _ Z) (add_le_add (hφ ζ Z) (hψ ζ Z))

end CatCrypt.Crypto.SquirrelLogic

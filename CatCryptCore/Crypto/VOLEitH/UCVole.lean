/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.VOLEitH.UCBavc
public import CatCryptCore.Crypto.UCRealizesPure
public import CatCryptCore.Crypto.UCGlobal
public import CatCryptCore.Crypto.Assumptions.OWF

/-!
# An index-first `F_VOLE` from the GGM tree of FAEST v3

The VOLE functionality of FAEST for one tree of depth `d` (`GgmTreeV3`), an honest prover, a
public transcript and a verifier that draws its index `Δ` uniformly. The prover's leaf seeds
`sd_i` are expanded to leaf strings `cv sd_i` in a `K`-module `M` (`ConvertToVOLE`), and
the prover outputs `u = ∑ cv sd_i` and `V = ∑ e i • cv sd_i`. The verifier's value
`Q = ∑_{i ≠ Δ} (e Δ - e i) • cv sd_i` is computed from the opened seeds, and
`V = e Δ • u - Q` (`UCBavc.vole_correlation`).

## Main definitions

* `uOf`, `vOf`, `qOf`: the VOLE values of a vector of leaf seeds.
* `voleOut`, `voleReal`: the protocol, the GGM tree of `UCBavc.lateSys` with the prover's
  seeds converted to `(u, V)`.
* `fvole`: the functionality. It draws `Δ` and gives it to the simulator, takes `Q` from the
  simulator, draws `u` uniformly and gives `(u, e Δ • u - Q)` to the prover.
* `voleSim`: the linear simulator, a multi-call hybrid over `fvole`; it samples the simulated
  tree `GgmTreeV3.ideal` at `Δ` and computes `Q` from its opened seeds.
* `voleHyb`: the hybrid, `bavcSim` running with `UCBavc.fbavc` with the seeds converted.
* `cvRed`: the reduction to the PRG `cv`; on the challenge `y` it runs the environment on the
  transcript with `u = y + ∑_{i ≠ α} cv sd_i` over the simulated tree.
* `voleBound`: the bound, the hiding gap of `F_BAVC` at the reduced environment plus the PRG
  advantage of `cvRed`.

## Main results

* `vOf_eq`: the VOLE relation `V = e Δ • u - Q` of the prover's outputs; `qOf_update`,
  `uOf_update`: the values with the seed at the hidden index replaced.
* `fvole_isPure`, `fvole_idleAt`: the functionality is heap-independent and idle at `idle`.
* `voleSim_opaque`: the linear simulator is opaque.
* `view_voleHyb`, `view_voleSim`: the hybrid and the simulator with `fvole` are the
  protocol on the draws `smpHyb` and `smpSim`; `smpHyb_eq`, `smpSim_eq` write both as
  `smpOf` of the PRG games.
* `voleReal_realizes_hyb`: the protocol realizes the hybrid, with the hiding gap of
  `UCBavc.bavc_realizes_fbavc` at the reduced environment.
* `hyb_realizes_voleSim`: the hybrid realizes `voleSim` with `fvole`, with the PRG advantage
  of `cvRed`.
* `vole_realizes_fvole`, `vole_realizesSim_fvole`, `vole_realizesSimPure_fvole`: the protocol
  realizes `F_VOLE` behind `voleSim` with bound `voleBound`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FAEST.UCVole

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.NonUniform
open CatCrypt.Crypto.UCTransparent (Sys Strat Realizes MultiHybrid view adv)
open CatCrypt.Crypto.UCConcrete (Env)
open CatCrypt.Crypto.FAEST.GgmTreeV3 CatCrypt.Crypto.FAEST.UCBavc
open CatCrypt.Crypto.Assumptions (PRGDef PRG_Advantage prg_real prg_ideal)
open scoped ENNReal

section Vole

variable (P : GgmPrg) {C : Type} (com : P.Sd × P.X1 → C) (iv : P.Iv) (d : ℕ)
  {K M : Type} [Field K] [AddCommGroup M] [Module K M] [Fintype M] [Nonempty M]
  (e : Idx d → K) (cv : P.Sd → M)

/-! ## The VOLE values -/

/-- The prover's value `u = ∑ cv m_i`. -/
def uOf (m : Idx d → P.Sd) : M := ∑ i, cv (m i)

/-- The prover's value `V = ∑ e i • cv m_i`. -/
def vOf (m : Idx d → P.Sd) : M := ∑ i, e i • cv (m i)

/-- The verifier's value `Q = ∑_{i ≠ Δ} (e Δ - e i) • cv m_i`, which reads only the opened
seeds. -/
def qOf (Δ : Idx d) (m : Idx d → P.Sd) : M := ∑ i ∈ Finset.univ.erase Δ, (e Δ - e i) • cv (m i)

/-- The sum of the leaf strings outside the hidden index `Δ`. -/
def restOf (Δ : Idx d) (m : Idx d → P.Sd) : M := ∑ i ∈ Finset.univ.erase Δ, cv (m i)

omit [Fintype M] [Nonempty M] in
/-- **The VOLE relation** of the prover's outputs: `V = e Δ • u - Q`. -/
theorem vOf_eq (Δ : Idx d) (m : Idx d → P.Sd) :
    vOf P d e cv m = e Δ • uOf P d cv m - qOf P d e cv Δ m := by
  rw [qOf, vole_correlation e Δ (fun i => cv (m i)), uOf, vOf]
  abel

omit [Fintype M] [Nonempty M] in
/-- `Q` does not read the seed at the hidden index. -/
theorem qOf_update (Δ : Idx d) (m : Idx d → P.Sd) (x : P.Sd) :
    qOf P d e cv Δ (Function.update m Δ x) = qOf P d e cv Δ m := by
  unfold qOf
  refine Finset.sum_congr rfl fun i hi => ?_
  grind [Function.update_of_ne]

omit [Fintype M] [Nonempty M] in
/-- `u` with the seed `x` at the hidden index. -/
theorem uOf_update (Δ : Idx d) (m : Idx d → P.Sd) (x : P.Sd) :
    uOf P d cv (Function.update m Δ x) = cv x + restOf P d cv Δ m := by
  unfold uOf restOf
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Δ), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  grind [Function.update_of_ne]

/-! ## The protocol and the functionality -/

/-- The outputs: at a commitment the leaf commitments and the prover's `(u, V)`, at an opening
the hidden index and the co-path seeds. -/
abbrev VPub (P : GgmPrg) (C M : Type) (d : ℕ) : Type :=
  Option ((Idx d → C) × (M × M)) ⊕ Option (Idx d × (Fin d → P.Seed))

/-- The conversion of an output of the commitment protocol: the prover's seeds go to `(u, V)`. -/
def voleOut : Pub P C d → VPub P C M d
  | .inl o => .inl (o.map fun z => (z.1, (uOf P d cv z.2, vOf P d e cv z.2)))
  | .inr o => .inr o

/-- **The VOLE protocol**: the GGM tree of `lateSys` with the prover's seeds converted. -/
noncomputable def voleReal : Sys (Option (P.Seed × Option (Idx d))) Ev (VPub P C M d) :=
  (lateSys P com iv d).mapPorts id (voleOut P d e cv)

/-- The events of the VOLE functionality. -/
inductive VEv (M : Type) where
  /-- Draw the index `Δ` and give it to the simulator. -/
  | draw
  /-- The verifier's value `Q`, from the simulator. -/
  | give (q : M)
  /-- Open. -/
  | opn
  /-- No action; the answer is empty in every state. -/
  | idle

/-- The answers of the VOLE functionality: the index, or the prover's `(u, V)`. -/
abbrev VOut (d : ℕ) (M : Type) : Type := Option (Idx d) ⊕ Option (M × M)

variable (M) in
/-- **The index-first VOLE functionality.** It draws the index `Δ` at the commitment and gives
it to the simulator, takes `Q` from the simulator, draws `u` uniformly and gives
`(u, e Δ • u - Q)` to the prover. At the opening it gives `Δ`. -/
noncomputable def fvole : Sys (Option (Idx d) × Option (M × M)) (VEv M) (VOut d M) where
  init := (none, none)
  step := fun s ev => match s, ev with
    | (none, _), .draw => (SPComp.sample (Idx d)).bind fun Δ =>
        SPComp.pure ((some Δ, none), .inl (some Δ))
    | (some Δ, w), .draw => SPComp.pure ((some Δ, w), .inl none)
    | (some Δ, none), .give q => (SPComp.sample M).bind fun u =>
        SPComp.pure ((some Δ, some (u, e Δ • u - q)), .inr (some (u, e Δ • u - q)))
    | s, .give _ => SPComp.pure (s, .inr none)
    | (some Δ, some w), .opn => SPComp.pure ((some Δ, some w), .inl (some Δ))
    | s, .opn => SPComp.pure (s, .inl none)
    | s, .idle => SPComp.pure (s, .inl none)

variable (M) in
/-- Every step of the VOLE functionality is heap-independent. -/
theorem fvole_isPure (t : Option (Idx d) × Option (M × M)) (ev : VEv M) :
    SPComp.IsPure ((fvole d M e).step t ev) := by
  rcases t with ⟨_ | Δ, _ | w⟩ <;> cases ev <;> simp only [fvole] <;>
    grind [SPComp.bind_isPure, SPComp.pure_isPure, SPComp.sample_isPure]

variable (M) in
/-- The event `idle` of the VOLE functionality leaves every state unchanged. -/
theorem fvole_idleAt : MultiHybrid.IdleAt (fvole d M e) .idle (.inl none) := by
  rintro ⟨_ | Δ, _ | w⟩ <;> rfl

/-- **The linear simulator.** At a commitment it asks for `Δ`, samples the simulated tree
`GgmTreeV3.ideal` at `Δ`, gives `Q` of its opened seeds to the functionality and outputs its
leaf commitments with the functionality's `(u, V)`. At an opening it outputs `Δ` and its
co-path seeds. It reads the index only. -/
noncomputable def voleSim :
    MultiHybrid (Option (Idx d × Out P d)) Ev (VPub P C M d) (VEv M) (VOut d M) where
  init := none
  fuel := 1
  start := fun s ev => match s, ev with
    | none, .commit => SPComp.pure (none, .inl .draw)
    | some s, .commit => SPComp.pure (some s, .inr (.inl none))
    | s, .opn => SPComp.pure (s, .inl .opn)
  resume := fun s o => match s, o with
    | none, .inl (some Δ) => (ideal P iv d 0 Δ).bind fun o =>
        SPComp.pure (some (Δ, o), .inl (.give (qOf P d e cv Δ fun p => (o.2 p).1)))
    | some s, .inl (some _) => SPComp.pure (some s, .inr (.inr (some (s.1, s.2.1))))
    | s, _ => SPComp.pure (s, .inr (.inr none))
  finish := fun s o => match s, o with
    | some s, .inr (some w) => SPComp.pure (some s, .inl (some (fun p => com (s.2.2 p), w)))
    | s, _ => SPComp.pure (s, .inl none)
  start_noFail s ev := by
    cases s <;> cases ev <;> grind [SPComp.pure_noFail]
  resume_noFail s o := by
    rcases s with _ | s <;> rcases o with (_ | Δ) | _ <;>
      grind [Assumptions.SPComp.bind_noFail, SPComp.pure_noFail, ideal_noFail]
  finish_noFail s o := by
    rcases s with _ | s <;> rcases o with _ | _ | w <;> grind [SPComp.pure_noFail]

/-! ## The simulator is opaque -/

/-- The public part of an output: the leaf commitments and the opening, without `(u, V)`. -/
def vPubOut : VPub P C M d → Option (Idx d → C) ⊕ Option (Idx d × (Fin d → P.Seed))
  | .inl o => .inl (o.map Prod.fst)
  | .inr o => .inr o

/-- The public part of an answer of the functionality: the index, and whether `(u, V)` was
given. -/
def vOutPub : VOut d M → Option (Idx d) ⊕ Bool
  | .inl a => .inl a
  | .inr w => .inr w.isSome

/-- The view of the protocol interface: every event is public, an output is public up to the
prover's `(u, V)`. -/
def vOuterView : UCTransparent.PubView Ev (VPub P C M d) :=
  UCTransparent.PubView.ofProj id (vPubOut P (C := C) (M := M) d)

variable (M) in
/-- The view of the interface of the VOLE functionality. -/
def vFuncView : UCTransparent.PubView (VEv M) (VOut d M) :=
  UCTransparent.PubView.ofProj id (vOutPub d (M := M))

omit [Fintype M] [Nonempty M] in
/-- **The linear simulator is opaque**: its commitments, openings and the events it sends to the
functionality depend on the answers of the functionality only through `Δ`; the prover's
`(u, V)` reaches only the corresponding part of its outputs. -/
theorem voleSim_opaque :
    (voleSim P com iv d e cv).Opaque (vOuterView P (C := C) (M := M) d) (vFuncView d M) := by
  refine ⟨Eq, rfl, ?_, ?_, ?_⟩
  · rintro s _ ev _ rfl rfl
    exact rHoare_self _ _ fun r => ⟨rfl, by rcases r with ⟨_, _ | _⟩ <;> rfl⟩
  · rintro s _ o o' rfl ho
    rcases o with a | w <;> rcases o' with a' | w'
    · have : a = a' := by simpa [vFuncView, UCTransparent.PubView.ofProj, vOutPub] using ho
      subst this
      exact rHoare_self _ _ fun r => ⟨rfl, by rcases r with ⟨_, _ | _⟩ <;> rfl⟩
    · simp [vFuncView, UCTransparent.PubView.ofProj, vOutPub] at ho
    · simp [vFuncView, UCTransparent.PubView.ofProj, vOutPub] at ho
    · rcases s with _ | s <;> exact Relational.rHoare_ret fun _ _ hh => ⟨hh, rfl, rfl⟩
  · rintro s _ o o' rfl ho
    rcases o with a | w <;> rcases o' with a' | w'
    · rcases s with _ | s <;> exact Relational.rHoare_ret fun _ _ hh => ⟨hh, rfl, rfl⟩
    · simp [vFuncView, UCTransparent.PubView.ofProj, vOutPub] at ho
    · simp [vFuncView, UCTransparent.PubView.ofProj, vOutPub] at ho
    · have hs : w.isSome = w'.isSome := by
        simpa [vFuncView, UCTransparent.PubView.ofProj, vOutPub] using ho
      rcases s with _ | s <;> rcases w with _ | w <;> rcases w' with _ | w' <;>
        simp at hs <;> exact Relational.rHoare_ret fun _ _ hh => ⟨hh, rfl, rfl⟩

omit [Fintype M] [Nonempty M] in
/-- \`V\` with the seed \`x\` at the hidden index. -/
theorem vOf_update (Δ : Idx d) (m : Idx d → P.Sd) (x : P.Sd) :
    vOf P d e cv (Function.update m Δ x) =
      e Δ • (cv x + restOf P d cv Δ m) - qOf P d e cv Δ m := by
  rw [vOf_eq P d e cv Δ, qOf_update, uOf_update]

/-! ## The VOLE protocol on a fixed transcript -/

/-- The output of a commitment at the hidden index \`w.1\`, the tree output \`w.2.1\` and the
prover's value \`u = w.2.2\`: the leaf commitments and \`(u, e Δ • u - Q)\`. -/
def voleCommit (w : Idx d × Out P d × M) : (Idx d → C) × (M × M) :=
  (fun p => com (w.2.1.2 p), (w.2.2, e w.1 • w.2.2 - qOf P d e cv w.1 fun p => (w.2.1.2 p).1))

/-- The VOLE protocol at a fixed hidden index, tree output and prover's value \`u\`. -/
noncomputable def voleAt (w : Idx d × Out P d × M) : Sys Bool Ev (VPub P C M d) where
  init := false
  step := fun b ev => match b, ev with
    | false, .commit => SPComp.pure (true, .inl (some (voleCommit P com d e cv w)))
    | true, .commit => SPComp.pure (true, .inl none)
    | false, .opn => SPComp.pure (false, .inr none)
    | true, .opn => SPComp.pure (true, .inr (some (w.1, w.2.1.1)))

/-- The VOLE protocol with the hidden index, the tree output and \`u\` drawn by \`smp\` at the
commitment. -/
noncomputable def voleShot (smp : SPComp (Idx d × Out P d × M)) :
    Sys (Option (Idx d × Out P d × M)) Ev (VPub P C M d) where
  init := none
  step := fun s ev => match s, ev with
    | none, .commit => smp.bind fun w =>
        SPComp.pure (some w, .inl (some (voleCommit P com d e cv w)))
    | some w, .commit => SPComp.pure (some w, .inl none)
    | none, .opn => SPComp.pure (none, .inr none)
    | some w, .opn => SPComp.pure (some w, .inr (some (w.1, w.2.1.1)))

omit [Fintype M] [Nonempty M] in
/-- With the draw fixed to \`w\`, the protocol on the states \`none\` and \`some w\` is
\`voleAt w\`. -/
theorem view_voleShot_pure (w : Idx d × Out P d × M) {ζ : Type}
    (Z : Strat ζ Ev (VPub P C M d)) :
    view (voleShot P com d e cv (SPComp.pure w)) Z = view (voleAt P com d e cv w) Z := by
  have hpure : ∀ t ev, (t = none ∨ t = some w) → ∃ x,
      (voleShot P com d e cv (SPComp.pure w)).step t ev = SPComp.pure x ∧
        (x.1 = none ∨ x.1 = some w) := by
    intro t ev ht
    rcases ht with rfl | rfl <;> cases ev
    · exact ⟨(some w, .inl (some (voleCommit P com d e cv w))), by simp [voleShot], .inr rfl⟩
    · exact ⟨(none, .inr none), by simp [voleShot], .inl rfl⟩
    · exact ⟨(some w, .inl none), by simp [voleShot], .inr rfl⟩
    · exact ⟨(some w, .inr (some (w.1, w.2.1.1))), by simp [voleShot], .inr rfl⟩
  refine UCTransparent.view_eq_of_stepMap_on _ _ (fun t => t = none ∨ t = some w)
    (fun t => t.isSome) (.inl rfl) rfl ?_ ?_ Z
  · intro t ev ht
    obtain ⟨x, hx, hx'⟩ := hpure t ev ht
    exact ⟨Unit, SPComp.pure (), fun _ => x, by rw [hx]; simp [SPComp.pure_bind], fun _ => hx'⟩
  · intro t ev ht
    rcases ht with rfl | rfl <;> cases ev <;>
      simp [voleShot, voleAt, SPComp.map, SPComp.pure_bind]

omit [Fintype M] [Nonempty M] in
/-- The view of the protocol with a lifted draw is the average of the views of \`voleAt\` (a
delayed draw). -/
theorem view_voleShot (μ : PMF (Idx d × Out P d × M)) {ζ : Type}
    (Z : Strat ζ Ev (VPub P C M d)) :
    view (voleShot P com d e cv (liftPMF μ)) Z =
      (liftPMF μ).bind fun w => view (voleAt P com d e cv w) Z := by
  have hμ : liftPMF μ = sampleFrom (ofPMF μ) := (sampleFrom_ofPMF_eq_liftPMF μ).symm
  rw [hμ]
  refine ((Sys.delayedDraw_ofSlot (voleShot P com d e cv (sampleFrom (ofPMF μ)))
    (fun w => voleShot P com d e cv (SPComp.pure w)) μ id ?_ ?_ ?_ ?_ ?_).view_eq Z).trans ?_
  · intro w; rfl
  · intro s w ev hs
    simp only [id] at hs
    subst hs
    cases ev <;> rfl
  · intro s w ev hs q hq
    simp only [id] at hs
    subst hs
    cases ev <;> simp only [voleShot, UCTransparent.isOutcome_pure_iff] at hq <;> subst hq <;> rfl
  · intro s ev hs
    rcases s with _ | w
    · cases ev
      · left
        refine ⟨by simp only [voleShot, SPComp.pure_bind], fun w q hq => ?_⟩
        simp only [voleShot, SPComp.pure_bind, UCTransparent.isOutcome_pure_iff] at hq
        subst hq; rfl
      · right
        exact ⟨fun w => rfl, fun q hq => by
          simp only [voleShot, UCTransparent.isOutcome_pure_iff] at hq; subst hq; rfl⟩
    · simp at hs
  · rfl
  · congr 1; funext w
    exact view_voleShot_pure P com d e cv w Z

/-! ## The samplers -/

/-- The hidden index and the simulated tree at it. -/
noncomputable def preS : SPComp (Idx d × Out P d) :=
  (SPComp.sample (Idx d)).bind fun α => (ideal P iv d 0 α).bind fun o => SPComp.pure (α, o)

/-- The draw of the hybrid: the hidden index, the simulated tree, and \`u = cv x + ∑_{i ≠ α} cv
m_i\` for a uniform seed \`x\` at the hidden leaf. -/
noncomputable def smpHyb : SPComp (Idx d × Out P d × M) :=
  (SPComp.sample (Idx d)).bind fun α => (ideal P iv d 0 α).bind fun o =>
    (SPComp.sample P.Sd).bind fun x =>
      SPComp.pure (α, o, cv x + restOf P d cv α fun p => (o.2 p).1)

variable (M) in
/-- The draw of the simulator: the hidden index, the simulated tree, and a uniform \`u\`. -/
noncomputable def smpSim : SPComp (Idx d × Out P d × M) :=
  (SPComp.sample (Idx d)).bind fun α => (ideal P iv d 0 α).bind fun o =>
    (SPComp.sample M).bind fun u => SPComp.pure (α, o, u)

/-- The draw with \`y\` from \`src\` first: the hidden index, the simulated tree, and
\`u = y + ∑_{i ≠ α} cv m_i\`. -/
noncomputable def smpOf (src : SPComp M) : SPComp (Idx d × Out P d × M) :=
  src.bind fun y => (preS P iv d).bind fun ao =>
    SPComp.pure (ao.1, ao.2, y + restOf P d cv ao.1 fun p => (ao.2.2 p).1)

/-- The hidden index and the simulated tree are a lifted distribution. -/
theorem preS_liftPMF : ∃ μ : PMF (Idx d × Out P d), preS P iv d = liftPMF μ := by
  have h : ∀ α, ∃ μ : PMF (Out P d), ideal P iv d 0 α = liftPMF μ :=
    fun α => hyb_liftPMF P iv d 0 α _
  choose μ hμ using h
  refine ⟨(PMF.uniformFintype (Idx d)).bind fun α => (μ α).map fun o => (α, o), ?_⟩
  simp only [preS, hμ, liftPMF_bind_pure]
  rw [sample_eq_liftPMF, liftPMF_bind_liftPMF]

omit [Fintype M] [Nonempty M] in
/-- \`smpOf\` of a lifted distribution is a lifted distribution. -/
theorem smpOf_liftPMF (ν : PMF M) :
    ∃ μ : PMF (Idx d × Out P d × M), smpOf P iv d cv (liftPMF ν) = liftPMF μ := by
  obtain ⟨μp, hp⟩ := preS_liftPMF P iv d
  refine ⟨ν.bind fun y => μp.map fun ao =>
    (ao.1, ao.2, y + restOf P d cv ao.1 fun p => (ao.2.2 p).1), ?_⟩
  simp only [smpOf, hp, liftPMF_bind_pure]
  rw [liftPMF_bind_liftPMF]

omit [Fintype M] [Nonempty M] in
/-- The draw of the hybrid is \`smpOf\` of the PRG output \`cv x\`: the draw of \`x\` moves to the
front. -/
theorem smpHyb_eq : smpHyb P iv d cv = smpOf P iv d cv (prg_real (PRGDef.mk cv)) := by
  obtain ⟨μp, hp⟩ := preS_liftPMF P iv d
  have h1 : smpHyb P iv d cv = (preS P iv d).bind fun ao => (SPComp.sample P.Sd).bind fun x =>
      SPComp.pure (ao.1, ao.2, cv x + restOf P d cv ao.1 fun p => (ao.2.2 p).1) := by
    simp [smpHyb, preS, SPComp.bind_assoc, SPComp.pure_bind]
  rw [h1, SPComp.isPure_bind_comm _ _ _ (hp ▸ liftPMF_isPure μp) (SPComp.sample_isPure _)]
  simp [smpOf, prg_real, SPComp.bind_assoc, SPComp.pure_bind]

/-- The draw of the simulator is \`smpOf\` of a uniform \`y\`: the draw moves to the front and
\`u = y + ∑_{i ≠ α} cv m_i\` is uniform. -/
theorem smpSim_eq : smpSim P iv d M = smpOf P iv d cv prg_ideal := by
  obtain ⟨μp, hp⟩ := preS_liftPMF P iv d
  have h1 : smpSim P iv d M = (preS P iv d).bind fun ao => (SPComp.sample M).bind fun y =>
      SPComp.pure (ao.1, ao.2, y + restOf P d cv ao.1 fun p => (ao.2.2 p).1) := by
    simp only [smpSim, preS, SPComp.bind_assoc, SPComp.pure_bind]
    congr 1; funext α; congr 1; funext o
    exact (SPComp.sample_bind_equiv (Equiv.addRight _) _).symm
  rw [h1, SPComp.isPure_bind_comm _ _ _ (hp ▸ liftPMF_isPure μp) (SPComp.sample_isPure _)]
  rfl

/-! ## The hybrid and the simulator as fixed-transcript averages -/

/-- The hybrid: the simulator \`bavcSim\` running with \`F_BAVC\`, with the prover's seeds
converted to \`(u, V)\`. -/
noncomputable def voleHyb :
    Sys (Option (Idx d × Out P d) × (Option (Idx d) × Option (Idx d → P.Sd))) Ev
      (VPub P C M d) :=
  ((bavcSim P com iv d).withSub (fbavc P d)).mapPorts id (voleOut P d e cv)

omit [Fintype M] [Nonempty M] in
/-- The hybrid is the protocol on the draw \`smpHyb\`: the seed at the hidden leaf reaches the
view only through \`u\`. -/
theorem view_voleHyb {ζ : Type} (Z : Strat ζ Ev (VPub P C M d)) :
    view (voleHyb P com iv d e cv) Z = view (voleShot P com d e cv (smpHyb P iv d cv)) Z := by
  let Inv : Option (Idx d × Out P d) × (Option (Idx d) × Option (Idx d → P.Sd)) → Prop :=
    fun t => t = (none, (none, none)) ∨
      ∃ α o x, t = (some (α, o), (some α, some (Function.update (fun p => (o.2 p).1) α x)))
  let g : Option (Idx d × Out P d) × (Option (Idx d) × Option (Idx d → P.Sd)) →
      Option (Idx d × Out P d × M) := fun t =>
    match t with
    | (some (α, o), (_, some m)) => some (α, o, uOf P d cv m)
    | _ => none
  have s1 : (voleHyb P com iv d e cv).step (none, (none, none)) .commit =
      (SPComp.sample (Idx d)).bind fun α => (ideal P iv d 0 α).bind fun o =>
        (SPComp.sample P.Sd).bind fun x => SPComp.pure
          ((some (α, o), (some α, some (Function.update (fun p => (o.2 p).1) α x))),
            .inl (some (fun p => com (o.2 p),
              (uOf P d cv (Function.update (fun p => (o.2 p).1) α x),
                vOf P d e cv (Function.update (fun p => (o.2 p).1) α x))))) := by
    simp [voleHyb, Sys.mapPorts, Sys.relabel, SPComp.map, MultiHybrid.withSub, bavcSim, fbavc,
      MultiHybrid.drive, SPComp.bind_assoc, SPComp.pure_bind, voleOut]
  have s2 : (voleHyb P com iv d e cv).step (none, (none, none)) .opn =
      SPComp.pure ((none, (none, none)), .inr none) := by
    simp [voleHyb, Sys.mapPorts, Sys.relabel, SPComp.map, MultiHybrid.withSub, bavcSim, fbavc,
      MultiHybrid.drive, SPComp.pure_bind, voleOut]
  have s3 : ∀ α o m, (voleHyb P com iv d e cv).step (some (α, o), (some α, some m)) .commit =
      SPComp.pure ((some (α, o), (some α, some m)), .inl none) := by
    intro α o m
    simp [voleHyb, Sys.mapPorts, Sys.relabel, SPComp.map, MultiHybrid.withSub, bavcSim, fbavc,
      MultiHybrid.drive, SPComp.pure_bind, voleOut]
  have s4 : ∀ α o m, (voleHyb P com iv d e cv).step (some (α, o), (some α, some m)) .opn =
      SPComp.pure ((some (α, o), (some α, some m)), .inr (some (α, o.1))) := by
    intro α o m
    simp [voleHyb, Sys.mapPorts, Sys.relabel, SPComp.map, MultiHybrid.withSub, bavcSim, fbavc,
      MultiHybrid.drive, SPComp.pure_bind, voleOut]
  refine UCTransparent.view_eq_of_stepMap_on _ _ Inv g (Or.inl rfl) rfl ?_ ?_ Z
  · intro t ev ht
    rcases ht with rfl | ⟨α, o, x, rfl⟩ <;> cases ev
    · rw [s1]
      refine ⟨Idx d × Out P d × P.Sd, (SPComp.sample (Idx d)).bind fun α =>
        (ideal P iv d 0 α).bind fun o => (SPComp.sample P.Sd).bind fun x =>
          SPComp.pure (α, o, x), fun w =>
          ((some (w.1, w.2.1), (some w.1, some
            (Function.update (fun p => (w.2.1.2 p).1) w.1 w.2.2))),
            .inl (some (fun p => com (w.2.1.2 p),
              (uOf P d cv (Function.update (fun p => (w.2.1.2 p).1) w.1 w.2.2),
                vOf P d e cv (Function.update (fun p => (w.2.1.2 p).1) w.1 w.2.2))))), ?_,
        fun w => Or.inr ⟨_, _, _, rfl⟩⟩
      simp [SPComp.bind_assoc, SPComp.pure_bind]
    · rw [s2]
      exact ⟨Unit, SPComp.pure (), fun _ => ((none, (none, none)), .inr none),
        by simp [SPComp.pure_bind], fun _ => Or.inl rfl⟩
    · rw [s3]
      exact ⟨Unit, SPComp.pure (), fun _ => ((some (α, o), (some α,
        some (Function.update (fun p => (o.2 p).1) α x))), .inl none),
        by simp [SPComp.pure_bind], fun _ => Or.inr ⟨_, _, _, rfl⟩⟩
    · rw [s4]
      exact ⟨Unit, SPComp.pure (), fun _ => ((some (α, o), (some α,
        some (Function.update (fun p => (o.2 p).1) α x))), .inr (some (α, o.1))),
        by simp [SPComp.pure_bind], fun _ => Or.inr ⟨_, _, _, rfl⟩⟩
  · intro t ev ht
    rcases ht with rfl | ⟨α, o, x, rfl⟩ <;> cases ev
    · change _ = (voleShot P com d e cv (smpHyb P iv d cv)).step none .commit
      rw [s1]
      simp [voleShot, smpHyb, g, voleCommit, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind,
        uOf_update, vOf_update]
    · rw [s2]
      simp [voleShot, g, SPComp.map, SPComp.pure_bind]
    · rw [s3]
      simp [voleShot, g, SPComp.map, SPComp.pure_bind]
    · rw [s4]
      simp [voleShot, g, SPComp.map, SPComp.pure_bind]

/-- The simulator running with \`F_VOLE\` is the protocol on the draw \`smpSim\`. -/
theorem view_voleSim {ζ : Type} (Z : Strat ζ Ev (VPub P C M d)) :
    view ((voleSim P com iv d e cv).withSub (fvole d M e)) Z =
      view (voleShot P com d e cv (smpSim P iv d M)) Z := by
  let Inv : Option (Idx d × Out P d) × (Option (Idx d) × Option (M × M)) → Prop :=
    fun t => t = (none, (none, none)) ∨
      ∃ α o u, t = (some (α, o), (some α, some (u, e α • u - qOf P d e cv α fun p => (o.2 p).1)))
  let g : Option (Idx d × Out P d) × (Option (Idx d) × Option (M × M)) →
      Option (Idx d × Out P d × M) := fun t =>
    match t with
    | (some (α, o), (_, some w)) => some (α, o, w.1)
    | _ => none
  have s1 : ((voleSim P com iv d e cv).withSub (fvole d M e)).step (none, (none, none)) .commit =
      (SPComp.sample (Idx d)).bind fun α => (ideal P iv d 0 α).bind fun o =>
        (SPComp.sample M).bind fun u => SPComp.pure
          ((some (α, o), (some α, some (u, e α • u - qOf P d e cv α fun p => (o.2 p).1))),
            .inl (some (fun p => com (o.2 p),
              (u, e α • u - qOf P d e cv α fun p => (o.2 p).1)))) := by
    simp [MultiHybrid.withSub, voleSim, fvole, MultiHybrid.drive, SPComp.bind_assoc,
      SPComp.pure_bind]
  have s2 : ((voleSim P com iv d e cv).withSub (fvole d M e)).step (none, (none, none)) .opn =
      SPComp.pure ((none, (none, none)), .inr none) := by
    simp [MultiHybrid.withSub, voleSim, fvole, MultiHybrid.drive, SPComp.pure_bind]
  have s3 : ∀ α o w, ((voleSim P com iv d e cv).withSub (fvole d M e)).step
      (some (α, o), (some α, some w)) .commit =
      SPComp.pure ((some (α, o), (some α, some w)), .inl none) := by
    intro α o w
    simp [MultiHybrid.withSub, voleSim, fvole, MultiHybrid.drive, SPComp.pure_bind]
  have s4 : ∀ α o w, ((voleSim P com iv d e cv).withSub (fvole d M e)).step
      (some (α, o), (some α, some w)) .opn =
      SPComp.pure ((some (α, o), (some α, some w)), .inr (some (α, o.1))) := by
    intro α o w
    simp [MultiHybrid.withSub, voleSim, fvole, MultiHybrid.drive, SPComp.pure_bind]
  refine UCTransparent.view_eq_of_stepMap_on _ _ Inv g (Or.inl rfl) rfl ?_ ?_ Z
  · intro t ev ht
    rcases ht with rfl | ⟨α, o, u, rfl⟩ <;> cases ev
    · rw [s1]
      refine ⟨Idx d × Out P d × M, (SPComp.sample (Idx d)).bind fun α =>
        (ideal P iv d 0 α).bind fun o => (SPComp.sample M).bind fun u =>
          SPComp.pure (α, o, u), fun w =>
          ((some (w.1, w.2.1), (some w.1, some
            (w.2.2, e w.1 • w.2.2 - qOf P d e cv w.1 fun p => (w.2.1.2 p).1))),
            .inl (some (fun p => com (w.2.1.2 p),
              (w.2.2, e w.1 • w.2.2 - qOf P d e cv w.1 fun p => (w.2.1.2 p).1)))), ?_,
        fun w => Or.inr ⟨_, _, _, rfl⟩⟩
      simp [SPComp.bind_assoc, SPComp.pure_bind]
    · rw [s2]
      exact ⟨Unit, SPComp.pure (), fun _ => ((none, (none, none)), .inr none),
        by simp [SPComp.pure_bind], fun _ => Or.inl rfl⟩
    · rw [s3]
      exact ⟨Unit, SPComp.pure (), fun _ => ((some (α, o), (some α,
        some (u, e α • u - qOf P d e cv α fun p => (o.2 p).1))), .inl none),
        by simp [SPComp.pure_bind], fun _ => Or.inr ⟨_, _, _, rfl⟩⟩
    · rw [s4]
      exact ⟨Unit, SPComp.pure (), fun _ => ((some (α, o), (some α,
        some (u, e α • u - qOf P d e cv α fun p => (o.2 p).1))), .inr (some (α, o.1))),
        by simp [SPComp.pure_bind], fun _ => Or.inr ⟨_, _, _, rfl⟩⟩
  · intro t ev ht
    rcases ht with rfl | ⟨α, o, u, rfl⟩ <;> cases ev
    · change _ = (voleShot P com d e cv (smpSim P iv d M)).step none .commit
      rw [s1]
      simp [voleShot, smpSim, g, voleCommit, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    · rw [s2]
      simp [voleShot, g, SPComp.map, SPComp.pure_bind]
    · rw [s3]
      simp [voleShot, g, SPComp.map, SPComp.pure_bind]
    · rw [s4]
      simp [voleShot, g, SPComp.map, SPComp.pure_bind]

/-! ## The hops -/

omit [Fintype M] [Nonempty M] in
/-- **Hop 1.** The protocol realizes the hybrid: \`bavc_realizes_fbavc\` with the ports
relabelled by \`voleOut\`, with the average hiding advantage at the reduced environment as
bound. -/
theorem voleReal_realizes_hyb (h : MaskLaw com) :
    Realizes (voleReal P com iv d e cv) (voleHyb P com iv d e cv)
      (fun _ Z => hidingGap P com iv d
        ((UCTransparent.Open.mapPorts id (voleOut P d e cv)).reduceEnv Z)) := by
  have h1 := UCTransparent.Open.realizes_relabel () (fun ev : Ev => ((), id ev))
    (fun _ => voleOut P d e cv) (bavc_realizes_fbavc P com iv d h)
  exact h1

/-- The reduction to the PRG \`cv\`: on the challenge \`y\`, sample the hidden index and the
simulated tree, write the initial heap of \`Z\`, and run \`Z\` on the protocol at the transcript
with \`u = y + ∑_{i ≠ α} cv m_i\`. -/
noncomputable def cvRed {ζ : Type} (Z : Env (Strat ζ Ev (VPub P C M d)) ζ) (y : M) :
    SPComp Bool :=
  (preS P iv d).bind fun ao => (putHeap Z.heap).bind fun _ =>
    (view (voleAt P com d e cv (ao.1, ao.2, y + restOf P d cv ao.1 fun p => (ao.2.2 p).1))
      Z.input).bind Z.dist

/-- **Hop 2.** The hybrid realizes the simulator \`voleSim\` running with \`F_VOLE\`, with the PRG
advantage of \`cvRed\` against \`cv\` as bound. -/
theorem hyb_realizes_voleSim :
    Realizes (voleHyb P com iv d e cv) ((voleSim P com iv d e cv).withSub (fvole d M e))
      (fun _ Z => PRG_Advantage (PRGDef.mk cv) (cvRed P com iv d e cv Z)) := by
  intro ζ Z
  change adv (voleHyb P com iv d e cv) ((voleSim P com iv d e cv).withSub (fvole d M e)) Z ≤ _
  have key : ∀ src : SPComp M, (∃ ν, src = liftPMF ν) →
      prTrue ((view (voleShot P com d e cv (smpOf P iv d cv src)) Z.input).bind Z.dist)
          Z.heap =
        prTrue (src.bind (cvRed P com iv d e cv Z)) Heap.empty := by
    rintro src ⟨ν, rfl⟩
    obtain ⟨μ, hμ⟩ := smpOf_liftPMF P iv d cv ν
    rw [hμ, view_voleShot, SPComp.bind_assoc]
    unfold prTrue
    rw [← liftPMF_bind_putHeap_apply μ _ Z.heap Heap.empty, ← hμ]
    simp only [smpOf, SPComp.bind_assoc, SPComp.pure_bind]
    rfl
  have hreal : ∃ ν, prg_real (PRGDef.mk cv) = liftPMF ν :=
    ⟨_, by unfold prg_real; rw [sample_eq_liftPMF]; exact liftPMF_bind_pure _ _⟩
  have hideal : ∃ ν, (prg_ideal : SPComp M) = liftPMF ν := ⟨_, sample_eq_liftPMF M⟩
  rw [UCTransparent.adv_eq, view_voleHyb, view_voleSim, smpHyb_eq, smpSim_eq P iv d cv,
    key _ hreal, key _ hideal]
  exact le_of_eq rfl

/-- The bound of \`F_VOLE\`: the average hiding advantage of \`F_BAVC\` at the reduced environment
and the PRG advantage of \`cvRed\` against \`cv\`. -/
noncomputable def voleBound {ζ : Type} (Z : Env (Strat ζ Ev (VPub P C M d)) ζ) : ℝ≥0∞ :=
  hidingGap P com iv d ((UCTransparent.Open.mapPorts id (voleOut P d e cv)).reduceEnv Z) +
    PRG_Advantage (PRGDef.mk cv) (cvRed P com iv d e cv Z)

/-- **The protocol realizes the index-first \`F_VOLE\`** behind \`voleSim\`, for an honest prover
and a verifier that draws the hidden index, for every environment, with bound \`voleBound\`
(genuine UC). -/
theorem vole_realizes_fvole (h : MaskLaw com) :
    Realizes (voleReal P com iv d e cv) ((voleSim P com iv d e cv).withSub (fvole d M e))
      (fun _ Z => voleBound P com iv d e cv Z) :=
  Realizes.trans (voleReal_realizes_hyb P com iv d e cv h) (hyb_realizes_voleSim P com iv d e cv)

/-- **The protocol realizes \`F_VOLE\` behind the opaque simulator \`voleSim\`**, with bound
\`voleBound\` (genuine UC). -/
theorem vole_realizesSim_fvole (h : MaskLaw com) :
    UCTransparent.RealizesSim (voleReal P com iv d e cv) (fvole d M e)
      (UCTransparent.Simulator.ofMultiHybrid (voleSim P com iv d e cv)
        (voleSim_opaque P com iv d e cv))
      (fun _ Z => voleBound P com iv d e cv Z) :=
  vole_realizes_fvole P com iv d e cv h

/-- **The protocol realizes the heap-independent \`F_VOLE\` behind \`voleSim\`**, with bound
\`voleBound\` (genuine UC). -/
theorem vole_realizesSimPure_fvole (h : MaskLaw com) :
    UCTransparent.RealizesSimPure (voleReal P com iv d e cv) (fvole d M e)
      (UCTransparent.Simulator.ofMultiHybrid (voleSim P com iv d e cv)
        (voleSim_opaque P com iv d e cv))
      (fun _ Z => voleBound P com iv d e cv Z) :=
  ⟨fvole_isPure d M e, vole_realizesSim_fvole P com iv d e cv h⟩

end Vole

end CatCrypt.Crypto.FAEST.UCVole

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.VOLEitH.GgmTreeV3
public import CatCryptCore.Crypto.UCTransparentMulti
public import CatCryptCore.ForMathlib.PMFUniform
public import CatCryptCore.Crypto.UCDelayedDraw
public import CatCryptCore.Crypto.UCIndexedDynamic
public import CatCryptCore.Crypto.TraceEqLaws
public import CatCryptCore.Crypto.SPCompPMF
public import CatCryptCore.Crypto.SPCompSampleFrom

/-!
# An index-first `F_BAVC` for the GGM tree of FAEST v3

The all-but-one vector commitment functionality of FAEST and its realization, for one tree of
depth `d` (`GgmTreeV3`), an honest prover, a public transcript and a verifier that draws the
hidden index uniformly.

## Main definitions

* `subMsgs`: the leaf seeds of a subtree as a function of its root seed.
* `MaskLaw com`: for every leaf seed, the leaf commitment is a bijection of the mask.
* `lateSys`: the protocol; the hidden index is drawn at the opening.
* `treeSys smp`: the protocol with the index drawn at the commitment and the tree sampled by
  `smp`; at `GgmTreeV3.real` it is the protocol, at `GgmTreeV3.ideal` the simulated tree.
* `fbavc`: the functionality. It draws the hidden index at the commitment and gives it to the
  simulator, takes the opened messages from the simulator and draws the hidden message.
* `bavcSim`: the simulator, a multi-call hybrid over `fbavc` with two calls per activation; it
  samples `GgmTreeV3.ideal` at the leaked index.
* `fixedSys`, `treeDist`, `hidingGap`: the distinguisher of an environment and the average of
  its hiding advantages over the hidden index.

## Main statements

* `card_image_subMsgs_le`: a subtree has at most `|Seed|` vectors of leaf seeds. A functionality
  that draws the opened messages uniformly is therefore not realized by the tree.
* `MaskLaw.map_uniform`, `maskLawLinear`: the mask law, and its instance at a commitment
  `h sd + x₁`; `linear_com_sub_mask`: with the mask published the commitment gives `h sd`.
* `lateSys_realizes_treeSys`, `adv_treeSys_le`, `treeSys_ideal_realizes_fbavc`: the three hops.
* `bavc_realizes_fbavc`: the tree realizes `fbavc` behind `bavcSim` with bound `hidingGap`;
  `hidingGap_le`: the bound in PRG advantages, by `GgmTreeV3.ggm_hiding`.
* `bavcSim_opaque`, `bavc_realizesSim_fbavc`: the simulator is opaque, and the realization in
  the form `RealizesSim` for every environment; `fbavc_idleAt`, `fbavc_isPure`.
* `vole_correlation`: the VOLE relation `Q = Δ·u - V` of the opened messages.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FAEST.UCBavc

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.NonUniform
open CatCrypt.Crypto.UCTransparent (Sys Strat Realizes MultiHybrid view adv)
open CatCrypt.Crypto.UCConcrete (Env)
open CatCrypt.Crypto.FAEST.GgmTreeV3
open scoped ENNReal

/-! ## The counting argument against uniform opened messages -/

/-- The leaf seeds of the subtree of depth `d` at heap index `a` expanded from the seed `n`. -/
def subMsgs (P : GgmPrg) (iv : P.Iv) (d a : ℕ) (n : P.Seed) : (Fin d → Bool) → P.Sd :=
  fun p => (leafOut P iv d a n p).1

open Classical in
/-- A subtree has at most `|Seed|` vectors of leaf seeds. -/
theorem card_image_subMsgs_le (P : GgmPrg) (iv : P.Iv) (d a : ℕ) :
    (Finset.univ.image (subMsgs P iv d a)).card ≤ Fintype.card P.Seed :=
  Finset.card_image_le

/-- A GGM PRG with two node seeds and four leaf seeds. -/
def toyPrg : GgmPrg where
  Seed := Bool
  Sd := Fin 4
  X1 := Unit
  Iv := Unit
  node _ _ k := (k, !k)
  leaf _ a k := (if k then 0 else Fin.ofNat 4 a, ())

/-- At depth 2 of `toyPrg`, the leaf seeds of the right half expanded from a seed of heap node 2
are `(0, 2)` or `(1, 0)`, 2 of the 16 pairs: against uniform opened messages the test of the
co-path seed is passed with probability at most `2/16`, and with probability 1 by the tree. -/
theorem toyPrg_right_pairs : ∀ n : Bool,
    ((subMsgs toyPrg () 1 2 n ![false], subMsgs toyPrg () 1 2 n ![true]) : Fin 4 × Fin 4) =
      if n then (0, 2) else (1, 0) := by
  decide

/-! ## The mask law -/

/-- The mask law of a leaf commitment `com`: for every leaf seed, the commitment is a bijection
of the mask, with inverse `unmask`. -/
structure MaskLaw {Sd X1 C : Type} (com : Sd × X1 → C) where
  /-- The mask of a commitment at a leaf seed. -/
  unmask : Sd → C → X1
  /-- `unmask` inverts the commitment on the left. -/
  left : ∀ sd x, unmask sd (com (sd, x)) = x
  /-- `unmask` inverts the commitment on the right. -/
  right : ∀ sd c, com (sd, unmask sd c) = c

/-- The bijection of the mask law: the leaf pair to the leaf seed and its commitment. -/
def MaskLaw.equiv {Sd X1 C : Type} {com : Sd × X1 → C} (h : MaskLaw com) : Sd × X1 ≃ Sd × C where
  toFun z := (z.1, com z)
  invFun z := (z.1, h.unmask z.1 z.2)
  left_inv z := Prod.ext rfl (h.left z.1 z.2)
  right_inv z := Prod.ext rfl (h.right z.1 z.2)

/-- **The mask law.** Under a uniform leaf pair, the leaf seed and the commitment are uniform
and independent. -/
theorem MaskLaw.map_uniform {Sd X1 C : Type} [Fintype Sd] [Nonempty Sd] [Fintype X1]
    [Nonempty X1] [Fintype C] [Nonempty C] {com : Sd × X1 → C} (h : MaskLaw com) :
    (PMF.uniformFintype (Sd × X1)).map (fun z => (z.1, com z)) = PMF.uniformFintype (Sd × C) :=
  PMF.uniformFintype_map_equiv h.equiv

/-- The mask law of the commitment `h sd + x₁` (`LeafHash` of FAEST v3 with the key fixed). -/
def maskLawLinear {Sd C : Type} [AddCommGroup C] (hsh : Sd → C) :
    MaskLaw (fun z : Sd × C => hsh z.1 + z.2) where
  unmask sd c := c - hsh sd
  left sd x := by simp
  right sd c := by simp

/-- With the mask published, the commitment `h sd + x₁` gives `h sd`. -/
theorem linear_com_sub_mask {Sd C : Type} [AddCommGroup C] (hsh : Sd → C) (z : Sd × C) :
    hsh z.1 + z.2 - z.2 = hsh z.1 := by
  simp

/-! ## The systems -/

/-- Positions of a tree of depth `d`. -/
abbrev Idx (d : ℕ) : Type := Fin d → Bool

/-- The events of the commitment phase. -/
inductive Ev where
  /-- The prover commits. -/
  | commit
  /-- The verifier draws the hidden index and the prover opens. -/
  | opn

/-- The outputs: at a commitment the leaf commitments (the transcript) and the messages of the
prover; at an opening the hidden index and the co-path seeds. -/
abbrev Pub (P : GgmPrg) (C : Type) (d : ℕ) : Type :=
  Option ((Idx d → C) × (Idx d → P.Sd)) ⊕ Option (Idx d × (Fin d → P.Seed))

section Systems

variable (P : GgmPrg) {C : Type} (com : P.Sd × P.X1 → C) (iv : P.Iv) (d : ℕ)

/-- The output of a commitment with the tree output `o`. -/
def commitOut (o : Out P d) : (Idx d → C) × (Idx d → P.Sd) :=
  (fun p => com (o.2 p), fun p => (o.2 p).1)

/-- The protocol: the tree of a uniform root seed at the commitment, a uniform hidden index at
the first opening. -/
noncomputable def lateSys : Sys (Option (P.Seed × Option (Idx d))) Ev (Pub P C d) where
  init := none
  step := fun s e => match s, e with
    | none, .commit => (SPComp.sample P.Seed).bind fun k =>
        SPComp.pure (some (k, none),
          .inl (some (fun p => com (leafOut P iv d 0 k p), fun p => (leafOut P iv d 0 k p).1)))
    | some s, .commit => SPComp.pure (some s, .inl none)
    | none, .opn => SPComp.pure (none, .inr none)
    | some (k, none), .opn => (SPComp.sample (Idx d)).bind fun α =>
        SPComp.pure (some (k, some α), .inr (some (α, (expandTree P iv d 0 α k).1)))
    | some (k, some α), .opn =>
        SPComp.pure (some (k, some α), .inr (some (α, (expandTree P iv d 0 α k).1)))

/-- The protocol with the hidden index drawn at the commitment and the tree output sampled by
`smp` at that index. -/
noncomputable def treeSys (smp : Idx d → SPComp (Out P d)) :
    Sys (Option (Idx d × Out P d)) Ev (Pub P C d) where
  init := none
  step := fun s e => match s, e with
    | none, .commit => (SPComp.sample (Idx d)).bind fun α => (smp α).bind fun o =>
        SPComp.pure (some (α, o), .inl (some (commitOut P com d o)))
    | some s, .commit => SPComp.pure (some s, .inl none)
    | none, .opn => SPComp.pure (none, .inr none)
    | some s, .opn => SPComp.pure (some s, .inr (some (s.1, s.2.1)))

/-- The events of the functionality: the draw of the hidden index, the opened messages given by
the simulator, the opening. -/
inductive FEv (P : GgmPrg) (d : ℕ) where
  /-- Draw the hidden index and give it to the simulator. -/
  | draw
  /-- The opened messages, from the simulator; the value at the hidden index is not read. -/
  | give (f : Idx d → P.Sd)
  /-- Open. -/
  | opn
  /-- No action; the answer is empty in every state. -/
  | idle

/-- The answers of the functionality: the hidden index, or the messages of the prover. -/
abbrev FOut (P : GgmPrg) (d : ℕ) : Type := Option (Idx d) ⊕ Option (Idx d → P.Sd)

/-- **The index-first commitment functionality.** It draws the hidden index `α` at the
commitment and gives it to the simulator, takes the opened messages from the simulator, draws
the message at `α` uniformly, and gives the messages to the prover. At the opening it gives
`α`. -/
noncomputable def fbavc : Sys (Option (Idx d) × Option (Idx d → P.Sd)) (FEv P d) (FOut P d) where
  init := (none, none)
  step := fun s e => match s, e with
    | (none, _), .draw => (SPComp.sample (Idx d)).bind fun α =>
        SPComp.pure ((some α, none), .inl (some α))
    | (some α, m), .draw => SPComp.pure ((some α, m), .inl none)
    | (some α, none), .give f => (SPComp.sample P.Sd).bind fun x =>
        SPComp.pure ((some α, some (Function.update f α x)),
          .inr (some (Function.update f α x)))
    | s, .give _ => SPComp.pure (s, .inr none)
    | (some α, some m), .opn => SPComp.pure ((some α, some m), .inl (some α))
    | s, .opn => SPComp.pure (s, .inl none)
    | s, .idle => SPComp.pure (s, .inl none)

/-- Every hybrid of the tree sampler never fails. -/
theorem hyb_noFail (d a : ℕ) (α : Idx d) (i : ℕ) : SPComp.NoFail (hyb P iv d a α i) := by
  induction d generalizing a i with
  | zero =>
    cases i <;> simp only [hyb, real] <;>
      solve_by_elim only [*, Assumptions.SPComp.bind_noFail, SPComp.pure_noFail,
        Assumptions.SPComp.sample_noFail]
  | succ d ih =>
    cases i with
    | zero =>
      simp only [hyb, real]
      solve_by_elim only [*, Assumptions.SPComp.bind_noFail, SPComp.pure_noFail,
        Assumptions.SPComp.sample_noFail]
    | succ i =>
      simp only [hyb]
      grind [Assumptions.SPComp.bind_noFail, SPComp.pure_noFail, Assumptions.SPComp.sample_noFail]

/-- The simulated tree never fails. -/
theorem ideal_noFail (a : ℕ) (α : Idx d) : SPComp.NoFail (ideal P iv d a α) :=
  hyb_noFail P iv d a α _

/-- **The simulator.** At a commitment it asks for the hidden index `α`, samples the simulated
tree `GgmTreeV3.ideal` at `α`, gives its opened leaf seeds to the functionality and outputs the
leaf commitments of its tree with the messages of the functionality. At an opening it outputs
`α` and its co-path seeds. It reads the index only. -/
noncomputable def bavcSim :
    MultiHybrid (Option (Idx d × Out P d)) Ev (Pub P C d) (FEv P d) (FOut P d) where
  init := none
  fuel := 1
  start := fun s e => match s, e with
    | none, .commit => SPComp.pure (none, .inl .draw)
    | some s, .commit => SPComp.pure (some s, .inr (.inl none))
    | s, .opn => SPComp.pure (s, .inl .opn)
  resume := fun s o => match s, o with
    | none, .inl (some α) => (ideal P iv d 0 α).bind fun o =>
        SPComp.pure (some (α, o), .inl (.give fun p => (o.2 p).1))
    | some s, .inl (some _) => SPComp.pure (some s, .inr (.inr (some (s.1, s.2.1))))
    | s, _ => SPComp.pure (s, .inr (.inr none))
  finish := fun s o => match s, o with
    | some s, .inr (some m) => SPComp.pure (some s, .inl (some (fun p => com (s.2.2 p), m)))
    | s, _ => SPComp.pure (s, .inl none)
  start_noFail s e := by
    cases s <;> cases e <;>
      solve_by_elim only [*, Assumptions.SPComp.bind_noFail, SPComp.pure_noFail,
        Assumptions.SPComp.sample_noFail]
  resume_noFail s o := by
    rcases s with _ | s <;> rcases o with (_ | α) | _ <;>
      grind [Assumptions.SPComp.bind_noFail, SPComp.pure_noFail, ideal_noFail]
  finish_noFail s o := by
    rcases s with _ | s <;> rcases o with _ | _ | m <;>
      solve_by_elim only [*, Assumptions.SPComp.bind_noFail, SPComp.pure_noFail,
        Assumptions.SPComp.sample_noFail]

/-! ## The hops -/

/-- The protocol with the hidden index `α` fixed and the tree output drawn by `smp` at the
commitment. -/
noncomputable def treeSysAt (α : Idx d) (smp : SPComp (Out P d)) :
    Sys (Option (Idx d × Out P d)) Ev (Pub P C d) where
  init := none
  step := fun s e => match s, e with
    | none, .commit => smp.bind fun o =>
        SPComp.pure (some (α, o), .inl (some (commitOut P com d o)))
    | some s, .commit => SPComp.pure (some s, .inl none)
    | none, .opn => SPComp.pure (none, .inr none)
    | some s, .opn => SPComp.pure (some s, .inr (some (α, s.2.1)))

/-- The view of `treeSys` is the average over the hidden index of the views of `treeSysAt`: the
index is a delayed draw (`Sys.delayedDraw_ofSlot`). -/
theorem view_treeSys (smp : Idx d → SPComp (Out P d)) {ζ : Type}
    (Z : Strat ζ Ev (Pub P C d)) :
    view (treeSys P com d smp) Z =
      (SPComp.sample (Idx d)).bind fun α => view (treeSysAt P com d α (smp α)) Z := by
  have hμ : SPComp.sample (Idx d) = sampleFrom (ofPMF (PMF.uniformFintype (Idx d))) := by
    rw [sample_eq_liftPMF, sampleFrom_ofPMF_eq_liftPMF]
  rw [hμ]
  refine (Sys.delayedDraw_ofSlot (treeSys P com d smp) (fun α => treeSysAt P com d α (smp α))
    _ (fun s => s.map (·.1)) ?_ ?_ ?_ ?_ ?_).view_eq Z
  · intro k; rfl
  · intro s k e hs
    rcases s with _ | ⟨α, o⟩ <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at hs
    subst hs
    cases e <;> rfl
  · intro s k e hs q hq
    rcases s with _ | ⟨α, o⟩ <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at hs
    subst hs
    cases e <;> simp only [treeSysAt, UCTransparent.isOutcome_pure_iff] at hq <;> subst hq <;> rfl
  · intro s e hs
    rcases s with _ | ⟨α, o⟩
    · cases e
      · left
        refine ⟨by rw [← hμ]; rfl, fun k q hq => ?_⟩
        simp only [treeSysAt] at hq
        obtain ⟨o, -, h⟩ := UCTransparent.isOutcome_bind hq
        simp only [UCTransparent.isOutcome_pure_iff] at h
        subst h; rfl
      · right
        exact ⟨fun k => rfl, fun q hq => by
          simp only [treeSys, UCTransparent.isOutcome_pure_iff] at hq; subst hq; rfl⟩
    · simp only [Option.map, reduceCtorEq] at hs
  · rfl

/-- The protocol with the hidden index `α` fixed: the opening does not draw. -/
noncomputable def lateSysAt (α : Idx d) :
    Sys (Option (P.Seed × Option (Idx d))) Ev (Pub P C d) where
  init := none
  step := fun s e => match s, e with
    | none, .commit => (SPComp.sample P.Seed).bind fun k =>
        SPComp.pure (some (k, none),
          .inl (some (fun p => com (leafOut P iv d 0 k p), fun p => (leafOut P iv d 0 k p).1)))
    | some s, .commit => SPComp.pure (some s, .inl none)
    | none, .opn => SPComp.pure (none, .inr none)
    | some (k, _), .opn =>
        SPComp.pure (some (k, some α), .inr (some (α, (expandTree P iv d 0 α k).1)))

/-- The view of `lateSys` is the average over the hidden index of the views of `lateSysAt`. -/
theorem view_lateSys {ζ : Type} (Z : Strat ζ Ev (Pub P C d)) :
    view (lateSys P com iv d) Z =
      (SPComp.sample (Idx d)).bind fun α => view (lateSysAt P com iv d α) Z := by
  have hμ : SPComp.sample (Idx d) = sampleFrom (ofPMF (PMF.uniformFintype (Idx d))) := by
    rw [sample_eq_liftPMF, sampleFrom_ofPMF_eq_liftPMF]
  rw [hμ]
  refine (Sys.delayedDraw_ofSlot (lateSys P com iv d) (fun α => lateSysAt P com iv d α)
    _ (fun s => s.bind (·.2)) ?_ ?_ ?_ ?_ ?_).view_eq Z
  · intro k; rfl
  · intro s k e hs
    rcases s with _ | ⟨kk, a⟩ <;> simp only [Option.bind, reduceCtorEq] at hs
    rcases a with _ | α <;> simp only [Option.some.injEq, reduceCtorEq] at hs
    subst hs
    cases e <;> rfl
  · intro s k e hs q hq
    rcases s with _ | ⟨kk, a⟩ <;> simp only [Option.bind, reduceCtorEq] at hs
    rcases a with _ | α <;> simp only [Option.some.injEq, reduceCtorEq] at hs
    subst hs
    cases e <;> simp only [lateSysAt, UCTransparent.isOutcome_pure_iff] at hq <;> subst hq <;> rfl
  · intro s e hs
    rcases s with _ | ⟨kk, a⟩
    · cases e
      · right
        refine ⟨fun k => rfl, fun q hq => ?_⟩
        have hq' : UCTransparent.IsOutcome
            ((lateSysAt P com iv d (fun _ => false)).step none .commit) q := hq
        simp only [lateSysAt] at hq'
        obtain ⟨o, -, h⟩ := UCTransparent.isOutcome_bind hq'
        simp only [UCTransparent.isOutcome_pure_iff] at h
        subst h; rfl
      · right
        exact ⟨fun k => rfl, fun q hq => by
          simp only [lateSys, UCTransparent.isOutcome_pure_iff] at hq; subst hq; rfl⟩
    · rcases a with _ | α
      · cases e
        · right
          exact ⟨fun k => rfl, fun q hq => by
            simp only [lateSys, UCTransparent.isOutcome_pure_iff] at hq; subst hq; rfl⟩
        · left
          refine ⟨by rw [← hμ]; rfl, fun k q hq => ?_⟩
          simp only [lateSysAt, UCTransparent.isOutcome_pure_iff] at hq; subst hq; rfl
      · simp only [Option.bind, reduceCtorEq] at hs
  · rfl

/-- The state map of `lateSysAt α` to `treeSysAt α`: the root seed `k` goes to the tree
`expandTree α k`. -/
def lateToTree (α : Idx d) : Option (P.Seed × Option (Idx d)) → Option (Idx d × Out P d) :=
  fun t => t.map fun s => (α, expandTree P iv d 0 α s.1)

/-- The state map `lateToTree` commutes with single steps. -/
theorem lateSysAt_map_step (α : Idx d) (t : Option (P.Seed × Option (Idx d))) (e : Ev) :
    SPComp.map (fun p => (lateToTree P iv d α p.1, p.2)) ((lateSysAt P com iv d α).step t e) =
      (treeSysAt P com d α (real P iv d 0 α)).step (lateToTree P iv d α t) e := by
  rcases t with _ | ⟨k, x⟩ <;> cases e
  · simp only [lateSysAt, treeSysAt, real, lateToTree, SPComp.map, SPComp.bind_assoc,
      SPComp.pure_bind, Option.map]
    congr 1; funext k
    simp only [commitOut, expandTree_leaf]
  · simp [lateSysAt, treeSysAt, SPComp.map, lateToTree]
  · simp [lateSysAt, treeSysAt, SPComp.map, lateToTree]
  · simp [lateSysAt, treeSysAt, SPComp.map, lateToTree]

/-- At a fixed hidden index, the protocol is the protocol on the real tree: the state map sends
the root seed `k` to the tree `expandTree α k`. -/
theorem lateSysAt_realizes_treeSysAt (α : Idx d) :
    Realizes (lateSysAt P com iv d α) (treeSysAt P com d α (real P iv d 0 α)) (fun _ _ => 0) :=
  UCTransparent.realizes_zero_of_stepMap _ _ (lateToTree P iv d α) rfl
    (lateSysAt_map_step P com iv d α)

/-- **Hop 1.** The draw of the hidden index moves from the opening to the commitment. -/
theorem lateSys_realizes_treeSys :
    Realizes (lateSys P com iv d) (treeSys P com d (real P iv d 0)) (fun _ _ => 0) := by
  intro ζ
  have hv : (view (lateSys P com iv d) : Strat ζ Ev (Pub P C d) → SPComp ζ) =
      view (treeSys P com d (real P iv d 0)) := by
    funext Z
    rw [view_lateSys, view_treeSys]
    congr 1; funext α
    exact UCTransparent.view_eq_of_stepMap _ _ (lateToTree P iv d α) rfl
      (lateSysAt_map_step P com iv d α) Z
  rw [hv]
  exact UCConcrete.DistC.refl _

/-- The protocol at a fixed hidden index and tree output. -/
noncomputable def fixedSys (α : Idx d) (o : Out P d) : Sys Bool Ev (Pub P C d) where
  init := false
  step := fun b e => match b, e with
    | false, .commit => SPComp.pure (true, .inl (some (commitOut P com d o)))
    | true, .commit => SPComp.pure (true, .inl none)
    | false, .opn => SPComp.pure (false, .inr none)
    | true, .opn => SPComp.pure (true, .inr (some (α, o.1)))

/-- The distinguisher of the environment `Z` at the hidden index `α`: the run of `Z` on the
protocol at `α` and the given tree output. -/
noncomputable def treeDist {ζ : Type} (Z : Env (Strat ζ Ev (Pub P C d)) ζ) (α : Idx d) :
    Out P d → SPComp Bool :=
  fun o => (view (fixedSys P com d α o) Z.input).bind Z.dist

/-- Replace the heap by `h`. -/
noncomputable def putHeap (h : Heap) : SPComp Unit := fun _ => SDistr.pure ((), h)

/-- The distinguisher `treeDist` run from the initial heap of `Z`: a write of that heap, then
`treeDist`. -/
noncomputable def heapDist {ζ : Type} (Z : Env (Strat ζ Ev (Pub P C d)) ζ) (α : Idx d) :
    Out P d → SPComp Bool :=
  fun o => (putHeap Z.heap).bind fun _ => treeDist P com d Z α o

/-- The bound: the average over the hidden index of the hiding advantage of `heapDist`. -/
noncomputable def hidingGap {ζ : Type} (Z : Env (Strat ζ Ev (Pub P C d)) ζ) : ℝ≥0∞ :=
  ∑ α : Idx d, ((2 : ℝ≥0∞) ^ d)⁻¹ *
    AdvantageA (real P iv d 0 α) (ideal P iv d 0 α) (heapDist P com d Z α)

/-- A lifted distribution followed by a write of the heap `h` and `D` is, from any heap, the
distribution followed by `D` from `h`. -/
theorem liftPMF_bind_putHeap_apply {γ : Type} (μ : PMF γ) (D : γ → SPComp Bool) (h h' : Heap) :
    SPComp.bind (liftPMF μ) (fun o => SPComp.bind (putHeap h) fun _ => D o) h' =
      SPComp.bind (liftPMF μ) D h := by
  rw [liftPMF_bind_apply, liftPMF_bind_apply]
  congr 1; funext o
  simp [SPComp.bind, putHeap, SDistr.pure_bind]

/-- The real tree sampler is a lifted distribution. -/
theorem real_liftPMF (P : GgmPrg) (iv : P.Iv) (d a : ℕ) (α : Idx d) :
    ∃ μ : PMF (Out P d), real P iv d a α = liftPMF μ :=
  ⟨_, by unfold real; rw [sample_eq_liftPMF]; exact liftPMF_bind_pure _ _⟩

/-- Every hybrid of the tree sampler is a lifted distribution. -/
theorem hyb_liftPMF (P : GgmPrg) (iv : P.Iv) (d a : ℕ) (α : Idx d) (i : ℕ) :
    ∃ μ : PMF (Out P d), hyb P iv d a α i = liftPMF μ := by
  induction d generalizing a i with
  | zero =>
    cases i with
    | zero => rw [hyb_zero]; exact real_liftPMF P iv 0 a α
    | succ i => exact ⟨_, by simp only [hyb]; rw [sample_eq_liftPMF]; exact liftPMF_bind_pure _ _⟩
  | succ d ih =>
    cases i with
    | zero => rw [hyb_zero]; exact real_liftPMF P iv _ a α
    | succ i =>
      obtain ⟨μ, hμ⟩ := ih (childIdx a (α 0)) (Fin.tail α) i
      refine ⟨(PMF.uniformFintype P.Seed).bind fun off => μ.map (combine P iv a α off), ?_⟩
      simp only [hyb, hμ, liftPMF_bind_pure]
      rw [sample_eq_liftPMF, liftPMF_bind_liftPMF]

/-- Averaging over a uniform prefix: the advantage between `sample γ >>= f` and
`sample γ >>= g` is at most the average of the advantages between `f x` and `g x`. -/
theorem advantage_bind_sample_le_avg {γ : Type} [Fintype γ] [Nonempty γ]
    (f g : γ → SPComp Bool) :
    Advantage ((SPComp.sample γ).bind f) ((SPComp.sample γ).bind g) ≤
      ∑ x : γ, (Fintype.card γ : ℝ≥0∞)⁻¹ * Advantage (f x) (g x) := by
  change (prTrue ((SPComp.sample γ).bind f) Heap.empty -
      prTrue ((SPComp.sample γ).bind g) Heap.empty) ⊔
    (prTrue ((SPComp.sample γ).bind g) Heap.empty -
      prTrue ((SPComp.sample γ).bind f) Heap.empty) ≤ _
  rw [prTrue_bind_sample, prTrue_bind_sample]
  have hf : ∀ x, prTrue (f x) Heap.empty ≤ Advantage (f x) (g x) + prTrue (g x) Heap.empty :=
    fun x => le_tsub_add.trans (add_le_add_left (le_max_left _ _) _)
  have hg : ∀ x, prTrue (g x) Heap.empty ≤ Advantage (f x) (g x) + prTrue (f x) Heap.empty :=
    fun x => le_tsub_add.trans (add_le_add_left (le_max_right _ _) _)
  refine max_le ?_ ?_ <;>
  · rw [tsub_le_iff_right, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => by
      rw [← mul_add]; gcongr; first | exact hf x | exact hg x

/-- With the tree output `o` fixed, the protocol on the states `none` and `some (α, o)` is
`fixedSys α o`. -/
theorem view_treeSysAt_pure (α : Idx d) (o : Out P d) {ζ : Type} (Z : Strat ζ Ev (Pub P C d)) :
    view (treeSysAt P com d α (SPComp.pure o)) Z = view (fixedSys P com d α o) Z := by
  have hpure : ∀ t e, (t = none ∨ t = some (α, o)) → ∃ x,
      (treeSysAt P com d α (SPComp.pure o)).step t e = SPComp.pure x ∧
        (x.1 = none ∨ x.1 = some (α, o)) := by
    intro t e ht
    rcases ht with rfl | rfl <;> cases e
    · exact ⟨(some (α, o), .inl (some (commitOut P com d o))), by simp [treeSysAt], .inr rfl⟩
    · exact ⟨(none, .inr none), by simp [treeSysAt], .inl rfl⟩
    · exact ⟨(some (α, o), .inl none), by simp [treeSysAt], .inr rfl⟩
    · exact ⟨(some (α, o), .inr (some (α, o.1))), by simp [treeSysAt], .inr rfl⟩
  refine UCTransparent.view_eq_of_stepMap_on _ _ (fun t => t = none ∨ t = some (α, o))
    (fun t => t.isSome) (.inl rfl) rfl ?_ ?_ Z
  · intro t e ht
    obtain ⟨x, hx, hx'⟩ := hpure t e ht
    exact ⟨Unit, SPComp.pure (), fun _ => x, by rw [hx]; simp [SPComp.pure_bind], fun _ => hx'⟩
  · intro t e ht
    rcases ht with rfl | rfl <;> cases e <;>
      simp [treeSysAt, fixedSys, SPComp.map, SPComp.pure_bind]

/-- The view of the protocol with the hidden index `α` fixed and a lifted tree sampler is the
average of the views of the protocol at `α` and the tree output (a delayed draw of the tree
output). -/
theorem view_treeSysAt (α : Idx d) (μ : PMF (Out P d)) {ζ : Type}
    (Z : Strat ζ Ev (Pub P C d)) :
    view (treeSysAt P com d α (liftPMF μ)) Z =
      (liftPMF μ).bind fun o => view (fixedSys P com d α o) Z := by
  have hμ : liftPMF μ = sampleFrom (ofPMF μ) := (sampleFrom_ofPMF_eq_liftPMF μ).symm
  rw [hμ]
  refine ((Sys.delayedDraw_ofSlot (treeSysAt P com d α (sampleFrom (ofPMF μ)))
    (fun o => treeSysAt P com d α (SPComp.pure o)) μ (fun s => s.map (·.2)) ?_ ?_ ?_ ?_ ?_).view_eq
    Z).trans ?_
  · intro o; rfl
  · intro s o e hs
    rcases s with _ | ⟨α', o'⟩ <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at hs
    subst hs
    cases e <;> rfl
  · intro s o e hs q hq
    rcases s with _ | ⟨α', o'⟩ <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at hs
    subst hs
    cases e <;> simp only [treeSysAt, UCTransparent.isOutcome_pure_iff] at hq <;> subst hq <;> rfl
  · intro s e hs
    rcases s with _ | ⟨α', o'⟩
    · cases e
      · left
        refine ⟨by simp only [treeSysAt, SPComp.pure_bind], fun o q hq => ?_⟩
        simp only [treeSysAt, SPComp.pure_bind, UCTransparent.isOutcome_pure_iff] at hq
        subst hq; rfl
      · right
        exact ⟨fun o => rfl, fun q hq => by
          simp only [treeSysAt, UCTransparent.isOutcome_pure_iff] at hq; subst hq; rfl⟩
    · simp only [Option.map, reduceCtorEq] at hs
  · rfl
  · congr 1; funext o
    exact view_treeSysAt_pure P com d α o Z

/-- **Hop 2.** The tree to the simulated tree: the average of the hiding advantages. -/
theorem adv_treeSys_le {ζ : Type} (Z : Env (Strat ζ Ev (Pub P C d)) ζ) :
    adv (treeSys P com d (real P iv d 0)) (treeSys P com d (ideal P iv d 0)) Z ≤
      hidingGap P com iv d Z := by
  have key : ∀ smp : Idx d → SPComp (Out P d), (∀ α, ∃ μ : PMF (Out P d), smp α = liftPMF μ) →
      (view (treeSys P com d smp) Z.input).bind Z.dist =
        (SPComp.sample (Idx d)).bind fun α => (smp α).bind (treeDist P com d Z α) := by
    intro smp hsmp
    rw [view_treeSys, SPComp.bind_assoc]
    congr 1; funext α
    obtain ⟨μ, hμ⟩ := hsmp α
    rw [hμ, view_treeSysAt, SPComp.bind_assoc]
    rfl
  have hreal : ∀ α, ∃ μ : PMF (Out P d), real P iv d 0 α = liftPMF μ :=
    fun α => real_liftPMF P iv d 0 α
  have hideal : ∀ α, ∃ μ : PMF (Out P d), ideal P iv d 0 α = liftPMF μ :=
    fun α => hyb_liftPMF P iv d 0 α _
  have hmove : ∀ smp : Idx d → SPComp (Out P d), (∀ α, ∃ μ : PMF (Out P d), smp α = liftPMF μ) →
      prTrue ((SPComp.sample (Idx d)).bind fun α => (smp α).bind (treeDist P com d Z α)) Z.heap =
        prTrue ((SPComp.sample (Idx d)).bind fun α => (smp α).bind (heapDist P com d Z α))
          Heap.empty := by
    intro smp hsmp
    rw [prTrue_bind_sample, prTrue_bind_sample]
    refine Finset.sum_congr rfl fun α _ => ?_
    obtain ⟨μ, hμ⟩ := hsmp α
    rw [hμ]
    unfold prTrue heapDist
    rw [liftPMF_bind_putHeap_apply]
  rw [UCTransparent.adv_eq, key _ hreal, key _ hideal, hmove _ hreal, hmove _ hideal]
  refine (advantage_bind_sample_le_avg _ _).trans ?_
  unfold hidingGap AdvantageA
  have hc : (Fintype.card (Idx d) : ℝ≥0∞) = 2 ^ d := by
    simp [Idx]
  rw [hc]

/-- The permutation of a seed and leaf pair: the pair of a fresh seed and the mask that gives
the old commitment, with the old seed as the second component. -/
def maskPerm {Sd X1 C : Type} {com : Sd × X1 → C} (h : MaskLaw com) :
    (Sd × X1) × Sd ≃ (Sd × X1) × Sd where
  toFun q := ((q.2, h.unmask q.2 (com q.1)), q.1.1)
  invFun r := ((r.2, h.unmask r.2 (com r.1)), r.1.1)
  left_inv q := by simp [h.right, h.left]
  right_inv r := by simp [h.right, h.left]

/-- With the leaf pair resampled through the mask law, a uniform leaf pair is unchanged: the
new leaf seed is uniform, and the mask is the one that gives the old commitment. -/
theorem leaf_resample {Sd X1 C : Type} [Fintype Sd] [Nonempty Sd] [Fintype X1] [Nonempty X1]
    {com : Sd × X1 → C} (h : MaskLaw com) :
    (SPComp.sample (Sd × X1)).bind (fun z => (SPComp.sample Sd).bind fun x =>
      SPComp.pure (x, h.unmask x (com z))) = SPComp.sample (Sd × X1) := by
  have hsamp : ∀ {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (e : A ≃ B),
      (SPComp.sample A).bind (fun a => SPComp.pure (e a)) = SPComp.sample B := by
    intro A B _ _ _ _ e
    rw [sample_eq_liftPMF, sample_eq_liftPMF, liftPMF_bind_pure, PMF.uniformFintype_map_equiv]
  have h1 : (SPComp.sample (Sd × X1)).bind (fun z => (SPComp.sample Sd).bind fun x =>
      SPComp.pure (x, h.unmask x (com z))) =
      ((SPComp.sample ((Sd × X1) × Sd)).bind fun q => SPComp.pure (maskPerm h q)).bind
        fun r => SPComp.pure r.1 := by
    simp [SPComp.sample_prod_eq, maskPerm, SPComp.bind_assoc, SPComp.pure_bind]
  rw [h1, hsamp (maskPerm h), SPComp.sample_prod_eq]
  simp [SPComp.bind_assoc, SPComp.pure_bind]

/-- The tree output `o` with the pair at leaf `α` replaced by the seed `x` and the mask that
gives the commitment of the old pair. -/
def setLeaf {P : GgmPrg} {C : Type} {com : P.Sd × P.X1 → C} (h : MaskLaw com) {d : ℕ}
    (α : Idx d) (o : Out P d) (x : P.Sd) : Out P d :=
  (o.1, Function.update o.2 α (x, h.unmask x (com (o.2 α))))

/-- Setting the leaf at the hidden index commutes with `combine`. -/
theorem combine_update (P : GgmPrg) (iv : P.Iv) {d : ℕ} (a : ℕ) (α : Fin (d + 1) → Bool)
    (off : P.Seed) (sub : Out P d) (z : P.Sd × P.X1) :
    combine P iv a α off (sub.1, Function.update sub.2 (Fin.tail α) z) =
      ((combine P iv a α off sub).1, Function.update (combine P iv a α off sub).2 α z) := by
  unfold combine
  refine Prod.ext rfl (funext fun p => ?_)
  by_cases hp : p = α
  · subst hp; simp
  · grind [Function.update_of_ne, Fin.cons_self_tail]

/-- Every hybrid of the sampler that has the uniform leaf pair at `α` is a core with the pair
at `α` set afterwards. -/
theorem ideal_split (P : GgmPrg) (iv : P.Iv) (d a : ℕ) (α : Idx d) :
    ∃ core : SPComp (Out P d), ideal P iv d a α = core.bind fun o =>
      (SPComp.sample (P.Sd × P.X1)).bind fun z => SPComp.pure (o.1, Function.update o.2 α z) := by
  induction d generalizing a with
  | zero =>
    refine ⟨SPComp.pure (fun i => i.elim0, fun _ => Classical.arbitrary _), ?_⟩
    simp only [ideal, hyb, SPComp.pure_bind]
    congr 1; funext z
    congr 1
    refine Prod.ext rfl (funext fun p => ?_)
    rw [Subsingleton.elim p α]; simp
  | succ d ih =>
    obtain ⟨core, hc⟩ := ih (childIdx a (α 0)) (Fin.tail α)
    refine ⟨(SPComp.sample P.Seed).bind fun off => core.bind fun o =>
      SPComp.pure (combine P iv a α off o), ?_⟩
    have hc' : hyb P iv d (childIdx a (α 0)) (Fin.tail α) (d + 1) = _ := hc
    simp only [ideal, hyb, hc', SPComp.bind_assoc, SPComp.pure_bind, combine_update]

/-- Resampling the seed at the hidden leaf of the simulated tree through the mask law leaves
the simulated tree unchanged. -/
theorem ideal_resample (P : GgmPrg) {C : Type} {com : P.Sd × P.X1 → C} (h : MaskLaw com)
    (iv : P.Iv) (d a : ℕ) (α : Idx d) :
    (ideal P iv d a α).bind (fun o => (SPComp.sample P.Sd).bind fun x =>
      SPComp.pure (setLeaf h α o x)) = ideal P iv d a α := by
  obtain ⟨core, hc⟩ := ideal_split P iv d a α
  rw [hc]
  simp only [SPComp.bind_assoc, SPComp.pure_bind, setLeaf, Function.update_idem,
    Function.update_self]
  congr 1; funext o
  calc _ = ((SPComp.sample (P.Sd × P.X1)).bind fun z => (SPComp.sample P.Sd).bind fun x =>
        SPComp.pure (x, h.unmask x (com z))).bind
        (fun w => SPComp.pure (o.1, Function.update o.2 α w)) := by
        simp [SPComp.bind_assoc, SPComp.pure_bind]
    _ = _ := by rw [leaf_resample h]

/-- The commitment output of a resampled tree. -/
theorem commitOut_setLeaf (P : GgmPrg) {C : Type} (com : P.Sd × P.X1 → C) (h : MaskLaw com)
    (d : ℕ) (α : Idx d) (o : Out P d) (x : P.Sd) :
    commitOut P com d (setLeaf h α o x) =
      (fun p => com (o.2 p), Function.update (fun p => (o.2 p).1) α x) := by
  unfold commitOut setLeaf
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
  · by_cases hp : p = α
    · subst hp; simp [h.right]
    · simp [Function.update_of_ne hp]
  · by_cases hp : p = α
    · subst hp; simp
    · simp [Function.update_of_ne hp]

/-- **Hop 3.** Under the mask law, the protocol on the simulated tree is the simulator running
with the functionality: the seed of the hidden leaf is uniform and independent of its
commitment. -/
theorem treeSys_ideal_realizes_fbavc (h : MaskLaw com) :
    Realizes (treeSys P com d (ideal P iv d 0)) ((bavcSim P com iv d).withSub (fbavc P d))
      (fun _ _ => 0) := by
  intro ζ
  let Inv : Option (Idx d × Out P d) × (Option (Idx d) × Option (Idx d → P.Sd)) → Prop :=
    fun t => t = (none, (none, none)) ∨ ∃ α o m, t = (some (α, o), (some α, some m))
  let g : Option (Idx d × Out P d) × (Option (Idx d) × Option (Idx d → P.Sd)) →
      Option (Idx d × Out P d) := fun t =>
    match t with
    | (some (α, o), (_, some m)) => some (α, setLeaf h α o (m α))
    | _ => none
  have s1 : ((bavcSim P com iv d).withSub (fbavc P d)).step (none, (none, none)) .commit =
      (SPComp.sample (Idx d)).bind fun α => (ideal P iv d 0 α).bind fun o =>
        (SPComp.sample P.Sd).bind fun x => SPComp.pure
          ((some (α, o), (some α, some (Function.update (fun p => (o.2 p).1) α x))),
            .inl (some (fun p => com (o.2 p), Function.update (fun p => (o.2 p).1) α x))) := by
    simp [MultiHybrid.withSub, bavcSim, fbavc, MultiHybrid.drive, SPComp.bind_assoc,
      SPComp.pure_bind]
  have s2 : ((bavcSim P com iv d).withSub (fbavc P d)).step (none, (none, none)) .opn =
      SPComp.pure ((none, (none, none)), .inr none) := by
    simp [MultiHybrid.withSub, bavcSim, fbavc, MultiHybrid.drive, SPComp.pure_bind]
  have s3 : ∀ α o m, ((bavcSim P com iv d).withSub (fbavc P d)).step
      (some (α, o), (some α, some m)) .commit =
      SPComp.pure ((some (α, o), (some α, some m)), .inl none) := by
    intro α o m
    simp [MultiHybrid.withSub, bavcSim, fbavc, MultiHybrid.drive, SPComp.pure_bind]
  have s4 : ∀ α o m, ((bavcSim P com iv d).withSub (fbavc P d)).step
      (some (α, o), (some α, some m)) .opn =
      SPComp.pure ((some (α, o), (some α, some m)), .inr (some (α, o.1))) := by
    intro α o m
    simp [MultiHybrid.withSub, bavcSim, fbavc, MultiHybrid.drive, SPComp.pure_bind]
  have hv : (view (treeSys P com d (ideal P iv d 0)) : Strat ζ Ev (Pub P C d) → SPComp ζ) =
      view ((bavcSim P com iv d).withSub (fbavc P d)) := by
    funext Z
    refine (UCTransparent.view_eq_of_stepMap_on _ _ Inv g (Or.inl rfl) rfl ?_ ?_ Z).symm
    · intro t e ht
      rcases ht with rfl | ⟨α, o, m, rfl⟩ <;> cases e
      · rw [s1]
        refine ⟨Idx d × Out P d × P.Sd, (SPComp.sample (Idx d)).bind fun α =>
          (ideal P iv d 0 α).bind fun o => (SPComp.sample P.Sd).bind fun x =>
            SPComp.pure (α, o, x), fun w => ((some (w.1, w.2.1), (some w.1, some
              (Function.update (fun p => (w.2.1.2 p).1) w.1 w.2.2))),
              .inl (some (fun p => com (w.2.1.2 p),
                Function.update (fun p => (w.2.1.2 p).1) w.1 w.2.2))), ?_,
          fun w => Or.inr ⟨_, _, _, rfl⟩⟩
        simp [SPComp.bind_assoc, SPComp.pure_bind]
      · rw [s2]
        exact ⟨Unit, SPComp.pure (), fun _ => ((none, (none, none)), .inr none),
          by simp [SPComp.pure_bind], fun _ => Or.inl rfl⟩
      · rw [s3]
        exact ⟨Unit, SPComp.pure (), fun _ => ((some (α, o), (some α, some m)), .inl none),
          by simp [SPComp.pure_bind], fun _ => Or.inr ⟨_, _, _, rfl⟩⟩
      · rw [s4]
        exact ⟨Unit, SPComp.pure (), fun _ =>
          ((some (α, o), (some α, some m)), .inr (some (α, o.1))),
          by simp [SPComp.pure_bind], fun _ => Or.inr ⟨_, _, _, rfl⟩⟩
    · intro t e ht
      rcases ht with rfl | ⟨α, o, m, rfl⟩ <;> cases e
      · change _ = (treeSys P com d (ideal P iv d 0)).step none .commit
        rw [s1]
        simp only [treeSys, g, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind,
          Function.update_self]
        congr 1; funext α
        calc _ = ((ideal P iv d 0 α).bind fun o => (SPComp.sample P.Sd).bind fun x =>
              SPComp.pure (setLeaf h α o x)).bind (fun o =>
              SPComp.pure (some (α, o), .inl (some (commitOut P com d o)))) := by
              simp [SPComp.bind_assoc, SPComp.pure_bind, commitOut_setLeaf]
          _ = _ := by rw [ideal_resample P h iv d 0 α]
      · rw [s2]
        simp [treeSys, g, SPComp.map, SPComp.pure_bind]
      · rw [s3]
        simp [treeSys, g, SPComp.map, SPComp.pure_bind]
      · rw [s4]
        simp [treeSys, g, setLeaf, SPComp.map, SPComp.pure_bind]
  rw [hv]
  exact UCConcrete.DistC.refl _

/-- **The GGM tree realizes the index-first `F_BAVC`** behind `bavcSim`, for an honest prover
and a verifier that draws the hidden index, for every environment, with the average hiding
advantage as bound (genuine UC). -/
theorem bavc_realizes_fbavc (h : MaskLaw com) :
    Realizes (lateSys P com iv d) ((bavcSim P com iv d).withSub (fbavc P d))
      (fun _ Z => hidingGap P com iv d Z) := by
  intro ζ Z
  change adv (lateSys P com iv d) ((bavcSim P com iv d).withSub (fbavc P d)) Z ≤ _
  have h1 := lateSys_realizes_treeSys P com iv d ζ Z
  have h2 := adv_treeSys_le P com iv d Z
  have h3 := treeSys_ideal_realizes_fbavc P com iv d h ζ Z
  have tri : ∀ {τ υ υ' : Type} (R : Sys τ Ev (Pub P C d)) (I : Sys υ Ev (Pub P C d))
      (J : Sys υ' Ev (Pub P C d)), adv R J Z ≤ adv R I Z + adv I J Z :=
    fun _ _ _ => absDiff_triangle _ _ _
  have e1 : adv (lateSys P com iv d) (treeSys P com d (real P iv d 0)) Z ≤ 0 := h1
  have e3 : adv (treeSys P com d (ideal P iv d 0)) ((bavcSim P com iv d).withSub (fbavc P d))
      Z ≤ 0 := h3
  calc _ ≤ adv (lateSys P com iv d) (treeSys P com d (real P iv d 0)) Z +
        (adv (treeSys P com d (real P iv d 0)) (treeSys P com d (ideal P iv d 0)) Z +
        adv (treeSys P com d (ideal P iv d 0)) ((bavcSim P com iv d).withSub (fbavc P d)) Z) :=
        (tri _ (treeSys P com d (real P iv d 0)) _).trans
          (by gcongr; exact tri _ (treeSys P com d (ideal P iv d 0)) _)
    _ ≤ 0 + (hidingGap P com iv d Z + 0) := by gcongr
    _ = _ := by simp

/-- The bound in PRG advantages: for each hidden index, the node-PRG advantages along its path
and the leaf-PRG advantage at its leaf, of the reductions of `GgmTreeV3.ggm_hiding`. -/
theorem hidingGap_le {ζ : Type} (Z : Env (Strat ζ Ev (Pub P C d)) ζ) :
    hidingGap P com iv d Z ≤ ∑ α : Idx d, ((2 : ℝ≥0∞) ^ d)⁻¹ *
      (∑ i ∈ Finset.range d, FAEST.PRG_Adv (nodeScheme P iv (pathIdx d 0 α i))
          (nodeRed P iv d 0 α i (heapDist P com d Z α)) +
        CatCrypt.Examples.PRG.PRG_Adv (leafScheme P iv (leafIdx d 0 α))
          (leafRed P iv d 0 α (heapDist P com d Z α))) := by
  refine Finset.sum_le_sum fun α _ => ?_
  gcongr
  exact ggm_hiding P iv d 0 α _

/-! ## The simulator is opaque -/

/-- The public part of an output of the protocol: the leaf commitments and the opening, without
the messages of the prover. -/
def pubOut : Pub P C d → Option (Idx d → C) ⊕ Option (Idx d × (Fin d → P.Seed))
  | .inl o => .inl (o.map Prod.fst)
  | .inr o => .inr o

/-- The public part of an answer of the functionality: the hidden index, and whether messages
were given, without the messages. -/
def fOutPub : FOut P d → Option (Idx d) ⊕ Bool
  | .inl a => .inl a
  | .inr m => .inr m.isSome

/-- The view of the protocol interface: every event is public, an output is public up to the
messages of the prover. -/
def outerView : UCTransparent.PubView Ev (Pub P C d) :=
  UCTransparent.PubView.ofProj id (pubOut P (C := C) d)

/-- The view of the interface of the functionality: every event is public, an answer is public
up to the messages it gives. -/
def funcView : UCTransparent.PubView (FEv P d) (FOut P d) :=
  UCTransparent.PubView.ofProj id (fOutPub P d)

/-- Two runs of one computation from equal heaps are coupled with equal heaps and results
related by a reflexive relation. -/
theorem rHoare_self {α : Type} (c : SPComp α) (Q : α → α → Prop) (hQ : ∀ a, Q a a) :
    Relational.rHoare Relational.eqPre c c (fun a h a' h' => h = h' ∧ Q a a') :=
  Relational.rHoare_conseq (fun _ _ hh => hh)
    (fun _ _ _ _ hp => by obtain ⟨rfl, rfl⟩ := hp; exact ⟨rfl, hQ _⟩) (Relational.rHoare_refl c)

/-- **The simulator is opaque**: its leaf commitments and openings, and the events it sends to
the functionality, depend on the answers of the functionality only through the hidden index;
the messages of the functionality reach only the message part of its outputs. -/
theorem bavcSim_opaque :
    (bavcSim P com iv d).Opaque (outerView P (C := C) d) (funcView P d) := by
  refine ⟨Eq, rfl, ?_, ?_, ?_⟩
  · rintro s _ e _ rfl rfl
    exact rHoare_self _ _ fun r => ⟨rfl, by rcases r with ⟨_, _ | _⟩ <;> rfl⟩
  · rintro s _ o o' rfl ho
    rcases o with a | m <;> rcases o' with a' | m'
    · have : a = a' := by simpa [funcView, UCTransparent.PubView.ofProj, fOutPub] using ho
      subst this
      exact rHoare_self _ _ fun r => ⟨rfl, by rcases r with ⟨_, _ | _⟩ <;> rfl⟩
    · simp [funcView, UCTransparent.PubView.ofProj, fOutPub] at ho
    · simp [funcView, UCTransparent.PubView.ofProj, fOutPub] at ho
    · rcases s with _ | s <;> exact Relational.rHoare_ret fun _ _ hh => ⟨hh, rfl, rfl⟩
  · rintro s _ o o' rfl ho
    rcases o with a | m <;> rcases o' with a' | m'
    · rcases s with _ | s <;> exact Relational.rHoare_ret fun _ _ hh => ⟨hh, rfl, rfl⟩
    · simp [funcView, UCTransparent.PubView.ofProj, fOutPub] at ho
    · simp [funcView, UCTransparent.PubView.ofProj, fOutPub] at ho
    · have hs : m.isSome = m'.isSome := by
        simpa [funcView, UCTransparent.PubView.ofProj, fOutPub] using ho
      rcases s with _ | s <;> rcases m with _ | m <;> rcases m' with _ | m' <;>
        simp at hs <;> exact Relational.rHoare_ret fun _ _ hh => ⟨hh, rfl, rfl⟩

/-- Every step of the functionality is heap-independent. -/
theorem fbavc_isPure (t : Option (Idx d) × Option (Idx d → P.Sd)) (e : FEv P d) :
    SPComp.IsPure ((fbavc P d).step t e) := by
  rcases t with ⟨_ | α, _ | m⟩ <;> cases e <;> simp only [fbavc] <;>
    solve_by_elim only [SPComp.bind_isPure, SPComp.pure_isPure, SPComp.sample_isPure]

/-- The event `idle` of the functionality leaves every state unchanged with an empty answer. -/
theorem fbavc_idleAt : MultiHybrid.IdleAt (fbavc P d) .idle (.inl none) := by
  rintro ⟨_ | α, _ | m⟩ <;> rfl

/-- **The GGM tree realizes `F_BAVC` behind the opaque simulator `bavcSim`**, for every
environment, with bound `hidingGap` (genuine UC). This is the hypothesis `h₁` of
`RealizesSim.compose_ofMultiHybrid` with `fbavc` as the intermediate system. -/
theorem bavc_realizesSim_fbavc (h : MaskLaw com) :
    UCTransparent.RealizesSim (lateSys P com iv d) (fbavc P d)
      (UCTransparent.Simulator.ofMultiHybrid (bavcSim P com iv d) (bavcSim_opaque P com iv d))
      (fun _ Z => hidingGap P com iv d Z) :=
  bavc_realizes_fbavc P com iv d h

end Systems

/-! ## The VOLE relation of the opened messages -/

/-- **The VOLE relation.** For messages `m` in a module over `K` and positions embedded in `K`
by `e`, the value `Q` computed from the messages opened at `Δ` is `Δ·u - V` with `u = ∑ m i`
and `V = ∑ e i • m i`. -/
theorem vole_correlation {K M ι : Type} [Field K] [AddCommGroup M] [Module K M] [Fintype ι]
    [DecidableEq ι] (e : ι → K) (Δ : ι) (m : ι → M) :
    ∑ i ∈ Finset.univ.erase Δ, (e Δ - e i) • m i = e Δ • ∑ i, m i - ∑ i, e i • m i := by
  have h0 : (e Δ - e Δ) • m Δ = 0 := by simp
  have h1 := Finset.sum_erase (s := Finset.univ) (f := fun i => (e Δ - e i) • m i) (a := Δ) h0
  rw [h1]
  simp only [sub_smul, Finset.sum_sub_distrib, Finset.smul_sum]

end CatCrypt.Crypto.FAEST.UCBavc

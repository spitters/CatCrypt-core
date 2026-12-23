/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Budget

/-!
# The deduction criterion by values with a budget

A simulator deduces a protocol against a side when, at every enabled activation, it meets the
side's precondition and the values its terms compute are the condition and the output of the
protocol. This is the criterion for a simulator whose terms on the side equal the protocol's only
in value, such as one that compares its input with a challenge before a decryption: the
syntactic criteria `SimProto.deduces_of_proj_pot` and `SimProto.deduces_of_proj_budget` do not
apply to it, since its projection differs from the protocol's terms.

The criterion here discharges the counter part of the precondition by the budget of the
simulator, as `SimProto.deduces_of_proj_pot` does, with the invariant `SimProto.budgetInv`.
Against the side of a slot specification it is `SimProto.deduces_of_val_budget`, the value form
of `SimProto.deduces_of_proj_budget`: the side's precondition reduces to the user part
`SlotSpec.preU` at every enabled activation.

Its consumers are the deductions of a CCA2 replay side, whose answers are values: the
multi-challenge IND-CCA2 rule (`CryptoRule/Games/CCA2Multi.lean`), the NSL protocol
(`Examples/NSL.lean`) and the CCA deduction (`CCA.lean`).

## Main results

* `SimProto.run_prog_of_val` — one enabled activation from its precondition and values.
* `SimProto.budgetInv_nil`, `SimProto.budgetInv_stepK` — `budgetInv` holds initially and is kept
  by the steps of the protocol.
* `SimProto.deduces_of_val_pot` — the criterion by values with the invariant `budgetInv`.
* `SimProto.deduces_of_val_budget` — the criterion by values against the side of a slot
  specification.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic

variable {N : NameSig} {F : FunSig N}

namespace SimProto

variable {I : GameIface N F} {A : ActSig} (S : EquivSide I)

/-- **One activation by values.** An enabled activation that meets the side's precondition, and
whose condition and output values are those of `P`, runs to the step of `P` and the replayed state
of the new history. -/
theorem run_prog_of_val (D : SimProto I A) (P : SqProto N F A) (hdep : D.dep = P.dep)
    (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) (hen : P.Enabled h e.act e.ix)
    (hpre : D.StepPre S ν h e)
    (hcv : P.condVal ν e.act e.ix e.inp = ((D.cond e.act e.ix).val S ν h e.inp []).isTrue)
    (hov : (histExec h && P.condVal ν e.act e.ix e.inp) = true →
      P.outVal ν e.act e.ix e.inp = (D.out e.act e.ix).val S ν h e.inp []) :
    OracleAdv.run (S.game.oracle (S.lens.get ν)) (D.prog ν h e) (D.replay S ν h) =
      PMF.pure (P.stepK ν h e, D.replay S ν (P.stepK ν h e).1) := by
  have hen' : D.Enabled h e.act e.ix := (enabled_iff hdep h _ _).2 hen
  obtain ⟨hpc, hpo⟩ := hpre
  simp only [prog, SqProto.stepK, hen, hen', ite_true, OracleAdv.run_bind,
    DTm.run_sim S ν h e.inp _ [] _ hpc, PMF.pure_bind, hcv]
  cases hx : (histExec h && ((D.cond e.act e.ix).val S ν h e.inp []).isTrue)
  · simp [replay, stepPost, hx]
  · have hov' := hov (by rw [hcv]; exact hx)
    simp [OracleAdv.run_bind, DTm.run_sim S ν h e.inp _ [] _ (hpo hx), replay, stepPost, hx, hov']

/-- The invariant `budgetInv` holds at the empty history when `Inv` and the state invariant hold
initially and the initial counter plus the budget is at most `B`. -/
theorem budgetInv_nil (D : SimProto I A) (Rs : NameVal N → S.game.State → Prop)
    (μ : S.game.State → ℕ) (B : ℕ) (Inv : NameVal N → SqHist F A → Prop)
    (hR0 : ∀ ν, Rs ν S.game.init) (hμ0 : μ S.game.init + D.budget ≤ B)
    (hinit : ∀ ν, Inv ν []) (ν : NameVal N) : D.budgetInv S Rs μ B Inv ν [] := by
  refine ⟨hinit ν, ?_, hR0 ν⟩
  change μ S.game.init + histPot D.instCalls [] ≤ B
  rw [histPot_nil]
  exact hμ0

/-- **The steps of the protocol keep `budgetInv`** when they keep `Inv` and every enabled
activation from a history of the invariant keeps the state invariant and raises the counter by at
most the calls of its instance. -/
theorem budgetInv_stepK (D : SimProto I A) (P : SqProto N F A)
    (Rs : NameVal N → S.game.State → Prop) (μ : S.game.State → ℕ) (B : ℕ)
    (Inv : NameVal N → SqHist F A → Prop)
    (hpres : ∀ ν h e, Inv ν h → Inv ν (P.stepK ν h e).1)
    (hstep : ∀ ν h e, D.budgetInv S Rs μ B Inv ν h → P.Enabled h e.act e.ix →
      Rs ν (D.stepPost S ν h e (D.replay S ν h)) ∧
        μ (D.stepPost S ν h e (D.replay S ν h)) ≤ μ (D.replay S ν h) + D.instCalls ⟨e.act, e.ix⟩)
    (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) (hI : D.budgetInv S Rs μ B Inv ν h) :
    D.budgetInv S Rs μ B Inv ν (P.stepK ν h e).1 := by
  by_cases hen : P.Enabled h e.act e.ix
  · obtain ⟨hRs, hμs⟩ := hstep ν h e hI hen
    have hstepK : (P.stepK ν h e).1 =
        ⟨e.act, e.ix, e.inp, histExec h && P.condVal ν e.act e.ix e.inp,
          if histExec h && P.condVal ν e.act e.ix e.inp then P.outVal ν e.act e.ix e.inp
          else .empty⟩ :: h := by
      simp only [SqProto.stepK, hen, ↓reduceIte]
    have hx : histPot D.instCalls
        (⟨e.act, e.ix, e.inp, histExec h && P.condVal ν e.act e.ix e.inp,
          if histExec h && P.condVal ν e.act e.ix e.inp then P.outVal ν e.act e.ix e.inp
          else .empty⟩ :: h) + D.instCalls ⟨e.act, e.ix⟩ = histPot D.instCalls h :=
      histPot_cons D.instCalls _ h hen.1
    have hI1 := hpres ν h e hI.1
    have hB := hI.2.1
    rw [hstepK] at hI1 ⊢
    refine ⟨hI1, ?_, hRs⟩
    change μ (D.stepPost S ν h e (D.replay S ν h)) + histPot D.instCalls (_ :: h) ≤ B
    omega
  · simp only [SqProto.stepK, hen, ↓reduceIte]
    exact hI

/-- **The criterion by values with a budget.** Against a side `S` with a state invariant `Rs`
and a counter `μ` raised by at most one at each call, a simulator deduces `P` when it samples no
name `S` owns, the initial counter plus the budget is at most `B`, the predicate `p` implies `pre`
at the states of `Rs` with counter below `B`, and every enabled activation under `budgetInv`
meets `p` and computes the condition and the output of `P` as values. The invariant of the
deduction is `budgetInv`. -/
theorem deduces_of_val_pot (D : SimProto I A) (P : SqProto N F A)
    (p : S.game.Key → S.game.State → (o : I.Orc) → I.Ix o →
      (Fin (I.arity o) → SqMsg F) → Prop)
    (Rs : NameVal N → S.game.State → Prop) (μ : S.game.State → ℕ) (B : ℕ)
    (hp : ∀ ν s o ix args, Rs ν s → μ s < B → p (S.lens.get ν) s o ix args →
      S.pre (S.lens.get ν) s o ix args)
    (hR : ∀ ν s o ix args, S.pre (S.lens.get ν) s o ix args → Rs ν s →
      Rs ν (S.next (S.lens.get ν) s o ix args))
    (hμ : ∀ ν s o ix args, μ (S.next (S.lens.get ν) s o ix args) ≤ μ s + 1)
    (hR0 : ∀ ν, Rs ν S.game.init) (hμ0 : μ S.game.init + D.budget ≤ B)
    (Inv : NameVal N → SqHist F A → Prop)
    (hdep : D.dep = P.dep) (hnames : ∀ a i, (D.cond a i).SimNames S ∧ (D.out a i).SimNames S)
    (hinit : ∀ ν, Inv ν []) (hpres : ∀ ν h e, Inv ν h → Inv ν (P.stepK ν h e).1)
    (hval : ∀ ν h e, D.budgetInv S Rs μ B Inv ν h → P.Enabled h e.act e.ix →
      D.StepPreP S p ν h e ∧
        P.condVal ν e.act e.ix e.inp = ((D.cond e.act e.ix).val S ν h e.inp []).isTrue ∧
        ((histExec h && P.condVal ν e.act e.ix e.inp) = true →
          P.outVal ν e.act e.ix e.inp = (D.out e.act e.ix).val S ν h e.inp [])) :
    D.Deduces S P (D.budgetInv S Rs μ B Inv) := by
  have hstep : ∀ ν h e, D.budgetInv S Rs μ B Inv ν h → P.Enabled h e.act e.ix →
      D.StepPre S ν h e ∧ Rs ν (D.stepPost S ν h e (D.replay S ν h)) ∧
        μ (D.stepPost S ν h e (D.replay S ν h)) ≤
          μ (D.replay S ν h) + D.instCalls ⟨e.act, e.ix⟩ := by
    intro ν h e hI hen
    have hle := le_histPot D.instCalls h ⟨e.act, e.ix⟩ hen.1
    exact D.stepPre_lift S p Rs μ B hp hR hμ ν h e hI.2.2 (by have := hI.2.1; omega)
      (hval ν h e hI hen).1
  refine ⟨hdep, hnames, D.budgetInv_nil S Rs μ B Inv hR0 hμ0 hinit,
    D.budgetInv_stepK S P Rs μ B Inv hpres fun ν h e hI hen => (hstep ν h e hI hen).2, ?_⟩
  intro ν h e hI hen
  obtain ⟨-, hcv, hov⟩ := hval ν h e hI hen
  exact D.run_prog_of_val S P hdep ν h e hen (hstep ν h e hI hen).1 hcv hov

end SimProto

namespace SimProto

variable {X : SqExt N F} {Orc : Type} {arity : Orc → ℕ} {Ix : Orc → Type}
  [DecidableEq Orc] [∀ o, DecidableEq (Ix o)] {A : ActSig}

/-- **The criterion by values against the side of a slot specification.** If the call bound of
every oracle is at least the budget of the simulator, the counter and reachability parts of the
side's precondition hold at every call; what remains at every enabled activation under the
invariant is the user part `SlotSpec.preU` and the values of the condition and the output of `P`.
The invariant of the deduction is the one of `SimProto.deduces_of_proj_budget`. -/
theorem deduces_of_val_budget (T : SlotSpec X Orc arity Ix) (ρ : ParamVal)
    (nq : ((o : Orc) × Ix o) → ParamId) (hρ : ∀ op, T.q op.1 ≤ ρ (nq op))
    (D : SimProto (GameIface.raw X Orc arity Ix) A) (P : SqProto N F A)
    (Inv : NameVal N → SqHist F A → Prop) (hq : ∀ o, D.budget ≤ T.q o)
    (hdep : D.dep = P.dep)
    (hnames : ∀ a i, (D.cond a i).SimNames (EquivSide.ofTmpl T ρ nq hρ) ∧
      (D.out a i).SimNames (EquivSide.ofTmpl T ρ nq hρ))
    (hinit : ∀ ν, Inv ν []) (hpres : ∀ ν h e, Inv ν h → Inv ν (P.stepK ν h e).1)
    (hval : ∀ ν h e, D.budgetInv (EquivSide.ofTmpl T ρ nq hρ)
        (fun ν => T.Reach ρ nq (T.lens.get ν)) (T.cntSum ρ nq) D.budget Inv ν h →
      P.Enabled h e.act e.ix →
      D.StepPreP (EquivSide.ofTmpl T ρ nq hρ) (T.preU ρ nq) ν h e ∧
        P.condVal ν e.act e.ix e.inp =
          ((D.cond e.act e.ix).val (EquivSide.ofTmpl T ρ nq hρ) ν h e.inp []).isTrue ∧
        ((histExec h && P.condVal ν e.act e.ix e.inp) = true →
          P.outVal ν e.act e.ix e.inp =
            (D.out e.act e.ix).val (EquivSide.ofTmpl T ρ nq hρ) ν h e.inp [])) :
    D.Deduces (EquivSide.ofTmpl T ρ nq hρ) P
      (D.budgetInv (EquivSide.ofTmpl T ρ nq hρ) (fun ν => T.Reach ρ nq (T.lens.get ν))
        (T.cntSum ρ nq) D.budget Inv) :=
  D.deduces_of_val_pot _ P (T.preU ρ nq) (fun ν => T.Reach ρ nq (T.lens.get ν)) (T.cntSum ρ nq)
    D.budget
    (fun _ s o ix args hRs hlt hU => T.pre_of_preU ρ nq _ s o ix args hRs
      ((T.cnt_le_cntSum ρ nq s ⟨o, ix⟩).trans_lt (hlt.trans_le (hq o))) hU)
    (fun _ s o ix args hpre hRs => T.reach_next ρ nq _ s o ix args hpre hRs)
    (fun _ s o ix args => T.cntSum_next_le ρ nq _ s o ix args)
    (fun _ => T.reach_init ρ nq _)
    ((congrArg (· + D.budget) (T.cntSum_init ρ nq)).trans_le (by simp)) Inv hdep hnames hinit
    hpres hval

end SimProto

section Example

variable {I : GameIface N F}

/-- The criterion by values at a simulator without calls: the simulator of a protocol with one
action that outputs the constant `d` deduces it against every side, at the counter `0`. -/
example (S : EquivSide I) (d : F.D) :
    (⟨fun _ _ => .bool true, fun _ _ => .cst d, fun _ _ _ _ => false⟩ :
        SimProto I ⟨Unit, fun _ => Unit⟩).Deduces S
      ⟨fun _ _ => .bool true, fun _ _ => .cst d, fun _ _ _ _ => false⟩
      ((⟨fun _ _ => .bool true, fun _ _ => .cst d, fun _ _ _ _ => false⟩ :
        SimProto I ⟨Unit, fun _ => Unit⟩).budgetInv S (fun _ _ => True) (fun _ => 0) 0
          (fun _ _ => True)) :=
  SimProto.deduces_of_val_pot S _ _ (fun _ _ _ _ _ => False) _ _ _
    (fun _ _ _ _ _ _ _ hf => hf.elim) (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => by simp)
    (fun _ => trivial) (by rfl) _ rfl (fun _ _ => ⟨trivial, trivial⟩) (fun _ => trivial)
    (fun _ _ _ _ => trivial) fun _ _ _ _ _ => ⟨⟨trivial, fun _ => trivial⟩, rfl, fun _ => rfl⟩

end Example

end CatCrypt.Crypto.SquirrelLogic

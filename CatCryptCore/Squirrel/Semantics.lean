/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.History
public import CatCryptCore.Squirrel.State.Hist
public import CatCryptCore.Squirrel.GameLang.Proto
public import CatCryptCore.Crypto.UCDelayedDraw

/-!
# Computational semantics of Squirrel protocols

A protocol of `CatCrypt.Crypto.SquirrelLogic.Syntax` denotes a reactive system against which an
interactive environment runs. The environment replaces Squirrel's attacker, its distinguisher
and its trace model at once: it chooses each action instance and its input after seeing the
earlier outputs, and outputs a bit. Every bound is a function of the environment.

## Main results

* Events, outputs, bounds and the `exec` and `frame` macros of a history (`Ev`, `SqOut`,
  `SqBound`, `histExec`, `frameOf`) are those of `CatCrypt.Crypto.SquirrelLogic.State.Hist`;
  history entries and histories (`Entry`, `Hist`) are those of
  `CatCrypt.Crypto.SquirrelLogic.History`.
* `SqProto.Enabled` — an instance not yet executed whose dependencies have been executed.
* `SqProto.stepK` — one activation at a valuation of the names: an enabled event appends its
  entry with `exec := exec ∧ cond` and outputs `exec` with the output, or the empty message when
  `exec` is false; any other event outputs `(false, empty)`.
* `SqProto.toS_stepKS` — the step of the embedding `P.toS` as a protocol with the empty cell
  signature is the step `stepK`.
* `SqProto.keyed`, `nameDist` — the protocol as a `KeyedSys` keyed by the valuation of the
  names, and the uniform distribution of the valuations.
* `SqProto.sys` — the system of the protocol: the system of the package of `P.toS`
  (`SqProtoS.sysS`), which draws the uniform valuation at the first activation.
* `Indist P.sys Q.sys ε` — Squirrel's `frame_P ~ frame_Q` for the protocols `P` and `Q`, with
  the frame indexed by the environment (`view`) and a concrete bound: every environment, which
  schedules the actions, provides the inputs and outputs a bit, distinguishes the systems with
  advantage at most `ε` at that environment.
* `HRef`, `STm.inputAt`, `STm.outputAt`, `histRead` — Squirrel's history macros `input@a(i)`
  and `output@a(i)` as the variables of terms `STm N F (HRef A)`, read in a history; an
  instance not executed reads the empty message.
* `histBefore`, `histFml` — the entries older than an entry, and the local formula of a Boolean
  term over the history.
* `locBadH`, `SqHoldsH P φ δ` — the local formula `φ` over the history holds with error `δ`:
  the bad event that some executed instance falsifies `φ`, with the history before it, read at
  the Squirrel state of a configuration (`SqProtoS.absS`), has probability at most `δ`
  (`prBad`).
* `locBad`, `SqHolds P φ δ` — `SqHoldsH` at a formula that reads no earlier entry.
* `SqProto.execM`, `SqProto.frameM` — Squirrel's `exec` and `frame` macros along a schedule;
  `SqProto.frame_eq_macros`: on every schedule of enabled events, the run computes them.
* `SqProto.view_sys` — the view of the system is the average over the valuations of the views
  with the valuation drawn at the start; `SqProto.view_sys_eq_of_vals`: protocols with the same
  conditions, outputs and dependencies have the same views.

The section `Examples` holds the names, actions and tests of BasicHash (tags `T(i, j)` answer
`⟨n, h(n, key[i])⟩`, the reader session `j` checks `exists (i, k), snd(x) = h(fst(x), key[i])`);
its flow description and protocol are in
`CatCrypt.Crypto.SquirrelLogic.Examples.BasicHashFlow`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig} {M : Type}

/-- States of the system of a protocol: the valuation of the names once drawn, and the
history. -/
abbrev SqState (F : FunSig N) (A : ActSig) := Option (NameVal N) × SqHist F A

namespace SqProto

/-- The action instance `(a, i)` is enabled after the history `h`: it has not been executed,
and every instance it depends on has. -/
def Enabled (P : SqProto N F A) (h : Hist A M) (a : A.Act) (i : A.Ix a) : Prop :=
  (⟨a, i⟩ : (a : A.Act) × A.Ix a) ∉ h.map Entry.key ∧
    ∀ b j, P.dep a i b j = true → (⟨b, j⟩ : (a : A.Act) × A.Ix a) ∈ h.map Entry.key

/-- The truth value of the condition of `(a, i)` at the valuation `ν` and the input `inp`. -/
noncomputable def condVal (P : SqProto N F A) (ν : NameVal N) (a : A.Act) (i : A.Ix a)
    (inp : SqMsg F) : Bool :=
  ((P.cond a i).eval ν inp Empty.elim).isTrue

/-- The value of the output of `(a, i)` at the valuation `ν` and the input `inp`. -/
noncomputable def outVal (P : SqProto N F A) (ν : NameVal N) (a : A.Act) (i : A.Ix a)
    (inp : SqMsg F) : SqMsg F :=
  (P.out a i).eval ν inp Empty.elim

open Classical in
/-- One activation at the valuation `ν`: an enabled event appends its entry, whose `exec` value
is the conjunction of the previous one with the condition, and outputs that value with the
output, or the empty message when `exec` is false; an event that is not enabled leaves the
history and outputs `(false, empty)`. -/
noncomputable def stepK (P : SqProto N F A) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) :
    SqHist F A × SqOut F :=
  if P.Enabled h e.act e.ix then
    (⟨e.act, e.ix, e.inp, histExec h && P.condVal ν e.act e.ix e.inp,
        if histExec h && P.condVal ν e.act e.ix e.inp then P.outVal ν e.act e.ix e.inp
        else .empty⟩ :: h,
      (histExec h && P.condVal ν e.act e.ix e.inp,
        if histExec h && P.condVal ν e.act e.ix e.inp then P.outVal ν e.act e.ix e.inp
        else .empty))
  else (h, (false, .empty))

/-- The protocol as a keyed system whose key is the valuation of the names; every activation
reads it. -/
noncomputable def keyed (P : SqProto N F A) :
    KeyedSys (NameVal N) (SqHist F A) (SqEv F A) (SqOut F) where
  init := []
  step ν h e := SPComp.pure (P.stepK ν h e)
  step₀ h _ := SPComp.pure (h, (false, .empty))
  uses _ _ := true

end SqProto

/-- The empty cell signature has no cell reference. -/
instance : IsEmpty (CRef CellSig.empty) := ⟨fun r => r.1.elim⟩

/-- The step of the embedding of a protocol without cells is the step of the protocol; the store
of the empty cell signature is unique. -/
theorem SqProto.toS_stepKS (P : SqProto N F A) (ν : NameVal N) (h : SqHist F A)
    (w : SqStore F CellSig.empty) (e : SqEv F A) :
    P.toS.stepKS ν (h, w) e = (((P.stepK ν h e).1, w), (P.stepK ν h e).2) := by
  have hρ : ∀ (inp : SqMsg F) (ρ : CRef CellSig.empty → SqMsg F),
      (fun x : Empty => (Empty.elim x : STm N F (CRef CellSig.empty)).eval ν inp ρ) =
        Empty.elim := fun _ _ => funext fun x => x.elim
  have hc : ∀ a i inp, P.toS.condVal ν w a i inp = P.condVal ν a i inp := by
    intro a i inp
    simp only [SqProtoS.condVal, SqProto.condVal, SqProto.toS, STm.eval_bind, hρ]
  have ho : ∀ a i inp, P.toS.outVal ν w a i inp = P.outVal ν a i inp := by
    intro a i inp
    simp only [SqProtoS.outVal, SqProto.outVal, SqProto.toS, STm.eval_bind, hρ]
  have hw : ∀ w' : SqStore F CellSig.empty, w' = w := fun _ => Subsingleton.elim _ _
  unfold SqProtoS.stepKS SqProto.stepK
  have hen : P.toS.Enabled h e.act e.ix ↔ P.Enabled h e.act e.ix := Iff.rfl
  split_ifs <;> simp_all

/-- The uniform distribution of the valuations of the names: independent uniform values. -/
noncomputable def nameDist (N : NameSig) : PMF (NameVal N) := PMF.uniformFintype (NameVal N)

/-- The system of a protocol: the system of the package of its embedding as a protocol with the
empty cell signature (`SqProtoS.sysS`), which draws the valuation of the names at the first
activation. -/
noncomputable def SqProto.sys (P : SqProto N F A) :
    Sys (CryptoVerifLogic.CvConf P.toS.game) (SqEv F A) (SqOut F) :=
  P.toS.sysS

/-! ## History macros and local formulas over the history -/

/-- History macros: `input a i` and `output a i` are Squirrel's `input@a(i)` and `output@a(i)`,
the input and the output of the action instance `(a, i)`. A term over the history is a term
whose variables are history macros, `STm N F (HRef A)`. -/
inductive HRef (A : ActSig) where
  /-- The input of the instance `(a, i)`. -/
  | input (a : A.Act) (i : A.Ix a)
  /-- The output of the instance `(a, i)`. -/
  | output (a : A.Act) (i : A.Ix a)

/-- The term `input@a(i)`. -/
def STm.inputAt (a : A.Act) (i : A.Ix a) : STm N F (HRef A) := .var (.input a i)

/-- The term `output@a(i)`. -/
def STm.outputAt (a : A.Act) (i : A.Ix a) : STm N F (HRef A) := .var (.output a i)

open Classical in
/-- The entry of the instance `(a, i)` in a history: the newest one with that instance. -/
noncomputable def histFind (h : Hist A M) (a : A.Act) (i : A.Ix a) : Option (Entry A M) :=
  h.find? fun x => decide (x.key = ⟨a, i⟩)

/-- The value of a history macro in the history `h`: the input, or the stored output, of the
entry of the instance. An instance absent from `h` reads the empty message, the fixed default
that Squirrel's semantics gives a macro at a timestamp that has not happened. The stored output
of an entry whose `exec` value is false is the empty message (`SqProto.stepK`). -/
noncomputable def histRead (h : SqHist F A) : HRef A → SqMsg F
  | .input a i => ((histFind h a i).map Entry.inp).getD .empty
  | .output a i => ((histFind h a i).map Entry.out).getD .empty

open Classical in
/-- The entries of `h` older than the entry `x`, newest first: those after the first occurrence
of `x`. -/
noncomputable def histBefore (h : Hist A M) (x : Entry A M) : Hist A M :=
  (h.dropWhile fun y => decide (y ≠ x)).tail

/-- The history before the newest entry is the rest of the history. -/
@[simp] theorem histBefore_cons_self (x : Entry A M) (h : Hist A M) :
    histBefore (x :: h) x = h := by
  simp [histBefore]

/-- The history before an older entry is unchanged by a newer one. -/
theorem histBefore_cons_of_ne {x y : Entry A M} (h : Hist A M) (hxy : y ≠ x) :
    histBefore (x :: h) y = histBefore h y := by
  simp [histBefore, Ne.symm hxy]

/-- The local formula of a Boolean term over the history: the term at an entry, with the input
of the entry as `input` and its macros read in the history before the entry. -/
noncomputable def histFml (t : STm N F (HRef A)) (ν : NameVal N) (pre : SqHist F A)
    (x : Entry A (SqMsg F)) : Bool :=
  (t.eval ν x.inp (histRead pre)).isTrue

/-- The bad event of a local formula `φ` over the history at a state: the valuation is drawn
and some entry `x` of the history falsifies `φ` with the history before `x`. -/
noncomputable def locBadH (φ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool) :
    SqState F A → Bool
  | (none, _) => false
  | (some ν, h) => h.any fun x => !φ ν (histBefore h x) x

/-- The bad event of a local formula `φ` that reads no earlier entry: the valuation is drawn
and some entry of the history falsifies `φ`. It is the bad event of `locBadH` at the formula
`fun ν _ x => φ ν x`, up to unfolding. -/
def locBad (φ : NameVal N → Entry A (SqMsg F) → Bool) : SqState F A → Bool
  | (none, _) => false
  | (some ν, h) => h.any fun x => !φ ν x

/-- The local formula `φ` over the history, a predicate of the valuation, the history before an
executed action instance and that instance, holds with error `δ`: in the run of every
environment, the probability that some executed instance falsifies it, read at the valuation and
the history of the Squirrel state of a configuration (`SqProtoS.absS`), is at most `δ` at that
environment. -/
def SqHoldsH (P : SqProto N F A) (φ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool)
    (δ : SqBound F A) : Prop :=
  ∀ (ζ : Type) (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ),
    prBad P.sys (fun c => locBadH φ ((P.toS.absS c).1, (P.toS.absS c).2.1)) Z ≤ δ ζ Z

/-- The local formula `φ`, a predicate of the valuation and an executed action instance, holds
with error `δ`: `SqHoldsH` at the formula that ignores the earlier history. -/
def SqHolds (P : SqProto N F A) (φ : NameVal N → Entry A (SqMsg F) → Bool) (δ : SqBound F A) :
    Prop :=
  SqHoldsH P (fun ν _ x => φ ν x) δ

namespace SqProto

/-! ## Squirrel's macros -/

/-- Squirrel's `exec` macro along a schedule, the newest event first. -/
noncomputable def execM (P : SqProto N F A) (ν : NameVal N) : List (SqEv F A) → Bool
  | [] => true
  | e :: τ => P.execM ν τ && P.condVal ν e.act e.ix e.inp

/-- Squirrel's `frame` macro along a schedule, the newest event first:
`frame@τ = ⟨exec@τ, ⟨if exec@τ then output@τ else empty, frame@pred τ⟩⟩`. -/
noncomputable def frameM (P : SqProto N F A) (ν : NameVal N) : List (SqEv F A) → SqMsg F
  | [] => .empty
  | e :: τ => .pair (.bool (P.execM ν (e :: τ)))
      (.pair (if P.execM ν (e :: τ) then P.outVal ν e.act e.ix e.inp else .empty)
        (P.frameM ν τ))

/-- The history after a schedule, the newest event first, at the valuation `ν`. -/
noncomputable def histOf (P : SqProto N F A) (ν : NameVal N) : List (SqEv F A) → SqHist F A
  | [] => []
  | e :: τ => (P.stepK ν (P.histOf ν τ) e).1

/-- A schedule whose every event is enabled when it occurs. -/
def Scheduled (P : SqProto N F A) (ν : NameVal N) : List (SqEv F A) → Prop
  | [] => True
  | e :: τ => P.Scheduled ν τ ∧ P.Enabled (P.histOf ν τ) e.act e.ix

/-- **Frame and exec macros.** On every schedule of enabled events and at every valuation, the
`exec` value after the run is Squirrel's `exec` macro and the observer's frame is Squirrel's
`frame` macro. -/
theorem frame_eq_macros (P : SqProto N F A) (ν : NameVal N) (τ : List (SqEv F A))
    (hτ : P.Scheduled ν τ) :
    histExec (P.histOf ν τ) = P.execM ν τ ∧ frameOf (P.histOf ν τ) = P.frameM ν τ := by
  induction τ with
  | nil => simp [histOf, execM, frameM, frameOf, histExec]
  | cons e τ ih =>
    obtain ⟨hτ', he⟩ := hτ
    obtain ⟨ih1, ih2⟩ := ih hτ'
    simp [histOf, stepK, he, frameOf, execM, frameM, ih1, ih2]

/-- After a failed condition, `exec` stays false. -/
theorem execM_cons_of_false (P : SqProto N F A) (ν : NameVal N) (e : SqEv F A)
    (τ : List (SqEv F A)) (h : P.execM ν τ = false) : P.execM ν (e :: τ) = false := by
  simp [execM, h]

/-! ## Steps and views of the system -/

/-- Unfolding lemma of `KeyedSys.withKey` at `P.keyed`: the step with the valuation `ν`. -/
theorem keyed_withKey_step (P : SqProto N F A) (ν : NameVal N) :
    (P.keyed.withKey ν).step = fun h e => SPComp.pure (P.stepK ν h e) := rfl

/-- A step adds at most one entry to the history. -/
theorem length_stepK_le (P : SqProto N F A) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) :
    (P.stepK ν h e).1.length ≤ h.length + 1 := by
  unfold stepK
  split_ifs <;> simp

/-- A step depends on the valuation only through the names occurring in the protocol. -/
theorem stepK_congr (P : SqProto N F A) {ν ν' : NameVal N}
    (hν : ∀ a i s y, ((P.cond a i).occurs s y = true ∨ (P.out a i).occurs s y = true) →
      ν s y = ν' s y) (h : SqHist F A) (e : SqEv F A) : P.stepK ν h e = P.stepK ν' h e := by
  have hc : P.condVal ν e.act e.ix e.inp = P.condVal ν' e.act e.ix e.inp := by
    unfold condVal
    rw [STm.eval_congr _ _ _ fun s y hy => hν _ _ s y (Or.inl hy)]
  have ho : P.outVal ν e.act e.ix e.inp = P.outVal ν' e.act e.ix e.inp := by
    unfold outVal
    rw [STm.eval_congr _ _ _ fun s y hy => hν _ _ s y (Or.inr hy)]
  simp only [stepK, hc, ho]

/-- The view of the system of a protocol is the average over the valuations of the views of
the system with the valuation drawn at the start. -/
theorem view_sys (P : SqProto N F A) {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)) :
    view P.sys Z =
      SPComp.bind (SPComp.sample (NameVal N)) fun ν => view (P.keyed.withKey ν) Z := by
  rw [sys, P.toS.view_sysS]
  refine congrArg (SPComp.bind _) (funext fun ν => ?_)
  rw [P.toS.view_keyedS_stepSys ν Z]
  refine view_eq_of_stepMap _ _ Prod.fst rfl (fun t e => ?_) Z
  rcases t with ⟨h, w⟩
  simp only [SqProtoS.stepSys, toS_stepKS, SPComp.map_pure, KeyedSys.withKey_step, keyed]

/-- Two protocols with the same values of conditions and outputs and the same dependencies
have the same views. -/
theorem view_sys_eq_of_vals {P Q : SqProto N F A}
    (hc : ∀ ν a i inp, P.condVal ν a i inp = Q.condVal ν a i inp)
    (ho : ∀ ν a i inp, P.outVal ν a i inp = Q.outVal ν a i inp) (hd : P.dep = Q.dep)
    {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)) : view P.sys Z = view Q.sys Z := by
  have hs : P.stepK = Q.stepK := by
    obtain ⟨cP, oP, dP⟩ := P
    obtain ⟨cQ, oQ, dQ⟩ := Q
    dsimp only at hd
    subst hd
    funext ν h e
    simp only [stepK, Enabled, hc, ho]
    congr 1
  have hk : P.keyed = Q.keyed := by simp only [keyed, hs]
  rw [P.view_sys, Q.view_sys, hk]

/-- Two protocols with the same values of the conditions, the same values of the outputs where
the condition holds, and the same dependencies have the same transition kernel. -/
theorem stepK_eq_of_condVal_outVal {P Q : SqProto N F A}
    (hc : ∀ ν a i inp, P.condVal ν a i inp = Q.condVal ν a i inp)
    (ho : ∀ ν a i inp, P.condVal ν a i inp = true → P.outVal ν a i inp = Q.outVal ν a i inp)
    (hd : P.dep = Q.dep) : P.stepK = Q.stepK := by
  funext ν h e
  have hE : P.Enabled h e.act e.ix ↔ Q.Enabled h e.act e.ix := by
    simp only [Enabled, hd]
  by_cases he : P.Enabled h e.act e.ix
  · have he' := hE.mp he
    by_cases hcv : P.condVal ν e.act e.ix e.inp = true
    · simp [stepK, he, he', ← hc, hcv, ho ν _ _ _ hcv]
    · simp [stepK, he, he', ← hc, hcv]
  · have he' : ¬ Q.Enabled h e.act e.ix := fun h' => he (hE.mpr h')
    simp only [stepK, he, he', ite_false]

/-- Two protocols with the same values of the conditions, the same values of the outputs where
the condition holds, and the same dependencies have the same views. -/
theorem view_sys_eq_of_condVal_outVal {P Q : SqProto N F A}
    (hc : ∀ ν a i inp, P.condVal ν a i inp = Q.condVal ν a i inp)
    (ho : ∀ ν a i inp, P.condVal ν a i inp = true → P.outVal ν a i inp = Q.outVal ν a i inp)
    (hd : P.dep = Q.dep) {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)) :
    view P.sys Z = view Q.sys Z := by
  have hk : P.keyed = Q.keyed := by
    simp only [keyed, stepK_eq_of_condVal_outVal hc ho hd]
  rw [P.view_sys, Q.view_sys, hk]

/-- Two protocols with the same values of the conditions, the same values of the outputs where
the condition holds, and the same dependencies are equivalent with bound `0`. -/
theorem indist_of_condVal_outVal {P Q : SqProto N F A}
    (hc : ∀ ν a i inp, P.condVal ν a i inp = Q.condVal ν a i inp)
    (ho : ∀ ν a i inp, P.condVal ν a i inp = true → P.outVal ν a i inp = Q.outVal ν a i inp)
    (hd : P.dep = Q.dep) : Indist P.sys Q.sys fun _ _ => 0 := by
  intro ζ
  have h : (view P.sys : Strat ζ (SqEv F A) (SqOut F) → SPComp ζ) = view Q.sys :=
    funext fun Z => view_sys_eq_of_condVal_outVal hc ho hd Z
  rw [h]
  exact DistC.refl _

end SqProto

/-! ## BasicHash -/

namespace Examples

/-- Name symbols of BasicHash: the keys and the nonces. -/
inductive BHSym
  | key
  | nonce
  deriving DecidableEq

/-- The two name symbols of BasicHash. -/
instance BHSym.fintype : Fintype BHSym :=
  ⟨{.key, .nonce}, fun x => by cases x <;> simp⟩

/-- Index types of BasicHash: `key[i]` and `nonce[i, j]`. -/
abbrev bhIdx (k m : ℕ) : BHSym → Type
  | .key => Fin k
  | .nonce => Fin k × Fin m

/-- The index types of BasicHash are finite. -/
instance bhIdx.fintype (k m : ℕ) (s : BHSym) : Fintype (bhIdx k m s) := by
  cases s <;> infer_instance

/-- The index types of BasicHash have decidable equality. -/
instance bhIdx.decEq (k m : ℕ) (s : BHSym) : DecidableEq (bhIdx k m s) := by
  cases s <;> infer_instance

/-- The names of BasicHash with `k` identities, `m` sessions and values in `V`. -/
noncomputable abbrev bhNames (k m : ℕ) (V : Type) [Fintype V] [Nonempty V] : NameSig where
  Sym := BHSym
  Idx := bhIdx k m
  Val _ := V

/-- Actions of BasicHash: the tag, and the accepting and rejecting branches of the reader. -/
inductive BHAct
  | tag
  | accept
  | reject
  deriving DecidableEq

/-- The three actions of BasicHash. -/
instance BHAct.fintype : Fintype BHAct :=
  ⟨{.tag, .accept, .reject}, fun x => by cases x <;> simp⟩

/-- Index types of the actions: tag session `(i, j)`, and the accepting and the rejecting
branch of the reader session `j`. -/
abbrev bhIx (k m : ℕ) : BHAct → Type
  | .tag => Fin k × Fin m
  | .accept => Fin m
  | .reject => Fin m

/-- The index types of the actions of BasicHash are finite. -/
instance bhIx.fintype (k m : ℕ) (a : BHAct) : Fintype (bhIx k m a) := by
  cases a <;> infer_instance

/-- The index types of the actions of BasicHash have decidable equality. -/
instance bhIx.decEq (k m : ℕ) (a : BHAct) : DecidableEq (bhIx k m a) := by
  cases a <;> infer_instance

/-- The action signature of BasicHash. -/
abbrev bhActs (k m : ℕ) : ActSig where
  Act := BHAct
  Ix := bhIx k m

variable {k m : ℕ} {V : Type} [Fintype V] [Nonempty V]

/-- The reader's test of the input against `key[i]`: `snd(x) = h(fst(x), key[i])`. -/
def bhCheck {F : FunSig (bhNames k m V)} (h : F.Hs) (i : Fin k) :
    STm (bhNames k m V) F Empty :=
  .eq (.snd .input) (.hash h (.fst .input) (.name BHSym.key i))

/-- The reader's condition `exists (i, k), snd(x) = h(fst(x), key[i])` of basic-hash.sp, as the
finite disjunction over `(i, k)`. -/
noncomputable def bhExists {F : FunSig (bhNames k m V)} (h : F.Hs) : STm (bhNames k m V) F Empty :=
  STm.anyOf (List.finRange k ×ˢ List.finRange m) fun ik => bhCheck h ik.1

/-- Roles of BasicHash: the tag and the reader. -/
inductive BHRole
  | tag
  | reader

/-- Session indices of the roles: tag session `(i, j)`, reader session `j`. -/
abbrev bhSess (k m : ℕ) : BHRole → Type
  | .tag => Fin k × Fin m
  | .reader => Fin m

/-- Events of BasicHash: the tag's output and the reader's acceptance. -/
inductive BHEvt
  | tag
  | accept

end Examples

end CatCrypt.Crypto.SquirrelLogic

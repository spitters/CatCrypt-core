/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.UC.Bridge
public import CatCryptCore.Squirrel.DDH
public import CatCryptCore.Crypto.AKE.FAKESys
public import CatCryptCore.Crypto.UCParallel

/-!
# The Diffie-Hellman exchange realizes the ideal key exchange

The Diffie-Hellman exchange `dhExchange` of `CatCrypt.Crypto.SquirrelLogic.DDH`, with the key
output on the honest port and the shares on the adversary port, realizes core's
unauthenticated ideal key exchange `F_KE` with uniform keys behind the simulator `dhSim`, with
bound the DDH advantage of the reduction `ddhRed` at the environment reduced by the port
relabelling. The proof is the chain of `SqProto.realizesSim_of_indist`: the `ddh` rule replaces
the key by a fresh name (`dhExchange_ddh`), and the protocol with the fresh key has the views of the
simulator running with `F_KE` (`dhIdeal_view`).

**Simulator.** `dhSimH` draws two exponents at its first activation, opens the session `(0, 0)`
of `F_KE` with peer `1` and asks `F_KE` to deliver its key; it answers the shares `g^a`, `g^b`
from its exponents and keeps the history of the executed instances. On the key action, when
enabled, it reads the key of the session from `F_KE` and outputs it on the honest port. Its
state and its adversary outputs do not depend on the key (`dhSimH_opaque`). It computes the
steps of the ideal protocol with Boolean tests (`dhStepK`, `dhStepK_eq`), so that it has a
costed form (`CatCrypt.Crypto.SquirrelLogic.UC.DHExchangeTimed`).

**View equality.** The ideal protocol draws the whole valuation at the first activation; the
simulator draws the exponents and `F_KE` the key in the same activation. The state map `dhMap`
sends the state of the simulator running with `F_KE` to the valuation with its exponents and
the key of `F_KE`, and to the history with its outputs recomputed at that valuation
(`SqProto.relog`); drawing a valuation is drawing the three values (`sample_nameVal_bind`).

## Main results

* `SqProto.relog`, `SqProto.relog_stepK`, `SqProto.stepK_relog_snd` — the history with its
  outputs recomputed at a valuation.
* `dhHon`, `dhIdealP` — the honest action, the protocol with the fresh key.
* `dhSimH`, `dhSimH_opaque`, `dhSim` — the simulator.
* `dhIdeal_view` — the protocol with the fresh key has the views of the simulator running with
  `F_KE`.
* `dhExchange_realizesSim_FKE` — the exchange realizes `F_KE` behind `dhSim`.
* `dhExchange_realizesSim_FKE_unit` — at bound `0` over a one-element group.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform CatCrypt.Relational
open CatCrypt.Crypto.Assumptions (DDH_Advantage)
open scoped ENNReal

/-! ## Histories with outputs recomputed at a valuation -/

namespace SqProto

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-- The history `h` with the output of each entry recomputed at the valuation `ν`: the output
of the action at `ν` when the entry's `exec` value is true, the empty message otherwise. -/
noncomputable def relog (P : SqProto N F A) (ν : NameVal N) (h : SqHist F A) : SqHist F A :=
  h.map fun x => { x with out := if x.exec then P.outVal ν x.act x.ix x.inp else .empty }

/-- Recomputing the outputs keeps the executed instances. -/
theorem map_key_relog (P : SqProto N F A) (ν : NameVal N) (h : SqHist F A) :
    (P.relog ν h).map Entry.key = h.map Entry.key := by
  simp [relog, Entry.key, List.map_map, Function.comp_def]

/-- Recomputing the outputs keeps the value of `exec`. -/
theorem histExec_relog (P : SqProto N F A) (ν : NameVal N) (h : SqHist F A) :
    histExec (P.relog ν h) = histExec h := by
  cases h <;> simp [relog, histExec]

/-- Recomputing the outputs keeps the enabled instances. -/
theorem enabled_relog_iff (P : SqProto N F A) (ν : NameVal N) (h : SqHist F A) (a : A.Act)
    (i : A.Ix a) : P.Enabled (P.relog ν h) a i ↔ P.Enabled h a i := by
  simp only [Enabled, map_key_relog]

/-- The output of a step after a history with recomputed outputs is the output after the
history. -/
theorem stepK_relog_snd (P : SqProto N F A) (ν ν' : NameVal N) (h : SqHist F A)
    (e : SqEv F A) : (P.stepK ν (P.relog ν' h) e).2 = (P.stepK ν h e).2 := by
  by_cases he : P.Enabled h e.act e.ix
  · simp [stepK, he, enabled_relog_iff, histExec_relog]
  · simp [stepK, he, enabled_relog_iff]

/-- For a protocol whose conditions do not read the names, recomputing the outputs at `ν`
commutes with a step: the step at any valuation `ν'` followed by the recomputation at `ν` is
the step at `ν` after the recomputed history. -/
theorem relog_stepK (P : SqProto N F A)
    (hc : ∀ ν ν' a i inp, P.condVal ν a i inp = P.condVal ν' a i inp) (ν ν' : NameVal N)
    (h : SqHist F A) (e : SqEv F A) :
    P.relog ν (P.stepK ν' h e).1 = (P.stepK ν (P.relog ν h) e).1 := by
  by_cases he : P.Enabled h e.act e.ix
  · have he' := (enabled_relog_iff P ν h e.act e.ix).mpr he
    simp only [stepK, he, he', ite_true, histExec_relog]
    simp [relog, hc ν' ν]
  · simp [stepK, he, enabled_relog_iff]

end SqProto

namespace Examples

open FAKE
open PubView (eqView)

variable {X W : Type} [Fintype X] [Nonempty X] [SampleableType W]

/-! ## The ideal protocol -/

/-- The honest action: the key output. -/
def dhHon : DHAct → Bool
  | .key => true
  | _ => false

/-- The exchange with the key replaced by the fresh name `c[()]`. -/
noncomputable abbrev dhIdealP (priv pub : X → W) (ecdh : W → W → W) :
    SqProto (dhNames X W) (dhFun priv pub ecdh) dhActs :=
  (dhExchange priv pub ecdh).ddhIdeal (dhSpot priv pub ecdh) () DHSym.c ()

/-- The conditions of the ideal protocol are `true`. -/
theorem dhIdealP_condVal (priv pub : X → W) (ecdh : W → W → W) (ν : NameVal (dhNames X W))
    (a : DHAct) (i : Unit) (inp : Msg (dhNames X W) W) :
    (dhIdealP priv pub ecdh).condVal ν a i inp = true := by
  cases a <;> rfl

/-- The shares of the ideal protocol do not read `c[()]`. -/
theorem dhIdealP_outVal_set (priv pub : X → W) (ecdh : W → W → W) (ν : NameVal (dhNames X W))
    (k : W) (a : DHAct) (ha : a ≠ .key) (i : Unit) (inp : Msg (dhNames X W) W) :
    (dhIdealP priv pub ecdh).outVal (ν.set DHSym.c () k) a i inp =
      (dhIdealP priv pub ecdh).outVal ν a i inp := by
  cases a
  · rfl
  · rfl
  · exact (ha rfl).elim

/-- A step of the ideal protocol that is not an enabled key event has the same output at a
valuation with another value of `c[()]`. -/
theorem dhIdealP_stepK_snd_set (priv pub : X → W) (ecdh : W → W → W)
    (ν : NameVal (dhNames X W)) (k : W) (h : SqHist (dhFun priv pub ecdh) dhActs)
    (e : SqEv (dhFun priv pub ecdh) dhActs)
    (he : ¬ (e.act = .key ∧ (dhIdealP priv pub ecdh).Enabled h e.act e.ix)) :
    ((dhIdealP priv pub ecdh).stepK (ν.set DHSym.c () k) h e).2 =
      ((dhIdealP priv pub ecdh).stepK ν h e).2 := by
  by_cases hen : (dhIdealP priv pub ecdh).Enabled h e.act e.ix
  · have ha : e.act ≠ .key := fun ha => he ⟨ha, hen⟩
    simp only [SqProto.stepK, hen, ite_true, dhIdealP_outVal_set priv pub ecdh ν k e.act ha,
      dhIdealP_condVal]
  · simp [SqProto.stepK, hen]

/-- The key action is not enabled at the empty history. -/
theorem dhIdealP_not_enabled_key_nil (priv pub : X → W) (ecdh : W → W → W) (i : Unit) :
    ¬ (dhIdealP priv pub ecdh).Enabled ([] : SqHist (dhFun priv pub ecdh) dhActs) .key i := by
  intro h
  simpa using h.2 .sendA () rfl

/-- No event at the empty history is an enabled key event. -/
theorem dhIdealP_not_key_nil (priv pub : X → W) (ecdh : W → W → W)
    (e : SqEv (dhFun priv pub ecdh) dhActs) :
    ¬ (e.act = .key ∧
      (dhIdealP priv pub ecdh).Enabled ([] : SqHist (dhFun priv pub ecdh) dhActs) e.act e.ix) := by
  rintro ⟨ha, hen⟩
  exact dhIdealP_not_enabled_key_nil priv pub ecdh e.ix (ha ▸ hen)

/-! ## The simulator -/

/-- Messages of the exchange. -/
abbrev DHMsg (X W : Type) [Fintype X] [Nonempty X] [SampleableType W] : Type :=
  Msg (dhNames X W) W

/-- Events of the exchange. -/
abbrev DHEv (X W : Type) [Fintype X] [Nonempty X] [SampleableType W] : Type :=
  Ev dhActs (DHMsg X W)

/-- Outputs of the exchange. -/
abbrev DHOut (X W : Type) [Fintype X] [Nonempty X] [SampleableType W] : Type :=
  Bool × DHMsg X W

/-- The stage of the simulator: between activations (`idle`); in the first activation after
opening the session (`opened`) and after the key delivery (`keyed`); after asking for the key
(`asked`). The last three keep the pending event. -/
inductive DHStage (E : Type) where
  /-- Between activations. -/
  | idle
  /-- The session of `F_KE` was opened. -/
  | opened (e : E)
  /-- The key of the session was delivered. -/
  | keyed (e : E)
  /-- The key of the session was asked for. -/
  | asked (e : E)

/-- The state of the simulator: its exponents once drawn, its history, its stage. -/
abbrev DHSimSt (X W : Type) [Fintype X] [Nonempty X] [SampleableType W] : Type :=
  Option (X × X) × Hist dhActs (DHMsg X W) × DHStage (DHEv X W)

/-- The valuation of the names of the exchange with the values `a`, `b`, `c`. -/
def dhNameVal (a b : X) (c : W) : NameVal (dhNames X W)
  | .a => fun _ => a
  | .b => fun _ => b
  | .c => fun _ => c

/-- Setting `c[()]` in `dhNameVal`. -/
theorem dhNameVal_set (a b : X) (c k : W) :
    (dhNameVal a b c).set DHSym.c () k = dhNameVal a b k := by
  funext s i
  cases s <;> simp [dhNameVal, NameVal.set]

/-- The valuations of the names of the exchange are the triples of their values. -/
def dhNameValEquiv : (X × X) × W ≃ NameVal (dhNames X W) where
  toFun p := dhNameVal p.1.1 p.1.2 p.2
  invFun ν := ((ν DHSym.a (), ν DHSym.b ()), ν DHSym.c ())
  left_inv _ := rfl
  right_inv ν := by
    funext s i
    cases s <;> rfl

/-- Drawing a valuation of the names is drawing the three values. -/
theorem sample_nameVal_bind {β : Type} (F : NameVal (dhNames X W) → SPComp β) :
    SPComp.bind (SPComp.sample (NameVal (dhNames X W))) F =
      SPComp.bind (SPComp.sample X) fun a => SPComp.bind (SPComp.sample X) fun b =>
        SPComp.bind (SPComp.sample W) fun c => F (dhNameVal a b c) := by
  rw [← SPComp.sample_bind_equiv dhNameValEquiv F]
  simp only [SPComp.sample_prod_eq, SPComp.bind_assoc, SPComp.pure_bind]
  rfl

/-- Decisions of the simulator: an event of `F_KE` or an output of the exchange. -/
abbrev DHDec (X W : Type) [Fintype X] [Nonempty X] [SampleableType W] : Type :=
  (HEv ⊕ AEv W) ⊕ (DHOut X W ⊕ DHOut X W)

/-- The entry `x` is an instance of the action `a`. -/
def dhActIs (a : DHAct) (x : Entry dhActs (DHMsg X W)) : Bool :=
  match a, x.act with
  | .sendA, .sendA => true
  | .sendB, .sendB => true
  | .key, .key => true
  | _, _ => false

/-- The action is the key action. -/
def dhIsKey : DHAct → Bool
  | .key => true
  | _ => false

/-- The enabled actions of the exchange after a history, as a Boolean test: a share not yet
sent; the key once both shares and not the key have been output. -/
def dhEnabledB (h : Hist dhActs (DHMsg X W)) : DHAct → Bool
  | .sendA => !(h.any (dhActIs .sendA))
  | .sendB => !(h.any (dhActIs .sendB))
  | .key => !(h.any (dhActIs .key)) && h.any (dhActIs .sendA) && h.any (dhActIs .sendB)

/-- The outputs of the ideal protocol at the values `a`, `b`, `c` of the names: `g^a`, `g^b`
and `c`. -/
def dhOutAt (pub : X → W) (a b : X) (c : W) : DHAct → DHMsg X W
  | .sendA => .dat (pub a)
  | .sendB => .dat (pub b)
  | .key => .dat c

/-- The step of the ideal protocol at the values `a`, `b`, `c` of the names, computed with
`dhEnabledB` and `dhOutAt`. -/
def dhStepK (pub : X → W) (a b : X) (c : W) (h : Hist dhActs (DHMsg X W))
    (e : DHEv X W) : Hist dhActs (DHMsg X W) × DHOut X W :=
  if dhEnabledB h e.act = true then
    (⟨e.act, e.ix, e.inp, histExec h, if histExec h then dhOutAt pub a b c e.act else .empty⟩ :: h,
      (histExec h, if histExec h then dhOutAt pub a b c e.act else .empty))
  else (h, (false, .empty))

/-- An action instance occurs in a history exactly when `dhActIs` holds at an entry. -/
theorem mem_key_iff_any (h : Hist dhActs (DHMsg X W)) (b : DHAct) :
    (⟨b, ()⟩ : (_ : DHAct) × Unit) ∈ h.map Entry.key ↔ h.any (dhActIs b) = true := by
  induction h with
  | nil => simp
  | cons x h ih =>
    simp only [List.map_cons, List.mem_cons, List.any_cons, Bool.or_eq_true, ih]
    rcases x with ⟨a, i, _, _, _⟩
    cases a <;> cases b <;> simp [Entry.key, dhActIs]

/-- `dhEnabledB` decides the enabledness of the ideal protocol. -/
theorem dhEnabledB_iff (priv pub : X → W) (ecdh : W → W → W) (h : Hist dhActs (DHMsg X W))
    (a : DHAct) (i : Unit) : dhEnabledB h a = true ↔ (dhIdealP priv pub ecdh).Enabled h a i := by
  cases i
  have hm : ∀ (b : DHAct) (j : Unit), (⟨b, j⟩ : (a : DHAct) × Unit) ∈ h.map Entry.key ↔
      h.any (dhActIs b) = true := fun b j => by
    cases j
    exact mem_key_iff_any h b
  simp only [SqProto.Enabled, hm]
  cases a
  · refine ⟨fun H => ⟨by simpa [dhEnabledB] using H, fun b j hb => ?_⟩,
      fun H => by simpa [dhEnabledB] using H.1⟩
    cases b <;> simp [SqProto.ddhIdeal, SqProto.dhSubst, dhExchange] at hb
  · refine ⟨fun H => ⟨by simpa [dhEnabledB] using H, fun b j hb => ?_⟩,
      fun H => by simpa [dhEnabledB] using H.1⟩
    cases b <;> simp [SqProto.ddhIdeal, SqProto.dhSubst, dhExchange] at hb
  · refine ⟨fun H => ?_, fun H => ?_⟩
    · simp only [dhEnabledB, Bool.and_eq_true, Bool.not_eq_true'] at H
      refine ⟨by simp [H.1.1], fun b j hb => ?_⟩
      cases b
      · exact H.1.2
      · exact H.2
      · simp [SqProto.ddhIdeal, SqProto.dhSubst, dhExchange] at hb
    · have hA := H.2 .sendA () rfl
      have hB := H.2 .sendB () rfl
      simp [dhEnabledB, hA, hB, H.1]

/-- `dhStepK` is the step of the ideal protocol. -/
theorem dhStepK_eq (priv pub : X → W) (ecdh : W → W → W) (a b : X) (c : W)
    (h : Hist dhActs (DHMsg X W)) (e : DHEv X W) :
    dhStepK pub a b c h e = (dhIdealP priv pub ecdh).stepK (dhNameVal a b c) h e := by
  have ho : ∀ a' i inp, (dhIdealP priv pub ecdh).outVal (dhNameVal a b c) a' i inp =
      dhOutAt pub a b c a' := by
    intro a' i inp
    cases a' <;> rfl
  by_cases hen : (dhIdealP priv pub ecdh).Enabled h e.act e.ix
  · have hb := (dhEnabledB_iff priv pub ecdh h e.act e.ix).mpr hen
    simp [dhStepK, SqProto.stepK, hen, hb, dhIdealP_condVal, ho]
  · have hb : dhEnabledB h e.act = false :=
      Bool.eq_false_iff.mpr fun hh => hen ((dhEnabledB_iff priv pub ecdh h e.act e.ix).mp hh)
    simp [dhStepK, SqProto.stepK, hen, hb]

/-- The simulator at an event once its exponents `ab` are drawn: on an enabled key event it
asks `F_KE` for the key of the session `(0, 0)`; on every other event it steps the ideal
protocol at its exponents, with `g^a` in place of the key, and outputs on the port of the
action. -/
def dhProc (pub : X → W) (ab : X × X) (h : Hist dhActs (DHMsg X W))
    (e : DHEv X W) : DHSimSt X W × DHDec X W :=
  if (dhIsKey e.act && dhEnabledB h e.act) = true then
    ((some ab, h, .asked e), .inl (.inl (.getKey 0 0)))
  else
    ((some ab, (dhStepK pub ab.1 ab.2 (pub ab.1) h e).1, .idle),
      .inr (sqPort (dhHon e.act) (dhStepK pub ab.1 ab.2 (pub ab.1) h e).2))

open Classical in
/-- `dhProc` in terms of the ideal protocol. -/
theorem dhProc_eq (priv pub : X → W) (ecdh : W → W → W) (ab : X × X)
    (h : Hist dhActs (DHMsg X W)) (e : DHEv X W) :
    dhProc pub ab h e =
      if e.act = .key ∧ (dhIdealP priv pub ecdh).Enabled h e.act e.ix then
        ((some ab, h, .asked e), .inl (.inl (.getKey 0 0)))
      else
        ((some ab, ((dhIdealP priv pub ecdh).stepK (dhNameVal ab.1 ab.2 (pub ab.1)) h e).1, .idle),
          .inr (sqPort (dhHon e.act)
            ((dhIdealP priv pub ecdh).stepK (dhNameVal ab.1 ab.2 (pub ab.1)) h e).2)) := by
  have hb : (dhIsKey e.act && dhEnabledB h e.act) = true ↔
      (e.act = .key ∧ (dhIdealP priv pub ecdh).Enabled h e.act e.ix) := by
    rw [Bool.and_eq_true, dhEnabledB_iff priv pub ecdh h e.act e.ix]
    rcases e with ⟨a, i, inp⟩
    cases a <;> simp [dhIsKey]
  unfold dhProc
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (hb.mp h1)).elim
  · exact (h1 (hb.mpr h2)).elim
  · simp only [dhStepK_eq priv pub ecdh]

/-- The key in an answer of `F_KE`: the delivered key, or the default `d`. -/
def dhKeyOf (d : W) : HOut W ⊕ AOut → W
  | .inl (.key (some k)) => k
  | _ => d

/-- The simulator on an answer of `F_KE`: after opening the session it asks for the key
delivery with the adversary key `g^a` (unused for a session that is not exposed); after the
delivery it handles the pending event; after asking for the key it outputs the key action of
the ideal protocol with the key of `F_KE` on the honest port. -/
def dhResume (pub : X → W) : DHSimSt X W → HOut W ⊕ AOut → DHSimSt X W × DHDec X W
  | (some (a, b), h, .opened e), _ =>
    ((some (a, b), h, .keyed e), .inl (.inr (.newKey 0 0 (pub a))))
  | (some (a, b), h, .keyed e), _ => dhProc pub (a, b) h e
  | (some (a, b), h, .asked e), o =>
    ((some (a, b), (dhStepK pub a b (pub a) h e).1, .idle),
      .inr (.inl (dhStepK pub a b (dhKeyOf (pub a) o) h e).2))
  | s, _ => (s, .inr (.inr (false, .empty)))

/-- The simulator on the answer to its last allowed call: `dhResume`, with an outer output in
place of a further call. -/
noncomputable def dhFinish (pub : X → W) (s : DHSimSt X W)
    (o : HOut W ⊕ AOut) : DHSimSt X W × (DHOut X W ⊕ DHOut X W) :=
  match dhResume pub s o with
  | (s', .inr out) => (s', out)
  | (s', .inl _) => (s', .inr (false, .empty))

/-- The simulator on an outer event: at the first activation it draws two exponents and opens
the session `(0, 0)` of `F_KE` with peer `1` as initiator; afterwards `dhProc`. -/
noncomputable def dhStart (pub : X → W) (s : DHSimSt X W)
    (e : DHEv X W) : SPComp (DHSimSt X W × DHDec X W) :=
  match s.1 with
  | none => SPComp.bind (SPComp.sample X) fun a => SPComp.bind (SPComp.sample X) fun b =>
      SPComp.pure ((some (a, b), s.2.1, .opened e), .inl (.inl (.newSession 0 0 1 .initiator)))
  | some ab => SPComp.pure (dhProc pub ab s.2.1 e)

/-- **The simulator** of the Diffie-Hellman exchange against `F_KE`, with at most three calls
per activation. -/
noncomputable def dhSimH (pub : X → W) :
    MultiHybrid (DHSimSt X W) (DHEv X W) (DHOut X W ⊕ DHOut X W) (HEv ⊕ AEv W)
      (HOut W ⊕ AOut) where
  init := (none, [], .idle)
  fuel := 2
  start := dhStart pub
  resume s o := SPComp.pure (dhResume pub s o)
  finish s o := SPComp.pure (dhFinish pub s o)
  start_noFail s e := by
    rcases s with ⟨_ | ν, h, g⟩
    · simp only [dhStart]
      exact CatCrypt.Crypto.Assumptions.SPComp.bind_noFail
        (fun h => CatCrypt.Crypto.Assumptions.SPComp.sample_noFail h)
        fun _ => CatCrypt.Crypto.Assumptions.SPComp.bind_noFail
          (fun h => CatCrypt.Crypto.Assumptions.SPComp.sample_noFail h)
          fun _ => SPComp.pure_noFail _
    · exact SPComp.pure_noFail _
  resume_noFail _ _ := SPComp.pure_noFail _
  finish_noFail _ _ := SPComp.pure_noFail _

/-- Equal decisions of the simulator are related for its views. -/
theorem dh_stepRel_refl (d : DHDec X W) :
    PubView.StepRel (sqView : PubView (DHEv X W) (DHOut X W ⊕ DHOut X W))
      ((keHonView (K := W)).sum (eqView : PubView (AEv W) AOut)) d d := by
  rcases d with (g | g) | (o | o)
  · exact Sum.LiftRel.inl rfl
  · exact Sum.LiftRel.inr rfl
  · exact Sum.LiftRel.inl trivial
  · exact Sum.LiftRel.inr rfl

/-- Equal outputs are related for the view of the split interface. -/
theorem dh_sqView_out_refl (o : DHOut X W ⊕ DHOut X W) :
    (sqView : PubView (DHEv X W) (DHOut X W ⊕ DHOut X W)).out o o := by
  rcases o with o | o
  · exact Sum.LiftRel.inl trivial
  · exact Sum.LiftRel.inr rfl

/-- **Opacity of the simulator**: its state and its decisions, up to the honest outputs, are
functions of the public parts of the answers of `F_KE`. -/
theorem dhSimH_opaque (pub : X → W) :
    (dhSimH pub).Opaque sqView (keHonView.sum eqView) := by
  refine ⟨Eq, rfl, ?_, ?_, ?_⟩
  · rintro s _ e _ rfl rfl
    refine rHoare_conseq (fun _ _ h => h) ?_ (rHoare_refl _)
    rintro r h r' h' ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, dh_stepRel_refl r.2⟩
  · rintro s _ o o' rfl ho
    refine rHoare_ret fun _ _ hh => ⟨hh, ?_, ?_⟩
    · rcases s with ⟨_ | ν, h, _ | e | e | e⟩ <;> rfl
    · rcases s with ⟨_ | ν, h, _ | e | e | e⟩ <;>
        first
        | exact dh_stepRel_refl _
        | exact Sum.LiftRel.inl (r := fun _ _ => True) (s := Eq) trivial
  · rintro s _ o o' rfl ho
    refine rHoare_ret fun _ _ hh => ⟨hh, ?_, ?_⟩
    · rcases s with ⟨_ | ν, h, _ | e | e | e⟩ <;> rfl
    · rcases s with ⟨_ | ν, h, _ | e | e | e⟩ <;>
        first
        | exact dh_sqView_out_refl _
        | exact Sum.LiftRel.inl (r := fun _ _ => True) (s := Eq) trivial

/-- The simulator as a simulator from `F_KE` with its view to the split interface of the
exchange. -/
noncomputable def dhSim (pub : X → W) :
    Simulator (DHEv X W) (DHOut X W ⊕ DHOut X W) (HEv ⊕ AEv W) (HOut W ⊕ AOut)
      sqView (keHonView.sum eqView) :=
  Simulator.ofMultiHybrid (dhSimH pub) (dhSimH_opaque pub)

/-! ## The view equality -/

/-- The invariant of the simulator running with `F_KE` between activations: the initial state,
or drawn exponents with the session `(0, 0)` of `F_KE` holding a key. -/
def DHInv (p : DHSimSt X W × St W) : Prop :=
  (p.1.1 = none ∧ p.1.2.1 = [] ∧ p.1.2.2 = .idle ∧ p.2 = initSt) ∨
    ∃ ab k, p.1.1 = some ab ∧ p.1.2.2 = .idle ∧ keyOf p.2 (0, 0) = some k

/-- The state map to the ideal protocol: the valuation with the exponents of the simulator and
the key of `F_KE` as the value of `c[()]`, and the history with its outputs recomputed at it. -/
noncomputable def dhMap (priv pub : X → W) (ecdh : W → W → W) (p : DHSimSt X W × St W) :
    SqState (dhFun priv pub ecdh) dhActs :=
  match p.1.1 with
  | none => (none, p.1.2.1)
  | some (a, b) =>
    (some (dhNameVal a b ((keyOf p.2 (0, 0)).getD (pub a))),
      (dhIdealP priv pub ecdh).relog (dhNameVal a b ((keyOf p.2 (0, 0)).getD (pub a))) p.1.2.1)

/-- The state of `F_KE` after the session `(0, 0)` is opened and receives the fresh key `kf`,
the adversary key being `k`. -/
def dhKeySt (k kf : W) : St W :=
  newKeyStep (addSession initSt (0, 0) 1 .initiator) (0, 0) k kf

omit [SampleableType W] in
/-- The session `(0, 0)` holds the fresh key. -/
theorem keyOf_dhKeySt (k kf : W) : keyOf (dhKeySt k kf) (0, 0) = some kf := by
  simp [dhKeySt, keyOf, newKeyStep, addSession, initSt, setRec, newKeyVal, Exposed]

/-- The step of the simulator running with `F_KE` at the first activation. -/
theorem dhComp_step_init (priv pub : X → W) (ecdh : W → W → W) (e : DHEv X W) :
    ((dhSimH pub).withSub (F_KE (SPComp.sample W))).step ((none, [], .idle), initSt) e =
      SPComp.bind (SPComp.sample X) fun a => SPComp.bind (SPComp.sample X) fun b =>
        SPComp.bind (SPComp.sample W) fun kf =>
          SPComp.pure (((some (a, b),
              ((dhIdealP priv pub ecdh).stepK (dhNameVal a b (pub a)) [] e).1, .idle),
              dhKeySt (pub a) kf),
            sqPort (dhHon e.act)
              ((dhIdealP priv pub ecdh).stepK (dhNameVal a b (pub a)) [] e).2) := by
  have hp : ∀ ab : X × X, dhProc pub ab [] e =
      ((some ab, ((dhIdealP priv pub ecdh).stepK (dhNameVal ab.1 ab.2 (pub ab.1)) [] e).1, .idle),
        .inr (sqPort (dhHon e.act)
          ((dhIdealP priv pub ecdh).stepK (dhNameVal ab.1 ab.2 (pub ab.1)) [] e).2)) := by
    intro ab
    rw [dhProc_eq priv pub ecdh]
    simp only [dhIdealP_not_key_nil priv pub ecdh e, ite_false]
  simp [MultiHybrid.withSub, MultiHybrid.drive, dhSimH, dhStart, dhResume, hp, F_KE, F_AKEImp,
    F_AKEImpK, Sys.ofPorts, honSys, honStep, advSysImp, dhKeySt, SPComp.map, SPComp.bind_assoc,
    SPComp.pure_bind]

/-- The step of the simulator running with `F_KE` after the first activation. -/
theorem dhComp_step_some (priv pub : X → W) (ecdh : W → W → W) (a b : X)
    (h : Hist dhActs (DHMsg X W)) (t : St W) (k : W) (hk : keyOf t (0, 0) = some k)
    (e : DHEv X W) :
    ((dhSimH pub).withSub (F_KE (SPComp.sample W))).step ((some (a, b), h, .idle), t) e =
      SPComp.pure (((some (a, b),
          ((dhIdealP priv pub ecdh).stepK (dhNameVal a b (pub a)) h e).1, .idle), t),
        sqPort (dhHon e.act) ((dhIdealP priv pub ecdh).stepK (dhNameVal a b k) h e).2) := by
  by_cases he : e.act = .key ∧ (dhIdealP priv pub ecdh).Enabled h e.act e.ix
  · have hp : dhProc pub (a, b) h e = ((some (a, b), h, .asked e), .inl (.inl (.getKey 0 0))) :=
      by rw [dhProc_eq priv pub ecdh]; simp only [he, and_self, ite_true]
    rw [show dhHon e.act = true by rw [he.1]; rfl]
    simp [MultiHybrid.withSub, MultiHybrid.drive, dhSimH, dhStart, dhResume, hp, F_KE,
      F_AKEImp, F_AKEImpK, Sys.ofPorts, honSys, honStep, hk, dhKeyOf, sqPort, SPComp.map,
      SPComp.pure_bind, dhStepK_eq priv pub ecdh]
  · have hp : dhProc pub (a, b) h e =
        ((some (a, b), ((dhIdealP priv pub ecdh).stepK (dhNameVal a b (pub a)) h e).1, .idle),
          .inr (sqPort (dhHon e.act)
            ((dhIdealP priv pub ecdh).stepK (dhNameVal a b (pub a)) h e).2)) :=
      by rw [dhProc_eq priv pub ecdh]; simp only [he, ite_false]
    rw [← dhNameVal_set a b (pub a) k,
      dhIdealP_stepK_snd_set priv pub ecdh (dhNameVal a b (pub a)) k h e he]
    simp [MultiHybrid.withSub, MultiHybrid.drive, dhSimH, dhStart, hp, SPComp.pure_bind]

/-- **The view equality.** The ideal protocol, split at `dhHon`, has the views of the
simulator running with `F_KE`. -/
theorem dhIdeal_view (priv pub : X → W) (ecdh : W → W → W) :
    Indist ((dhIdealP priv pub ecdh).sysH dhHon)
      ((dhSim pub).withSub (F_KE (SPComp.sample W))) fun _ _ => 0 := by
  have h := realizes_zero_of_stepMap_on
    ((dhSimH pub).withSub (F_KE (SPComp.sample W)))
    (((dhIdealP priv pub ecdh).keyed.lazy (nameDist _)).relabel (sqTag dhHon) sqPort :
      Sys _ (SqEv (dhFun priv pub ecdh) dhActs) _) DHInv
    (dhMap priv pub ecdh) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) rfl ?_ ?_
  · have hl := Open.realizes_relabel false (sqTag dhHon) sqPort
      (dhIdealP priv pub ecdh).indist_sys_lazy
    intro ζ Z
    have := (hl.trans (UCCoupling.realizes_symm h)) ζ Z
    exact this.trans (le_of_eq (add_zero 0))
  · rintro ⟨⟨vo, l, g⟩, t⟩ e (⟨hv, hl, hg, ht⟩ | ⟨⟨a, b⟩, k, hv, hg, hk⟩)
    · simp only at hv hl hg ht
      subst hv hl hg ht
      refine ⟨(X × X) × W,
        SPComp.bind (SPComp.sample X) fun a => SPComp.bind (SPComp.sample X) fun b =>
          SPComp.bind (SPComp.sample W) fun kf => SPComp.pure ((a, b), kf),
        fun p => (((some p.1,
            ((dhIdealP priv pub ecdh).stepK (dhNameVal p.1.1 p.1.2 (pub p.1.1)) [] e).1, .idle),
            dhKeySt (pub p.1.1) p.2),
          sqPort (dhHon e.act)
            ((dhIdealP priv pub ecdh).stepK (dhNameVal p.1.1 p.1.2 (pub p.1.1)) [] e).2), ?_,
        fun p => Or.inr ⟨p.1, p.2, rfl, rfl, keyOf_dhKeySt _ _⟩⟩
      rw [dhComp_step_init priv pub ecdh]
      simp [SPComp.bind_assoc, SPComp.pure_bind]
    · simp only at hv hg
      subst hv hg
      refine ⟨Unit, SPComp.pure (),
        fun _ => (((some (a, b),
            ((dhIdealP priv pub ecdh).stepK (dhNameVal a b (pub a)) l e).1, .idle), t),
          sqPort (dhHon e.act) ((dhIdealP priv pub ecdh).stepK (dhNameVal a b k) l e).2),
        ?_, fun _ => Or.inr ⟨(a, b), k, rfl, rfl, hk⟩⟩
      rw [dhComp_step_some priv pub ecdh a b l t k hk]
      simp [SPComp.pure_bind]
  · rintro ⟨⟨vo, l, g⟩, t⟩ e (⟨hv, hl, hg, ht⟩ | ⟨⟨a, b⟩, k, hv, hg, hk⟩)
    · simp only at hv hl hg ht
      subst hv hl hg ht
      rw [dhComp_step_init priv pub ecdh]
      rw [show dhMap priv pub ecdh ((none, [], .idle), initSt) = (none, []) from rfl]
      simp only [Sys.relabel, sqTag, KeyedSys.lazy, KeyedSys.lazyStep, SqProto.keyed, nameDist,
        ofPMF_uniformFintype, sampleFrom_uniform, ite_true, SPComp.pure_bind]
      conv_rhs => rw [sample_nameVal_bind]
      simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
      congr 1
      funext a
      congr 1
      funext b
      congr 1
      funext kf
      simp only [dhMap, keyOf_dhKeySt, Option.getD_some]
      rw [SqProto.relog_stepK _ (fun _ _ _ _ _ => by rw [dhIdealP_condVal, dhIdealP_condVal]),
        ← dhNameVal_set a b (pub a) kf,
        dhIdealP_stepK_snd_set priv pub ecdh _ kf [] e (dhIdealP_not_key_nil priv pub ecdh e)]
      rfl
    · simp only at hv hg
      subst hv hg
      rw [dhComp_step_some priv pub ecdh a b l t k hk]
      have hk' : keyOf t (0, 0) = some k := hk
      simp only [dhMap, hk', Option.getD_some, Sys.relabel, sqTag, KeyedSys.lazy,
        KeyedSys.lazyStep, SqProto.keyed, SPComp.map, SPComp.pure_bind]
      rw [SqProto.relog_stepK _ (fun _ _ _ _ _ => by rw [dhIdealP_condVal, dhIdealP_condVal]),
        SqProto.stepK_relog_snd]

/-! ## Realization of `F_KE` -/

/-- **The Diffie-Hellman exchange realizes `F_KE`** (genuine UC).

* Ideal functionality: `F_KE (SPComp.sample W)`, core's unauthenticated multi-session key
  exchange with uniform keys in `W`.
* Real world: the exchange `dhExchange priv pub ecdh` (the parties output `g^a`, `g^b` and,
  once both have, the key `g^(ab)`), with the key on the honest port and the shares on the
  adversary port (`SqProto.sysH dhHon`).
* Simulator: `dhSim`, which draws its own exponents, answers the shares from them, opens one
  session of `F_KE`, has its key delivered, and forwards the key of `F_KE` on the honest port;
  its adversary outputs do not depend on the key (`dhSimH_opaque`).

The bound is the DDH advantage of the reduction `ddhRed` against the Diffie-Hellman definition
`expDDH X priv pub ecdh`, at the environment reduced by the port relabelling. -/
theorem dhExchange_realizesSim_FKE (priv pub : X → W) (ecdh : W → W → W) :
    RealizesSim ((dhExchange priv pub ecdh).sysH dhHon) (F_KE (SPComp.sample W))
      (dhSim pub)
      (sqPortBound dhHon fun _ Z => DDH_Advantage (expDDH X priv pub ecdh)
        (ddhRed (dhExchange priv pub ecdh) (dhSpot priv pub ecdh) id Z)) :=
  SqProto.realizesSim_of_indist (F := dhFun priv pub ecdh) (A := dhActs)
    (P := dhExchange priv pub ecdh) (Q := dhIdealP priv pub ecdh) dhHon (dhSim pub)
    (F_KE (SPComp.sample W))
    (dhExchange_ddh priv pub ecdh) (dhIdeal_view priv pub ecdh)

/-- The one-element type as a type of uniform samples. -/
local instance unitSampleableUC : SampleableType Unit := {}

/-- **Falsification gate, one-element group** (genuine UC): over a one-element group the
exchange realizes `F_KE` behind `dhSim` at distance `0`. Ideal functionality, real world and
simulator are those of `dhExchange_realizesSim_FKE`. -/
theorem dhExchange_realizesSim_FKE_unit (priv pub : X → Unit) (ecdh : Unit → Unit → Unit) :
    RealizesSim ((dhExchange priv pub ecdh).sysH dhHon) (F_KE (SPComp.sample Unit))
      (dhSim pub) fun _ _ => 0 := by
  intro ζ
  exact (SqProto.realizesSim_of_indist (F := dhFun priv pub ecdh) (A := dhActs)
      (P := dhExchange priv pub ecdh) (Q := dhIdealP priv pub ecdh) dhHon (dhSim pub)
      (F_KE (SPComp.sample Unit)) (dhExchange_ddh_unit priv pub ecdh)
      (dhIdeal_view priv pub ecdh)) ζ

/-- A step of the computed ideal protocol adds at most one entry to the history. -/
theorem dhStepK_length (pub : X → W) (a b : X) (c : W) (h : Hist dhActs (DHMsg X W))
    (e : DHEv X W) : (dhStepK pub a b c h e).1.length ≤ h.length + 1 := by
  unfold dhStepK
  split <;> simp

/-- `dhProc` adds at most one entry to the history. -/
theorem dhProc_length (pub : X → W) (ab : X × X) (h : Hist dhActs (DHMsg X W))
    (e : DHEv X W) : (dhProc pub ab h e).1.2.1.length ≤ h.length + 1 := by
  unfold dhProc
  split
  · simp
  · exact dhStepK_length pub _ _ _ h e

/-- `dhResume` adds at most one entry to the history. -/
theorem dhResume_length (pub : X → W) (s : DHSimSt X W) (o : HOut W ⊕ AOut) :
    (dhResume pub s o).1.2.1.length ≤ s.2.1.length + 1 := by
  rcases s with ⟨_ | ⟨a, b⟩, h, _ | e | e | e⟩
  all_goals first
    | exact dhProc_length pub _ h e
    | exact dhStepK_length pub _ _ _ h e
    | simp [dhResume]

/-- `dhFinish` adds at most one entry to the history. -/
theorem dhFinish_length (pub : X → W) (s : DHSimSt X W) (o : HOut W ⊕ AOut) :
    (dhFinish pub s o).1.2.1.length ≤ s.2.1.length + 1 := by
  have := dhResume_length pub s o
  unfold dhFinish
  split <;> simp_all

end Examples

end CatCrypt.Crypto.SquirrelLogic

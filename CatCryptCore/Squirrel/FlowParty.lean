/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Semantics
public import CatCryptCore.Squirrel.Examples.BasicHashFlow
public import CatCryptCore.Crypto.Party.Prog
public import CatCryptCore.Crypto.TraceEqLaws

/-!
# Flow descriptions as party programs

A role session of a flow description is a program of the party language
`CatCrypt.Crypto.Party.ProgE`. Its effect has one operation, which reads the valuation of the
names; the handler at the valuation `ν` answers it with the code of `ν`. Block `b` of the
session reads the names, receives its input, evaluates its checks and sends the pair of their
conjunction and, when they hold, its output; it then continues with block `b + 1`. The failure
action of a block is a one-shot program of the same shape that sends the failure output when a
check fails.

The system of a flow runs these programs side by side, one per role session and one per failure
action instance. Its scheduler holds the executed action instances and the value of `exec`: an
event `(a, i, inp)` whose instance is enabled after the executed ones in the protocol `D.toSq`
is delivered to the program of `(a, i)` (the session program for a success action, the
failure program for a failure action), and the output is masked by `exec`. The valuation of the
names is drawn at the first activation, as in `SqProto.sys`.

On a description whose every block of every session has exactly one success action instance
(`FlowDesc.SuccBij`), this system and the system of `D.toSq` have equal views against every
environment. The scheduling is that of `D.toSq`: the session program receives the input of
block `b` when the success action of block `b` is enabled, which is when its session has
executed `b` success actions (`FlowDesc.pos_eq_count_of_enabled`).

## Main results

* `nameHandler` — the handler at a valuation of the names.
* `Block.checksVal`, `Block.okOut`, `Block.failOut` — the checks of a block and its outputs on
  success and on failure.
* `FlowDesc.chainFrom`, `FlowDesc.toParty` — the program of a role session from block `b`, and
  from its first block; `FlowDesc.act_chainFrom`: one activation runs one block.
* `FlowDesc.failProg` — the program of a failure action instance.
* `FlowDesc.partyKeyed`, `FlowDesc.partySys` — the system of all programs with the scheduler.
* `FlowDesc.SuccBij` — every block of every session has exactly one success action instance.
* `FlowDesc.view_partySys`, `FlowDesc.partySys_traceEq`, `FlowDesc.indist_partySys` — on
  `SuccBij`, the party system and `D.toSq.sys` have equal views and realize each other at
  distance `0`.
* `Examples.basicHash_view_partySys` — the case of BasicHash.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-! ## The name effect -/

/-- An encoding of the valuations of the names in `ℕ`. -/
@[instance_reducible] noncomputable def nameEnc (N : NameSig) : Encodable (NameVal N) :=
  Encodable.ofCountable _

/-- The code of a valuation of the names. -/
noncomputable def nameCode (ν : NameVal N) : ℕ := (nameEnc N).encode ν

/-- The valuation of the names with the code `n`, if any. -/
noncomputable def nameOfCode (N : NameSig) (n : ℕ) : Option (NameVal N) := (nameEnc N).decode n

/-- Decoding the code of a valuation gives the valuation. -/
@[simp] theorem nameOfCode_nameCode (ν : NameVal N) : nameOfCode N (nameCode ν) = some ν :=
  (nameEnc N).encodek ν

/-- The handler of the name effect at the valuation `ν`: the operation returns the code of
`ν`. -/
noncomputable def nameHandler (ν : NameVal N) : Party.Handler Unit SPComp :=
  Party.Prog.handler.comap fun _ => SPComp.pure (nameCode ν)

/-- Programs of a role session: the name effect, inputs, and outputs of the protocols over
`F`. -/
abbrev SqParty (F : FunSig N) : Type := Party.ProgE Unit (SqMsg F) (SqOut F) Unit

/-! ## Blocks -/

namespace Block

variable {Evt V : Type}

/-- The checks of a block at the valuation `ν` and the input `inp`: all of them hold. -/
noncomputable def checksVal (B : Block N F Evt V) (ν : NameVal N) (inp : SqMsg F) : Bool :=
  B.checks.all fun c => (c.closeTm.eval ν inp Empty.elim).isTrue

/-- The output of a block on success: the value of its checks, and its output when they
hold. -/
noncomputable def okOut (B : Block N F Evt V) (ν : NameVal N) (inp : SqMsg F) : SqOut F :=
  (B.checksVal ν inp, if B.checksVal ν inp then B.out.close.eval ν inp Empty.elim else .empty)

/-- The output of a block on failure: whether a check fails, and its failure output (the
message `false` when it has none) when one does. -/
noncomputable def failOut (B : Block N F Evt V) (ν : NameVal N) (inp : SqMsg F) : SqOut F :=
  (!B.checksVal ν inp, if !B.checksVal ν inp then
    ((B.onFail.map STm.close).getD (.bool false)).eval ν inp Empty.elim else .empty)

end Block

namespace FlowDesc

variable (D : FlowDesc N F A)

/-! ## Programs of role sessions -/

/-- The role session of an action instance. -/
def sessOf (k : (a : A.Act) × A.Ix a) : (r : D.Role) × D.Sess r := ⟨D.role k.1, D.sess k.1 k.2⟩

/-- **The program of the role session `x` from block `b`.** Block `b` reads the names, receives
its input, and sends the value of its checks with its output when they hold; it continues with
block `b + 1`. After the last block the program returns. -/
noncomputable def chainFrom (x : (r : D.Role) × D.Sess r) (b : ℕ) : SqParty F :=
  if hb : b < D.len x.1 then
    .opN () fun n => match nameOfCode N n with
      | some ν => .recv fun inp =>
          .send ((D.blk x.1 x.2 ⟨b, hb⟩).okOut ν inp) (chainFrom x (b + 1))
      | none => .fail
  else .ret ()
termination_by D.len x.1 - b

/-- **The program of the role session `x`**: its blocks in program order. -/
noncomputable def toParty (x : (r : D.Role) × D.Sess r) : SqParty F := D.chainFrom x 0

/-- The program of the failure action instance `k`: it reads the names, receives its input and
sends the failure output of its block. -/
noncomputable def failProg (k : (a : A.Act) × A.Ix a) : SqParty F :=
  .opN () fun n => match nameOfCode N n with
    | some ν => .recv fun inp => .send ((D.blkAt k.1 k.2).failOut ν inp) (.ret ())
    | none => .fail

/-- **One activation of a role session runs one block.** -/
theorem act_chainFrom (ν : NameVal N) (x : (r : D.Role) × D.Sess r) (b : ℕ)
    (hb : b < D.len x.1) (inp : SqMsg F) :
    Party.ProgE.act (nameHandler ν) (D.chainFrom x b) inp =
      SPComp.pure (D.chainFrom x (b + 1), (D.blk x.1 x.2 ⟨b, hb⟩).okOut ν inp) := by
  rw [chainFrom, dite_eq_left hb]
  simp [Party.ProgE.act, Party.ProgE.stepWith, Party.ProgE.awaitK, Party.ProgE.emitK,
    nameHandler, Party.Handler.comap, Party.Prog.handler, SPComp.pure_bind]

/-- One activation of a failure program sends the failure output and returns. -/
theorem act_failProg (ν : NameVal N) (k : (a : A.Act) × A.Ix a) (inp : SqMsg F) :
    Party.ProgE.act (nameHandler ν) (D.failProg k) inp =
      SPComp.pure (.ret (), (D.blkAt k.1 k.2).failOut ν inp) := by
  simp [failProg, Party.ProgE.act, Party.ProgE.stepWith, Party.ProgE.awaitK, Party.ProgE.emitK,
    nameHandler, Party.Handler.comap, Party.Prog.handler, SPComp.pure_bind]

/-! ## The system of a flow -/

/-- The programs of the system: one per role session (`inl`), one per failure action instance
(`inr`). -/
abbrev Comp := ((r : D.Role) × D.Sess r) ⊕ ((a : A.Act) × A.Ix a)

/-- The program that runs an action instance: the session program for a success action, the
failure program for a failure action. -/
def compOf (k : (a : A.Act) × A.Ix a) : D.Comp := bif D.ok k.1 then .inl (D.sessOf k) else .inr k

/-- The initial programs. -/
noncomputable def initProg : D.Comp → SqParty F
  | .inl x => D.toParty x
  | .inr k => D.failProg k

/-- States of the system of a flow: the value of `exec`, the executed action instances, newest
first, and the residual programs. -/
structure PState where
  /-- The value of `exec`. -/
  exec : Bool
  /-- The executed action instances. -/
  keys : List ((a : A.Act) × A.Ix a)
  /-- The residual programs. -/
  progs : D.Comp → SqParty F

/-- The instance `(a, i)` is enabled after the executed instances `keys` in the protocol `P`:
the predicate `SqProto.Enabled` read on the instances of a history. -/
def _root_.CatCrypt.Crypto.SquirrelLogic.SqProto.EnabledAt (P : SqProto N F A)
    (keys : List ((a : A.Act) × A.Ix a)) (a : A.Act) (i : A.Ix a) : Prop :=
  (⟨a, i⟩ : (a : A.Act) × A.Ix a) ∉ keys ∧
    ∀ b j, P.dep a i b j = true → (⟨b, j⟩ : (a : A.Act) × A.Ix a) ∈ keys

open Classical in
/-- **One activation of the system of a flow at the valuation `ν`.** An event whose instance is
enabled is delivered to the program of the instance; the instance is recorded, `exec` becomes
its conjunction with the value the program sends, and the output is that of the program when
`exec` holds and `(false, empty)` otherwise. Any other event outputs `(false, empty)`. -/
noncomputable def partyStep (ν : NameVal N) (t : D.PState) (e : SqEv F A) :
    SPComp (D.PState × SqOut F) :=
  if D.toSq.EnabledAt t.keys e.act e.ix then
    SPComp.bind (Party.ProgE.act (nameHandler ν) (t.progs (D.compOf ⟨e.act, e.ix⟩)) e.inp)
      fun q => SPComp.pure
        (⟨t.exec && q.2.1, ⟨e.act, e.ix⟩ :: t.keys,
            Function.update t.progs (D.compOf ⟨e.act, e.ix⟩) q.1⟩,
          (t.exec && q.2.1, if t.exec && q.2.1 then q.2.2 else .empty))
  else SPComp.pure (t, (false, .empty))

/-- The system of a flow as a keyed system whose key is the valuation of the names. -/
noncomputable def partyKeyed : KeyedSys (NameVal N) D.PState (SqEv F A) (SqOut F) where
  init := ⟨true, [], D.initProg⟩
  step ν t e := D.partyStep ν t e
  step₀ t _ := SPComp.pure (t, (false, .empty))
  uses _ _ := true

/-- **The system of a flow**: the role session programs and the failure programs with the
scheduler, the valuation of the names drawn at the first activation. -/
noncomputable def partySys : Sys (Option (NameVal N) × D.PState) (SqEv F A) (SqOut F) :=
  D.partyKeyed.lazy (nameDist N)

/-! ## Equal views -/

/-- Every block of every role session has exactly one success action instance. -/
def SuccBij : Prop :=
  ∀ (x : (r : D.Role) × D.Sess r) (b : Fin (D.len x.1)), ∃! k : (a : A.Act) × A.Ix a,
    D.ok k.1 = true ∧ D.sessOf k = x ∧ (D.pos k.1).val = b.val

open Classical in
/-- The number of success actions of the role session `x` in a history. -/
noncomputable def count (x : (r : D.Role) × D.Sess r) (h : SqHist F A) : ℕ :=
  h.countP fun y => D.ok y.act && decide (D.sessOf y.key = x)

/-- A success action instance is in the history exactly when its block comes before the number
of success actions of its session in the history. -/
def ChainInv (h : SqHist F A) : Prop :=
  ∀ k : (a : A.Act) × A.Ix a, D.ok k.1 = true →
    (k ∈ h.map Entry.key ↔ (D.pos k.1).val < D.count (D.sessOf k) h)

open Classical in
/-- The state of the system of a flow that corresponds to a history of `D.toSq`. -/
noncomputable def stateOf (h : SqHist F A) : D.PState where
  exec := histExec h
  keys := h.map Entry.key
  progs
    | .inl x => D.chainFrom x (D.count x h)
    | .inr k => if D.ok k.1 = false ∧ k ∈ h.map Entry.key then .ret () else D.failProg k

variable {D}

/-- **An enabled success action is at the block its session has reached.** -/
theorem pos_eq_count_of_enabled (hD : D.SuccBij) {h : SqHist F A} (hI : D.ChainInv h)
    (k : (a : A.Act) × A.Ix a) (hok : D.ok k.1 = true) (hen : D.toSq.Enabled h k.1 k.2) :
    (D.pos k.1).val = D.count (D.sessOf k) h := by
  obtain ⟨hnot, hdep⟩ := hen
  have h1 : D.count (D.sessOf k) h ≤ (D.pos k.1).val := by
    by_contra hc
    exact hnot ((hI k hok).2 (by omega))
  rcases hp : (D.pos k.1).val with _ | b
  · omega
  · have hb : b < D.len (D.sessOf k).1 := by
      have := (D.pos k.1).isLt
      simp only [sessOf]
      omega
    obtain ⟨k1, ⟨hok1, hs1, hp1⟩, -⟩ := hD (D.sessOf k) ⟨b, hb⟩
    have hd : D.toSq.dep k.1 k.2 k1.1 k1.2 = true := by
      simp only [toSq, Bool.and_eq_true, decide_eq_true_eq, hok1]
      refine ⟨⟨by simp only at hp1; omega, trivial⟩, ?_⟩
      exact hs1.symm
    have hm := (hI k1 hok1).1 (hdep k1.1 k1.2 hd)
    rw [hs1, hp1] at hm
    simp only at hm
    omega

open Classical in
/-- The number of success actions of a session after one more entry. -/
theorem count_cons (x : (r : D.Role) × D.Sess r) (y : Entry A (SqMsg F)) (h : SqHist F A) :
    D.count x (y :: h) =
      D.count x h + if D.ok y.act = true ∧ D.sessOf y.key = x then 1 else 0 := by
  simp only [count, List.countP_cons, Bool.and_eq_true, decide_eq_true_eq]

/-- The invariant holds after an entry of an enabled instance. -/
theorem chainInv_cons (hD : D.SuccBij) {h : SqHist F A} (hI : D.ChainInv h)
    (y : Entry A (SqMsg F)) (hen : D.toSq.Enabled h y.act y.ix) : D.ChainInv (y :: h) := by
  intro k hok
  simp only [List.map_cons, List.mem_cons, count_cons]
  by_cases h0 : D.ok y.act = true
  · have hp0 := pos_eq_count_of_enabled hD hI y.key h0 hen
    by_cases hx : D.sessOf y.key = D.sessOf k
    · rw [ite_eq_left ⟨h0, hx⟩]
      rw [hx] at hp0
      constructor
      · rintro (hk | hm)
        · subst hk
          omega
        · have := (hI k hok).1 hm
          omega
      · intro hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
        · exact Or.inr ((hI k hok).2 hlt)
        · left
          obtain ⟨k', -, hu⟩ := hD (D.sessOf k) ⟨(D.pos k.1).val, (D.pos k.1).isLt⟩
          rw [hu k ⟨hok, rfl, rfl⟩, hu y.key ⟨h0, hx, by simp only; omega⟩]
    · rw [ite_eq_right fun h' => hx h'.2]
      constructor
      · rintro (hk | hm)
        · exact absurd (congrArg D.sessOf hk) (Ne.symm hx)
        · exact (hI k hok).1 hm
      · exact fun hlt => Or.inr ((hI k hok).2 (by omega))
  · rw [ite_eq_right fun h' => h0 h'.1]
    constructor
    · rintro (hk | hm)
      · subst hk
        exact absurd hok h0
      · exact (hI k hok).1 hm
    · exact fun hlt => Or.inr ((hI k hok).2 (by omega))

/-- The invariant holds after every step of `D.toSq`. -/
theorem chainInv_stepK (hD : D.SuccBij) {h : SqHist F A} (hI : D.ChainInv h) (ν : NameVal N)
    (e : SqEv F A) : D.ChainInv (D.toSq.stepK ν h e).1 := by
  unfold SqProto.stepK
  by_cases hen : D.toSq.Enabled h e.act e.ix
  · rw [ite_eq_left hen]
    exact chainInv_cons hD hI _ hen
  · rw [ite_eq_right hen]
    exact hI

/-- The value of the checks of the block of a success action is its condition in `D.toSq`. -/
theorem checksVal_eq_condVal (ν : NameVal N) (a : A.Act) (i : A.Ix a) (ha : D.ok a = true)
    (inp : SqMsg F) : (D.blkAt a i).checksVal ν inp = D.toSq.condVal ν a i inp := by
  simp [Block.checksVal, SqProto.condVal, toSq, ha, Block.condTm, STm.isTrue_eval_conj,
    List.all_map]
  grind

/-- The negated value of the checks of the block of a failure action is its condition in
`D.toSq`. -/
theorem not_checksVal_eq_condVal (ν : NameVal N) (a : A.Act) (i : A.Ix a) (ha : D.ok a = false)
    (inp : SqMsg F) : (!(D.blkAt a i).checksVal ν inp) = D.toSq.condVal ν a i inp := by
  have hc := STm.isTrue_eval_conj ((D.blkAt a i).checks.map Check.closeTm) ν inp Empty.elim
  rw [List.all_map] at hc
  simp only [SqProto.condVal, toSq, ha, Bool.cond_false, STm.eval, Block.condTm] at hc ⊢
  rw [hc]
  split <;> simp_all [Block.checksVal, Msg.isTrue]

/-- **A step of `D.toSq` is a step of the system of the flow on the corresponding states.** -/
theorem stateOf_step (hD : D.SuccBij) {h : SqHist F A} (hI : D.ChainInv h) (ν : NameVal N)
    (e : SqEv F A) :
    SPComp.map (fun p => (D.stateOf p.1, p.2)) (SPComp.pure (D.toSq.stepK ν h e)) =
      D.partyStep ν (D.stateOf h) e := by
  classical
  have hEA : D.toSq.EnabledAt (D.stateOf h).keys e.act e.ix ↔ D.toSq.Enabled h e.act e.ix :=
    Iff.rfl
  rw [SPComp.map_pure]
  unfold partyStep SqProto.stepK
  by_cases hen : D.toSq.Enabled h e.act e.ix
  · rw [ite_eq_left hen, ite_eq_left (hEA.mpr hen)]
    by_cases h0 : D.ok e.act = true
    · have hp0 := pos_eq_count_of_enabled hD hI ⟨e.act, e.ix⟩ h0 hen
      have hprog : (D.stateOf h).progs (D.compOf ⟨e.act, e.ix⟩) =
          D.chainFrom (D.sessOf ⟨e.act, e.ix⟩) (D.pos e.act).val := by
        simp [compOf, h0, stateOf, hp0]
      rw [hprog, D.act_chainFrom ν _ _ (D.pos e.act).isLt, SPComp.pure_bind]
      have hblk : D.blk (D.sessOf ⟨e.act, e.ix⟩).1 (D.sessOf ⟨e.act, e.ix⟩).2
          ⟨(D.pos e.act).val, (D.pos e.act).isLt⟩ = D.blkAt e.act e.ix := rfl
      have hc := D.checksVal_eq_condVal ν e.act e.ix h0 e.inp
      have ho : (D.blkAt e.act e.ix).out.close.eval ν e.inp Empty.elim =
          D.toSq.outVal ν e.act e.ix e.inp := by
        simp [SqProto.outVal, toSq, h0]
      have hcomp : D.compOf ⟨e.act, e.ix⟩ = .inl (D.sessOf ⟨e.act, e.ix⟩) := by
        simp [compOf, h0]
      simp only [hblk, Block.okOut, hc, ho, hcomp]
      congr 1
      refine Prod.ext ?_ ?_
      · simp only [stateOf, histExec_cons, List.map_cons, PState.mk.injEq, true_and]
        refine ⟨rfl, ?_⟩
        funext c
        rcases c with x | k
        · by_cases hx : x = D.sessOf ⟨e.act, e.ix⟩
          · subst hx
            simp [count_cons, h0, Entry.key, ← hp0]
          · simp [count_cons, hx, Entry.key, Ne.symm hx]
        · have hiff : (D.ok k.1 = false ∧ (k = ⟨e.act, e.ix⟩ ∨ k ∈ List.map Entry.key h)) ↔
              (D.ok k.1 = false ∧ k ∈ List.map Entry.key h) := by
            constructor
            · rintro ⟨hk, hk' | hm⟩
              · subst hk'
                simp_all
              · exact ⟨hk, hm⟩
            · rintro ⟨hk, hm⟩
              exact ⟨hk, Or.inr hm⟩
          simp only [Function.update_of_ne Sum.inr_ne_inl, List.mem_cons, Entry.key]
          by_cases hc : D.ok k.1 = false ∧ k ∈ List.map Entry.key h
          · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
          · rw [ite_eq_right (fun h' => hc (hiff.mp h')), ite_eq_right hc]
      · simp [stateOf]
        grind
    · have h0' : D.ok e.act = false := by simpa using h0
      have hmem : (⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) ∉ h.map Entry.key := hen.1
      have hcomp : D.compOf ⟨e.act, e.ix⟩ = .inr ⟨e.act, e.ix⟩ := by
        simp [compOf, h0']
      have hprog : (D.stateOf h).progs (D.compOf ⟨e.act, e.ix⟩) = D.failProg ⟨e.act, e.ix⟩ := by
        rw [hcomp]
        simp only [stateOf]
        rw [ite_eq_right fun h' => hmem h'.2]
      rw [hprog, D.act_failProg, SPComp.pure_bind]
      have hc := D.not_checksVal_eq_condVal ν e.act e.ix h0' e.inp
      have ho : (((D.blkAt e.act e.ix).onFail.map STm.close).getD (.bool false)).eval ν e.inp
          Empty.elim = D.toSq.outVal ν e.act e.ix e.inp := by
        simp [SqProto.outVal, toSq, h0']
      simp only [Block.failOut, hc, ho, hcomp]
      congr 1
      refine Prod.ext ?_ ?_
      · simp only [stateOf, histExec_cons, List.map_cons, PState.mk.injEq, true_and]
        refine ⟨rfl, ?_⟩
        funext c
        rcases c with x | k
        · simp [count_cons, h0']
        · by_cases hk : k = ⟨e.act, e.ix⟩
          · subst hk
            simp [h0', Entry.key]
          · simp [hk, Entry.key]
      · simp [stateOf]
        grind
  · rw [ite_eq_right hen, ite_eq_right (fun h' => hen (hEA.mp h'))]

/-- At every valuation of the names, the system of `D.toSq` and the system of the flow have
equal views. -/
theorem view_withKey (hD : D.SuccBij) (ν : NameVal N) {ζ : Type}
    (Z : Strat ζ (SqEv F A) (SqOut F)) :
    view (D.toSq.keyed.withKey ν) Z = view (D.partyKeyed.withKey ν) Z := by
  refine view_eq_of_stepMap_on _ _ D.ChainInv D.stateOf ?_ ?_ ?_ ?_ Z
  · intro k _
    simp [count, SqProto.keyed, KeyedSys.withKey]
  · simp only [SqProto.keyed, KeyedSys.withKey, partyKeyed, stateOf, PState.mk.injEq,
      histExec, List.map_nil, true_and]
    funext c
    cases c <;> simp [count, initProg, toParty]
  · intro h e hI
    exact ⟨Unit, SPComp.pure (), fun _ => D.toSq.stepK ν h e, by simp [SqProto.keyed],
      fun _ => chainInv_stepK hD hI ν e⟩
  · intro h e hI
    simpa [SqProto.keyed, partyKeyed] using stateOf_step hD hI ν e

/-- **The party system of a flow has the views of its Squirrel protocol.** On a description
whose every block of every session has exactly one success action instance, the system of the
role session programs and the failure programs and the system `D.toSq.sys` have equal views
against every environment. -/
theorem view_partySys (hD : D.SuccBij) {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)) :
    view D.partySys Z = view D.toSq.sys Z := by
  rw [SqProto.view_sys, partySys,
    KeyedSys.view_lazy _ _ (fun _ _ _ h => by simp [partyKeyed] at h), nameDist,
    ofPMF_uniformFintype, sampleFrom_uniform]
  congr 1
  funext ν
  exact (view_withKey hD ν Z).symm

/-- The party system of a flow is trace equivalent to the system of its Squirrel protocol. -/
theorem partySys_traceEq (hD : D.SuccBij) : Sys.TraceEq D.partySys D.toSq.sys :=
  Sys.traceEq_iff_view_eq.mpr fun _ Z => view_partySys hD Z

/-- The party system of a flow and the system of its Squirrel protocol realize each other at
distance `0`. -/
theorem indist_partySys (hD : D.SuccBij) :
    Indist D.partySys D.toSq.sys (fun _ _ => 0) ∧
      Indist D.toSq.sys D.partySys (fun _ _ => 0) :=
  ⟨Sys.traceEq_iff_realizes_zero.mp (partySys_traceEq hD),
    Sys.traceEq_iff_realizes_zero.mp (partySys_traceEq hD).symm⟩

end FlowDesc

/-! ## BasicHash -/

namespace Examples

variable {k m : ℕ} {V : Type} [Fintype V] [Nonempty V]

/-- Every block of every role session of the flow of BasicHash has exactly one success action
instance: `tag (i, j)` for the tag session `(i, j)`, `accept j` for the reader session `j`. -/
theorem bhFlow_succBij {N : NameSig} {F : FunSig N} (tagOut test : Fin k × Fin m → STm N F Empty) :
    (bhFlow tagOut test).SuccBij := by
  rintro ⟨r, s⟩ b
  cases r with
  | tag =>
    refine ⟨⟨BHAct.tag, s⟩, ⟨rfl, rfl, by simp [bhFlow]; omega⟩, ?_⟩
    rintro ⟨a, i⟩ ⟨-, hs, -⟩
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp hs
    cases a <;> cases h1
    cases eq_of_heq h2
    rfl
  | reader =>
    refine ⟨⟨BHAct.accept, s⟩, ⟨rfl, rfl, by simp [bhFlow]; omega⟩, ?_⟩
    rintro ⟨a, i⟩ ⟨hok, hs, -⟩
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp hs
    cases a <;> cases h1 <;> cases eq_of_heq h2 <;> simp_all [bhFlow]

/-- **BasicHash as party programs.** The system of the role session programs of the flow of
BasicHash has the views of `basicHash`. -/
theorem basicHash_view_partySys (F : FunSig (bhNames k m V)) (h : F.Hs) {ζ : Type}
    (Z : Strat ζ (SqEv F (bhActs k m)) (SqOut F)) :
    view (basicHashFlow F h).partySys Z = view (basicHash F h).sys Z :=
  FlowDesc.view_partySys (bhFlow_succBij _ _) Z

end Examples

end CatCrypt.Crypto.SquirrelLogic

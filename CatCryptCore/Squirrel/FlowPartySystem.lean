/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.FlowPartyState

/-!
# The party system of a flow description with state

The programs of a flow description with tables, recorded terms and phases (`FlowDescP`), one per
role session and one per failure action instance, run side by side under a scheduler that holds
the value of `exec`, the executed action instances and the shared store. An event whose instance
is enabled is delivered to the program of the instance, which reads and writes the store; the
output is masked by `exec`.

On a description whose every block of every session has exactly one success action instance, this
system has the views of the system of the Squirrel cell protocol `P.toSqSP`.

## Main definitions

* `FlowDescP.PStateP` — the states of the system.
* `FlowDescP.partyStepP` — one activation at a valuation of the names.
* `FlowDescP.partyKeyedP`, `FlowDescP.partySysP` — the system of all programs with the scheduler.
* `FlowDescP.RelP` — the relation between a history with its store and a state of the system.

## Main results

* `FlowDescP.relP_step` — from related states, the system of the programs and the cell protocol
  have equal outputs and related successors.
* `FlowDescP.view_partySysP`, `FlowDescP.partySysP_traceEq`, `FlowDescP.indist_partySysP` — on
  `SuccBij`, the party system and `P.toSqSP.sysS` have equal views and realize each other at
  distance `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform

variable {N : NameSig} {F : FunSig N} {A : ActSig}

namespace FlowDescP

variable (P : FlowDescP N F A) [Fintype P.T.D.Role] [DecidableEq P.T.D.Role]
  [∀ r, Fintype (P.T.D.Sess r)] [∀ r, DecidableEq (P.T.D.Sess r)] [Countable F.D]

/-! ## The system of the programs -/

/-- The initial programs: the session programs and the failure programs. -/
noncomputable def initProgP : P.T.D.Comp → StParty F P.cellsP
  | .inl x => P.toParty x
  | .inr k => P.failProg k

/-- States of the system of a flow description with state: the value of `exec`, the executed
action instances, newest first, the residual programs and the shared store. -/
structure PStateP where
  /-- The value of `exec`. -/
  exec : Bool
  /-- The executed action instances. -/
  keys : List ((a : A.Act) × A.Ix a)
  /-- The residual programs. -/
  progs : P.T.D.Comp → StParty F P.cellsP
  /-- The shared cells. -/
  store : SqStore F P.cellsP

open Classical in
/-- **One activation of the system at the valuation `ν`.** An event whose instance is enabled is
delivered to the program of the instance, run on the shared store; the instance is recorded,
`exec` becomes its conjunction with the value the program sends, and the output is that of the
program when `exec` holds and `(false, empty)` otherwise. The store is that left by the program.
Any other event outputs `(false, empty)`. -/
noncomputable def partyStepP (ν : NameVal N) (s : P.PStateP) (e : SqEv F A) :
    SPComp (P.PStateP × SqOut F) :=
  if P.T.D.toSq.EnabledAt s.keys e.act e.ix then
    SPComp.bind (Party.ProgE.act (storeHandler ν) (s.progs (P.T.D.compOf ⟨e.act, e.ix⟩)) e.inp
        s.store) fun q => SPComp.pure
      (⟨s.exec && q.1.2.1, ⟨e.act, e.ix⟩ :: s.keys,
          Function.update s.progs (P.T.D.compOf ⟨e.act, e.ix⟩) q.1.1, q.2⟩,
        (s.exec && q.1.2.1, if s.exec && q.1.2.1 then q.1.2.2 else .empty))
  else SPComp.pure (s, (false, .empty))

/-- The system as a keyed system whose key is the valuation of the names. -/
noncomputable def partyKeyedP : KeyedSys (NameVal N) P.PStateP (SqEv F A) (SqOut F) where
  init := ⟨true, [], P.initProgP, fun _ => none⟩
  step ν s e := P.partyStepP ν s e
  step₀ s _ := SPComp.pure (s, (false, .empty))
  uses _ _ := true

/-- **The system of a flow description with state**: the session programs and the failure
programs with the scheduler and the shared store, the valuation of the names drawn at the first
activation. -/
noncomputable def partySysP : Sys (Option (NameVal N) × P.PStateP) (SqEv F A) (SqOut F) :=
  P.partyKeyedP.lazy (nameDist N)

/-! ## The relation with the cell protocol -/

/-- **The relation between a history with its store and a state of the system.** The history
satisfies the invariant of the chains, the state holds its value of `exec` and its instances, the
stores agree while `exec` holds, a failure program whose instance is not executed is initial,
and every session program is at the block after its success actions, with the recorded values of
the store while `exec` holds. -/
structure RelP (h : SqHist F A) (w : SqStore F P.cellsP) (s : P.PStateP) : Prop where
  /-- The invariant of the chains. -/
  inv : P.T.D.ChainInv h
  /-- The value of `exec`. -/
  exec : s.exec = histExec h
  /-- The executed instances. -/
  keys : s.keys = h.map Entry.key
  /-- The stores agree while `exec` holds. -/
  store : histExec h = true → s.store = w
  /-- The failure programs of instances not executed. -/
  fail : ∀ k : (a : A.Act) × A.Ix a, k ∉ s.keys → s.progs (.inr k) = P.failProg k
  /-- The session programs. -/
  sess : ∀ x : P.RSess, ∃ (n : ℕ) (ρ : Fin n → SqMsg F), n = P.T.D.count x h ∧
    s.progs (.inl x) = P.chainFrom x n ρ ∧
    (histExec h = true → ∀ (j : Fin n) (hj : j.val < P.T.D.len x.1),
      ρ j = rdV w (P.blkC x ⟨j.val, hj⟩))

/-! ## The store after a successful block -/

omit [Countable F.D] in
/-- The cells of distinct blocks are distinct. -/
theorem blkC_injective :
    Function.Injective fun p : (x : P.RSess) × Fin (P.T.D.len x.1) => P.blkC p.1 p.2 := by
  rintro ⟨⟨r, s⟩, b⟩ ⟨⟨r', s'⟩, b'⟩ h
  cases h
  rfl

omit [Countable F.D] in
/-- The cell of a block is not the phase cell. -/
theorem blkC_ne_phC (x : P.RSess) (b : Fin (P.T.D.len x.1)) : P.blkC x b ≠ P.phC := by
  intro h
  cases h

omit [Countable F.D] in
/-- The cell of a block is not the cell of a table. -/
theorem blkC_ne_tblC (x : P.RSess) (b : Fin (P.T.D.len x.1)) (t : P.T.Tbl) :
    P.blkC x b ≠ P.tblC t := by
  intro h
  cases h

omit [Countable F.D] in
/-- An `insert` leaves the cells of the blocks. -/
theorem rdV_insW_blkC (w : SqStore F P.cellsP) (g : Option (P.T.Tbl × SqMsg F × SqMsg F))
    (x : P.RSess) (b : Fin (P.T.D.len x.1)) :
    rdV (P.insW w g) (P.blkC x b) = rdV w (P.blkC x b) := by
  rcases g with _ | ⟨t, k, v⟩
  · rfl
  · simp [insW, wrV, rdV, P.blkC_ne_tblC]

omit [Countable F.D] in
/-- After a successful block, the cell of a block holds the value it held before with the cell of
the successful block updated. -/
theorem rdV_succW_blkC (w : SqStore F P.cellsP) (x : P.RSess) (b : Fin (P.T.D.len x.1))
    (v : SqMsg F) (g : Option (P.T.Tbl × SqMsg F × SqMsg F)) (x' : P.RSess)
    (b' : Fin (P.T.D.len x'.1)) :
    rdV (P.succW x b v g w) (P.blkC x' b') =
      rdV (wrV w (P.blkC x b) v) (P.blkC x' b') := by
  unfold succW
  split
  · refine Eq.trans (show _ = rdV (P.insW (wrV w (P.blkC x b) v) g) (P.blkC x' b') by
      simp [wrV, rdV, P.blkC_ne_phC]) (P.rdV_insW_blkC _ g x' b')
  · exact P.rdV_insW_blkC _ g x' b'

omit [Countable F.D] in
/-- After a successful block, its cell holds the recorded value. -/
theorem rdV_succW_self (w : SqStore F P.cellsP) (x : P.RSess) (b : Fin (P.T.D.len x.1))
    (v : SqMsg F) (g : Option (P.T.Tbl × SqMsg F × SqMsg F)) :
    rdV (P.succW x b v g w) (P.blkC x b) = v := by
  rw [rdV_succW_blkC]
  simp [wrV, rdV]

omit [Countable F.D] in
/-- After a successful block, the cells of the other blocks hold their values. -/
theorem rdV_succW_of_ne (w : SqStore F P.cellsP) (x : P.RSess) (b : Fin (P.T.D.len x.1))
    (v : SqMsg F) (g : Option (P.T.Tbl × SqMsg F × SqMsg F)) (x' : P.RSess)
    (b' : Fin (P.T.D.len x'.1))
    (h : (⟨x', b'⟩ : (x : P.RSess) × Fin (P.T.D.len x.1)) ≠ ⟨x, b⟩) :
    rdV (P.succW x b v g w) (P.blkC x' b') = rdV w (P.blkC x' b') := by
  have hne : P.blkC x' b' ≠ P.blkC x b := fun e => h (P.blkC_injective e)
  rw [rdV_succW_blkC]
  simp [wrV, rdV, hne]

/-! ## One step -/

/-- The relation after the entry of an enabled success action whose session program has run the
block and recorded `v`. -/
theorem relP_ok {h : SqHist F A} {w w' t' : SqStore F P.cellsP} {s : P.PStateP}
    (hR : P.RelP h w s) (hD : P.T.D.SuccBij) (y : Entry A (SqMsg F))
    (h0 : P.T.D.ok y.act = true) (hen : P.T.D.toSq.Enabled h y.act y.ix)
    (ρ : Fin (P.T.D.pos y.act).val → SqMsg F) (v : SqMsg F)
    (hρ : histExec h = true → ∀ (j : Fin (P.T.D.pos y.act).val)
      (hj : j.val < P.T.D.len (P.T.D.sessOf y.key).1),
      ρ j = rdV w (P.blkC (P.T.D.sessOf y.key) ⟨j.val, hj⟩))
    (hx : y.exec = true → histExec h = true ∧ t' = w' ∧
      rdV w' (P.blkC (P.T.D.sessOf y.key) (P.T.D.pos y.act)) = v ∧
      ∀ (x' : P.RSess) (b' : Fin (P.T.D.len x'.1)),
        (⟨x', b'⟩ : (x : P.RSess) × Fin (P.T.D.len x.1)) ≠
          ⟨P.T.D.sessOf y.key, P.T.D.pos y.act⟩ →
        rdV w' (P.blkC x' b') = rdV w (P.blkC x' b')) :
    P.RelP (y :: h) w' ⟨y.exec, y.key :: s.keys,
      Function.update s.progs (.inl (P.T.D.sessOf y.key))
        (P.chainFrom (P.T.D.sessOf y.key) ((P.T.D.pos y.act).val + 1)
          (Fin.snoc (α := fun _ => SqMsg F) ρ v)), t'⟩ := by
  have hp0 : (P.T.D.pos y.act).val = P.T.D.count (P.T.D.sessOf y.key) h :=
    FlowDesc.pos_eq_count_of_enabled hD hR.inv y.key h0 hen
  constructor
  · exact FlowDesc.chainInv_cons hD hR.inv y hen
  · rfl
  · simp [hR.keys]
  · intro he
    exact (hx he).2.1
  · intro k hk
    have hk' : k ∉ s.keys := fun m => hk (List.mem_cons_of_mem _ m)
    simpa using hR.fail k hk'
  · intro x
    by_cases hxx : x = P.T.D.sessOf y.key
    · subst hxx
      refine ⟨(P.T.D.pos y.act).val + 1, Fin.snoc (α := fun _ => SqMsg F) ρ v, ?_, ?_, ?_⟩
      · simp [FlowDesc.count_cons, h0, hp0]
      · simp
      · intro he j hj
        obtain ⟨hh, -, hv, hother⟩ := hx he
        cases j using Fin.lastCases with
        | last =>
          rw [Fin.snoc_last]
          exact hv.symm
        | cast j =>
          rw [Fin.snoc_castSucc, hρ hh j (by simpa using hj)]
          refine (hother _ _ ?_).symm
          intro e
          have := congrArg (fun p => p.2.val) e
          have hjl := j.isLt
          simp at this
          omega
    · obtain ⟨n, σ, hn, hprog, hσ⟩ := hR.sess x
      refine ⟨n, σ, ?_, ?_, ?_⟩
      · simp [FlowDesc.count_cons, hn, Ne.symm hxx]
      · simp [hxx, hprog]
      · intro he j hj
        obtain ⟨hh, -, -, hother⟩ := hx he
        rw [hσ hh j hj]
        refine (hother _ _ ?_).symm
        intro e
        exact hxx (congrArg Sigma.fst e)

/-- The relation after the entry of an enabled failure action whose program has returned. -/
theorem relP_fail {h : SqHist F A} {w w' t' : SqStore F P.cellsP} {s : P.PStateP}
    (hR : P.RelP h w s) (hD : P.T.D.SuccBij) (y : Entry A (SqMsg F))
    (h0 : P.T.D.ok y.act = false) (hen : P.T.D.toSq.Enabled h y.act y.ix)
    (hx : y.exec = true → histExec h = true ∧ t' = w' ∧ w' = w) :
    P.RelP (y :: h) w' ⟨y.exec, y.key :: s.keys,
      Function.update s.progs (.inr y.key) (.ret ()), t'⟩ := by
  constructor
  · exact FlowDesc.chainInv_cons hD hR.inv y hen
  · rfl
  · simp [hR.keys]
  · intro he
    exact (hx he).2.1
  · intro k hk
    have hne : k ≠ y.key := fun e => hk (by simp [e])
    have hk' : k ∉ s.keys := fun m => hk (List.mem_cons_of_mem _ m)
    simpa [hne] using hR.fail k hk'
  · intro x
    obtain ⟨n, σ, hn, hprog, hσ⟩ := hR.sess x
    refine ⟨n, σ, ?_, ?_, ?_⟩
    · simp [FlowDesc.count_cons, hn, h0]
    · simp [hprog]
    · intro he j hj
      obtain ⟨hh, -, hw⟩ := hx he
      rw [hw, hσ hh j hj]

/-- One activation of the session program of an enabled success action whose block succeeds. -/
theorem act_sess_some (ν : NameVal N) (a : A.Act) (i : A.Ix a)
    (ρ : Fin (P.T.D.pos a).val → SqMsg F) (inp : SqMsg F) (w : SqStore F P.cellsP) (v : SqMsg F)
    (hb : P.blockV (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp ρ w = some v) :
    Party.ProgE.act (storeHandler ν)
        (P.chainFrom (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a).val ρ) inp w =
      SPComp.pure
        ((P.chainFrom (P.T.D.sessOf ⟨a, i⟩) ((P.T.D.pos a).val + 1)
            (Fin.snoc (α := fun _ => SqMsg F) ρ v),
            (true, (P.T.D.blkAt a i).out.eval ν inp ρ)),
          P.succW (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) v
            (P.insArg (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp ρ) w) := by
  refine (P.act_chainFrom ν _ _ (P.T.D.pos a).isLt ρ inp w).trans ?_
  split
  · rename_i m hm
    obtain rfl : m = v := Option.some.inj (hm.symm.trans hb)
    rfl
  · rename_i hm
    exact absurd (hm.symm.trans hb) (by simp)

/-- One activation of the session program of an enabled success action whose block fails. -/
theorem act_sess_none (ν : NameVal N) (a : A.Act) (i : A.Ix a)
    (ρ : Fin (P.T.D.pos a).val → SqMsg F) (inp : SqMsg F) (w : SqStore F P.cellsP)
    (hb : P.blockV (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp ρ w = none) :
    Party.ProgE.act (storeHandler ν)
        (P.chainFrom (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a).val ρ) inp w =
      SPComp.pure
        ((P.chainFrom (P.T.D.sessOf ⟨a, i⟩) ((P.T.D.pos a).val + 1)
            (Fin.snoc (α := fun _ => SqMsg F) ρ inp), (false, .empty)), w) := by
  refine (P.act_chainFrom ν _ _ (P.T.D.pos a).isLt ρ inp w).trans ?_
  split
  · rename_i m hm
    exact absurd (hb.symm.trans hm) (by simp)
  · rfl

/-- **One step.** From related states, the system of the programs performs the step
of the cell protocol: the outputs are equal and the successors are related. -/
theorem relP_step {h : SqHist F A} {w : SqStore F P.cellsP} {s : P.PStateP}
    (hR : P.RelP h w s) (hD : P.T.D.SuccBij) (ν : NameVal N) (e : SqEv F A) :
    ∃ s' : P.PStateP,
      P.partyStepP ν s e = SPComp.pure (s', (P.toSqSP.stepKS ν (h, w) e).2) ∧
        P.RelP (P.toSqSP.stepKS ν (h, w) e).1.1 (P.toSqSP.stepKS ν (h, w) e).1.2 s' := by
  by_cases hen : P.T.D.toSq.Enabled h e.act e.ix
  · have hen' : P.toSqSP.Enabled h e.act e.ix := hen
    have hE : P.T.D.toSq.EnabledAt s.keys e.act e.ix := by
      rw [hR.keys]
      exact hen
    unfold partyStepP SqProtoS.stepKS
    rw [ite_eq_left hE, ite_eq_left hen']
    dsimp only
    by_cases h0 : P.T.D.ok e.act = true
    · have hp0 : (P.T.D.pos e.act).val = P.T.D.count (P.T.D.sessOf ⟨e.act, e.ix⟩) h :=
        FlowDesc.pos_eq_count_of_enabled hD hR.inv ⟨e.act, e.ix⟩ h0 hen
      obtain ⟨n, ρ, hn, hprog, hρ⟩ := hR.sess (P.T.D.sessOf ⟨e.act, e.ix⟩)
      obtain rfl : n = (P.T.D.pos e.act).val := hn.trans hp0.symm
      have hcomp : P.T.D.compOf ⟨e.act, e.ix⟩ = .inl (P.T.D.sessOf ⟨e.act, e.ix⟩) := by
        simp [FlowDesc.compOf, h0]
      rw [hcomp, hprog]
      have hcur : histExec h = true → s.store = w ∧ P.curV w ⟨e.act, e.ix⟩ = ρ :=
        fun hx => ⟨hR.store hx, funext fun j => (hρ hx j _).symm⟩
      have hc : histExec h = true → P.toSqSP.condVal ν w e.act e.ix e.inp =
          (P.blockV (P.T.D.sessOf ⟨e.act, e.ix⟩) (P.T.D.pos e.act) ν e.inp ρ s.store).isSome := by
        intro hx
        obtain ⟨hs, hρc⟩ := hcur hx
        rw [P.condVal_ok ν w e.act e.ix e.inp h0, hρc, hs]
      cases hb : P.blockV (P.T.D.sessOf ⟨e.act, e.ix⟩) (P.T.D.pos e.act) ν e.inp ρ s.store with
      | some v =>
        rw [P.act_sess_some ν _ _ ρ _ _ v hb, SPComp.pure_bind]
        simp only [Bool.and_true]
        cases hx : histExec h with
        | false =>
          have hsx : s.exec = false := hR.exec.trans hx
          simp only [hsx, Bool.false_and, Bool.false_eq_true, ite_false]
          refine ⟨_, rfl, ?_⟩
          exact P.relP_ok hR hD ⟨e.act, e.ix, e.inp, false, .empty⟩ h0 hen ρ v hρ
            (fun he => absurd he Bool.false_ne_true)
        | true =>
          have hsx : s.exec = true := hR.exec.trans hx
          obtain ⟨hs, hρc⟩ := hcur hx
          have hcv : P.toSqSP.condVal ν w e.act e.ix e.inp = true := by
            rw [hc hx, hb]
            rfl
          have hout : P.toSqSP.outVal ν w e.act e.ix e.inp =
              (P.T.D.blkAt e.act e.ix).out.eval ν e.inp ρ := by
            rw [P.outVal_ok ν w e.act e.ix e.inp h0, hρc]
          have hupd : P.toSqSP.updStore ν w e.act e.ix e.inp =
              P.succW (P.T.D.sessOf ⟨e.act, e.ix⟩) (P.T.D.pos e.act) v
                (P.insArg (P.T.D.sessOf ⟨e.act, e.ix⟩) (P.T.D.pos e.act) ν e.inp ρ) w := by
            rw [P.updStore_ok ν w e.act e.ix e.inp h0 v (by rw [hρc, ← hs]; exact hb), hρc]
          simp only [hsx, hcv, hout, hupd, hs, Bool.and_true, ite_true]
          refine ⟨_, rfl, ?_⟩
          exact P.relP_ok hR hD ⟨e.act, e.ix, e.inp, true,
              (P.T.D.blkAt e.act e.ix).out.eval ν e.inp ρ⟩ h0 hen ρ v hρ
            (fun _ => ⟨hx, rfl, P.rdV_succW_self _ _ _ _ _,
              fun x' b' hne => P.rdV_succW_of_ne _ _ _ _ _ x' b' hne⟩)
      | none =>
        have hcv : (histExec h && P.toSqSP.condVal ν w e.act e.ix e.inp) = false := by
          cases hx : histExec h with
          | false => rfl
          | true => rw [hc hx, hb]; rfl
        have hcv' : ¬(histExec h = true ∧ P.toSqSP.condVal ν w e.act e.ix e.inp = true) := by
          rw [← Bool.and_eq_true, hcv]
          exact Bool.false_ne_true
        rw [P.act_sess_none ν _ _ ρ _ _ hb, SPComp.pure_bind]
        simp only [hcv, Bool.and_false, Bool.false_eq_true, ite_false]
        refine ⟨_, rfl, ?_⟩
        exact P.relP_ok hR hD ⟨e.act, e.ix, e.inp, false, .empty⟩ h0 hen ρ e.inp hρ
          (fun he => absurd he Bool.false_ne_true)
    · have h0' : P.T.D.ok e.act = false := by simpa using h0
      have hcomp : P.T.D.compOf ⟨e.act, e.ix⟩ = .inr ⟨e.act, e.ix⟩ := by
        simp [FlowDesc.compOf, h0']
      have hprog : s.progs (.inr ⟨e.act, e.ix⟩) = P.failProg ⟨e.act, e.ix⟩ :=
        hR.fail _ (by rw [hR.keys]; exact hen.1)
      rw [hcomp, hprog, P.act_failProg, SPComp.pure_bind]
      obtain ⟨r, hr⟩ : ∃ r : SqOut F,
          r = bif P.failB (P.T.D.sessOf ⟨e.act, e.ix⟩) (P.T.D.pos e.act) ν e.inp
              (P.curV s.store ⟨e.act, e.ix⟩) s.store then
            (true, P.failV (P.T.D.sessOf ⟨e.act, e.ix⟩) (P.T.D.pos e.act) ν e.inp
              (P.curV s.store ⟨e.act, e.ix⟩))
          else (false, .empty) := ⟨_, rfl⟩
      rw [← hr]
      have hfin : (s.exec && r.1) = (histExec h && P.toSqSP.condVal ν w e.act e.ix e.inp) := by
        rw [hR.exec]
        cases hx : histExec h with
        | false => rfl
        | true =>
          rw [hr, hR.store hx, P.condVal_fail ν w e.act e.ix e.inp h0']
          cases P.failB (P.T.D.sessOf ⟨e.act, e.ix⟩) (P.T.D.pos e.act) ν e.inp
            (P.curV w ⟨e.act, e.ix⟩) w <;> rfl
      have hout : (histExec h && P.toSqSP.condVal ν w e.act e.ix e.inp) = true →
          r.2 = P.toSqSP.outVal ν w e.act e.ix e.inp := by
        intro hc
        rw [Bool.and_eq_true] at hc
        obtain ⟨hx, hcv⟩ := hc
        rw [P.condVal_fail ν w e.act e.ix e.inp h0'] at hcv
        rw [hr, hR.store hx, hcv, P.outVal_fail ν w e.act e.ix e.inp h0']
        rfl
      have hw : (if (histExec h && P.toSqSP.condVal ν w e.act e.ix e.inp) = true then
          P.toSqSP.updStore ν w e.act e.ix e.inp else w) = w := by
        rw [P.updStore_fail ν w e.act e.ix e.inp h0', ite_self]
      have hmask : (if (s.exec && r.1) = true then r.2 else .empty) =
          (if (histExec h && P.toSqSP.condVal ν w e.act e.ix e.inp) = true then
            P.toSqSP.outVal ν w e.act e.ix e.inp else .empty) := by
        rw [hfin]
        split_ifs with hc
        · exact hout hc
        · rfl
      refine ⟨⟨histExec h && P.toSqSP.condVal ν w e.act e.ix e.inp, ⟨e.act, e.ix⟩ :: s.keys,
        Function.update s.progs (.inr ⟨e.act, e.ix⟩) (.ret ()), s.store⟩, ?_, ?_⟩
      · rw [hmask, hfin]
      · rw [hw]
        exact P.relP_fail hR hD ⟨e.act, e.ix, e.inp,
            histExec h && P.toSqSP.condVal ν w e.act e.ix e.inp,
            if (histExec h && P.toSqSP.condVal ν w e.act e.ix e.inp) = true then
              P.toSqSP.outVal ν w e.act e.ix e.inp else .empty⟩ h0' hen
          (fun he => ⟨(Bool.and_eq_true_iff.mp he).1,
            hR.store (Bool.and_eq_true_iff.mp he).1, rfl⟩)
  · have hen' : ¬P.toSqSP.Enabled h e.act e.ix := hen
    have hE : ¬P.T.D.toSq.EnabledAt s.keys e.act e.ix := by
      rw [hR.keys]
      exact hen
    unfold partyStepP SqProtoS.stepKS
    rw [ite_eq_right hE, ite_eq_right hen']
    exact ⟨s, rfl, hR⟩

/-- The initial states are related. -/
theorem relP_init : P.RelP [] (fun _ => none) P.partyKeyedP.init := by
  constructor
  · simp [FlowDesc.ChainInv, FlowDesc.count]
  · rfl
  · rfl
  · simp [partyKeyedP]
  · simp [partyKeyedP, initProgP]
  · intro x
    refine ⟨0, Fin.elim0, ?_, ?_, ?_⟩
    · simp [FlowDesc.count]
    · simp [partyKeyedP, initProgP, toParty]
    · simp

/-! ## Equal views -/

/-- At every valuation of the names, the system of the steps of `toSqSP` and the system of the
programs have equal views. -/
theorem view_withKeyP (hD : P.T.D.SuccBij) (ν : NameVal N) {ζ : Type}
    (Z : Strat ζ (SqEv F A) (SqOut F)) :
    view (P.toSqSP.stepSys ν) Z = view (P.partyKeyedP.withKey ν) Z := by
  let R : Sys {p : (SqHist F A × SqStore F P.cellsP) × P.PStateP // P.RelP p.1.1 p.1.2 p.2}
      (SqEv F A) (SqOut F) :=
    { init := ⟨(([], fun _ => none), P.partyKeyedP.init), P.relP_init⟩
      step := fun p e => SPComp.pure
        (⟨((P.toSqSP.stepKS ν p.1.1 e).1, Classical.choose (P.relP_step p.2 hD ν e)),
            (Classical.choose_spec (P.relP_step p.2 hD ν e)).2⟩,
          (P.toSqSP.stepKS ν p.1.1 e).2) }
  have h1 : view R Z = view (P.toSqSP.stepSys ν) Z := by
    refine view_eq_of_stepMap R _ (fun p => p.1.1) rfl (fun p e => ?_) Z
    simp [R, SPComp.map_pure, SqProtoS.stepSys]
  have h2 : view R Z = view (P.partyKeyedP.withKey ν) Z := by
    refine view_eq_of_stepMap R _ (fun p => p.1.2) rfl (fun p e => ?_) Z
    simp only [R, SPComp.map_pure, KeyedSys.withKey, partyKeyedP]
    exact (Classical.choose_spec (P.relP_step p.2 hD ν e)).1.symm
  exact h1.symm.trans h2

/-- **The party system of a flow description with state has the views of its Squirrel cell
protocol.** On a description whose every block of every session has exactly one success action
instance, the system of the session programs and the failure programs and the system
`P.toSqSP.sysS` have equal views against every environment. -/
theorem view_partySysP (hD : P.T.D.SuccBij) {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)) :
    view P.partySysP Z = view P.toSqSP.sysS Z := by
  rw [SqProtoS.view_sysS, partySysP,
    KeyedSys.view_lazy _ _ (fun _ _ _ h => by simp [partyKeyedP] at h), nameDist,
    ofPMF_uniformFintype, sampleFrom_uniform]
  congr 1
  funext ν
  rw [SqProtoS.view_keyedS_stepSys, P.view_withKeyP hD]

/-- The party system of a flow description with state is trace equivalent to the system of its
Squirrel cell protocol. -/
theorem partySysP_traceEq (hD : P.T.D.SuccBij) : Sys.TraceEq P.partySysP P.toSqSP.sysS :=
  Sys.traceEq_iff_view_eq.mpr fun _ Z => P.view_partySysP hD Z

/-- The party system of a flow description with state and the system of its Squirrel cell
protocol realize each other at distance `0`. -/
theorem indist_partySysP (hD : P.T.D.SuccBij) :
    Indist P.partySysP P.toSqSP.sysS (fun _ _ => 0) ∧
      Indist P.toSqSP.sysS P.partySysP (fun _ _ => 0) :=
  ⟨Sys.traceEq_iff_realizes_zero.mp (P.partySysP_traceEq hD),
    Sys.traceEq_iff_realizes_zero.mp (P.partySysP_traceEq hD).symm⟩

end FlowDescP

end CatCrypt.Crypto.SquirrelLogic

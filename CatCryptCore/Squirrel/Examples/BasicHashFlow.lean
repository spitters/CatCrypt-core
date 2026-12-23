/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Semantics
public import CatCryptCore.Squirrel.Flow

/-!
# BasicHash as a flow description

BasicHash (tags `T(i, j)` answer `⟨n, h(n, key[i])⟩`, the reader session `j` checks
`exists (i, k), snd(x) = h(fst(x), key[i])`) as a flow description, whose protocol is its image
under `FlowDesc.toSq`. The names, actions and tests of BasicHash are those of
`CatCrypt.Crypto.SquirrelLogic.Semantics`.

## Main results

* `bhFlow`, `bhFlow_sqOK` — the flow of BasicHash over any names and function signature, and
  that it reads no earlier input; `bhFlow_cond_accept`, `bhFlow_cond_reject`, `bhFlow_out_tag`
  and the other `bhFlow_*` lemmas — the conditions, outputs and dependencies of its protocol.
* `bhCorr`, `bhCorr_comp` — the correspondence `wa_R` of basic-hash.sp and its local formula.
* `basicHashFlow`, `basicHash` — the flow with the tag output `⟨n[i, j], h(n[i, j], key[i])⟩`
  and the reader's test `bhCheck`, and its protocol; `basicHash_cond_accept` and the other
  `basicHash_*` lemmas.
* `basicHash_honest_frame` — the frame of an honest session.
* `basicHash_honest_history` — the history macro `output@T(i, j)` at the reader's entry.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig} {M : Type}

namespace Examples

variable {k m : ℕ} {V : Type} [Fintype V] [Nonempty V]

/-- **The flow of BasicHash** over any names and function signature. The tag session `(i, j)`
has one block that outputs `tagOut (i, j)` and logs `tag(tagOut (i, j))`. The reader session
`j` has one block that searches for `(i, l)` with `test (i, l)`, logs `accept(x)` of its input
`x` and outputs `ok = true`, and outputs `ko = false` when the search fails. The actions `tag`,
`accept`, `reject` of `bhActs` are the tag's block and the success and failure actions of the
reader's block. -/
noncomputable def bhFlow {N : NameSig} {F : FunSig N}
    (tagOut test : Fin k × Fin m → STm N F Empty) : FlowDesc N F (bhActs k m) where
  Role := BHRole
  Sess := bhSess k m
  len _ := 1
  Evt := BHEvt
  blk r := match r with
    | .tag => fun ij _ =>
      { checks := [], event := some (.tag, [(tagOut ij).lift]), out := (tagOut ij).lift,
        onFail := none }
    | .reader => fun _ _ =>
      { checks := [.find (List.finRange k ×ˢ List.finRange m) fun il => (test il).lift],
        event := some (.accept, [.input]), out := .bool true, onFail := some (.bool false) }
  role a := match a with
    | .tag => .tag
    | .accept => .reader
    | .reject => .reader
  pos _ := 0
  ok a := match a with
    | .reject => false
    | _ => true
  sess a := match a with
    | .tag => fun ij => ij
    | .accept => fun j => j
    | .reject => fun j => j

/-- The flow of BasicHash reads no earlier input. -/
theorem bhFlow_sqOK {N : NameSig} {F : FunSig N} (tagOut test : Fin k × Fin m → STm N F Empty) :
    (bhFlow tagOut test).SqOK := by
  intro r s b
  cases r <;> simp [bhFlow, Block.NoVar, Check.NoVar, STm.noVar]

section bhFlowSq

variable {N : NameSig} {F : FunSig N} (tagOut test : Fin k × Fin m → STm N F Empty)

/-- The condition of the tag in the protocol of `bhFlow`. -/
@[simp] theorem bhFlow_cond_tag (ij : Fin k × Fin m) :
    (bhFlow tagOut test).toSq.cond .tag ij = .bool true := rfl

/-- The condition of the reader's accepting branch in the protocol of `bhFlow`. -/
@[simp] theorem bhFlow_cond_accept (j : Fin m) :
    (bhFlow tagOut test).toSq.cond .accept j =
      STm.anyOf (List.finRange k ×ˢ List.finRange m) test := by
  simp [FlowDesc.toSq, FlowDesc.blkAt, bhFlow, Block.condTm, Check.closeTm, STm.conj]

/-- The condition of the reader's rejecting branch in the protocol of `bhFlow`. -/
@[simp] theorem bhFlow_cond_reject (j : Fin m) :
    (bhFlow tagOut test).toSq.cond .reject j =
      .ite (STm.anyOf (List.finRange k ×ˢ List.finRange m) test) (.bool false) (.bool true) := by
  simp [FlowDesc.toSq, FlowDesc.blkAt, bhFlow, Block.condTm, Check.closeTm, STm.conj]

/-- The output of the tag in the protocol of `bhFlow`. -/
@[simp] theorem bhFlow_out_tag (ij : Fin k × Fin m) :
    (bhFlow tagOut test).toSq.out .tag ij = tagOut ij := by
  simp [FlowDesc.toSq, FlowDesc.blkAt, bhFlow]

/-- The output of the reader's accepting branch in the protocol of `bhFlow`. -/
@[simp] theorem bhFlow_out_accept (j : Fin m) :
    (bhFlow tagOut test).toSq.out .accept j = .bool true := rfl

/-- The output of the reader's rejecting branch in the protocol of `bhFlow`. -/
@[simp] theorem bhFlow_out_reject (j : Fin m) :
    (bhFlow tagOut test).toSq.out .reject j = .bool false := rfl

/-- The protocol of `bhFlow` has no dependencies. -/
@[simp] theorem bhFlow_dep (a : BHAct) (i : bhIx k m a) (b : BHAct) (j : bhIx k m b) :
    (bhFlow tagOut test).toSq.dep a i b j = false := rfl

/-- **The correspondence of BasicHash (`wa_R` of basic-hash.sp).** Every acceptance `accept(x)`
of the reader is preceded by a tag output `tag(v)` with `x = v`. -/
def bhCorr : Corr (bhFlow tagOut test) where
  ea := BHEvt.accept
  eb := BHEvt.tag
  rel u v := u = v

/-- The local formula of `bhCorr` holds at an entry when, if the entry is an accepting branch of
the reader whose condition holds, an executed tag session `(i, j)` of `pre` output its input. -/
theorem bhCorr_comp (ν : NameVal N) (pre : SqHist F (bhActs k m))
    (x : Entry (bhActs k m) (SqMsg F))
    (hx : x.act = BHAct.accept → (bhFlow tagOut test).toSq.condVal ν x.act x.ix x.inp = true →
      ∃ y ∈ pre, y.exec = true ∧ ∃ ij : Fin k × Fin m, y.key = ⟨BHAct.tag, ij⟩ ∧
        x.inp = (tagOut ij).eval ν y.inp Empty.elim) :
    (bhCorr tagOut test).comp ν pre x = true := by
  simp only [Corr.comp, decide_eq_true_eq]
  intro u hu
  obtain ⟨act, ix, inp, ex, out⟩ := x
  cases act with
  | tag => simp [FlowDesc.evOf, FlowDesc.blkAt, bhFlow, bhCorr] at hu
  | reject => simp [FlowDesc.evOf, bhFlow] at hu
  | accept =>
    obtain ⟨hc, rfl⟩ : (bhFlow tagOut test).toSq.condVal ν .accept ix inp = true ∧ [inp] = u := by
      simpa [FlowDesc.evOf, SqProto.condVal, FlowDesc.blkAt, bhFlow, bhCorr, STm.close,
        STm.bind, STm.eval] using hu
    obtain ⟨y, hy, hex, ij, hk, hinp⟩ := hx rfl hc
    refine ⟨y, hy, hex, [(tagOut ij).eval ν y.inp Empty.elim], ?_, by simpa [bhCorr] using hinp⟩
    obtain ⟨yact, yix, yinp, yex, yout⟩ := y
    simp only [Entry.key, Sigma.mk.inj_iff] at hk
    obtain ⟨rfl, hix⟩ := hk
    cases eq_of_heq hix
    simp only [FlowDesc.evOf, bhFlow_cond_tag]
    simp [FlowDesc.blkAt, bhFlow, bhCorr, STm.eval, Msg.isTrue]

end bhFlowSq

/-- The flow of BasicHash with the tag output `⟨n[i, j], h(n[i, j], key[i])⟩` and the reader's
test `bhCheck`, as in basic-hash.sp. -/
noncomputable def basicHashFlow (F : FunSig (bhNames k m V)) (h : F.Hs) :
    FlowDesc (bhNames k m V) F (bhActs k m) :=
  bhFlow (fun ij => .pair (.name BHSym.nonce ij) (.hash h (.name BHSym.nonce ij)
    (.name BHSym.key ij.1))) fun ik => bhCheck h ik.1

/-- **BasicHash.** The tag `T(i, j)` outputs `⟨n[i, j], h(n[i, j], key[i])⟩`; the reader
session `j` accepts and outputs `ok = true` when its input passes the test against some key,
and rejects and outputs `ko = false` otherwise, as `reader(j)` of basic-hash.sp. It is the
protocol of the flow `basicHashFlow`. -/
noncomputable def basicHash (F : FunSig (bhNames k m V)) (h : F.Hs) :
    SqProto (bhNames k m V) F (bhActs k m) :=
  (basicHashFlow F h).toSq

/-- The protocol of the flow of BasicHash is `basicHash`. -/
example (F : FunSig (bhNames k m V)) (h : F.Hs) : (basicHashFlow F h).toSq = basicHash F h :=
  rfl

/-- The reader's accepting condition of BasicHash is `bhExists`. -/
@[simp] theorem basicHash_cond_accept (F : FunSig (bhNames k m V)) (h : F.Hs) (j : Fin m) :
    (basicHash F h).cond .accept j = bhExists h := by
  simp [basicHash, basicHashFlow, bhExists]

/-- The reader's rejecting condition of BasicHash is the negation of `bhExists`. -/
@[simp] theorem basicHash_cond_reject (F : FunSig (bhNames k m V)) (h : F.Hs) (j : Fin m) :
    (basicHash F h).cond .reject j = .ite (bhExists h) (.bool false) (.bool true) := by
  simp [basicHash, basicHashFlow, bhExists]

/-- The tag's condition of BasicHash is `true`. -/
@[simp] theorem basicHash_cond_tag (F : FunSig (bhNames k m V)) (h : F.Hs)
    (ij : Fin k × Fin m) : (basicHash F h).cond .tag ij = .bool true := rfl

/-- The tag's output of BasicHash. -/
@[simp] theorem basicHash_out_tag (F : FunSig (bhNames k m V)) (h : F.Hs)
    (ij : Fin k × Fin m) : (basicHash F h).out .tag ij =
      .pair (.name BHSym.nonce ij) (.hash h (.name BHSym.nonce ij) (.name BHSym.key ij.1)) := by
  simp [basicHash, basicHashFlow]

/-- The reader's accepting output of BasicHash. -/
@[simp] theorem basicHash_out_accept (F : FunSig (bhNames k m V)) (h : F.Hs) (j : Fin m) :
    (basicHash F h).out .accept j = .bool true := rfl

/-- The reader's rejecting output of BasicHash. -/
@[simp] theorem basicHash_out_reject (F : FunSig (bhNames k m V)) (h : F.Hs) (j : Fin m) :
    (basicHash F h).out .reject j = .bool false := rfl

/-- BasicHash has no dependencies. -/
@[simp] theorem basicHash_dep (F : FunSig (bhNames k m V)) (h : F.Hs) (a : BHAct)
    (i : bhIx k m a) (b : BHAct) (j : bhIx k m b) : (basicHash F h).dep a i b j = false := rfl

/-- The tag's output passes the reader's test. -/
theorem bhExists_tag (F : FunSig (bhNames k m V)) (h : F.Hs) (ν : NameVal (bhNames k m V))
    (i : Fin k) (j : Fin m) (inp : SqMsg F) :
    (basicHash F h).condVal ν BHAct.accept j ((basicHash F h).outVal ν BHAct.tag (i, j) inp) =
      true := by
  simp only [SqProto.condVal, basicHash_cond_accept, bhExists, STm.isTrue_eval_anyOf,
    List.any_eq_true]
  exact ⟨(i, j), by simp, by simp [bhCheck, STm.eval, SqProto.outVal, Msg.isTrue, Msg.fst,
    Msg.snd]⟩

/-- **Frame of an honest BasicHash session.** At every valuation, the schedule of the tag
`T(i, j)` followed by the accepting branch of the reader session `j'` on the tag's output is
enabled, `exec` holds, and the frame is `⟨true, ⟨ok, ⟨true, ⟨⟨n, h(n, key[i])⟩, empty⟩⟩⟩⟩`. -/
theorem basicHash_honest_frame (F : FunSig (bhNames k m V)) (h : F.Hs)
    (ν : NameVal (bhNames k m V)) (i : Fin k) (j j' : Fin m) (inp : SqMsg F) :
    (basicHash F h).Scheduled ν
        [⟨BHAct.accept, j', (basicHash F h).outVal ν BHAct.tag (i, j) inp⟩,
          ⟨BHAct.tag, (i, j), inp⟩] ∧
      frameOf ((basicHash F h).histOf ν
        [⟨BHAct.accept, j', (basicHash F h).outVal ν BHAct.tag (i, j) inp⟩,
          ⟨BHAct.tag, (i, j), inp⟩]) =
        .pair (.bool true) (.pair (.bool true) (.pair (.bool true)
          (.pair ((basicHash F h).outVal ν BHAct.tag (i, j) inp) .empty))) := by
  have hs : (basicHash F h).Scheduled ν
      [⟨BHAct.accept, j', (basicHash F h).outVal ν BHAct.tag (i, j) inp⟩,
        ⟨BHAct.tag, (i, j), inp⟩] := by
    simp [SqProto.Scheduled, SqProto.Enabled, SqProto.histOf, SqProto.stepK, Entry.key]
  refine ⟨hs, ?_⟩
  rw [(SqProto.frame_eq_macros _ ν _ hs).2]
  have hc : (basicHash F h).condVal ν BHAct.accept j'
      ((basicHash F h).outVal ν BHAct.tag (i, j) inp) = true := by
    have := bhExists_tag F h ν i j inp
    simpa [SqProto.condVal] using this
  simp [SqProto.frameM, SqProto.execM, hc]
  simp [SqProto.condVal, SqProto.outVal, STm.eval, Msg.isTrue]

/-- **History macros in the honest session.** After the tag `T(i, j)` and the accepting branch
of the reader session `j'` on its output, the history before the reader's entry gives the
formula `input = output@T(i, j)` the value `true`. -/
theorem basicHash_honest_history (F : FunSig (bhNames k m V)) (h : F.Hs)
    (ν : NameVal (bhNames k m V)) (i : Fin k) (j j' : Fin m) (inp : SqMsg F) :
    ∃ x pre, (basicHash F h).histOf ν
        [⟨BHAct.accept, j', (basicHash F h).outVal ν BHAct.tag (i, j) inp⟩,
          ⟨BHAct.tag, (i, j), inp⟩] = x :: pre ∧ x.act = BHAct.accept ∧
      histFml (.eq .input (STm.outputAt BHAct.tag (i, j))) ν pre x = true := by
  have hc : (basicHash F h).condVal ν BHAct.accept j'
      ((basicHash F h).outVal ν BHAct.tag (i, j) inp) = true := by
    have := bhExists_tag F h ν i j inp
    simpa [SqProto.condVal] using this
  have ht : (basicHash F h).condVal ν BHAct.tag (i, j) inp = true := rfl
  simp [SqProto.histOf, SqProto.stepK, SqProto.Enabled, hc, ht, Entry.key, histFml,
    histRead, histFind, STm.outputAt, STm.eval, Msg.isTrue, histExec, List.find?]

end Examples

end CatCrypt.Crypto.SquirrelLogic

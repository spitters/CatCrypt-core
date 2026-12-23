/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.SignalRO
public import CatCryptCore.Squirrel.State.Phase
public import CatCryptCore.Squirrel.State.RONames
public import CatCryptCore.Squirrel.State.ROSecret
public import CatCryptCore.Squirrel.State.EufSig
public import CatCryptCore.Squirrel.State.ROReplace
public import CatCryptCore.Squirrel.State.ROEval

/-!
# Signal authentication at the random oracle: the phase step and key secrecy

The protocol with cells of a description with phases, read along a map of signatures and at the
random oracle (`SqProtoS.withRO`), keeps the phase discipline of `FlowDescP.toSqSP`: the phase
cell holds the switch of the history, so a block of phase 1 executes only after a switch block.
A formula of phase 0 therefore holds in the protocol at the random oracle with the bound it has
in its cut at the blocks of phase 1 (`SqHoldsHS.of_cut`). At the Signal protocol `signalRO` the
cut removes the leak of the long-term keys, and the correspondences of the flow, which are read
before the switch, are stated on the cut.

The answers of the `x3dh`, `root` and chain-key sites of `signalRO` are used only as keys: every
instance is typed by the discipline of `SqProtoS.ROKeyOnly`, with Alice's and Bob's records of
block 1 holding a secret session key beside clean data, so the secrecy rule
`SqProtoS.ro_secret_ruleS` applies at Signal.

Outside the leak's block of phase 1, Bob's signing keys `sgB[i]` occur only as the keys of the
signatures of his signed prekeys and in the public keys of Alice's verifications, also at the random
oracle, whose symbols are the key derivations; the signature rule `euf_sig_ruleS` therefore holds
in the cut of Signal at the oracle. Every message signed under `sgB[i]` is Bob's signed prekey
`pk(spk[i])`, so a successful verification at Alice's block 1 is at `pk(spk[i])`, and Alice's copy
of the first component of her input may be rewritten to `pk(spk[i])` (`SqProtoS.replaceOut`, by
`SqProtoS.indist_of_holds_rel` with equal stores).

These steps enter Signal's authentication at the random oracle, `SignalAuth.signalRO_auth` in
`Examples/SignalAuthMain.lean`: at the group instance with uniform exponents, the four
correspondences hold at the cells of `signalRO` except with the EUF-CMA advantages of the
signature reductions of this module, gap Diffie-Hellman and INT-CTXT advantages, and statistical
terms. Its deterministic core `SignalAuth.SigAuthCore` is a theorem (`SignalAuth.sigAuthCore`,
from the receipts of `Examples/SignalAuthCore.lean`).

## Main results

* `FlowDescP.roPhaseAt`, `FlowDescP.roSwitched` — the phases of the instances at the random
  oracle (hash queries are of phase 0) and the switch of a history.
* `SqProtoS.roUpds_fst_of_bool` — the threaded updates assign a constant update its constant
  (`SqProtoS.roUpds_fst_of_none` of `State/ROEval.lean` leaves a cell without update
  unassigned).
* `FlowDescP.roCellVal_phC` — the phase cell holds the switch at the random oracle.
* `FlowDescP.holds_of_cut_withRO` — the phase-truncation rule at the random oracle.
* `SignalAuth.signalRO_holds_of_cut` — the rule at `signalRO`.
* `SignalAuth.sigSec`, `sigKc`, `sigLabs`, `sigΓ` — the secret sites, the sites with clean keys,
  the label shapes and the cell types of Signal.
* The statements of the Signal part of this file are at a payload mode `pm` of the flow
  (`SignalFlow.SPay`: `fresh`, the present flow, or `env uid`, the environment's plaintexts with
  the user identifiers in the associated data); the proofs about the blocks split over `pm`. The
  signing condition of the blocks is stated by `sigBlkOk` and `sig_guard_signsOK`,
  `sig_out_signsOK`, `sig_onFail_signsOK`, `sig_keep_signsOK`, `sig_get_signsOK`,
  `sig_ins_signsOK`, one conjunct each (`sig_blk_signsOK` collects them).
* `SignalAuth.signalSqR_typed`, `SignalAuth.signalSqR_roKeyOnly` — every instance of Signal is
  typed: its `x3dh`, `root` and chain-key answers occur only at the key components of oracle keys.
* `SignalAuth.signalRO_secret` — the secrecy rule at `signalRO`.
* `SqProtoS.sigPosS_cut`, `FlowDescP.toSqSP_sigPosS_of_blk` — the position condition of a
  signature spot in a cut, and in the protocol of a flow from its blocks.
* `SignalAuth.signalSqR_cut_sigPosS`, `SignalAuth.signalCutRO_sig` — Bob's signing keys `sgB` occur
  in the cut of Signal only in position form, and the signature rule at the cut of Signal at the
  random oracle.
* `FlowDescP.toSqSP_signsOK_of_blk`, `SignalAuth.signalCutRO_recSig` — every message signed under
  `sgB[i]` in the cut of Signal at the oracle is Bob's signed prekey `pk(spk[i])`.
* `SignalAuth.signalCutRO_aliceVer_spk` — Alice's verification of block 1 is at `pk(spk[i])`.
* `SignalAuth.signalReplRO`, `SignalAuth.signalCutRO_indist_repl` — Alice's copy of the signed
  prekey rewritten to `pk(spk[i])`, equivalent to the cut of Signal at the oracle with the EUF-CMA
  bound of the signature rule.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent

namespace SqProtoS

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig} {q : ℕ}

/-- The threaded updates assign a cell with the constant update `b` the constant `b`. -/
theorem roUpds_fst_of_bool (R : SqProtoS N F A C) (d : ROSpot N F A q) (a : A.Act)
    (i : A.Ix a) (r : CRef C) (b : Bool) (hr : R.upd a i r = some (.bool b))
    (L : List (CRef C)) (hL : r ∈ L) (st : ℕ × STm N F (CRef C.withTbl)) :
    (R.roUpds d a i L st).1 r = some (.bool b) := by
  induction L generalizing st with
  | nil => simp at hL
  | cons r' L ih =>
    simp only [roUpds_cons]
    by_cases hrr : r = r'
    · subst hrr
      rw [hr]
      simp only [ite_true]
      rfl
    · have hL' : r ∈ L := by simpa [hrr] using hL
      split
      · exact ih hL' st
      · simp only [hrr, ite_false]
        exact ih hL' _

/-- **The position condition of the cut**, from that of the initial terms and of the instances of
phase 0. -/
theorem sigPosS_cut (P : SqProtoS N F A C) (sd : SigSpotS N F) (ph : (a : A.Act) → A.Ix a → Bool)
    (hinit : ∀ c s, (P.init c).occurs sd.k s = false)
    (hc : ∀ a i, ph a i = false → (P.cond a i).SigPosS sd = true)
    (ho : ∀ a i, ph a i = false → (P.out a i).SigPosS sd = true)
    (hu : ∀ a i r t, ph a i = false → P.upd a i r = some t → t.SigPosS sd = true) :
    (P.cut ph).SigPosS sd := by
  refine ⟨hinit, fun a i => ?_, fun a i => ?_, fun a i r t ht => ?_⟩
  · cases hp : ph a i
    · simpa [cut, hp] using hc a i hp
    · simp [cut, hp, STm.SigPosS]
  · cases hp : ph a i
    · simpa [cut, hp] using ho a i hp
    · simp [cut, hp, STm.SigPosS]
  · cases hp : ph a i
    · exact hu a i r t hp (by simpa [cut, hp] using ht)
    · simp [cut, hp] at ht

end SqProtoS

namespace FlowDescP

variable {N : NameSig} {F : FunSig N} {A : ActSig}
  (P : FlowDescP N F A) [Fintype P.T.D.Role] [DecidableEq P.T.D.Role]
  [∀ r, Fintype (P.T.D.Sess r)] [∀ r, DecidableEq (P.T.D.Sess r)]
  {N' : NameSig} {F' : FunSig N'} (σ : SqSigMap N F N' F') (q : ℕ)

/-- The phase of an instance at the random oracle: the phase of its block for a protocol
instance, phase 0 for a hash query. -/
def roPhaseAt : (a : (A.withRO q).Act) → (A.withRO q).Ix a → Bool
  | .inl a, i => P.phaseAt a i
  | .inr _, _ => false

/-- Whether an instance at the random oracle is the success action of a switch block. -/
def roSwitchAt : (a : (A.withRO q).Act) → (A.withRO q).Ix a → Bool
  | .inl a, i => P.T.D.ok a && P.switchAt a i
  | .inr _, _ => false

/-- Whether the history `h` at the random oracle has executed the success action of a switch
block. -/
def roSwitched (h : SqHist F' (A.withRO q)) : Bool :=
  h.any fun x => x.exec && P.roSwitchAt q x.act x.ix

variable {q} (d : ROSpot N' F' A q)

/-- **The phase cell holds the switch at the random oracle.** At the store after a history of
the protocol of `P` along `σ` at the random oracle `d`, the phase cell holds `roSwitched`. -/
theorem roCellVal_phC (ν : NameVal N') (h : SqHist F' (A.withRO q)) :
    ((P.toSqSP.mapSig σ).withRO d).cellVal ν (((P.toSqSP.mapSig σ).withRO d).storeOf ν h)
      (CellSig.embRef P.phC) = .bool (P.roSwitched q h) := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    have hsw : P.roSwitched q (x :: h) =
        ((x.exec && P.roSwitchAt q x.act x.ix) || P.roSwitched q h) := by
      simp [roSwitched]
    rw [hsw]
    by_cases hx : x.exec = true
    · obtain ⟨a | u, i, inp, ex, out⟩ := x
      · by_cases hs : P.T.D.ok a = true ∧ P.switchAt a i = true
        · have hv : (P.toSqSP.mapSig σ).upd a i P.phC = some (.bool true) := by
            simp [SqProtoS.mapSig, toSqSP, updP, phC, phUpd, hs, STm.mapSig]
          have hb : (ex && P.roSwitchAt q (.inl a) i) = true := by
            simp_all [roSwitchAt]
          simp only at hx
          rw [hb, Bool.true_or]
          simp only [SqProtoS.storeOf, hx, ite_true, SqProtoS.cellVal, SqProtoS.updStore]
          rw [show ((P.toSqSP.mapSig σ).withRO d).upd (.inl a) i (CellSig.embRef P.phC) =
            some (.bool true) from SqProtoS.roUpds_fst_of_bool _ d a i P.phC true hv _
              (Finset.mem_toList.mpr (Finset.mem_univ _)) _]
          rfl
        · have hn : (P.toSqSP.mapSig σ).upd a i P.phC = none := by
            simp [SqProtoS.mapSig, toSqSP, updP, phC, phUpd, hs]
          have hb : (ex && P.roSwitchAt q (.inl a) i) = false := by
            simp only [roSwitchAt]
            grind
          rw [hb, Bool.false_or, ← ih]
          simp only at hx
          simp only [SqProtoS.storeOf, hx, ite_true, SqProtoS.cellVal, SqProtoS.updStore]
          rw [show ((P.toSqSP.mapSig σ).withRO d).upd (.inl a) i (CellSig.embRef P.phC) =
            none from SqProtoS.roUpds_fst_of_none _ d a i P.phC hn _ _]
      · have hb : (ex && P.roSwitchAt q (.inr u) i) = false := by simp [roSwitchAt]
        rw [hb, Bool.false_or, ← ih]
        simp only at hx
        simp only [SqProtoS.storeOf, hx, ite_true, SqProtoS.cellVal, SqProtoS.updStore]
        rfl
    · have hb : (x.exec && P.roSwitchAt q x.act x.ix) = false := by simp [hx]
      rw [hb, Bool.false_or]
      simp only [SqProtoS.storeOf, hx]
      exact ih

/-- **A block executes only in its phase at the random oracle.** If the step from a history
with its store executes an instance, the phase of the instance is the switch of the history. -/
theorem roExec_phase (ν : NameVal N') (h : SqHist F' (A.withRO q)) (e : SqEv F' (A.withRO q))
    (hx : (((P.toSqSP.mapSig σ).withRO d).stepKS ν
      (h, ((P.toSqSP.mapSig σ).withRO d).storeOf ν h) e).2.1 = true)
    (hp : P.roPhaseAt q e.act e.ix = true) : P.roSwitched q h = true := by
  obtain ⟨a | u, i, inp⟩ := e
  · have hc : ((P.toSqSP.mapSig σ).withRO d).condVal ν
        (((P.toSqSP.mapSig σ).withRO d).storeOf ν h) (.inl a) i inp = true := by
      unfold SqProtoS.stepKS at hx
      split_ifs at hx
      · simp only [Bool.and_eq_true] at hx
        exact hx.2
      · simp at hx
        grind
    have hph : P.phaseAt a i = true := hp
    have hcv := P.roCellVal_phC σ d ν h
    have hX : ∃ X, ((P.toSqSP.mapSig σ).withRO d).cond (.inl a) i =
        (STm.var (CellSig.embRef P.phC)).ite X (.bool false) := by
      simp only [SqProtoS.withRO, SqProtoS.roThread, SqProtoS.roThreadOf,
        SqProtoS.mapSig, toSqSP, phTest, hph, STm.mapSig, SqProtoS.liftC, STm.bind, STm.roize]
      exact ⟨_, rfl⟩
    obtain ⟨X, hX⟩ := hX
    simp only [SqProtoS.condVal, hX, STm.eval, hcv] at hc
    cases hs : P.roSwitched q h
    · simp [hs, Msg.isTrue] at hc
    · rfl
  · simp [roPhaseAt] at hp

/-- **The phase-truncation rule at the random oracle.** A formula that no entry falsifies at a
switched history holds in the protocol of `P` along `σ` at the random oracle with the bound it
has in the cut of that protocol at the blocks of phase 1. -/
theorem holds_of_cut_withRO (φ : NameVal N' → SqHist F' (A.withRO q) →
      Entry (A.withRO q) (SqMsg F') → Bool) (δ : SqBound F' (A.withRO q))
    (hφ : ∀ ν h x, P.roSwitched q h = true → φ ν h x = true)
    (hQ : SqHoldsHS (((P.toSqSP.mapSig σ).withRO d).cut (P.roPhaseAt q)) φ δ) :
    SqHoldsHS ((P.toSqSP.mapSig σ).withRO d) φ δ := by
  refine SqHoldsHS.of_cut _ (P.roPhaseAt q) (P.roSwitched q) φ δ ?_ ?_ hφ hQ
  · intro ν h e hs hp
    by_contra hne
    have := P.roExec_phase σ d ν h e (by simpa using hne) hp
    rw [hs] at this
    exact absurd this (by simp)
  · intro ν h e hs
    rcases SqProtoS.stepKS_hist_or _ ν (h, _) e with he | ⟨x, he⟩
    · rw [he]
      exact hs
    · rw [he]
      simp only [roSwitched, List.any_cons] at hs ⊢
      rw [hs, Bool.or_true]

/-- **Signature positions of an instance of the protocol of a flow with phases.** The condition,
the output and the updates of `(a, i)` in `P.toSqSP` are in position form when the guard, the
output, the failure output, the recorded term and the keys and values of the `get` and the
`insert` of its block are. -/
theorem toSqSP_sigPosS_of_blk (sd : SigSpotS N F) (a : A.Act) (i : A.Ix a)
    (hg : (P.T.D.blkAt a i).guard.SigPosS sd = true)
    (ho : (P.T.D.blkAt a i).out.SigPosS sd = true)
    (hf : ∀ t, (P.T.D.blkAt a i).onFail = some t → t.SigPosS sd = true)
    (hk : ∀ t, P.T.keepAt a i = some t → t.SigPosS sd = true)
    (hget : ∀ tb k, P.T.getAt a i = some (tb, k) → k.SigPosS sd = true)
    (hins : ∀ tb k v, P.T.insAt a i = some (tb, k, v) →
      k.SigPosS sd = true ∧ v.SigPosS sd = true) :
    (P.toSqSP.cond a i).SigPosS sd = true ∧ (P.toSqSP.out a i).SigPosS sd = true ∧
      ∀ r t, P.toSqSP.upd a i r = some t → t.SigPosS sd = true := by
  have hsub : ∀ t : STm N F (Fin (P.T.D.pos a).val),
      (t.bind (P.T.subT a i)).SigPosS sd = t.SigPosS sd := fun t => by
    unfold FlowDescT.subT
    exact STm.sigPosS_bind_var sd _ t
  have hemb : ∀ t : STm N F (CRef P.T.cellsT),
      (t.bind fun r => .var (P.emb r)).SigPosS sd = t.SigPosS sd := fun t =>
    STm.sigPosS_bind_var sd _ t
  have hcB : (P.T.condB a i).SigPosS sd = true := by
    unfold FlowDescT.condB FlowDescT.getOK
    cases hga : P.T.getAt a i with
    | none => simp [STm.SigPosS, hsub, hg]
    | some p =>
      obtain ⟨tb, k⟩ := p
      have := STm.sigPosS_tblFound sd P.T.cap (.var (P.T.cellT tb)) (k.bind (P.T.subT a i)) rfl
        (by rw [hsub]; exact hget tb k hga)
      simp [STm.SigPosS, hsub, hg, this]
  have hrec : (P.T.recTm a i).SigPosS sd = true := by
    unfold FlowDescT.recTm
    cases hga : P.T.getAt a i with
    | none =>
      cases hka : P.T.keepAt a i with
      | none => rfl
      | some t => simp [hsub, hk t hka]
    | some p =>
      obtain ⟨tb, k⟩ := p
      exact STm.sigPosS_tblVal sd _ _ _ rfl (by rw [hsub]; exact hget tb k hga)
  have hph : (P.phTest a i).SigPosS sd = true := by
    unfold phTest
    cases P.phaseAt a i <;> rfl
  refine ⟨?_, ?_, fun r t ht => ?_⟩
  · simp only [toSqSP_cond, STm.SigPosS, hemb, hph, FlowDescT.toSqST_cond, Bool.and_true,
      Bool.true_and]
    cases P.T.D.ok a <;> simp [STm.SigPosS, hcB]
  · simp only [toSqSP_out, hemb, FlowDescT.toSqST_out]
    cases P.T.D.ok a
    · cases hfa : (P.T.D.blkAt a i).onFail with
      | none => rfl
      | some t => simp [hsub, hf t hfa]
    · simp [hsub, ho]
  · rcases r with ⟨c | u, x⟩
    · simp only [toSqSP_upd, updP, Option.map_eq_some_iff] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      rw [hemb]
      simp only [FlowDescT.toSqST_upd] at ht'
      split_ifs at ht' with h1 h2
      · cases ht'
        exact hrec
      · unfold FlowDescT.insUpd at ht'
        split at ht'
        · simp at ht'
        · rename_i tb k v hia
          split_ifs at ht'
          cases ht'
          obtain ⟨hk1, hv1⟩ := hins tb k v hia
          simp [STm.tblIns, STm.SigPosS, hsub, hk1, hv1]
    · simp only [toSqSP_upd, updP, phUpd] at ht
      split_ifs at ht
      cases ht
      rfl

/-- **Signed messages of an instance of the protocol of a flow with phases.** The condition, the
output and the updates of `(a, i)` in `P.toSqSP` sign under `k[i₀]` only messages accepted by `ok`
when the terms of its block sign only messages whose substitution into the cells is accepted. -/
theorem toSqSP_signsOK_of_blk (sd : SigSpotS N F) (i₀ : N.Idx sd.k)
    (ok : STm N F (CRef P.cellsP) → Bool) (a : A.Act) (i : A.Ix a)
    (hg : (P.T.D.blkAt a i).guard.SignsOK sd i₀
      (fun u => ok ((u.bind (P.T.subT a i)).bind fun r => .var (P.emb r))) = true)
    (ho : (P.T.D.blkAt a i).out.SignsOK sd i₀
      (fun u => ok ((u.bind (P.T.subT a i)).bind fun r => .var (P.emb r))) = true)
    (hf : ∀ t, (P.T.D.blkAt a i).onFail = some t → t.SignsOK sd i₀
      (fun u => ok ((u.bind (P.T.subT a i)).bind fun r => .var (P.emb r))) = true)
    (hk : ∀ t, P.T.keepAt a i = some t → t.SignsOK sd i₀
      (fun u => ok ((u.bind (P.T.subT a i)).bind fun r => .var (P.emb r))) = true)
    (hget : ∀ tb k, P.T.getAt a i = some (tb, k) → k.SignsOK sd i₀
      (fun u => ok ((u.bind (P.T.subT a i)).bind fun r => .var (P.emb r))) = true)
    (hins : ∀ tb k v, P.T.insAt a i = some (tb, k, v) →
      k.SignsOK sd i₀ (fun u => ok ((u.bind (P.T.subT a i)).bind fun r => .var (P.emb r))) =
        true ∧
      v.SignsOK sd i₀ (fun u => ok ((u.bind (P.T.subT a i)).bind fun r => .var (P.emb r))) =
        true) :
    (P.toSqSP.cond a i).SignsOK sd i₀ ok = true ∧ (P.toSqSP.out a i).SignsOK sd i₀ ok = true ∧
      ∀ r t, P.toSqSP.upd a i r = some t → t.SignsOK sd i₀ ok = true := by
  have hemb : ∀ (ok' : STm N F (CRef P.cellsP) → Bool) (t : STm N F (CRef P.T.cellsT)),
      (t.bind fun r => .var (P.emb r)).SignsOK sd i₀ ok' =
        t.SignsOK sd i₀ (fun u => ok' (u.bind fun r => .var (P.emb r))) := fun ok' t =>
    STm.signsOK_bind_var sd i₀ ok' _ t
  have hsub : ∀ (ok' : STm N F (CRef P.T.cellsT) → Bool) (t : STm N F (Fin (P.T.D.pos a).val)),
      (t.bind (P.T.subT a i)).SignsOK sd i₀ ok' =
        t.SignsOK sd i₀ (fun u => ok' (u.bind (P.T.subT a i))) := fun ok' t => by
    unfold FlowDescT.subT
    exact STm.signsOK_bind_var sd i₀ ok' _ t
  set okT : STm N F (CRef P.T.cellsT) → Bool := fun u => ok (u.bind fun r => .var (P.emb r))
    with hokT
  have hcB : (P.T.condB a i).SignsOK sd i₀ okT = true := by
    unfold FlowDescT.condB FlowDescT.getOK
    cases hga : P.T.getAt a i with
    | none => simp [STm.SignsOK, hsub, hokT, hg]
    | some p =>
      obtain ⟨tb, k⟩ := p
      have := STm.signsOK_tblFound sd i₀ okT P.T.cap (.var (P.T.cellT tb))
        (k.bind (P.T.subT a i)) rfl (by rw [hsub]; exact hget tb k hga)
      simp only [STm.SignsOK, hsub, Bool.and_true]
      exact (Bool.and_eq_true _ _).mpr ⟨hg, this⟩
  have hrec : (P.T.recTm a i).SignsOK sd i₀ okT = true := by
    unfold FlowDescT.recTm
    cases hga : P.T.getAt a i with
    | none =>
      cases hka : P.T.keepAt a i with
      | none => rfl
      | some t => simp [hsub, hokT, hk t hka]
    | some p =>
      obtain ⟨tb, k⟩ := p
      exact STm.signsOK_tblVal sd i₀ okT _ _ _ rfl (by rw [hsub]; exact hget tb k hga)
  have hph : (P.phTest a i).SignsOK sd i₀ ok = true := by
    unfold phTest
    cases P.phaseAt a i <;> rfl
  refine ⟨?_, ?_, fun r t ht => ?_⟩
  · simp only [toSqSP_cond, STm.SignsOK, hemb, hph, FlowDescT.toSqST_cond, Bool.and_true,
      Bool.true_and]
    cases P.T.D.ok a <;> simpa [STm.SignsOK, hokT] using hcB
  · simp only [toSqSP_out, hemb, FlowDescT.toSqST_out]
    cases P.T.D.ok a
    · cases hfa : (P.T.D.blkAt a i).onFail with
      | none => rfl
      | some t => simpa [hsub] using hf t hfa
    · simpa [hsub] using ho
  · rcases r with ⟨c | u, x⟩
    · simp only [toSqSP_upd, updP, Option.map_eq_some_iff] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      rw [hemb]
      simp only [FlowDescT.toSqST_upd] at ht'
      split_ifs at ht' with h1 h2
      · cases ht'
        exact hrec
      · unfold FlowDescT.insUpd at ht'
        split at ht'
        · simp at ht'
        · rename_i tb k v hia
          split_ifs at ht'
          cases ht'
          obtain ⟨hk1, hv1⟩ := hins tb k v hia
          simp [STm.tblIns, STm.SignsOK, hsub, hk1, hv1]
    · simp only [toSqSP_upd, updP, phUpd] at ht
      split_ifs at ht
      cases ht
      rfl

end FlowDescP

namespace Examples.SignalAuth

open SignalFlow SignalRO

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (pm : SPay n D)

/-- The switch of a history of `signalRO`: an executed switch block of the leak. -/
abbrev sigSwitched (h : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)) : Bool :=
  (signalFlow n m V D (synI n m V D) (synH n m V D) pm).roSwitched q h

/-- The phases of the instances of `signalRO`: the leak's block of phase 1. -/
abbrev sigPhase : (a : ((sActs n m).withRO q).Act) → ((sActs n m).withRO q).Ix a → Bool :=
  (signalFlow n m V D (synI n m V D) (synH n m V D) pm).roPhaseAt q

/-- **The phase step of Signal authentication.** A formula of phase 0, which no entry falsifies
at a history after the switch, holds in `signalRO` with the bound it has in the cut of
`signalRO` at the leak's block of phase 1. -/
theorem signalRO_holds_of_cut (cap : ℕ)
    (φ : NameVal (roNames n m V K q) → SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)) → Bool)
    (δ : SqBound (roFun n m V K q D I H) ((sActs n m).withRO q))
    (hφ : ∀ ν h x, sigSwitched n m V K q D I H pm h = true → φ ν h x = true)
    (hQ : SqHoldsHS ((signalRO n m V K q D I H pm cap).cut (sigPhase n m V q D pm)) φ δ) :
    SqHoldsHS (signalRO n m V K q D I H pm cap) φ δ :=
  (signalFlow n m V D (synI n m V D) (synH n m V D) pm).holds_of_cut_withRO
    (sigMap n m V K q D I H) (sigRO n m V K q D I H cap) φ δ hφ hQ

/-! ## Secrecy of the key schedule -/

/-- The number of random-oracle sites of a block of Signal after block 1. -/
def sigSites : SRole → ℕ → ℕ
  | .alice _, 2 => 2
  | .alice _, 3 => 3
  | .alice _, 4 => 3
  | .alice _, 5 => 4
  | .bob _, 2 => 2
  | .bob _, 3 => 2
  | .bob _, 4 => 3
  | .bob _, 5 => 3
  | .bob _, 6 => 4
  | _, _ => 0

/-- The secret sites of Signal. -/
def sigSec : ((sActs n m).Act ⊕ Unit) → Fin K → Bool
  | .inl a, j => a.2.val == 1 || decide (j.val + 1 < sigSites a.1 a.2.val)
  | .inr _, _ => false

/-- The sites of Signal with a clean key. -/
def sigKc : ((sActs n m).Act ⊕ Unit) → Fin K → Bool
  | .inl a, _ => a.2.val == 1
  | .inr _, _ => false

/-- The label shapes of the secret sites of Signal. -/
def sigLabs : SHs → List LabShape
  | .kdf .chain => [.bool true]
  | _ => [.any]

/-- The types of the cells of Signal. -/
def sigΓ : CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP → SecTy
  | ⟨.inl (.inl r), x⟩ => if x.2.val = 1 ∧ r ≠ .leak then .pr .sec .clean else .clean
  | _ => .clean

/-- The record cell of an instance of Signal. -/
def sigRec (a : (sActs n m).Act) (x : Fin n × Fin m) :
    CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP :=
  ⟨.inl (.inl a.1), (x, a.2)⟩

/-- The updates of an instance of Signal at the cells other than its record are clean and have no
site. -/
theorem sig_upd_other (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m)
    (r : CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP)
    (hr : r ≠ sigRec n m V D pm a x) (u : STm (roNames n m V K q) (roFun n m V K q D I H) _)
    (hu : (signalSqR n m V K q D I H pm).upd a x r = some u) (j₀ : ℕ) :
    ∃ τ, u.secTy (sigRO n m V K q D I H cap) (.inl a) (sigSec n m K) (sigKc n m K) sigLabs
      (sigΓ n m V D pm) j₀ = some (τ, j₀) ∧ τ.le (sigΓ n m V D pm r) = true := by
  refine ⟨.clean, ?_, rfl⟩
  obtain ⟨⟨c | t⟩ | t, y⟩ := r
  · exfalso
    have hne : ¬ (⟨.inl c, y⟩ : CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.cellsT) =
        (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.cellB a.1 x a.2 := fun h =>
      hr (congrArg (signalFlow n m V D (synI n m V D) (synH n m V D) pm).emb h)
    simp only [signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP, FlowDescP.updP,
      FlowDescT.toSqST, ↓reduceIte, hne] at hu
    unfold FlowDescT.insUpd at hu
    split at hu
    · simp at hu
    · rename_i t _ _ _
      have hne' : ¬ (⟨.inl c, y⟩ :
          CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.cellsT) =
          (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.cellT t := fun h =>
        Sum.inl_ne_inr (congrArg Sigma.fst h)
      simp [hne'] at hu
  · have hne : ¬ (⟨.inr t, y⟩ : CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.cellsT) =
        (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.cellB a.1 x a.2 := fun h =>
      Sum.inr_ne_inl (congrArg Sigma.fst h)
    simp only [signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP, FlowDescP.updP,
      FlowDescT.toSqST, ↓reduceIte, hne] at hu
    unfold FlowDescT.insUpd FlowDescT.insAt at hu
    obtain ⟨r, b⟩ := a
    cases r with
    | alice o => simp at hu
    | leak => simp at hu
    | bob o =>
      cases o
      · simp at hu
      · by_cases hb : b.val = 0
        · obtain ⟨⟩ := t
          obtain ⟨⟩ := y
          simp [hb, FlowDescT.cellT] at hu
          obtain ⟨_, rfl, rfl⟩ := hu
          simp [STm.secTy, STm.mapSig, STm.bind, STm.tblIns, pkT, ikBT, opkT,
            SecTy.mkPr, sigΓ, sigMap, FlowDescP.emb]
        · simp [hb] at hu
  · simp only [signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP, FlowDescP.updP,
      FlowDescP.phUpd] at hu
    split_ifs at hu
    · simp at hu
      subst hu
      rfl
    · simp at hu

/-- The update of the record cell of an instance of Signal: its recorded term over the cells. -/
theorem sig_upd_rec_eq (a : (sActs n m).Act) (x : Fin n × Fin m) :
    (signalSqR n m V K q D I H pm).upd a x (sigRec n m V D pm a x) =
      some ((((signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.recTm a x).bind fun r =>
        .var ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).emb r)).mapSig
          (sigMap n m V K q D I H)) := by
  simp [signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP, FlowDescP.updP,
    FlowDescT.toSqST, sigRec, FlowDescT.cellB]

/-- Alice's block 0, the `get` of a one-time prekey in the variant with one. -/
def aliceGetBlk (o : Bool) : Fin (sLen (.alice o)) := ⟨0, by cases o <;> decide⟩

/-- The number of Alice's `get` block. -/
theorem aliceGetBlk_val (o : Bool) : (aliceGetBlk o).val = 0 := rfl

/-- Alice's `get` block has no check. -/
theorem aliceBlk_get_checks (o : Bool) (i : Fin n) (j : Fin m) :
    (aliceBlk (V := V) (D := D) (I := synI n m V D) (H := synH n m V D) pm o i j
      (aliceGetBlk o)).checks = [] := rfl

/-- Alice's `get` block outputs `true`. -/
theorem aliceBlk_get_out (o : Bool) (i : Fin n) (j : Fin m) :
    (aliceBlk (V := V) (D := D) (I := synI n m V D) (H := synH n m V D) pm o i j
      (aliceGetBlk o)).out = .bool true := rfl

/-- The condition and the output of Alice's `get` block with a one-time prekey are clean and have
no site. -/
theorem sig_preTy_get (cap K' : ℕ)
    (I : SFn → Msg (roNames n m V (K' + 4) q) D → Msg (roNames n m V (K' + 4) q) D)
    (H : SHs → Msg (roNames n m V (K' + 4) q) D → Msg (roNames n m V (K' + 4) q) D →
      Msg (roNames n m V (K' + 4) q) D) (i : Fin n) (j : Fin m) :
    (signalSqR n m V (K' + 4) q D I H pm).preTy (sigRO n m V (K' + 4) q D I H cap)
      (sigSec n m (K' + 4)) (sigKc n m (K' + 4)) sigLabs (sigΓ n m V D pm)
      ⟨.alice true, aliceGetBlk true⟩ (i, j) = some 0 := by
  simp only [SqProtoS.preTy, signalSqR, SqProtoS.mapSig, signalSqS, FlowDescP.toSqSP,
    FlowDescT.toSqST, FlowDescT.condB, FlowDescT.getOK, FlowDescT.getAt]
  unfold FlowDescT.subT
  simp [STm.tblFound_bind, STm.mapSig_tblFound, STm.secTy, STm.mapSig, STm.bind,
    FlowDescP.phTest, FlowDescP.phaseAt, Block.guard, STm.conj, SecTy.join, sigΓ,
    FlowDescT.cellT, FlowDescP.emb, sigMap, pkT, ikBT, aliceGetBlk_val, FlowDesc.blkAt,
    aliceBlk_get_checks, aliceBlk_get_out]
  have h := STm.secTy_tblFound (sigRO n m V (K' + 4) q D I H cap)
    (.inl ⟨.alice true, aliceGetBlk true⟩) (sigSec n m (K' + 4)) (sigKc n m (K' + 4)) sigLabs
    (sigΓ n m V D pm) (n * m) (.var ⟨.inl (.inr ()), ()⟩) (.fn SFn.pk (.name (.inl SSym.ikB) i))
    (fun _ => rfl) (fun _ => rfl) 0
  erw [h]
  rfl

/-- The record of Alice's `get` block with a one-time prekey, the value of the lookup, is clean and
has no site. -/
theorem sig_rec_get (cap K' : ℕ)
    (I : SFn → Msg (roNames n m V (K' + 4) q) D → Msg (roNames n m V (K' + 4) q) D)
    (H : SHs → Msg (roNames n m V (K' + 4) q) D → Msg (roNames n m V (K' + 4) q) D →
      Msg (roNames n m V (K' + 4) q) D) (i : Fin n) (j : Fin m) (j₀ : ℕ) :
    ∃ τ j₁, ((((signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.recTm
      ⟨.alice true, aliceGetBlk true⟩ (i, j)).bind fun r =>
        .var ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).emb r)).mapSig
          (sigMap n m V (K' + 4) q D I H)).secTy (sigRO n m V (K' + 4) q D I H cap)
        (.inl ⟨.alice true, aliceGetBlk true⟩) (sigSec n m (K' + 4)) (sigKc n m (K' + 4)) sigLabs
        (sigΓ n m V D pm) j₀ = some (τ, j₁) ∧
      τ.le (sigΓ n m V D pm (sigRec n m V D pm ⟨.alice true, aliceGetBlk true⟩ (i, j))) = true := by
  simp only [FlowDescT.recTm, FlowDescT.getAt]
  unfold FlowDescT.subT
  simp [STm.tblVal_bind, STm.mapSig_tblVal, STm.mapSig, STm.bind, FlowDescT.cellT,
    FlowDescP.emb, sigMap, pkT, ikBT, aliceGetBlk_val]
  have h := STm.secTy_tblVal (sigRO n m V (K' + 4) q D I H cap)
    (.inl ⟨.alice true, aliceGetBlk true⟩) (sigSec n m (K' + 4)) (sigKc n m (K' + 4)) sigLabs
    (sigΓ n m V D pm) (n * m) (.var ⟨.inl (.inr ()), ()⟩) (.fn SFn.pk (.name (.inl SSym.ikB) i))
    (fun _ => rfl) (fun _ => rfl) j₀
  exact ⟨.clean, ⟨j₀, by erw [h]⟩, rfl⟩

/-- The condition and the output of every instance of Signal are typed, with no site before the
record of block 1. -/
theorem sig_preTy (cap K' : ℕ)
    (I : SFn → Msg (roNames n m V (K' + 4) q) D → Msg (roNames n m V (K' + 4) q) D)
    (H : SHs → Msg (roNames n m V (K' + 4) q) D → Msg (roNames n m V (K' + 4) q) D →
      Msg (roNames n m V (K' + 4) q) D) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    ∃ j₀, (signalSqR n m V (K' + 4) q D I H pm).preTy (sigRO n m V (K' + 4) q D I H cap)
      (sigSec n m (K' + 4)) (sigKc n m (K' + 4)) sigLabs (sigΓ n m V D pm) a x = some j₀ ∧
      (a.2.val = 1 → j₀ = 0) := by
  obtain ⟨i, j⟩ := x
  obtain ⟨r, b⟩ := a
  cases r with
  | alice o =>
    cases pm <;> cases o <;> first
      | (fin_cases b <;> exact ⟨_, rfl, by simp⟩)
      | (by_cases hb : b = aliceGetBlk true
         · subst hb
           exact ⟨0, sig_preTy_get .., fun _ => rfl⟩
         · fin_cases b
           · exact absurd rfl hb
           all_goals exact ⟨_, rfl, by simp⟩)
  | bob o => cases pm <;> cases o <;> fin_cases b <;> exact ⟨_, rfl, by simp⟩
  | leak => fin_cases b <;> exact ⟨_, rfl, by simp⟩


/-- The record of every instance of Signal is typed after its condition and output. -/
theorem sig_upd_rec (cap K' : ℕ)
    (I : SFn → Msg (roNames n m V (K' + 4) q) D → Msg (roNames n m V (K' + 4) q) D)
    (H : SHs → Msg (roNames n m V (K' + 4) q) D → Msg (roNames n m V (K' + 4) q) D →
      Msg (roNames n m V (K' + 4) q) D) (a : (sActs n m).Act) (x : Fin n × Fin m) (j₀ : ℕ)
    (hj : a.2.val = 1 → j₀ = 0) :
    ∃ u, (signalSqR n m V (K' + 4) q D I H pm).upd a x (sigRec n m V D pm a x) = some u ∧ ∃ τ j₁,
      u.secTy (sigRO n m V (K' + 4) q D I H cap) (.inl a) (sigSec n m (K' + 4))
        (sigKc n m (K' + 4)) sigLabs (sigΓ n m V D pm) j₀ = some (τ, j₁) ∧
        τ.le (sigΓ n m V D pm (sigRec n m V D pm a x)) = true := by
  rw [sig_upd_rec_eq]
  refine ⟨_, rfl, ?_⟩
  obtain ⟨i, j⟩ := x
  obtain ⟨r, b⟩ := a
  cases r with
  | alice o =>
    cases pm <;> cases o <;> first
      | (fin_cases b <;>
          first | exact ⟨_, _, rfl, rfl⟩ | (obtain rfl := hj rfl; exact ⟨_, _, rfl, rfl⟩))
      | (by_cases hb : b = aliceGetBlk true
         · subst hb
           exact sig_rec_get ..
         · fin_cases b
           · exact absurd rfl hb
           all_goals
             first | exact ⟨_, _, rfl, rfl⟩ | (obtain rfl := hj rfl; exact ⟨_, _, rfl, rfl⟩))
  | bob o => cases pm <;> cases o <;> fin_cases b <;>
      first | exact ⟨_, _, rfl, rfl⟩ | (obtain rfl := hj rfl; exact ⟨_, _, rfl, rfl⟩)
  | leak => fin_cases b <;> exact ⟨_, _, rfl, rfl⟩


/-- Every instance of Signal is typed by `instTy`, with at least four sites per instance. -/
theorem signalSqR_typed (cap : ℕ) (hK : 4 ≤ K) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    ((signalSqR n m V K q D I H pm).instTy (sigRO n m V K q D I H cap) (sigSec n m K) (sigKc n m K)
      sigLabs (sigΓ n m V D pm) a x).isSome = true := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 4 := ⟨K - 4, by omega⟩
  erw [SqProtoS.instTy_eq_preTy]
  obtain ⟨j₀, hp, hj⟩ := sig_preTy n m V q D pm cap K' I H a x
  rw [hp, Option.bind_some]
  exact SqProtoS.updsTy_isSome_of_single _ _ _ _ _ _ _ _ _ _
    (sig_upd_rec n m V q D pm cap K' I H a x j₀ hj) (sig_upd_other n m V (K' + 4) q D I H pm cap a x)
    _ (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ _))

/-- **Signal's keys are used only as keys.** The answers of the `x3dh`, `root` and chain-key
sites (`sigSec`) occur only at the key components of oracle keys: the message keys are the only
answers that leave the key schedule. -/
theorem signalSqR_roKeyOnly (cap : ℕ) (hK : 4 ≤ K) :
    (signalSqR n m V K q D I H pm).ROKeyOnly (sigRO n m V K q D I H cap) (sigSec n m K)
      (sigKc n m K) sigLabs (sigΓ n m V D pm) where
  ansFree := signalSqR_ansFree n m V K q D I H pm cap
  qry _ := rfl
  typed a x := signalSqR_typed n m V K q D I H pm cap hK a x

/-- The tags of Signal's oracle read no input. -/
theorem sigRO_tagConst (cap : ℕ) : (sigRO n m V K q D I H cap).TagConst := by
  intro h ν inp
  cases h with
  | kdf f => cases f <;> rfl
  | _ => rfl

open scoped ENNReal in
/-- **Secrecy of Signal's key schedule at the random oracle.** If no hash query of the adversary
reveals a secret answer except with error `δ`, then no clean key of the oracle table and no hash
query hits an answer of an `x3dh`, `root` or chain-key site, and no two such answers collide,
except with error `δ + q · (1 + K) · q · K / |V| + (q · K)² / |V|`, `q` the number of activations
and `K ≥ 4` the number of sites of an instance. -/
theorem signalRO_secret (cap : ℕ) (hK : 4 ≤ K)
    {δ : SqBound (roFun n m V K q D I H) ((sActs n m).withRO q)}
    (hrev : SqHoldsHS (signalRO n m V K q D I H pm cap)
      ((signalSqR n m V K q D I H pm).revealFml (sigRO n m V K q D I H cap) (sigSec n m K)) δ) :
    SqHoldsHS (signalRO n m V K q D I H pm cap)
      ((signalSqR n m V K q D I H pm).secFml (sigRO n m V K q D I H cap) (sigSec n m K)) fun ζ Z =>
        δ ζ Z + (((Z.input.rounds * (1 + K) * (Z.input.rounds * K) : ℕ) : ℝ≥0∞) /
          Fintype.card V + (((Z.input.rounds * K) ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card V) :=
  SqProtoS.ro_secret_ruleS (signalSqR_roKeyOnly n m V K q D I H pm cap hK)
    (sigRO_tagConst n m V K q D I H cap) (Fintype.card V) (fun _ _ _ => rfl) hrev

/-! ## The signed prekey: positions of Bob's signing keys -/

/-- The spot of Bob's signing keys `sgB` in the flow: the public key `pk`, the signature `sign` and
the hash verification `ver`. -/
abbrev sgSpotF : SigSpotS (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D)) :=
  ⟨SSym.sgB, SFn.pk, SHs.sign, .hash SHs.ver⟩

/-- The spot of Bob's signing keys over the names with answer symbols. -/
abbrev sgSpot : SigSpotS (roNames n m V K q) (roFun n m V K q D I H) :=
  ⟨.inl SSym.sgB, SFn.pk, SHs.sign, .hash SHs.ver⟩

/-- The guards of the blocks of Signal are in position form at Bob's signing keys. -/
theorem sig_guard_sigPosS (a : (sActs n m).Act) (x : Fin n × Fin m) :
    ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.D.blkAt a x).guard.SigPosS
      (sgSpotF n m V D) = true := by
  obtain ⟨r, b⟩ := a
  obtain ⟨i, j⟩ := x
  rcases r with o | o | _
  · cases pm <;> cases o <;> fin_cases b <;>
      simp [FlowDesc.blkAt, Block.guard, aliceBlk, payPT, payAD, adChk, STm.conj, Check.tm, STm.SigPosS, STm.keyIdx,
        verT, pkT, sgBT, decT, mk3T, mkT, ckT, rkT, d1AT, dhT, dhDT, adT, ikAT, ikBT]
  · cases pm <;> cases o <;> fin_cases b <;>
      simp [FlowDesc.blkAt, Block.guard, bobBlk, payPT, payAD, adChk, STm.conj, Check.tm, STm.SigPosS, STm.keyIdx,
        pkT, sgBT, decT, mk1T, mk2T, mk4T, mkT, nxT, ckT, rkT, d1BT, dhT, dhDT, adT, ikAT, ikBT,
        spkT]
  · fin_cases b <;> simp [FlowDesc.blkAt, Block.guard, leakBlk, STm.conj, STm.SigPosS]

/-- The outputs, failure outputs, recorded terms and table keys and values of the blocks of
Signal outside the phase of the leak are in position form at Bob's signing keys. -/
theorem sig_blk_sigPosS (a : (sActs n m).Act) (x : Fin n × Fin m)
    (hp : (signalFlow n m V D (synI n m V D) (synH n m V D) pm).phaseAt a x = false) :
    ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.D.blkAt a x).out.SigPosS
        (sgSpotF n m V D) = true ∧
      (∀ t, ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.D.blkAt a x).onFail = some t →
        t.SigPosS (sgSpotF n m V D) = true) ∧
      (∀ t, (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.keepAt a x = some t →
        t.SigPosS (sgSpotF n m V D) = true) ∧
      (∀ tb k, (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.getAt a x = some (tb, k) →
        k.SigPosS (sgSpotF n m V D) = true) ∧
      (∀ tb k v, (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.insAt a x =
        some (tb, k, v) → k.SigPosS (sgSpotF n m V D) = true ∧
          v.SigPosS (sgSpotF n m V D) = true) := by
  obtain ⟨r, b⟩ := a
  obtain ⟨i, j⟩ := x
  rcases r with o | o | _
  · cases pm <;> cases o <;> fin_cases b <;>
      simp [FlowDesc.blkAt, aliceBlk, payPT, payAD, adChk, FlowDescT.keepAt, FlowDescT.getAt, FlowDescT.insAt,
        aliceKeep, STm.SigPosS, STm.keyIdx, encT, pkT, decT, mk1T, mk2T, mk3T, mk4T, mkT, nxT,
        ckT, rkT, d1AT, dhT, dhDT, adT, ikAT, ikBT, ephT, skAT, x3dhT] <;>
      rintro t ⟨⟩ <;> simp [STm.SigPosS, STm.keyIdx]
  · cases pm <;> cases o <;> fin_cases b <;>
      simp [FlowDesc.blkAt, bobBlk, payPT, payAD, adChk, FlowDescT.keepAt, FlowDescT.getAt, FlowDescT.insAt, bobKeep,
        STm.SigPosS, STm.keyIdx, encT, signT, pkT, sgBT, spkT, opkT, decT, mk1T, mk2T, mk3T, mk4T,
        mkT, nxT, ckT, rkT, d1BT, dhT, dhDT, adT, ikAT, ikBT, ephT, skBT, x3dhT] <;>
      rintro t ⟨⟩ <;> simp [STm.SigPosS, STm.keyIdx]
  · fin_cases b
    · simp [FlowDesc.blkAt, leakBlk, FlowDescT.keepAt, FlowDescT.getAt, FlowDescT.insAt,
        STm.SigPosS]
    · simp [FlowDescP.phaseAt] at hp

/-- The phases of the instances of Signal: the leak's block 1 is of phase 1. -/
abbrev sigPh : (a : (sActs n m).Act) → (sActs n m).Ix a → Bool :=
  (signalFlow n m V D (synI n m V D) (synH n m V D) pm).phaseAt

/-- **Bob's signing keys in the cut of Signal.** Outside the leak's block of phase 1 the names of
`sgB` occur in Signal only as the keys of the signatures of the signed prekeys and as arguments of
the public keys of the verifications of Alice's block 1. -/
theorem signalSqR_cut_sigPosS :
    ((signalSqR n m V K q D I H pm).cut (sigPh n m V D pm)).SigPosS (sgSpot n m V K q D I H) := by
  have hm := fun t : STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D))
      (CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP) =>
    STm.sigPosS_mapSig (sigMap n m V K q D I H) (sgSpotF n m V D) (sgSpot n m V K q D I H) rfl
      rfl rfl Sum.inl_injective (fun _ _ h => h) (fun _ _ h => h) t
  have hb := fun a x hp => have hb := sig_blk_sigPosS n m V D pm a x hp
    (signalFlow n m V D (synI n m V D) (synH n m V D) pm).toSqSP_sigPosS_of_blk (sgSpotF n m V D) a x
      (sig_guard_sigPosS n m V D pm a x) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2
  refine SqProtoS.sigPosS_cut _ _ _ (fun c s => rfl) (fun a x hp => ?_) (fun a x hp => ?_)
    (fun a x r t hp ht => ?_)
  · exact (hm _).trans (hb a x hp).1
  · exact (hm _).trans (hb a x hp).2.1
  · simp only [signalSqR, SqProtoS.mapSig, Option.map_eq_some_iff] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact (hm _).trans ((hb a x hp).2.2 _ _ hu)

/-- The cut of Signal at the leak's block of phase 1, at the random oracle. -/
noncomputable abbrev signalCutRO (cap : ℕ) :
    SqProtoS (roNames n m V K q) (roFun n m V K q D I H) ((sActs n m).withRO q)
      (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP.withTbl :=
  ((signalSqR n m V K q D I H pm).cut (sigPh n m V D pm)).withRO (sigRO n m V K q D I H cap)

open Signatures EUFCheck Classical in
/-- **The signed prekeys at the random oracle.** In the cut of Signal at the random oracle, every
successful verification under the public key of `sgB[i]` at an executed instance is at a message
signed under `sgB[i]` before it, except with the sum over `i` of the EUF-CMA advantage of the
reduction `eufSigRedS` against the scheme of the spot. -/
theorem signalCutRO_sig (cap : ℕ) :
    SqHoldsHS (signalCutRO n m V K q D I H pm cap)
      ((signalCutRO n m V K q D I H pm cap).sigFmlS (sgSpot n m V K q D I H)) fun _ Z =>
        ∑ i₀ : Fin n, eufcmaAdvantage (sgSpot n m V K q D I H).sch.toSigScheme
          (toEUFAdversary ((signalCutRO n m V K q D I H pm cap).eufSigRedS
            (sgSpot n m V K q D I H) i₀ Z)) :=
  euf_sig_ruleS _ _ (SqProtoS.withRO_sigPosS _ _ _ (signalSqR_cut_sigPosS n m V K q D I H pm) rfl
    fun _ _ => Sum.inr_ne_inl)

/-! ## The signed prekey: the messages signed under Bob's signing keys -/

open Classical in
/-- The message signed under `sgB[i₀]` at the random oracle: Bob's signed prekey `pk(spk[i₀])`. -/
noncomputable def sigOkR (i₀ : Fin n) :
    STm (roNames n m V K q) (roFun n m V K q D I H)
      (CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP.withTbl) → Bool :=
  fun t => decide (t = .fn SFn.pk (.name (.inl SSym.spk) i₀))

/-- The message signed under `sgB[i₀]` in the flow, read at the random oracle. -/
noncomputable def sigOkS (i₀ : Fin n) :
    STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D))
      (CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP) → Bool :=
  fun u => sigOkR n m V K q D I H pm i₀ (SqProtoS.liftC (u.mapSig (sigMap n m V K q D I H)))

/-- The inclusion of the names keeps the key index of a name of the flow. -/
theorem keyIdx_mapSig_sigMap {W : Type} (k : SSym)
    (t : STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D)) W) :
    (t.mapSig (sigMap n m V K q D I H)).keyIdx (Sum.inl k) = t.keyIdx k := by
  cases t with
  | name s i =>
    by_cases hs : s = k
    · subst hs
      simp [STm.mapSig, STm.keyIdx, sigMap]
    · simp [STm.mapSig, STm.keyIdx, sigMap, hs]
  | _ => rfl

/-- The signed messages along the inclusion of the names. -/
theorem signsOK_mapSig_sigMap {W : Type} (i₀ : Fin n)
    (ok : STm (roNames n m V K q) (roFun n m V K q D I H) W → Bool)
    (t : STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D)) W) :
    (t.mapSig (sigMap n m V K q D I H)).SignsOK (sgSpot n m V K q D I H) i₀ ok =
      t.SignsOK (sgSpotF n m V D) i₀ (fun u => ok (u.mapSig (sigMap n m V K q D I H))) := by
  induction t with
  | hash h t u iht ihu =>
    have hk := keyIdx_mapSig_sigMap n m V K q D I H SSym.sgB u
    simp only [STm.mapSig, STm.SignsOK, iht, ihu]
    cases h1 : u.keyIdx SSym.sgB with
    | none =>
      rw [h1] at hk
      simp only [hk]
    | some y =>
      rw [h1] at hk
      simp only [hk]
      congr 2
  | _ => simp_all [STm.mapSig, STm.SignsOK]

/-- The signing check of the terms of block `x` of action `a`: the cells of the block are
replaced by their terms. -/
noncomputable abbrev sigBlkOk (i₀ : Fin n) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D))
      (Fin ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.D.pos a).val) → Bool :=
  fun u => sigOkS n m V K q D I H pm i₀
    ((u.bind ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.subT a x)).bind fun r =>
      .var ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).emb r))

/-- The guard of every block of Signal signs under `sgB[i₀]` only Bob's signed prekey. -/
theorem sig_guard_signsOK (i₀ : Fin n) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.D.blkAt a x).guard.SignsOK
      (sgSpotF n m V D) i₀ (sigBlkOk n m V K q D I H pm i₀ a x) = true := by
  obtain ⟨r, b⟩ := a
  obtain ⟨i, j⟩ := x
  cases pm <;> rcases r with o | o | _ <;> (try cases o) <;> fin_cases b <;>
    simp [FlowDesc.blkAt, Block.guard, STm.conj, Check.tm, aliceBlk, bobBlk, payPT, payAD, adChk,
      leakBlk, STm.SignsOK,
      STm.keyIdx, encT, signT, pkT, verT, sgBT, spkT, opkT, decT, mk1T, mk2T, mk3T, mk4T, mkT, nxT,
      ckT, rkT, d1AT, d1BT, dhT, dhDT, adT, ikAT, ikBT, ephT, skAT, x3dhT]

/-- The output of every block of Signal signs under `sgB[i₀]` only Bob's signed prekey. -/
theorem sig_out_signsOK (i₀ : Fin n) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.D.blkAt a x).out.SignsOK
      (sgSpotF n m V D) i₀ (sigBlkOk n m V K q D I H pm i₀ a x) = true := by
  obtain ⟨r, b⟩ := a
  obtain ⟨i, j⟩ := x
  cases pm <;> rcases r with o | o | _ <;> (try cases o) <;> fin_cases b <;>
    simp [FlowDesc.blkAt, aliceBlk, bobBlk, payPT, payAD, adChk,
      leakBlk, STm.SignsOK,
      STm.keyIdx, encT, signT, pkT, verT, sgBT, spkT, opkT, decT, mk1T, mk2T, mk3T, mk4T, mkT, nxT,
      ckT, rkT, d1AT, d1BT, dhT, dhDT, adT, ikAT, ikBT, ephT, skAT, x3dhT, sigBlkOk, sigOkS,
      sigOkR, STm.bind, STm.mapSig, sigMap, SqProtoS.liftC]  <;>
    (by_cases hi : i = i₀ <;> simp [hi])

/-- The failure outputs of the blocks of Signal sign under `sgB[i₀]` only Bob's signed prekey. -/
theorem sig_onFail_signsOK (i₀ : Fin n) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    ∀ t, ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.D.blkAt a x).onFail = some t →
      t.SignsOK (sgSpotF n m V D) i₀ (sigBlkOk n m V K q D I H pm i₀ a x) = true := by
  obtain ⟨r, b⟩ := a
  obtain ⟨i, j⟩ := x
  cases pm <;> rcases r with o | o | _ <;> (try cases o) <;> fin_cases b <;>
    simp [FlowDesc.blkAt, aliceBlk, bobBlk, payPT, payAD, adChk,
      leakBlk,
      encT, signT, pkT, verT, sgBT, spkT, opkT, decT, mk1T, mk2T, mk3T, mk4T, mkT, nxT,
      ckT, rkT, d1AT, d1BT, dhT, dhDT, adT, ikAT, ikBT, ephT, skAT, x3dhT]

/-- The recorded terms of the blocks of Signal sign under `sgB[i₀]` only Bob's signed prekey. -/
theorem sig_keep_signsOK (i₀ : Fin n) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    ∀ t, (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.keepAt a x = some t →
      t.SignsOK (sgSpotF n m V D) i₀ (sigBlkOk n m V K q D I H pm i₀ a x) = true := by
  obtain ⟨r, b⟩ := a
  obtain ⟨i, j⟩ := x
  cases pm <;> rcases r with o | o | _ <;> (try cases o) <;> fin_cases b <;>
    simp [
      FlowDescT.keepAt, aliceKeep, bobKeep,
      pkT, spkT, opkT,
      dhT, dhDT, ikAT, ikBT, ephT, skAT, skBT, x3dhT]  <;>
    (rintro t ⟨⟩; simp [STm.SignsOK, STm.keyIdx])

/-- The table keys read by the blocks of Signal sign under `sgB[i₀]` only Bob's signed prekey. -/
theorem sig_get_signsOK (i₀ : Fin n) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    ∀ tb k, (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.getAt a x = some (tb, k) →
      k.SignsOK (sgSpotF n m V D) i₀ (sigBlkOk n m V K q D I H pm i₀ a x) = true := by
  obtain ⟨r, b⟩ := a
  obtain ⟨i, j⟩ := x
  cases pm <;> rcases r with o | o | _ <;> (try cases o) <;> fin_cases b <;>
    simp [
      FlowDescT.getAt, STm.SignsOK,
      pkT, opkT,
      ikBT]

/-- The table keys and values inserted by the blocks of Signal sign under `sgB[i₀]` only Bob's
signed prekey. -/
theorem sig_ins_signsOK (i₀ : Fin n) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    ∀ tb k v, (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.insAt a x = some (tb, k, v) →
      k.SignsOK (sgSpotF n m V D) i₀ (sigBlkOk n m V K q D I H pm i₀ a x) = true ∧
        v.SignsOK (sgSpotF n m V D) i₀ (sigBlkOk n m V K q D I H pm i₀ a x) = true := by
  obtain ⟨r, b⟩ := a
  obtain ⟨i, j⟩ := x
  cases pm <;> rcases r with o | o | _ <;> (try cases o) <;> fin_cases b <;>
    simp [
      FlowDescT.insAt, STm.SignsOK,
      pkT, opkT,
      ikBT]

/-- The terms of the blocks of Signal sign under `sgB[i₀]` only Bob's signed prekey
`pk(spk[i₀])`. -/
theorem sig_blk_signsOK (i₀ : Fin n) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    let ok := fun u : STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D))
        (Fin ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.D.pos a).val) =>
      sigOkS n m V K q D I H pm i₀
        ((u.bind ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.subT a x)).bind fun r =>
          .var ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).emb r))
    ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.D.blkAt a x).guard.SignsOK
        (sgSpotF n m V D) i₀ ok = true ∧
      ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.D.blkAt a x).out.SignsOK
        (sgSpotF n m V D) i₀ ok = true ∧
      (∀ t, ((signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.D.blkAt a x).onFail = some t →
        t.SignsOK (sgSpotF n m V D) i₀ ok = true) ∧
      (∀ t, (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.keepAt a x = some t →
        t.SignsOK (sgSpotF n m V D) i₀ ok = true) ∧
      (∀ tb k, (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.getAt a x = some (tb, k) →
        k.SignsOK (sgSpotF n m V D) i₀ ok = true) ∧
      (∀ tb k v, (signalFlow n m V D (synI n m V D) (synH n m V D) pm).T.insAt a x =
        some (tb, k, v) → k.SignsOK (sgSpotF n m V D) i₀ ok = true ∧
          v.SignsOK (sgSpotF n m V D) i₀ ok = true) := by
  intro ok
  exact ⟨sig_guard_signsOK n m V K q D I H pm i₀ a x, sig_out_signsOK n m V K q D I H pm i₀ a x,
    sig_onFail_signsOK n m V K q D I H pm i₀ a x, sig_keep_signsOK n m V K q D I H pm i₀ a x,
    sig_get_signsOK n m V K q D I H pm i₀ a x, sig_ins_signsOK n m V K q D I H pm i₀ a x⟩

/-- The lifted terms of the cut of Signal sign under `sgB[i₀]` only Bob's signed prekey. -/
theorem signalSqR_cut_signsOK (i₀ : Fin n) :
    (∀ a x, (SqProtoS.liftC (((signalSqR n m V K q D I H pm).cut (sigPh n m V D pm)).cond a x)).SignsOK
      (sgSpot n m V K q D I H) i₀ (sigOkR n m V K q D I H pm i₀) = true) ∧
    (∀ a x, (SqProtoS.liftC (((signalSqR n m V K q D I H pm).cut (sigPh n m V D pm)).out a x)).SignsOK
      (sgSpot n m V K q D I H) i₀ (sigOkR n m V K q D I H pm i₀) = true) ∧
    ∀ a x r u, ((signalSqR n m V K q D I H pm).cut (sigPh n m V D pm)).upd a x r = some u →
      (SqProtoS.liftC u).SignsOK (sgSpot n m V K q D I H) i₀ (sigOkR n m V K q D I H pm i₀) =
        true := by
  have hl : ∀ t, (SqProtoS.liftC t).SignsOK (sgSpot n m V K q D I H) i₀
      (sigOkR n m V K q D I H pm i₀) = t.SignsOK (sgSpot n m V K q D I H) i₀
        (fun u => sigOkR n m V K q D I H pm i₀ (SqProtoS.liftC u)) := fun t =>
    STm.signsOK_bind_var _ _ _ _ t
  have hm : ∀ t : STm (sNames n m V) (sFun n m V D (synI n m V D) (synH n m V D))
      (CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP),
      (t.mapSig (sigMap n m V K q D I H)).SignsOK (sgSpot n m V K q D I H) i₀
      (fun u => sigOkR n m V K q D I H pm i₀ (SqProtoS.liftC u)) =
        t.SignsOK (sgSpotF n m V D) i₀ (sigOkS n m V K q D I H pm i₀) := fun t =>
    signsOK_mapSig_sigMap n m V K q D I H i₀ _ t
  have hb := fun a x => have hb := sig_blk_signsOK n m V K q D I H pm i₀ a x
    (signalFlow n m V D (synI n m V D) (synH n m V D) pm).toSqSP_signsOK_of_blk (sgSpotF n m V D) i₀
      (sigOkS n m V K q D I H pm i₀) a x hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
  refine ⟨fun a x => ?_, fun a x => ?_, fun a x r u hu => ?_⟩
  · rw [hl]
    cases hp : sigPh n m V D pm a x
    · simp only [SqProtoS.cut, hp, Bool.cond_false]
      exact (hm _).trans (hb a x).1
    · simp only [SqProtoS.cut, hp, Bool.cond_true]
      rfl
  · rw [hl]
    cases hp : sigPh n m V D pm a x
    · simp only [SqProtoS.cut, hp, Bool.cond_false]
      exact (hm _).trans (hb a x).2.1
    · simp only [SqProtoS.cut, hp, Bool.cond_true]
      rfl
  · rw [hl]
    cases hp : sigPh n m V D pm a x
    · simp only [SqProtoS.cut, hp, Bool.cond_false, signalSqR, SqProtoS.mapSig,
        Option.map_eq_some_iff] at hu
      obtain ⟨u', hu', rfl⟩ := hu
      exact (hm _).trans ((hb a x).2.2 _ _ hu')
    · simp [SqProtoS.cut, hp] at hu

/-- **The messages signed under Bob's signing keys.** In the record of the signature oracle of
`sgB[i₀]` after a history of the cut of Signal at the oracle, every signed message is Bob's signed
prekey `pk(spk[i₀])`. -/
theorem signalCutRO_recSig (cap : ℕ) (i₀ : Fin n) (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)) :
    ∀ msg ∈ ((signalCutRO n m V K q D I H pm cap).recSig (sgSpot n m V K q D I H) i₀ ν h).1,
      msg = (roFun n m V K q D I H).fn SFn.pk (.name (.inl SSym.spk) (ν (.inl SSym.spk) i₀)) := by
  obtain ⟨hc, ho, hu⟩ := signalSqR_cut_signsOK n m V K q D I H pm i₀
  have hok : ∀ inp ρ t, sigOkR n m V K q D I H pm i₀ t = true →
      t.eval ν inp ρ =
        (roFun n m V K q D I H).fn SFn.pk (.name (.inl SSym.spk) (ν (.inl SSym.spk) i₀)) := by
    intro inp ρ t ht
    simp only [sigOkR, decide_eq_true_eq] at ht
    subst ht
    rfl
  have hro : ∀ x t st, sigOkR n m V K q D I H pm i₀ t = true →
      sigOkR n m V K q D I H pm i₀
        (t.roize (sigRO n m V K q D I H cap) ((sigRO n m V K q D I H cap).siteAns x) st).1 =
          true := by
    intro x t st ht
    simp only [sigOkR, decide_eq_true_eq] at ht ⊢
    subst ht
    rfl
  obtain ⟨hc', ho', hu'⟩ := SqProtoS.withRO_signsOK _ (sigRO n m V K q D I H cap)
    (sgSpot n m V K q D I H) i₀ (sigOkR n m V K q D I H pm i₀) hro hc ho hu
  exact SqProtoS.recSig_signed _ _ (SqProtoS.withRO_sigPosS _ _ _
    (signalSqR_cut_sigPosS n m V K q D I H pm) rfl fun _ _ => Sum.inr_ne_inl) i₀ ν _ _ hok hc' ho' hu' h

/-- Alice's block 1, which verifies Bob's signed prekey. -/
def aliceVerBlk (o : Bool) : Fin (sLen (.alice o)) := ⟨1, by cases o <;> decide⟩

/-- The condition of Alice's block 1 in the cut of Signal at the oracle: the phase test and the
verification of the signature of the first component of the input under `pk(sgB[i])`. -/
theorem signalCutRO_cond_aliceVer (cap : ℕ) (o : Bool) (i : Fin n) (j : Fin m) :
    (signalCutRO n m V K q D I H pm cap).cond (.inl ⟨.alice o, aliceVerBlk o⟩) (i, j) =
      .ite (.ite (.var (CellSig.embRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).phC))
          (.bool false) (.bool true))
        (.ite (.eq (.hash SHs.ver (.pair (.fst .input) (.snd .input))
            (.fn SFn.pk (.name (.inl SSym.sgB) i))) (.bool true)) (.bool true) (.bool false))
        (.bool false) := by
  cases o <;> rfl

open Classical in
/-- **Alice's verification is at a signed message.** At an enabled instance of Alice's block 1 of
pair `i` in the cut of Signal at the oracle whose condition holds, if the formula of the signature
rule at `sgB[i]` holds, the first component of the input is a message signed under `sgB[i]` before
it. -/
theorem signalCutRO_aliceVer_signed (cap : ℕ) (o : Bool) (i : Fin n) (j : Fin m)
    (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)))
    (hx : x.act = .inl ⟨.alice o, aliceVerBlk o⟩) (hxi : HEq x.ix (i, j))
    (hE : (signalCutRO n m V K q D I H pm cap).Enabled pre x.act x.ix)
    (hφ : (signalCutRO n m V K q D I H pm cap).sigFmlAtS (sgSpot n m V K q D I H) i ν pre x = true)
    (hc : (signalCutRO n m V K q D I H pm cap).condVal ν
      ((signalCutRO n m V K q D I H pm cap).storeOf ν pre) x.act x.ix x.inp = true) :
    x.inp.fst ∈
      ((signalCutRO n m V K q D I H pm cap).recSig (sgSpot n m V K q D I H) i ν pre).1 := by
  obtain ⟨a, ix, inp, ex, out⟩ := x
  simp only at hx hxi hE hc ⊢
  subst hx
  obtain rfl := eq_of_heq hxi
  have hP := SqProtoS.withRO_sigPosS _ (sigRO n m V K q D I H cap) _
    (signalSqR_cut_sigPosS n m V K q D I H pm) rfl fun _ _ => Sum.inr_ne_inl
  obtain ⟨s', hs'⟩ := SqProtoS.runDet_stepSS _ _ hP i ν
    (pre, (signalCutRO n m V K q D I H pm cap).storeOf ν pre)
    ⟨.inl ⟨.alice o, aliceVerBlk o⟩, (i, j), inp⟩
    (((signalCutRO n m V K q D I H pm cap).recSig (sgSpot n m V K q D I H) i ν pre).1, false)
  have hf : s'.2 = false := by
    simp only [SqProtoS.sigFmlAtS, hs', Option.map_some, Option.getD_some,
      Bool.not_eq_true'] at hφ
    exact hφ
  unfold SqProtoS.stepSS at hs'
  rw [ite_eq_left hE, runDet_bind, Option.bind_eq_some_iff] at hs'
  obtain ⟨⟨c, L1, b1⟩, h1, h2⟩ := hs'
  have hf1 : b1 = false := by
    simp only [SigSpotS.ostep] at h2
    rw [SigCheck.runDet_step_flag, Option.map_eq_some_iff] at h2
    obtain ⟨y, -, hy⟩ := h2
    obtain rfl := (Prod.mk.inj hy).2
    simp only [Bool.or_eq_false_iff] at hf
    exact hf.1
  subst hf1
  dsimp only at h1
  rw [signalCutRO_cond_aliceVer] at h1
  erw [SqProtoS.cellVal_hideS _ _ hP] at h1
  unfold SqProtoS.condVal at hc
  rw [signalCutRO_cond_aliceVer] at hc
  set ρ := (signalCutRO n m V K q D I H pm cap).cellVal ν
    ((signalCutRO n m V K q D I H pm cap).storeOf ν pre) with hρ
  have hT : ∀ b : Bool, (Msg.bool b : SqMsg (roFun n m V K q D I H)).isTrue = b := fun _ => rfl
  cases hph : (ρ (CellSig.embRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).phC)).isTrue
  · simp only [STm.eval, hph, hT, Bool.false_eq_true, ite_false, ite_true] at hc
    by_cases hv : H SHs.ver ((Msg.fst inp).pair (Msg.snd inp))
        (I SFn.pk (Msg.name (Sum.inl SSym.sgB) (ν (Sum.inl SSym.sgB) i))) = Msg.bool true
    · have hp1 : ∀ a b : SqMsg (roFun n m V K q D I H), (Msg.pair a b).fst = a := fun _ _ => rfl
      have hp2 : ∀ a b : SqMsg (roFun n m V K q D I H), (Msg.pair a b).snd = b := fun _ _ => rfl
      simp [STm.evalSS, STm.keyIdx, hph, hT, runDet_bind, runDet, SigSpotS.ostep,
        SigCheck.step, EUFCheck.Rec.check, hp1, hp2, SigSpotS.ver, SigSpotS.pk, hv] at h1
      exact h1.2.2
    · simp [hv, hT] at hc
  · simp [STm.eval, hph, hT] at hc

open Classical in
/-- **Alice verifies Bob's signed prekey.** At an enabled instance of Alice's block 1 of pair `i`
in the cut of Signal at the oracle whose condition holds, if the formula of the signature rule
holds, the first component of the input is Bob's signed prekey `pk(spk[i])`. -/
theorem signalCutRO_aliceVer_spk (cap : ℕ) (o : Bool) (i : Fin n) (j : Fin m)
    (ν : NameVal (roNames n m V K q))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)))
    (hx : x.act = .inl ⟨.alice o, aliceVerBlk o⟩) (hxi : HEq x.ix (i, j))
    (hE : (signalCutRO n m V K q D I H pm cap).Enabled pre x.act x.ix)
    (hφ : (signalCutRO n m V K q D I H pm cap).sigFmlS (sgSpot n m V K q D I H) ν pre x = true)
    (hc : (signalCutRO n m V K q D I H pm cap).condVal ν
      ((signalCutRO n m V K q D I H pm cap).storeOf ν pre) x.act x.ix x.inp = true) :
    x.inp.fst =
      (roFun n m V K q D I H).fn SFn.pk (.name (.inl SSym.spk) (ν (.inl SSym.spk) i)) := by
  simp only [SqProtoS.sigFmlS, decide_eq_true_eq] at hφ
  exact signalCutRO_recSig n m V K q D I H pm cap i ν pre _
    (signalCutRO_aliceVer_signed n m V K q D I H pm cap o i j ν pre x hx hxi hE (hφ i) hc)

/-! ## The signed prekey: Alice's copy rewritten -/

/-- The first component of the input, which Alice's block 1 reads as Bob's signed prekey; the
input elsewhere. -/
def sigOld : (a : (sActs n m).Act) → Fin n × Fin m →
    STm (roNames n m V K q) (roFun n m V K q D I H)
      (CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP)
  | ⟨.alice _, b⟩, _ => if b.val = 1 then .fst .input else .input
  | _, _ => .input

/-- Bob's signed prekey `pk(spk[i])` at Alice's block 1 of pair `i`; the input elsewhere. -/
def sigNew : (a : (sActs n m).Act) → Fin n × Fin m →
    STm (roNames n m V K q) (roFun n m V K q D I H)
      (CRef (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP)
  | ⟨.alice _, b⟩, x => if b.val = 1 then .fn SFn.pk (.name (.inl SSym.spk) x.1) else .input
  | _, _ => .input

/-- The cut of Signal at the oracle with Alice's copy of Bob's signed prekey in the outputs and
updates of block 1 rewritten to `pk(spk[i])`. -/
noncomputable abbrev signalReplRO (cap : ℕ) :
    SqProtoS (roNames n m V K q) (roFun n m V K q D I H) ((sActs n m).withRO q)
      (signalFlow n m V D (synI n m V D) (synH n m V D) pm).cellsP.withTbl :=
  (((signalSqR n m V K q D I H pm).cut (sigPh n m V D pm)).replaceOut (sigOld n m V K q D I H pm)
    (sigNew n m V K q D I H pm)).withRO (sigRO n m V K q D I H cap)

open Classical in
/-- The condition of the rewrite at an event: at a protocol instance whose condition holds, the
replaced term and its replacement have the same value. -/
noncomputable def sigPkFml (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (h : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)) :
    SqEv (roFun n m V K q D I H) ((sActs n m).withRO q) → Bool
  | ⟨.inl a, x, inp⟩ => decide ((signalCutRO n m V K q D I H pm cap).condVal ν
      ((signalCutRO n m V K q D I H pm cap).storeOf ν h) (.inl a) x inp = true →
    (SqProtoS.liftC (sigOld n m V K q D I H pm a x)).eval ν inp
        ((signalCutRO n m V K q D I H pm cap).cellVal ν
          ((signalCutRO n m V K q D I H pm cap).storeOf ν h)) =
      (SqProtoS.liftC (sigNew n m V K q D I H pm a x)).eval ν inp
        ((signalCutRO n m V K q D I H pm cap).cellVal ν
          ((signalCutRO n m V K q D I H pm cap).storeOf ν h)))
  | ⟨.inr _, _, _⟩ => true

/-- The replaced terms have no site of the oracle. -/
theorem sigOld_siteFree (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    (sigOld n m V K q D I H pm a x).siteFree (sigRO n m V K q D I H cap) = true := by
  obtain ⟨r, b⟩ := a
  rcases r with o | o | _ <;> simp only [sigOld] <;> (try split) <;> rfl

/-- The replacements have no site of the oracle. -/
theorem sigNew_siteFree (cap : ℕ) (a : (sActs n m).Act) (x : Fin n × Fin m) :
    (sigNew n m V K q D I H pm a x).siteFree (sigRO n m V K q D I H cap) = true := by
  obtain ⟨r, b⟩ := a
  rcases r with o | o | _ <;> simp only [sigNew] <;> (try split) <;> rfl

open Signatures EUFCheck Classical in
/-- **The rewrite condition from the signature rule.** In the cut of Signal at the oracle, at every
executed instance whose condition holds, Alice's copy of Bob's signed prekey is `pk(spk[i])`,
except with the sum over `i` of the EUF-CMA advantage of `eufSigRedS`. -/
theorem signalCutRO_pk (cap : ℕ) :
    SqHoldsHS (signalCutRO n m V K q D I H pm cap)
      (fun ν pre x => sigPkFml n m V K q D I H pm cap ν pre ⟨x.act, x.ix, x.inp⟩) fun _ Z =>
        ∑ i₀ : Fin n, eufcmaAdvantage (sgSpot n m V K q D I H).sch.toSigScheme
          (toEUFAdversary ((signalCutRO n m V K q D I H pm cap).eufSigRedS
            (sgSpot n m V K q D I H) i₀ Z)) := by
  refine (signalCutRO_sig n m V K q D I H pm cap).weaken_reach fun ν pre x hR hφ => ?_
  obtain ⟨-, hE, -⟩ := hR.cons_inv x pre rfl
  obtain ⟨a | u, ix, inp, ex, out⟩ := x
  · obtain ⟨r, b⟩ := a
    simp only [sigPkFml, decide_eq_true_eq]
    intro hc
    rcases r with o | o | _
    · by_cases hb : b.val = 1
      · have hb' : b = aliceVerBlk o := Fin.ext hb
        subst hb'
        have := signalCutRO_aliceVer_spk n m V K q D I H pm cap o ix.1 ix.2 ν pre
          ⟨.inl ⟨.alice o, aliceVerBlk o⟩, ix, inp, ex, out⟩ rfl HEq.rfl hE hφ hc
        simp only [sigOld, sigNew, aliceVerBlk, ite_true, SqProtoS.liftC, STm.bind, STm.eval]
        exact this
      · simp [sigOld, sigNew, hb]
    · rfl
    · rfl
  · rfl

open Signatures EUFCheck Classical in
/-- **Step 2: Alice's copy of the signed prekey.** The cut of Signal at the oracle and its rewrite
in which Alice's block 1 of pair `i` reads Bob's signed prekey `pk(spk[i])` in place of the first
component of its input are equivalent with bound the sum over `i` of the EUF-CMA advantage of
`eufSigRedS` against the signatures of Bob's signing keys. -/
theorem signalCutRO_indist_repl (cap : ℕ) :
    Indist (signalCutRO n m V K q D I H pm cap).sysS (signalReplRO n m V K q D I H pm cap).sysS
      fun _ Z => ∑ i₀ : Fin n, eufcmaAdvantage (sgSpot n m V K q D I H).sch.toSigScheme
        (toEUFAdversary ((signalCutRO n m V K q D I H pm cap).eufSigRedS
          (sgSpot n m V K q D I H) i₀ Z)) := by
  refine SqProtoS.indist_of_holds_rel (fun _ w w' => w = w')
    (sigPkFml n m V K q D I H pm cap) rfl (fun _ => rfl) ?_ (signalCutRO_pk n m V K q D I H pm cap)
  rintro ν h ⟨a | u, x, inp⟩ hψ hR
  · simp only [sigPkFml, decide_eq_true_eq] at hψ
    rw [← hR]
    refine ⟨rfl, fun hc => ?_⟩
    obtain ⟨-, e2, e3, e4⟩ := SqProtoS.roThread_replaceOut _ (sigRO n m V K q D I H cap)
      (sigOld n m V K q D I H pm) (sigNew n m V K q D I H pm) a x (sigOld_siteFree n m V K q D I H pm cap a x)
      (sigNew_siteFree n m V K q D I H pm cap a x) ν inp _ (hψ hc)
    refine ⟨e2, ?_⟩
    refine SqProtoS.updStore_congr (P := signalCutRO n m V K q D I H pm cap)
      (Q := signalReplRO n m V K q D I H pm cap) ν _ (Sum.inl a) x inp rfl fun r => ?_
    rcases r with ⟨c | w, y⟩
    · exact e3 ⟨c, y⟩
    · exact congrArg some e4
  · rw [← hR]
    exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

end Examples.SignalAuth

end CatCrypt.Crypto.SquirrelLogic

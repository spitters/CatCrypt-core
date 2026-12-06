/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.Signed

/-!
# PKINIT against the key-exchange functionality: the simulator

**Ideal functionality.** `F_AKE (SPComp.sample Sec) true` of
`CatCryptCore.Crypto.AKE.FAKESys`: the multi-session authenticated key exchange of Canetti and
Krawczyk with adversarial key delivery, adaptive corruption of parties, uniform keys in `Sec` and
the variant `unlinked`, in which a session can receive a key independent of its partner's. The
session key is the ticket session key AK of the AS exchange.

**Simulator.** `pkinitSim A` keeps a copy of the filtered state (`pkinitFiltGameK lazyKDF A`) and
draws every signing key, DH secret, nonce, reply key and AK of the copy itself. It forwards the
honest events, answers `poll`, `pubC`, `pubK`, `asReq` and `kdf` on its copy, refuses `corrupt`
as the protocol does on its copy and otherwise corrupts in the functionality. On `kdcRecv` and
`cliRecv` it runs the step of the filtered protocol on its copy; when the session completes there
with the AK `a` of the copy, an exposed session receives `a` by `newKey`, and any other session
receives the key of the functionality: `newKey` when the copy has no AK for the session of its
peer in the same protocol session or has `a` there, `newKeyUnlinked` otherwise. The EncASRepPart
the simulator outputs seals the AK of its copy, not the key of the functionality. The simulator
reads no key of the functionality (`pkinitSimProt_opaque`) and is a forwarding simulator
(`pkinitSimProt_isFwd`).

**Results.** The square in oracle-game form, `pkinit_filt_realizesSim_oracleGame`: the filtered
protocol realizes `F_AKE (SPComp.sample Sec) true` behind `pkinitSim A`, with bound at the
environment `Z` the advantage of `OProt.oracle.reduction Z` between `pkinitFiltGameK lazyKDF A`
and `pkinitSimGame A`.

## Main definitions

* `PSimSt`, `PDec`: the state and the decisions of the simulator.
* `newAK`, `deliverP`, `completeP`: the AK of a completion on the copy and its delivery.
* `pkinitSimCore`, `pkinitSimStart`, `pkinitSimProt`, `pkinitSim`, `pkinitFwd`: the simulator
  and its forwarding data.
* `pkinitSimGame`: the oracle game of the simulated world.

## Main results

* `pkinitSimProt_isFwd`, `pkinitSimProt_opaque`.
* `pkinitSimWorld_pureNF`, `pkinitSimWorld_realizes`.
* `pkinit_filt_realizesSim_oracleGame`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PKINIT

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp lazyKDF FEv FOut subView)
open CatCrypt.Crypto.Messaging.SignalStackUC (FwdData IsFwd fwdOut)
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure PureNF.map withSub_pureNF pureGame
  pureGame_realizes)
open CatCrypt.Crypto.AKE.TLSSquare (F_AKEImp_pureNF)

/-! ## The simulator -/

/-- The state of the simulator: its copy of the filtered state and the adversary output stored
for the answer of the functionality (`none` forwards the answer). -/
abbrev PSimSt (S W N Tm M VK SK Sig Sec Ct : Type) :=
  PRSt S W N Tm M VK SK Sec × Option (POut W N VK SK Sig Sec Ct)

/-- A decision of the simulator. -/
abbrev PDec (W N VK SK Sig Sec Ct : Type) :=
  FEv Sec ⊕ POOut W N VK SK Sig Sec Ct

/-- A call of the functionality or an adversary output as a decision. -/
def liftPDec {W N VK SK Sig Sec Ct : Type} :
    FEv Sec ⊕ POut W N VK SK Sig Sec Ct → PDec W N VK SK Sig Sec Ct
  | .inl e => .inl e
  | .inr o => .inr (.inr o)

section Sim

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Fintype S] [Nonempty S] [Fintype N]
  [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] [DecidableEq Sec]
  (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- The AK with which the session `x` completes in a step from `s` to `s'` of the copy: the AK of
`x` in `s'` when `s` has none. -/
def newAK {T : Type} (s s' : PRStT S W N Tm M VK SK Sec T) (x : Inst) : Option Sec :=
  if (s.ak x).isNone then s'.ak x else none

/-- The delivery of the key of the session `x` completing on the copy `rs` with the AK `a`, with
the adversary output `o`. An exposed session receives `a` by `newKey`. Any other session receives
the key of the functionality: `newKey` when the copy has no AK for the session of its peer in the
same protocol session or has `a` there, `newKeyUnlinked` otherwise. -/
def deliverP (rs : PRSt S W N Tm M VK SK Sec) (x : Inst) (a : Sec)
    (o : POut W N VK SK Sig Sec Ct) :
    PSimSt S W N Tm M VK SK Sig Sec Ct × (FEv Sec ⊕ POut W N VK SK Sig Sec Ct) :=
  match rs.st.recs x with
  | some r =>
    if Exposed rs.st x r then ((rs, some o), .inl (.inr (.newKey x.1 x.2 a)))
    else ((rs, some o), .inl (.inr (if (rs.ak (x.1, r.peer)).all (· = a) then .newKey x.1 x.2 a
      else .newKeyUnlinked x.1 x.2 a)))
  | none => ((rs, none), .inr o)

/-- The answer of the simulator to a step of the copy from `s` to `s'` at the session `x` with
the adversary output `o`: `deliverP` when `x` completes, the output `o` otherwise. -/
def completeP (s s' : PRSt S W N Tm M VK SK Sec) (x : Inst) (o : POut W N VK SK Sig Sec Ct) :
    PSimSt S W N Tm M VK SK Sig Sec Ct × (FEv Sec ⊕ POut W N VK SK Sig Sec Ct) :=
  match newAK s s' x with
  | some a => deliverP s' x a o
  | none => ((s', none), .inr o)

/-- The start of an activation of the simulator, as a distribution over the next state and a
call of the functionality or an adversary output. Honest events update the copy as the real
protocol does and go to the functionality; `corrupt pid` is answered `ack` without a call when
`Pending` holds on the copy, and otherwise corrupts in the functionality; `kdcRecv` and `cliRecv`
are the steps of the filtered protocol on the copy followed by `completeP`; every other event is
answered as the filtered protocol does on the copy. -/
noncomputable def pkinitSimCore (s : PSimSt S W N Tm M VK SK Sig Sec Ct) :
    POEv W N Tm M Sig Ct →
      PMF (PSimSt S W N Tm M VK SK Sig Sec Ct × (FEv Sec ⊕ POut W N VK SK Sig Sec Ct))
  | .inl h => (realHonK lazyKDF s.1 h).map fun p => ((p.2, none), .inl (.inl h))
  | .inr (.corrupt pid) =>
      if Pending s.1 pid then PMF.pure ((s.1, none), .inr .ack) else
        (corruptK A s.1 pid).map fun p => ((p.2, some p.1), .inl (.inr (.corrupt pid)))
  | .inr (.kdcRecv sid pid t n1 n2 X σ) =>
      (kdcRecvK lazyKDF A true s.1 (sid, pid) t n1 n2 X σ).map fun p =>
        completeP s.1 p.2 (sid, pid) p.1
  | .inr (.cliRecv sid pid Y σ ct) =>
      (cliRecvK lazyKDF A true s.1 (sid, pid) Y σ ct).map fun p =>
        completeP s.1 p.2 (sid, pid) p.1
  | .inr e => (realAdvK lazyKDF A true s.1 e).map fun p => ((p.2, none), .inr p.1)

/-- The start of an activation of the simulator: `pkinitSimCore` lifted to a computation. -/
noncomputable def pkinitSimStart (s : PSimSt S W N Tm M VK SK Sig Sec Ct)
    (e : POEv W N Tm M Sig Ct) :
    SPComp (PSimSt S W N Tm M VK SK Sig Sec Ct × PDec W N VK SK Sig Sec Ct) :=
  SPComp.map (fun q => (q.1, liftPDec q.2)) (liftPMF (pkinitSimCore A s e))

/-- The start of the simulator neither touches the heap nor fails. -/
theorem pkinitSimStart_pureNF (s : PSimSt S W N Tm M VK SK Sig Sec Ct)
    (e : POEv W N Tm M Sig Ct) : PureNF (pkinitSimStart A s e) :=
  PureNF.map _ ⟨liftPMF_isPure _, liftPMF_noFail _⟩

/-- The state of the simulator after an answer of the functionality. -/
def pkinitSimReset (s : PSimSt S W N Tm M VK SK Sig Sec Ct) : PSimSt S W N Tm M VK SK Sig Sec Ct :=
  (s.1, none)

/-- **The PKINIT simulator** as a multi-call simulator over `F_AKE`, one call per activation. -/
noncomputable def pkinitSimProt :
    MultiHybrid (PSimSt S W N Tm M VK SK Sig Sec Ct) (POEv W N Tm M Sig Ct)
      (POOut W N VK SK Sig Sec Ct) (FEv Sec) (FOut Sec) where
  init := (pInitK lazyKDF, none)
  fuel := 0
  start := pkinitSimStart A
  resume s o := SPComp.pure (pkinitSimReset s, .inr (fwdOut .ack s.2 o))
  finish s o := SPComp.pure (pkinitSimReset s, fwdOut .ack s.2 o)
  start_noFail s e := (pkinitSimStart_pureNF A s e).2
  resume_noFail _ _ := CatCrypt.Crypto.SPComp.pure_noFail _
  finish_noFail _ _ := CatCrypt.Crypto.SPComp.pure_noFail _

/-- **The forwarding data of the PKINIT simulator**: no stored output after an answer of the
functionality, the stored output of the state, and the acknowledgement `ack`. -/
def pkinitFwd : FwdData (PSimSt S W N Tm M VK SK Sig Sec Ct) (POut W N VK SK Sig Sec Ct) where
  reset := pkinitSimReset
  phase s := s.2
  ack := .ack

/-- **The PKINIT simulator is a forwarding simulator** for the data `pkinitFwd`. -/
theorem pkinitSimProt_isFwd : IsFwd (pkinitSimProt A) pkinitFwd where
  fuel_eq := rfl
  finish_eq _ _ := rfl
  start_noHon s e q hq h := by
    change IsOutcome (pkinitSimStart A s e) q at hq
    obtain ⟨a, _, rfl⟩ := isOutcome_map_iff.mp hq
    rcases a with ⟨_, d | d⟩ <;> simp [liftPDec]

end Sim

/-! ## Opacity of the simulator -/

/-- Every decision of the simulator is related to itself. -/
theorem pStepRel_refl {W N Tm M VK SK Sig Sec Ct : Type} (d : PDec W N VK SK Sig Sec Ct) :
    PubView.StepRel (pOuterView (Tm := Tm) (M := M)) subView d d := by
  rcases d with (h | a) | (o | o)
  · exact Sum.LiftRel.inl rfl
  · exact Sum.LiftRel.inr rfl
  · exact Sum.LiftRel.inl trivial
  · exact Sum.LiftRel.inr rfl

/-- The answers of the simulator to related answers of the functionality are related. -/
theorem pFwdOut_rel {W N Tm M VK SK Sig Sec Ct : Type} (ph : Option (POut W N VK SK Sig Sec Ct))
    {o o' : FOut Sec} (h : (subView (K := Sec)).out o o') :
    (pOuterView (Tm := Tm) (M := M)).out (fwdOut .ack ph o) (fwdOut .ack ph o') := by
  cases ph with
  | none =>
    cases h with
    | inl _ => exact Sum.LiftRel.inl trivial
    | inr _ => exact Sum.LiftRel.inr rfl
  | some r => exact Sum.LiftRel.inr rfl

section SimOpaque

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Fintype S] [Nonempty S] [Fintype N]
  [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] [DecidableEq Sec]
  (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- **The unwinding condition of the simulator** for the equality of states: its state and its
decisions depend on its events and not on the answers of the functionality on its honest
port. -/
theorem pkinitSimProt_unwinding : (pkinitSimProt A).Unwinding pOuterView subView Eq := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rintro s _ e e' rfl he
    have he' : e = e' := by
      cases he with
      | inl h => exact congrArg Sum.inl h
      | inr h => exact congrArg Sum.inr h
    subst he'
    exact rHoare_conseq (fun _ _ h => h)
      (fun _ _ _ _ hp => by obtain ⟨rfl, rfl⟩ := hp; exact ⟨rfl, rfl, pStepRel_refl _⟩)
      (rHoare_refl _)
  · rintro s _ o o' rfl ho
    exact rHoare_ret fun _ _ hh => ⟨hh, rfl, pFwdOut_rel _ ho⟩
  · rintro s _ o o' rfl ho
    exact rHoare_ret fun _ _ hh => ⟨hh, rfl, pFwdOut_rel _ ho⟩

/-- **Opacity of the simulator**: it reads no key of the functionality. -/
theorem pkinitSimProt_opaque : (pkinitSimProt A).Opaque pOuterView subView :=
  ⟨Eq, pkinitSimProt_unwinding A⟩

/-- **The PKINIT simulator** as a bundled opaque simulator. -/
noncomputable def pkinitSim :
    Simulator (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) (FEv Sec) (FOut Sec)
      pOuterView subView :=
  Simulator.ofMultiHybrid (pkinitSimProt A) (pkinitSimProt_opaque A)

/-! ## The square in oracle-game form -/

/-- The steps of the simulated world, the simulator running with the functionality, do not
touch the heap. -/
theorem pkinitSimWorld_pureNF :
    ∀ t e, PureNF (((pkinitSimProt A).withSub (F_AKE (SPComp.sample Sec) true)).step t e) :=
  withSub_pureNF _ _ (F_AKEImp_pureNF (fun _ => false)) (pkinitSimStart_pureNF A)
    (fun _ _ => pureNF_pure _) (fun _ _ => pureNF_pure _)

/-- **The simulated PKINIT game**: the oracle game of the simulator running with the
functionality. -/
noncomputable def pkinitSimGame :
    KeyedGame (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) :=
  pureGame ((pkinitSimProt A).withSub (F_AKE (SPComp.sample Sec) true))
    (pkinitSimWorld_pureNF A)

/-- **The simulated world as an oracle game**: the oracle system of `pkinitSimGame A` realizes
the simulator running with the functionality at distance `0`. -/
theorem pkinitSimWorld_realizes :
    Realizes ((OProt.oracle (Q := POEv W N Tm M Sig Ct) (A := POOut W N VK SK Sig Sec Ct)).sys
        (pkinitSimGame A))
      ((pkinitSimProt A).withSub (F_AKE (SPComp.sample Sec) true))
      (fun _ _ => 0) :=
  pureGame_realizes _ _

/-- **The filtered PKINIT protocol realizes `F_AKE` behind `pkinitSim`, in oracle-game form.**
Ideal functionality: `F_AKE (SPComp.sample Sec) true`, authenticated key exchange with uniform
keys and unlinked delivery. Real world: the filtered protocol `pkinitFiltOfK lazyKDF A`.
Simulator: `pkinitSim A`. For every environment `Z`, the distance is at most the advantage of
the oracle adversary `OProt.oracle.reduction Z` between the filtered game
`pkinitFiltGameK lazyKDF A` and the simulated game `pkinitSimGame A`. -/
theorem pkinit_filt_realizesSim_oracleGame :
    RealizesSim (pkinitFiltOfK (lazyKDF (D := KInp W M) (K := Sec)) A)
      (F_AKE (SPComp.sample Sec) true) (pkinitSim A)
      (fun _ Z => KeyedGame.advantage (pkinitFiltGameK lazyKDF A) (pkinitSimGame A)
        (OProt.oracle.reduction Z)) :=
  fun ζ Z => le_of_le_of_eq
    ((Realizes.trans
      (Realizes.ofOracleGame OProt.oracle
        (pkinitFiltGameK (lazyKDF (D := KInp W M) (K := Sec)) A) (pkinitSimGame A))
      (pkinitSimWorld_realizes A)) ζ Z) (add_zero _)

end SimOpaque

end CatCrypt.Crypto.PKINIT

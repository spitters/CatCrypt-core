/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.UC.Idle
public import CatCryptCore.Crypto.UCSimulator
public import CatCryptCore.Crypto.UCGlobal

/-!
# From Squirrel equivalences to realization behind a simulator

The environment of a Squirrel protocol schedules every action instance, as UC's dummy adversary
does for the network and the parties' callers at once. The port split `P.sysH hon` puts the
output of an action `a` on the honest port when `hon a` holds (a party output, such as a
session key) and on the adversary port otherwise (`Sys.relabel`). The public view `sqView`
relates equal events, any two honest outputs and equal adversary outputs.

A chain of `Indist P.sys Q.sys ε` followed by one view equality between `Q.sysH hon` and a
simulator
running with a functionality gives realization of the functionality by `P` behind the
simulator (`RealizesSim`), with the bound `ε` at the environment reduced by the port
relabelling, and the concrete UC emulation `UCEmulatesCSim` of core. The same statements over
the systems `sysI` of `CatCrypt.Crypto.SquirrelLogic.UC.Idle` have an idle event, for
`RealizesSim.compose_ofMultiHybrid`.

## Main results

* `sqTag`, `sqPort`, `SqProto.sysH`, `SqProto.sysIH` — the port split.
* `sqView` — the public view of the split interface.
* `sqPortBound` — a bound at the environment reduced by the port relabelling.
* `SqProto.indist_sysH`, `SqProto.indist_sysIH` — a realization between the split systems.
* `SqProto.realizesSim_of_indist`, `SqProto.realizesSimI_of_indist` — a realization of
  `sys` and a view equality at bound `0`
  give `RealizesSim`; core `RealizesSim.toUCEmulatesCSim` turns it into concrete UC emulation.
* `SqProto.idleAt_sysIH` — the idle event of the split system `sysIH`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-- The tag of an event: whether its action outputs on the honest port, and the event. -/
def sqTag (hon : A.Act → Bool) (e : SqEv F A) : Bool × SqEv F A := (hon e.act, e)

/-- The port of an output: the honest port (left) at the tag `true`, the adversary port (right)
at the tag `false`. -/
def sqPort {O : Type} : Bool → O → O ⊕ O
  | true, o => .inl o
  | false, o => .inr o

/-- The system of a protocol with the outputs of the actions `hon` on the honest port and the
other outputs on the adversary port. -/
noncomputable def SqProto.sysH (P : SqProto N F A) (hon : A.Act → Bool) :
    Sys (CryptoVerifLogic.CvConf P.toS.game) (SqEv F A) (SqOut F ⊕ SqOut F) :=
  P.sys.relabel (sqTag hon) sqPort

/-- The system `sysI` of a protocol with the outputs split as in `SqProto.sysH`. -/
noncomputable def SqProto.sysIH (P : SqProto N F A) (hon : A.Act → Bool) :
    Sys (SqState F A) (SqEv F A) (SqOut F ⊕ SqOut F) :=
  P.sysI.relabel (sqTag hon) sqPort

/-- The public view of a split interface: equal events, any two honest outputs, equal
adversary outputs. -/
def sqView {E O : Type} : PubView E (O ⊕ O) where
  ev := Eq
  out := Sum.LiftRel (fun _ _ => True) Eq

/-- The bound `ε` at the environment reduced by the port relabelling. -/
noncomputable def sqPortBound (hon : A.Act → Bool) (ε : SqBound F A) :
    (ζ : Type) → Env (Strat ζ (SqEv F A) (SqOut F ⊕ SqOut F)) ζ → ℝ≥0∞ :=
  fun ζ Z => ε (ζ × Bool) ((Open.relabel false (sqTag hon) sqPort).reduceEnv Z)

/-- **A realization between the split systems.** -/
theorem SqProto.indist_sysH {P Q : SqProto N F A} {ε : SqBound F A} (hon : A.Act → Bool)
    (h : Indist P.sys Q.sys ε) : Indist (P.sysH hon) (Q.sysH hon) (sqPortBound hon ε) :=
  Open.realizes_relabel false (sqTag hon) sqPort h

/-- **A realization between the split systems `sysIH`.** -/
theorem SqProto.indist_sysIH {P Q : SqProto N F A} {ε : SqBound F A} (hon : A.Act → Bool)
    (h : Indist P.sys Q.sys ε) :
    Indist (P.sysIH hon) (Q.sysIH hon) (sqPortBound hon ε) :=
  Open.realizes_relabel false (sqTag hon) sqPort (SqProto.indist_sysI h)

/-- **From a realization of `sys` to realization behind a simulator.** If
`P.sys` realizes `Q.sys` with bound `ε` and the split system of `Q` has the views of the
simulator `S` running with `G`, then `P` realizes `G` behind `S` with bound `ε` at the
environment reduced by the port relabelling. -/
theorem SqProto.realizesSim_of_indist {P Q : SqProto N F A} {ε : SqBound F A}
    (hon : A.Act → Bool) {υ EG OG : Type} {W : PubView EG OG}
    (S : Simulator (SqEv F A) (SqOut F ⊕ SqOut F) EG OG sqView W) (G : Sys υ EG OG)
    (h : Indist P.sys Q.sys ε) (hv : Indist (Q.sysH hon) (S.withSub G) fun _ _ => 0) :
    RealizesSim (P.sysH hon) G S (sqPortBound hon ε) := by
  intro ζ
  simpa using (Realizes.trans (SqProto.indist_sysH hon h) hv) ζ

/-- **From a realization of `sys` to realization behind a simulator, over `sysIH`.** -/
theorem SqProto.realizesSimI_of_indist {P Q : SqProto N F A} {ε : SqBound F A}
    (hon : A.Act → Bool) {υ EG OG : Type} {W : PubView EG OG}
    (S : Simulator (SqEv F A) (SqOut F ⊕ SqOut F) EG OG sqView W) (G : Sys υ EG OG)
    (h : Indist P.sys Q.sys ε) (hv : Indist (Q.sysIH hon) (S.withSub G) fun _ _ => 0) :
    RealizesSim (P.sysIH hon) G S (sqPortBound hon ε) := by
  intro ζ
  simpa using (Realizes.trans (SqProto.indist_sysIH hon h) hv) ζ

/-- An event of a self-dependent instance is idle in the split system `sysIH`. -/
theorem SqProto.idleAt_sysIH (P : SqProto N F A) (hon : A.Act → Bool) (a : A.Act)
    (i : A.Ix a) (hself : P.dep a i a i = true) (inp : SqMsg F) :
    MultiHybrid.IdleAt (P.sysIH hon) ⟨a, i, inp⟩ (sqPort (hon a) (false, .empty)) := by
  intro t
  simp [SqProto.sysIH, Sys.relabel, sqTag, P.idleAt_sysI a i hself inp t, SPComp.map]

end CatCrypt.Crypto.SquirrelLogic

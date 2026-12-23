/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.CryptoS
public import CatCryptCore.Squirrel.UC.Bridge

/-!
# From equivalences of protocols with cells to realization behind a simulator

The port split of `CatCrypt.Crypto.SquirrelLogic.UC.Bridge` for protocols with cells: the system
`SqProtoS.sysS` of `CatCrypt.Crypto.SquirrelLogic.State.Semantics` has the outputs of the actions
`hon` on the honest port and the others on the adversary port, and a chain of
`Indist P.sysS Q.sysS ε` followed by a view equality with a simulator running with a
functionality gives `RealizesSim`.

## Main results

* `SqProtoS.sysH` — the system of a protocol with cells with the port split.
* `SqProtoS.indist_sysH` — a realization between the split systems, with the bound at the
  environment reduced by the port relabelling.
* `SqProtoS.realizesSim_of_indist` — a realization of `sysS` and a view equality at bound `0`
  give `RealizesSim`.
* `Examples.twoCell_realizesSim` — the bridge on the two-cell protocol of
  `CatCrypt.Crypto.SquirrelLogic.State.CryptoS`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

/-- The system of a protocol with cells with the outputs of the actions `hon` on the honest port
and the other outputs on the adversary port. -/
noncomputable def SqProtoS.sysH (P : SqProtoS N F A C) (hon : A.Act → Bool) :
    Sys (CryptoVerifLogic.CvConf P.game) (SqEv F A) (SqOut F ⊕ SqOut F) :=
  P.sysS.relabel (sqTag hon) sqPort

/-- **A realization between the split systems.** -/
theorem SqProtoS.indist_sysH {C' : CellSig} {P : SqProtoS N F A C} {Q : SqProtoS N F A C'}
    {ε : SqBound F A} (hon : A.Act → Bool) (h : Indist P.sysS Q.sysS ε) :
    Indist (P.sysH hon) (Q.sysH hon) (sqPortBound hon ε) :=
  Open.realizes_relabel false (sqTag hon) sqPort h

/-- **From a realization of `sysS` to realization behind a simulator.** If `P.sysS` realizes
`Q.sysS` with bound `ε` and the split system of `Q` has the views of the simulator `S` running
with `G`, then `P` realizes `G` behind `S` with bound `ε` at the environment reduced by the port
relabelling. -/
theorem SqProtoS.realizesSim_of_indist {C' : CellSig} {P : SqProtoS N F A C}
    {Q : SqProtoS N F A C'}
    {ε : SqBound F A} (hon : A.Act → Bool) {υ EG OG : Type} {W : PubView EG OG}
    (S : Simulator (SqEv F A) (SqOut F ⊕ SqOut F) EG OG sqView W) (G : Sys υ EG OG)
    (h : Indist P.sysS Q.sysS ε) (hv : Indist (Q.sysH hon) (S.withSub G) fun _ _ => 0) :
    RealizesSim (P.sysH hon) G S (sqPortBound hon ε) := by
  intro ζ
  simpa using (Realizes.trans (SqProtoS.indist_sysH hon h) hv) ζ

namespace Examples

variable {A : ActSig}

/-- The bridge on the two-cell protocol, behind the identity simulator: the protocol realizes its
split system with bound `0`. -/
theorem twoCell_realizesSim (hon : A.Act → Bool) (k : N.Sym) (h₀ : F.Hs) (i₀ : N.Idx k) :
    RealizesSim ((twoCell (A := A) k h₀ i₀).sysH hon) ((twoCell k h₀ i₀).sysH hon)
      (Simulator.id _ _ sqView) (sqPortBound hon fun _ _ => 0) :=
  SqProtoS.realizesSim_of_indist hon _ _ (fun _ => DistC.refl _) (fun _ => DistC.refl _)

end Examples

end CatCrypt.Crypto.SquirrelLogic

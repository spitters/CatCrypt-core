/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QSizedAdm
public import CatCryptCore.Quantum.QSimTimed

/-!
# Pullbacks against quantum environments with classical control

A sized pullback `F : QSizedPullbackQ Orc d B cE cO cE' cO'` is a pullback over environments
with memory (`QEnvPullbackQ`) that sends an environment of time `(n, o, q)` and size `s` with
classical control over the bases `B` (`QEnvSized`) to one of time
`(n + F.nextC, o + F.obsC, F.roundsMul * q + F.roundsAdd)` and size `s + F.sizeC`, with a code
`F.ctxCode` of the state of the reduced environment. It is the counterpart of the costed pullback
`QCostedPullbackQ` and of the sized environment reduction `SizedEnvReduction` of classical
environments. Sized pullbacks compose (`QSizedPullbackQ.comp`) and satisfy the pullback law
against environments with classical control (`QSizedPullbackQ.realizesSized_map`).

A quantum system has time `n` and size `s` with classical control (`QSysSized`) when its steps
are the subinstruments of one admissible family and its initial state is the value of a closed
term. Absorption of a simulator with admissible steps (`QSimQ.toQSizedPullbackQ`,
`QSimQ.toQSizedPullbackQL`) and the two cascade contexts of such systems
(`QSys.cascadeLeft.toSized`, `QSys.cascadeRight.toSized`) are sized pullbacks, which gives the
composition theorem for the quantum cascade with the time and size of both reduced
environments (`QRealizesQB.cascade_sized`). Every bound is relative to the oracle of D, the
bases and the codes.

## Main definitions

* `QSysSized`: the time and size of a quantum system with classical control.
* `QSizedPullbackQ`, `QSizedPullbackQ.comp`: sized pullbacks and their composition.
* `QSimQ.toQSizedPullbackQ`, `QSimQ.toQSizedPullbackQL`, `QSys.cascadeLeft.toSized`,
  `QSys.cascadeRight.toSized`: the sized instances.

## Main results

* `exists_qSizedTimeAdm_pure`: the step that returns its input is admissible.
* `QSizedPullbackQ.realizesSized_map`: the pullback law against environments with classical
  control.
* `QSizedPullbackQ.realizes_twoHole`: the composition theorem for two holes with the time and
  size of each reduced environment.
* `QRealizesQB.cascade_sized`: the composition theorem for the quantum cascade with the time and
  size of each reduced environment.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CatCrypt.Crypto.Party CatCrypt.Quantum Matrix _root_.Quantum
open CatCrypt.Complexity.D CatCrypt.Core CatCrypt.Crypto

namespace CatCrypt.Quantum.ReactiveUC

open CatCrypt.Crypto.UCTransport (QSysObj)
open scoped ENNReal

/-- **The time and size of a quantum system with classical control.** With codes of the state,
the events and the outputs fixed, the steps of `X` are the subinstruments of one family
admissible at `(n, s)` over the basis `B`, and the initial state is the value of a closed term
of size at most `s` within `n` steps. -/
structure QSysSized {H : Type} [Fintype H] {τ E O : Type} {d : ℕ} (Orc : CTree.Oracle)
    (B : InstrBasis (Fin d × H)) (cτ : DCode τ) (cE : DCode E) (cO : DCode O)
    (X : QSys H τ E O d) (n s : ℕ) : Prop where
  /-- The steps. -/
  step : ∃ F : Val (cτ.prod cE).ty → QTree (Fin d × H) (Val (cτ.prod cO).ty),
    QSizedTimeAdm Orc B n s F ∧
      ∀ u e, X.step u e = (QTree.den (F ((cτ.prod cE).enc (u, e)))).map (cτ.prod cO).enc.symm
  /-- The initial state is the value of a closed term of size at most `s` within `n` steps. -/
  init : ∃ (m : Tm [] cτ.ty) (c : ℕ), m.EvalsTo c (cτ.enc X.init) ∧ c ≤ n ∧ m.size ≤ s

/-- The step that returns its input is the subinstrument of an admissible family at time `1`
and size `2`, over every basis. -/
theorem exists_qSizedTimeAdm_pure {d : ℕ} {M : Type} [Fintype M] (Orc : CTree.Oracle)
    (B : InstrBasis (Fin d × M)) {σ E : Type} (cσ : DCode σ) (cE : DCode E) :
    ∃ F : Val (cσ.prod cE).ty → QTree (Fin d × M) (Val (cσ.prod cE).ty),
      QSizedTimeAdm Orc B 1 2 F ∧ ∀ u e, (SubInstrument.pure (u, e) :
        SubInstrument (Fin d × M) (Fin d × M) (σ × E)) =
          (QTree.den (F ((cσ.prod cE).enc (u, e)))).map (cσ.prod cE).enc.symm :=
  ⟨fun x => ProgE.ret x, qSizedTimeAdm_pure Orc B (cσ.prod cE).fo, fun u e => by
    rw [SubInstrument.map_eq_bind_pure]
    refine Eq.symm ((SubInstrument.pure_bind ((cσ.prod cE).enc (u, e)) _).trans ?_)
    rw [Equiv.symm_apply_apply]⟩

/-- A pullback over environments with classical control: a pullback `QEnvPullbackQ` with a code
of the state of the reduced environment, constants added to the activation times and to the
size, and a map `r ↦ roundsMul * r + roundsAdd` of the activation count. -/
structure QSizedPullbackQ (Orc : CTree.Oracle) {E O E' O' : Type} (d : ℕ) (B : QEnvBasis d)
    (cE : DCode E) (cO : DCode O) (cE' : DCode E') (cO' : DCode O') : Type 1 extends
    QEnvPullbackQ E O E' O' d where
  /-- The code of the state of the reduced environment. -/
  ctxCode : {ζ : Type} → DCode ζ → DCode (Ctx ζ)
  /-- The time added to a `next` activation. -/
  nextC : ℕ
  /-- The time added to an `obs` activation. -/
  obsC : ℕ
  /-- The size added. -/
  sizeC : ℕ
  /-- The factor of the activation count. -/
  roundsMul : ℕ
  /-- The activations added. -/
  roundsAdd : ℕ
  /-- The time and size of the reduced environment. -/
  pull_sized : ∀ {K : Type} [Fintype K] [DecidableEq K] {ζ : Type} (cζ : DCode ζ)
    (Z : QStratQ K ζ E' O' d) {n o q s : ℕ}, QEnvSized Orc (B K) cζ cE' cO' Z n o q s →
      QEnvSized Orc (B (Mem K)) (ctxCode cζ) cE cO (pull Z) (n + nextC) (o + obsC)
        (roundsMul * q + roundsAdd) (s + sizeC)

namespace QSizedPullbackQ

variable {Orc : CTree.Oracle} {E O E₁ O₁ E₂ O₂ : Type} {d : ℕ} {B : QEnvBasis d}
  {cE : DCode E} {cO : DCode O} {cE₁ : DCode E₁} {cO₁ : DCode O₁} {cE₂ : DCode E₂}
  {cO₂ : DCode O₂}

/-- **Pullback law against environments with classical control.** If `X` realizes `Y` with bound
`b` against the environments of the time and size of the reduced environments, both admissible,
then `F.map X` realizes `F.map Y` with bound `b` at the reduced environment against the
environments of time `(n, o, q)` and size `s`. -/
theorem realizesSized_map (F : QSizedPullbackQ Orc d B cE cO cE₁ cO₁) {X Y : QSysObj E O d}
    (hX : F.Adm X) (hY : F.Adm Y) {n o q s : ℕ}
    {b : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E O d → ℝ≥0∞}
    (h : QRealizesQBSized Orc B cE cO X.sys Y.sys (n + F.nextC) (o + F.obsC)
      (F.roundsMul * q + F.roundsAdd) (s + F.sizeC) b) :
    QRealizesQBSized Orc B cE₁ cO₁ (F.map X).sys (F.map Y).sys n o q s
      fun K _ _ ζ Z => b (F.Mem K) (F.Ctx ζ) (F.pull Z) :=
  fun K _ _ ζ cζ Z hT => by
    rw [F.view_map hX, F.view_map hY]
    exact le_trans (cpDist_bind_pure_le _ _ _) (h _ _ (F.ctxCode cζ) _ (F.pull_sized cζ Z hT))

/-- **Composition of sized pullbacks**: the reduction of `G` followed by that of `F`; the codes
of the states nest, the constants add, and the maps of the activation count compose. -/
def comp (F : QSizedPullbackQ Orc d B cE cO cE₁ cO₁) (G : QSizedPullbackQ Orc d B cE₁ cO₁ cE₂ cO₂) :
    QSizedPullbackQ Orc d B cE cO cE₂ cO₂ where
  toQEnvPullbackQ := F.toQEnvPullbackQ.comp G.toQEnvPullbackQ
  ctxCode c := F.ctxCode (G.ctxCode c)
  nextC := G.nextC + F.nextC
  obsC := G.obsC + F.obsC
  sizeC := G.sizeC + F.sizeC
  roundsMul := F.roundsMul * G.roundsMul
  roundsAdd := F.roundsMul * G.roundsAdd + F.roundsAdd
  pull_sized cζ Z n o q s h := by
    have h' := F.pull_sized _ _ (G.pull_sized cζ Z h)
    refine h'.mono (by omega) (by omega) (le_of_eq ?_) (by omega)
    rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- **Composition theorem for two holes with classical control.** As
`QEnvPullbackQ.realizes_twoHole`; in addition, the reduced environment of each hole of an
environment of time `(n, o, q)` and size `s` has the time and size given by its sized
pullback. -/
theorem realizes_twoHole (F : QSizedPullbackQ Orc d B cE₁ cO₁ cE cO)
    (G : QSizedPullbackQ Orc d B cE₂ cO₂ cE cO)
    {X X' : QSysObj E₁ O₁ d} {Y Y' : QSysObj E₂ O₂ d}
    (hX : F.Adm X) (hX' : F.Adm X') (hY : G.Adm Y) (hY' : G.Adm Y')
    (hmid : ∀ (K : Type) [Fintype K] [DecidableEq K] (ζ : Type) (Z : QStratQ K ζ E O d),
      qviewQ (F.map X').sys Z = qviewQ (G.map Y).sys Z)
    {bX : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E₁ O₁ d →
      ℝ≥0∞}
    {bY : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E₂ O₂ d →
      ℝ≥0∞}
    (hXr : QRealizesQB X.sys X'.sys bX) (hYr : QRealizesQB Y.sys Y'.sys bY) :
    QRealizesQB (F.map X).sys (G.map Y').sys
        (fun K _ _ ζ Z => bX (F.Mem K) (F.Ctx ζ) (F.pull Z) + bY (G.Mem K) (G.Ctx ζ) (G.pull Z)) ∧
      ∀ {K : Type} [Fintype K] [DecidableEq K] {ζ : Type} (cζ : DCode ζ)
        (Z : QStratQ K ζ E O d) {n o q s : ℕ}, QEnvSized Orc (B K) cζ cE cO Z n o q s →
          QEnvSized Orc (B (F.Mem K)) (F.ctxCode cζ) cE₁ cO₁ (F.pull Z) (n + F.nextC)
              (o + F.obsC) (F.roundsMul * q + F.roundsAdd) (s + F.sizeC) ∧
            QEnvSized Orc (B (G.Mem K)) (G.ctxCode cζ) cE₂ cO₂ (G.pull Z) (n + G.nextC)
              (o + G.obsC) (G.roundsMul * q + G.roundsAdd) (s + G.sizeC) :=
  ⟨F.toQEnvPullbackQ.realizes_twoHole G.toQEnvPullbackQ hX hX' hY hY' hmid hXr hYr,
    fun cζ Z _ _ _ _ hT => ⟨F.pull_sized cζ Z hT, G.pull_sized cζ Z hT⟩⟩

end QSizedPullbackQ

namespace QSimQ

variable {M σ E O EG OG : Type} [Fintype M] [DecidableEq M] {d : ℕ}

/-- Absorption of a simulator with a private register as a sized pullback, from steps of the
simulator that are the subinstruments of families admissible at `(a, t)` and `(b, t)` over the
basis `BM` and an initial state given by a closed term within `(a, t)`, over a family of bases
that holds the placed operations: the code of the state pairs the codes, the constants are
`a + 13`, `b + 13` and `t + 66`, and the activation count is kept. -/
def toQSizedPullbackQ (Orc : CTree.Oracle) (S : QSimQ M σ E O EG OG d) (B : QEnvBasis d)
    (BM : InstrBasis (Fin d × M))
    (hK : ∀ (K : Type) [Fintype K] (q : SubInstrument (Fin d × K) (Fin d × K) ℕ),
      (B K).mem q → (B (K × M)).mem (placeLeft K M q) ∧
        (B (K × M)).weight (placeLeft K M q) ≤ (B K).weight q)
    (hM : ∀ (K : Type) [Fintype K] (q : SubInstrument (Fin d × M) (Fin d × M) ℕ),
      BM.mem q → (B (K × M)).mem (placeRight K M q) ∧
        (B (K × M)).weight (placeRight K M q) ≤ BM.weight q)
    (cσ : DCode σ) (cE : DCode E) (cO : DCode O) (cEG : DCode EG) (cOG : DCode OG) {a b t : ℕ}
    (hinit : ∃ (m : Tm [] cσ.ty) (c : ℕ), m.EvalsTo c (cσ.enc S.init) ∧ c ≤ a ∧ m.size ≤ t)
    (hpre : ∃ F : Val (cσ.prod cE).ty → QTree (Fin d × M) (Val (cσ.prod cEG).ty),
      QSizedTimeAdm Orc BM a t F ∧ ∀ u e, S.pre u e =
        (QTree.den (F ((cσ.prod cE).enc (u, e)))).map (cσ.prod cEG).enc.symm)
    (hpost : ∃ F : Val (cσ.prod cOG).ty → QTree (Fin d × M) (Val (cσ.prod cO).ty),
      QSizedTimeAdm Orc BM b t F ∧ ∀ u g, S.post u g =
        (QTree.den (F ((cσ.prod cOG).enc (u, g)))).map (cσ.prod cO).enc.symm) :
    QSizedPullbackQ Orc d B cEG cOG cE cO where
  toQEnvPullbackQ := S.toQEnvPullbackQ
  ctxCode cζ := cζ.prod cσ
  nextC := a + 13
  obsC := b + 13
  sizeC := t + 66
  roundsMul := 1
  roundsAdd := 0
  pull_sized {K} _ _ _ cζ Z _ _ _ _ h :=
    (absorb_envSized S Z (hK K) (hM K) h hinit hpre hpost).mono (by omega) (by omega)
      (by omega) (by omega)

/-- Absorption of a simulator with a private register, the simulator register on the left of
the system register, as a sized pullback; code, constants and hypotheses as in
`toQSizedPullbackQ`. -/
def toQSizedPullbackQL (Orc : CTree.Oracle) (S : QSimQ M σ E O EG OG d) (B : QEnvBasis d)
    (BM : InstrBasis (Fin d × M))
    (hK : ∀ (K : Type) [Fintype K] (q : SubInstrument (Fin d × K) (Fin d × K) ℕ),
      (B K).mem q → (B (K × M)).mem (placeLeft K M q) ∧
        (B (K × M)).weight (placeLeft K M q) ≤ (B K).weight q)
    (hM : ∀ (K : Type) [Fintype K] (q : SubInstrument (Fin d × M) (Fin d × M) ℕ),
      BM.mem q → (B (K × M)).mem (placeRight K M q) ∧
        (B (K × M)).weight (placeRight K M q) ≤ BM.weight q)
    (cσ : DCode σ) (cE : DCode E) (cO : DCode O) (cEG : DCode EG) (cOG : DCode OG) {a b t : ℕ}
    (hinit : ∃ (m : Tm [] cσ.ty) (c : ℕ), m.EvalsTo c (cσ.enc S.init) ∧ c ≤ a ∧ m.size ≤ t)
    (hpre : ∃ F : Val (cσ.prod cE).ty → QTree (Fin d × M) (Val (cσ.prod cEG).ty),
      QSizedTimeAdm Orc BM a t F ∧ ∀ u e, S.pre u e =
        (QTree.den (F ((cσ.prod cE).enc (u, e)))).map (cσ.prod cEG).enc.symm)
    (hpost : ∃ F : Val (cσ.prod cOG).ty → QTree (Fin d × M) (Val (cσ.prod cO).ty),
      QSizedTimeAdm Orc BM b t F ∧ ∀ u g, S.post u g =
        (QTree.den (F ((cσ.prod cOG).enc (u, g)))).map (cσ.prod cO).enc.symm) :
    QSizedPullbackQ Orc d B cEG cOG cE cO where
  toQEnvPullbackQ := S.toQEnvPullbackQL
  ctxCode cζ := cζ.prod cσ
  nextC := a + 13
  obsC := b + 13
  sizeC := t + 66
  roundsMul := 1
  roundsAdd := 0
  pull_sized {K} _ _ _ cζ Z _ _ _ _ h :=
    (absorb_envSized S Z (hK K) (hM K) h hinit hpre hpost).mono (by omega) (by omega)
      (by omega) (by omega)

end QSimQ

namespace QSys

variable {H H' : Type} [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H']
variable {τ υ E M O : Type} {d : ℕ}

/-- The cascade context with the hole on the left, `- ≫ Y`, as a sized pullback, from a system
`Y` of time `n` and size `s` with classical control: the events pass through, and the
constants are `n + 14`, `n + 13` and `s + 68`. -/
def cascadeLeft.toSized (Orc : CTree.Oracle) (E : Type) (Y : QSys H' υ M O d) (B : QEnvBasis d)
    (BH : InstrBasis (Fin d × H'))
    (hK : ∀ (K : Type) [Fintype K] (q : SubInstrument (Fin d × K) (Fin d × K) ℕ),
      (B K).mem q → (B (K × H')).mem (placeLeft K H' q) ∧
        (B (K × H')).weight (placeLeft K H' q) ≤ (B K).weight q)
    (hM : ∀ (K : Type) [Fintype K] (q : SubInstrument (Fin d × H') (Fin d × H') ℕ),
      BH.mem q → (B (K × H')).mem (placeRight K H' q) ∧
        (B (K × H')).weight (placeRight K H' q) ≤ BH.weight q)
    (cυ : DCode υ) (cE : DCode E) (cM : DCode M) (cO : DCode O) {n s : ℕ}
    (hY : QSysSized Orc BH cυ cM cO Y n s) : QSizedPullbackQ Orc d B cE cM cE cO :=
  (asPostSim E Y).toQSizedPullbackQ Orc B BH hK hM cυ cE cO cE cM (a := n + 1) (b := n)
    (t := s + 2)
    (hY.init.imp fun _ ⟨c, hc⟩ => ⟨c, hc.1, by omega, by omega⟩)
    (by
      obtain ⟨F, hF, hFe⟩ := exists_qSizedTimeAdm_pure Orc BH cυ cE
      exact ⟨F, hF.mono (by have := hF.one_le_time; omega) (by omega), fun u e => hFe u e⟩)
    (hY.step.imp fun _ hF => ⟨hF.1.mono le_rfl (by omega), hF.2⟩)

/-- The cascade context with the hole on the right, `X ≫ -`, as a sized pullback, from a system
`X` of time `n` and size `s` with classical control: the outputs pass through, and the
constants are `n + 13`, `n + 14` and `s + 68`. -/
def cascadeRight.toSized (Orc : CTree.Oracle) (O : Type) (X : QSys H τ E M d) (B : QEnvBasis d)
    (BH : InstrBasis (Fin d × H))
    (hK : ∀ (K : Type) [Fintype K] (q : SubInstrument (Fin d × K) (Fin d × K) ℕ),
      (B K).mem q → (B (K × H)).mem (placeLeft K H q) ∧
        (B (K × H)).weight (placeLeft K H q) ≤ (B K).weight q)
    (hM : ∀ (K : Type) [Fintype K] (q : SubInstrument (Fin d × H) (Fin d × H) ℕ),
      BH.mem q → (B (K × H)).mem (placeRight K H q) ∧
        (B (K × H)).weight (placeRight K H q) ≤ BH.weight q)
    (cτ : DCode τ) (cE : DCode E) (cM : DCode M) (cO : DCode O) {n s : ℕ}
    (hX : QSysSized Orc BH cτ cE cM X n s) : QSizedPullbackQ Orc d B cM cO cE cO :=
  (asPreSim O X).toQSizedPullbackQL Orc B BH hK hM cτ cE cO cM cO (a := n) (b := n + 1)
    (t := s + 2)
    (hX.init.imp fun _ ⟨c, hc⟩ => ⟨c, hc.1, hc.2.1, by omega⟩)
    (hX.step.imp fun _ hF => ⟨hF.1.mono le_rfl (by omega), hF.2⟩)
    (by
      obtain ⟨F, hF, hFe⟩ := exists_qSizedTimeAdm_pure Orc BH cτ cO
      exact ⟨F, hF.mono (by have := hF.one_le_time; omega) (by omega), fun u e => hFe u e⟩)

end QSys

/-- **Composition theorem for the quantum cascade with classical control.** As
`QRealizesQB.cascade`; in addition, for systems `Y` and `X'` of times `nY`, `nX` and sizes
`sY`, `sX` with classical control, the environment that absorbs `Y` and the environment that
absorbs `X'`, reduced from an environment of time `(n, o, q)` and size `s` with classical
control, have the times and sizes of the sized cascade contexts. -/
theorem QRealizesQB.cascade_sized {H H' H₁ H₂ : Type} [Fintype H] [DecidableEq H] [Fintype H']
    [DecidableEq H'] [Fintype H₁] [DecidableEq H₁] [Fintype H₂] [DecidableEq H₂]
    {τ υ τ₁ υ₂ E M O : Type} {d : ℕ} {X : QSys H τ E M d} {X' : QSys H₁ τ₁ E M d}
    {Y : QSys H' υ M O d} {Y' : QSys H₂ υ₂ M O d} (Orc : CTree.Oracle) (B : QEnvBasis d)
    (BY : InstrBasis (Fin d × H')) (BX : InstrBasis (Fin d × H₁))
    (hKY : ∀ (K : Type) [Fintype K] (q : SubInstrument (Fin d × K) (Fin d × K) ℕ),
      (B K).mem q → (B (K × H')).mem (placeLeft K H' q) ∧
        (B (K × H')).weight (placeLeft K H' q) ≤ (B K).weight q)
    (hMY : ∀ (K : Type) [Fintype K] (q : SubInstrument (Fin d × H') (Fin d × H') ℕ),
      BY.mem q → (B (K × H')).mem (placeRight K H' q) ∧
        (B (K × H')).weight (placeRight K H' q) ≤ BY.weight q)
    (hKX : ∀ (K : Type) [Fintype K] (q : SubInstrument (Fin d × K) (Fin d × K) ℕ),
      (B K).mem q → (B (K × H₁)).mem (placeLeft K H₁ q) ∧
        (B (K × H₁)).weight (placeLeft K H₁ q) ≤ (B K).weight q)
    (hMX : ∀ (K : Type) [Fintype K] (q : SubInstrument (Fin d × H₁) (Fin d × H₁) ℕ),
      BX.mem q → (B (K × H₁)).mem (placeRight K H₁ q) ∧
        (B (K × H₁)).weight (placeRight K H₁ q) ≤ BX.weight q)
    (cυ : DCode υ) (cτ₁ : DCode τ₁) (cE : DCode E) (cM : DCode M) (cO : DCode O)
    {nY sY nX sX : ℕ} (hYs : QSysSized Orc BY cυ cM cO Y nY sY)
    (hXs : QSysSized Orc BX cτ₁ cE cM X' nX sX)
    {bX : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E M d → ℝ≥0∞}
    {bY : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ M O d → ℝ≥0∞}
    (hX : QRealizesQB X X' bX) (hY : QRealizesQB Y Y' bY) :
    QRealizesQB (X.cascade Y) (X'.cascade Y') (fun K _ _ ζ Z =>
        bX (K × H') (ζ × υ) ((QSys.asPostSim E Y).absorb Z) +
          bY (K × H₁) (ζ × τ₁) ((QSys.asPreSim O X').absorb Z)) ∧
      ∀ {K : Type} [Fintype K] [DecidableEq K] {ζ : Type} (cζ : DCode ζ)
        (Z : QStratQ K ζ E O d) {n o q s : ℕ}, QEnvSized Orc (B K) cζ cE cO Z n o q s →
          QEnvSized Orc (B (K × H')) (cζ.prod cυ) cE cM ((QSys.asPostSim E Y).absorb Z)
              (n + (nY + 1 + 13)) (o + (nY + 13)) (1 * q + 0) (s + (sY + 2 + 66)) ∧
            QEnvSized Orc (B (K × H₁)) (cζ.prod cτ₁) cM cO ((QSys.asPreSim O X').absorb Z)
              (n + (nX + 13)) (o + (nX + 1 + 13)) (1 * q + 0) (s + (sX + 2 + 66)) :=
  ⟨QRealizesQB.cascade hX hY, fun cζ Z _ _ _ _ hT =>
    ⟨(QSys.cascadeLeft.toSized Orc E Y B BY hKY hMY cυ cE cM cO hYs).pull_sized cζ Z hT,
      (QSys.cascadeRight.toSized Orc O X' B BX hKX hMX cτ₁ cE cM cO hXs).pull_sized cζ Z hT⟩⟩

end CatCrypt.Quantum.ReactiveUC

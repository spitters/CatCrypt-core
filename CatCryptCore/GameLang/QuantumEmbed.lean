/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QuantumPackage
public import CatCryptCore.Quantum.BehavioralLift
public import CatCryptCore.GameLang.Pass.Swap
public import CatCryptCore.GameLang.Pass.Inline

/-!
# GameLang packages as quantum packages

A GameLang package denotes a protocol over its imported oracle (`OProt`, the protocol
`(P.den ρ enc).prot` of its context `Pkg.den`), whose activations are oracle programs
(`OracleAdv`): draws from probability mass functions and queries of the imports. Such a protocol
is a quantum package of `QuantumPackage` (`protQPkg`): its classical state is the state of the
protocol, it owns one register, the coin register `coinReg`, and each activation is the oracle
program read as a quantum program (`qprogOfAdv`), with each draw the classical lift `pmfLift` of
its distribution on the coin register and each query a call of the imports. The coin register
has dimension `1` and every instrument on it is a classical draw (`CPComp.sampleD`); a classical
draw commutes with every instrument (`sampleD_comm`), so the coin register is disjoint from every
register (`coinReg_disjoint`) and an embedded package links with every quantum package.

The quantum semantics of an embedded protocol is the classical lift of its classical semantics:
the run of `qprogOfAdv g T` is the interpretation `interpAdv` of the oracle program in the state
monad over instruments, with draws by the monad morphism `pmfHom : QMonadHom PMF (CPComp D)`
(`run_qprogOfAdv`, `protQPkg_sem_run`). For a game, whose programs make no query, it is the lift
of the probability mass function `OracleAdv.run (noOracle Unit)` that `Pkg.game` uses
(`Pkg.toQGame_sem_run`). With a quantum adversary of `BehavioralLift`, a function
`A : X → CPComp D Y` on the whole system, the interpretation is `interpQ A`
(`interpAdv_pmfHom`).

The embedding commutes with the link of protocols over oracles `OProt.link` of core
`GameLang/Link`, on which the link of GameLang packages `Pkg.link` and the `inline` pass are
built: the embedded link is the quantum link of the embedded protocols (`protQPkg_link`,
`protQPkg_link_sem`, `Pkg.link_toQPkg`).

A state map between two protocols that commutes with their activations, either as oracle
programs (`protQPkg_simulates_of_step`) or, for programs without queries, at their probability
mass functions (`protQPkg_simulates_of_run`), is a simulation of the embedded packages against
every implementation of their imports; then every quantum adversary package has the same game
against both (`play_link_eq_of_simulates`, `qGameAdvBound_zero_of_simulates`). The passes `swap`
and `inline` are instances (`swap_quantum`, `inline_quantum`, `inline_quantum_play`), and so is
every pass proved by `Pkg.indist_mapBody` with the identity memory map
(`Pkg.toQGame_simulates_mapBody`).

A classical bound `ε` on the gap of two families of game trees `hon → OracleAdv X Y Bool` that
call the adversary, against every classical stateful oracle, is the bound `QGameAdvBound ε` of
the embedded games linked with every quantum adversary `A : X → CPComp D Y`
(`qGameAdvBound_treeQPkg_of_cGap_le`, from `qGap_le_of_cGap_le`).

## Main definitions

* `pmfLift`, `pmfHom` — the classical lift of a probability mass function as an instrument, and
  the monad morphism from `PMF` to `CPComp D`.
* `coinReg`, `coinRegs`, `sysReg` — the coin register, its singleton set, and the register of the
  whole system.
* `qprogOfAdv`, `interpAdv` — an oracle program as a quantum program, and its interpretation in
  a monad with a morphism from `PMF`.
* `protQPkg`, `callQ` — a protocol over an oracle as a quantum package, and the calls of the
  imported oracle.
* `Pkg.toQPkg`, `Pkg.toQGame` — a GameLang package, and a GameLang game, as a quantum package.
* `advQPkg`, `treeQPkg` — a quantum adversary with a classical interface, and a family of game
  trees, as quantum packages.

## Main results

* `pmfLift_bind`, `pmfLift_map`, `outD_sampleD`, `branch_bind_pair`, `sampleD_comm`,
  `coinReg_disjoint`.
* `run_qprogOfAdv`, `protQPkg_sem_run`, `Pkg.toQGame_sem_run`, `interpAdv_pmfHom` — the quantum
  semantics is the classical lift.
* `protQPkg_link`, `protQPkg_link_sem`, `Pkg.link_toQPkg` — the embedding commutes with linking.
* `play_link_eq_of_simulates`, `qGameAdvBound_zero_of_simulates`,
  `protQPkg_simulates_of_step`, `protQPkg_simulates_of_run`, `simulates_link`,
  `simulates_trans` — transfer of
  passes at distance `0`.
* `swap_quantum`, `inline_quantum`, `inline_quantum_play`, `Pkg.toQGame_simulates_mapBody` — the
  passes `swap` and `inline` against quantum adversaries.
* `play_treeQPkg`, `qGameAdvBound_treeQPkg_of_cGap_le` — classical bounds against classical
  stateful oracles hold against quantum adversaries with classical queries.

## References

* [Song, A Note on Quantum Security for Post-Quantum Cryptography, PQCrypto 2014]
* [Blanchet, A Computationally Sound Mechanized Prover for Security Protocols, IEEE TDSC 2008]

Search words: GameLang, quantum package, classical lift, coin register, quantum adversary,
embedding, link, swap, inline, CryptoVerif, quantum SSP.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.GameLang

open CatCrypt.Prob CatCrypt.Crypto CatCrypt.Quantum
open CatCrypt.Quantum.QuantumPackage CatCrypt.Quantum.QuantumPackage.QProg
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCMonad.CPCompUC
open scoped ENNReal ComplexOrder

universe u

variable {D : ℕ}

/-! ## The classical lift of probability mass functions -/

/-- The classical lift of a probability mass function: sampling from it, as a completely positive
instrument of the `D`-dimensional system. -/
def pmfLift {α : Type} (p : PMF α) : CPComp D α := CPComp.sampleD (p.map some)

/-- The underlying instrument of a classical draw is the classical embedding. -/
theorem toQComp_sampleD {α : Type} (μ : SDistr α) :
    (CPComp.sampleD (d := D) μ).toQComp = classicalEmbed μ :=
  CPComp.toQComp_mk' _ _

/-- The classical lift of a point mass is the trivial instrument. -/
theorem pmfLift_pure {α : Type} (a : α) : (pmfLift (PMF.pure a) : CPComp D α) = pure a := by
  refine CPComp.ext ?_
  rw [pmfLift, toQComp_sampleD, PMF.pure_map, CPComp.pure_eq_qpure, CPComp.toQComp_qpure]
  exact classicalEmbed_pure a

/-- The sub-distribution of a bind of probability mass functions. -/
theorem map_some_bind {α β : Type} (p : PMF α) (f : α → PMF β) :
    (p.bind f).map some = SDistr.bind (p.map some) fun a => (f a).map some := by
  simp only [SDistr.bind, PMF.bind_map, PMF.map_bind]
  rfl

/-- The classical lift preserves binds. -/
theorem pmfLift_bind {α β : Type} (p : PMF α) (f : α → PMF β) :
    (pmfLift (p.bind f) : CPComp D β) = pmfLift p >>= fun a => pmfLift (f a) := by
  refine CPComp.ext ?_
  rw [CPComp.bind_eq_qbind, CPComp.toQComp_qbind]
  simp only [pmfLift, toQComp_sampleD, map_some_bind]
  exact classicalEmbed_bind _ _

/-- **The classical lift as a monad morphism** from `PMF` to the completely positive
instruments. -/
def pmfHom : QMonadHom PMF (CPComp D) where
  app := pmfLift
  map_pure := pmfLift_pure
  map_bind := pmfLift_bind

/-- Unfolding lemma of `pmfHom`. -/
@[simp] theorem pmfHom_app {α : Type} (p : PMF α) : (pmfHom (D := D)).app p = pmfLift p := rfl

/-- The classical lift commutes with mapping. -/
theorem pmfLift_map {α β : Type} (p : PMF α) (f : α → β) :
    (pmfLift (p.map f) : CPComp D β) = f <$> pmfLift p := by
  rw [map_eq_bind_pure_comp, ← PMF.bind_pure_comp, pmfLift_bind]
  simp only [Function.comp_apply, pmfLift_pure]
  rfl

/-- A monad morphism followed by the lift into the state monad. -/
def liftStHom {M N : Type → Type u} [Monad M] [Monad N] [LawfulMonad N] (φ : QMonadHom M N)
    (T : Type) : QMonadHom M (StateT T N) where
  app x := StateT.lift (φ.app x)
  map_pure a := by
    refine StateT.ext fun s => ?_
    simp [φ.map_pure]
  map_bind x f := by
    refine StateT.ext fun s => ?_
    simp [φ.map_bind]

/-- Unfolding lemma of `liftStHom`. -/
@[simp] theorem liftStHom_app {M N : Type → Type u} [Monad M] [Monad N] [LawfulMonad N]
    (φ : QMonadHom M N) (T : Type) {α : Type} (x : M α) :
    (liftStHom φ T).app x = StateT.lift (φ.app x) := rfl

/-! ## The coin register -/

/-- The density matrix of the one-dimensional system. -/
def unitState : DensityMatrix 1 := ⟨1, Matrix.PosSemidef.one, by simp⟩

/-- The outcome distribution of a classical draw is its distribution. -/
theorem outD_sampleD {d : ℕ} {α : Type} (μ : SDistr α) (ρ : DensityMatrix d) :
    CPComp.outD (CPComp.sampleD μ) ρ = μ := by
  classical
  refine SDistr.eq_of_some_eq fun a => ?_
  rw [CPComp.outD_some]
  have h := CPComp.outProb_sampleD_qbind μ CPComp.qpure ρ a
  rw [CPComp.qbind_qpure] at h
  rw [h]
  simp only [CPComp.outProb_qpure]
  simp_all

/-- The branch of a pairing of two instruments run one after the other is the composite of their
branches. -/
theorem branch_bind_pair {β γ : Type} (p : CPComp D β) (C : CPComp D γ) (b : β) (c : γ)
    (ρ : Matrix (Fin D) (Fin D) ℂ) :
    (p >>= fun b' => C >>= fun c' => pure (b', c')).branch (b, c) ρ =
      C.branch c (p.branch b ρ) := by
  classical
  rw [CPComp.bind_eq_qbind, CPComp.qbind]
  erw [_root_.Quantum.DSubInstrument.branch_bind_apply]
  rw [tsum_eq_single b]
  · rw [CPComp.bind_eq_qbind, CPComp.qbind]
    erw [_root_.Quantum.DSubInstrument.branch_bind_apply]
    rw [tsum_eq_single c]
    · erw [_root_.Quantum.SubInstrument.branch_pure_self]
      rfl
    · intro c' hc
      erw [_root_.Quantum.SubInstrument.branch_pure_of_ne (by simp [Ne.symm hc])]
      rfl
  · intro b' hb
    rw [CPComp.bind_eq_qbind, CPComp.qbind]
    erw [_root_.Quantum.DSubInstrument.branch_bind_apply]
    refine (tsum_congr fun c' => ?_).trans tsum_zero
    erw [_root_.Quantum.SubInstrument.branch_pure_of_ne (by simp [Ne.symm hb])]
    rfl

/-- The branch of a pairing of two instruments run one after the other, with the pair in the
order opposite to the order of the runs. -/
theorem branch_bind_pair_swap {β γ : Type} (p : CPComp D β) (C : CPComp D γ) (b : β) (c : γ)
    (ρ : Matrix (Fin D) (Fin D) ℂ) :
    (C >>= fun c' => p >>= fun b' => pure (b', c')).branch (b, c) ρ =
      p.branch b (C.branch c ρ) := by
  classical
  rw [CPComp.bind_eq_qbind, CPComp.qbind]
  erw [_root_.Quantum.DSubInstrument.branch_bind_apply]
  rw [tsum_eq_single c]
  · rw [CPComp.bind_eq_qbind, CPComp.qbind]
    erw [_root_.Quantum.DSubInstrument.branch_bind_apply]
    rw [tsum_eq_single b]
    · erw [_root_.Quantum.SubInstrument.branch_pure_self]
      rfl
    · intro b' hb
      erw [_root_.Quantum.SubInstrument.branch_pure_of_ne (by simp [Ne.symm hb])]
      rfl
  · intro c' hc
    rw [CPComp.bind_eq_qbind, CPComp.qbind]
    erw [_root_.Quantum.DSubInstrument.branch_bind_apply]
    refine (tsum_congr fun b' => ?_).trans tsum_zero
    erw [_root_.Quantum.SubInstrument.branch_pure_of_ne (by simp [Ne.symm hc])]
    rfl

/-- **A classical draw commutes with every instrument.** -/
theorem sampleD_comm {β γ : Type} (μ : SDistr β) (C : CPComp D γ) :
    (CPComp.sampleD μ >>= fun b => C >>= fun c => pure (b, c))
      = (C >>= fun c => CPComp.sampleD μ >>= fun b => pure (b, c)) := by
  refine _root_.Quantum.DSubInstrument.ext (funext fun bc => LinearMap.ext fun ρ => ?_)
  obtain ⟨b, c⟩ := bc
  rw [branch_bind_pair, branch_bind_pair_swap]
  change C.branch c (((μ (some b)).toReal : ℂ) • ρ) = ((μ (some b)).toReal : ℂ) • C.branch c ρ
  exact map_smul _ _ _

/-- **The coin register**: a register of dimension `1` whose instruments are the classical draws
from their outcome distributions. -/
def coinReg (D : ℕ) : QReg D where
  dim := 1
  lift _ C := CPComp.sampleD (CPComp.outD C unitState)

/-- The coin register is disjoint from every register. -/
theorem coinReg_disjoint (r : QReg D) : (coinReg D).Disjoint r :=
  fun _ _ _ _ => sampleD_comm _ _

/-- The register set of an embedded package: the coin register alone. -/
abbrev coinRegs (D : ℕ) : Set (QReg D) := {coinReg D}

/-- The coin register as an owned register. -/
def coin : ↥(coinRegs D) := ⟨coinReg D, rfl⟩

/-- The coin register set is pairwise disjoint. -/
theorem coinRegs_pairwise : (coinRegs D).Pairwise QReg.Disjoint := Set.pairwise_singleton _ _

/-- The coin register set is disjoint from every register set. -/
theorem regsDisjoint_coinRegs (R : Set (QReg D)) : RegsDisjoint (coinRegs D) R := by
  rintro r₁ rfl r₂ -
  exact coinReg_disjoint r₂

/-- Every register set is disjoint from the coin register set. -/
theorem regsDisjoint_coinRegs_right (R : Set (QReg D)) : RegsDisjoint R (coinRegs D) := by
  rintro r₁ - r₂ rfl
  exact (coinReg_disjoint r₁).symm

/-! ## Oracle programs as quantum programs -/

section Programs

variable {Q A : Type} {J : QIface}

/-- **An oracle program as a quantum program** over the coin register: each draw is the classical
lift of its distribution on the coin register, and each query is answered by the program `g`. -/
def qprogOfAdv (g : Q → QProg D (coinRegs D) J A) {α : Type} :
    OracleAdv Q A α → QProg D (coinRegs D) J α
  | .ret a => .ret a
  | .rand p k => .op coin (CPComp.sampleD (p.map some)) fun b => qprogOfAdv g (k b)
  | .query q k => g q >>= fun a => qprogOfAdv g (k a)

/-- The interpretation of an oracle program in a monad `M`: draws by the monad morphism `φ` from
`PMF`, queries by the handler `h`. -/
def interpAdv {M : Type → Type u} [Monad M] (φ : QMonadHom PMF M) (h : Q → M A) {α : Type} :
    OracleAdv Q A α → M α
  | .ret a => pure a
  | .rand p k => φ.app p >>= fun b => interpAdv φ h (k b)
  | .query q k => h q >>= fun a => interpAdv φ h (k a)

variable {α β : Type}

/-- `qprogOfAdv` commutes with sequencing. -/
theorem qprogOfAdv_bind (g : Q → QProg D (coinRegs D) J A) (X : OracleAdv Q A α)
    (f : α → OracleAdv Q A β) :
    qprogOfAdv g (X.bind f) = qprogOfAdv g X >>= fun a => qprogOfAdv g (f a) := by
  induction X with
  | ret a => rfl
  | rand p k ih => simp only [OracleAdv.bind, qprogOfAdv, ih, op_bind_eq]
  | query q k ih => simp only [OracleAdv.bind, qprogOfAdv, ih, bind_assoc]

/-- `interpAdv` commutes with sequencing. -/
theorem interpAdv_bind {M : Type → Type u} [Monad M] [LawfulMonad M] (φ : QMonadHom PMF M)
    (h : Q → M A) (X : OracleAdv Q A α) (f : α → OracleAdv Q A β) :
    interpAdv φ h (X.bind f) = interpAdv φ h X >>= fun a => interpAdv φ h (f a) := by
  induction X with
  | ret a => simp only [OracleAdv.bind, interpAdv, pure_bind]
  | rand p k ih => simp only [OracleAdv.bind, interpAdv, ih, bind_assoc]
  | query q k ih => simp only [OracleAdv.bind, interpAdv, ih, bind_assoc]

/-- **The quantum semantics of an oracle program is its classical lift.** Running the quantum
program of `X` against an implementation of `J` is interpreting `X` in the state monad over
instruments, with draws by the classical lift and queries by the runs of their programs. -/
theorem run_qprogOfAdv {T : Type} (g : Q → QProg D (coinRegs D) J A) (impl : QImpl D T J)
    (X : OracleAdv Q A α) :
    run (qprogOfAdv g X) impl = interpAdv (liftStHom pmfHom T) (fun q => run (g q) impl) X := by
  induction X with
  | ret a => rfl
  | rand p k ih =>
    simp only [qprogOfAdv, interpAdv, run_op, ih, liftStHom_app, pmfHom_app]
    change StateT.lift (CPComp.sampleD (CPComp.outD (CPComp.sampleD _) unitState)) >>= _ = _
    rw [outD_sampleD]
    rfl
  | query q k ih => simp only [qprogOfAdv, interpAdv, run_bind, ih]

/-- **The quantum adversaries of `BehavioralLift`.** Interpreting an oracle program with draws
by the classical lift and queries by a quantum adversary `A` is its run `interpQ A`. -/
theorem interpAdv_pmfHom {X Y : Type} (A : X → CPComp D Y) (T : OracleAdv X Y α) :
    interpAdv pmfHom A T = interpQ A T := by
  induction T with
  | ret a => rfl
  | rand p k ih => simp only [interpAdv, interpQ, ih, pmfHom_app, pmfLift]; rfl
  | query x k ih => simp only [interpAdv, interpQ, ih]; rfl

/-- **Programs without queries.** Their interpretation is the image under `φ` of their
probability mass function. -/
theorem interpAdv_of_isEmpty {M : Type → Type u} [Monad M] [LawfulMonad M]
    (φ : QMonadHom PMF M) [IsEmpty Q] (h : Q → M A) {S : Type} (O : S → Q → PMF (A × S))
    (s : S) (X : OracleAdv Q A α) :
    interpAdv φ h X = φ.app ((OracleAdv.run O X s).map Prod.fst) := by
  induction X with
  | ret a =>
    rw [OracleAdv.run_ret, PMF.pure_map]
    exact (φ.map_pure a).symm
  | rand p k ih =>
    rw [interpAdv, OracleAdv.run_rand, PMF.map_bind]
    simp only [ih]
    exact (φ.map_bind p _).symm
  | query q k ih => exact isEmptyElim q

/-- An interpretation whose queries are lifted into the state monad is lifted. -/
theorem interpAdv_liftSt (T : Type) (h : Q → CPComp D A) (X : OracleAdv Q A α) :
    interpAdv (liftStHom pmfHom T) (fun q => (StateT.lift (h q) : StateT T (CPComp D) A)) X =
      StateT.lift (interpAdv pmfHom h X) := by
  induction X with
  | ret a =>
    refine StateT.ext fun s => ?_
    simp only [interpAdv, StateT.run_pure, StateT.run_lift, pure_bind]
  | rand p k ih =>
    refine StateT.ext fun s => ?_
    simp only [interpAdv, StateT.run_bind, StateT.run_lift, liftStHom_app, ih, bind_assoc,
      pure_bind]
  | query q k ih =>
    refine StateT.ext fun s => ?_
    simp only [interpAdv, StateT.run_bind, StateT.run_lift, ih, bind_assoc, pure_bind]

end Programs

/-! ## Protocols over oracles as quantum packages -/

section Prot

variable {τ τ₂ υ E O Q A Q' A' T : Type}

/-- The calls of the imported oracle `(Q, A)`. -/
def callQ (Q A : Type) : Q → QProg D (coinRegs D) (QIface.oneShot Q A) A :=
  fun q => .call q .ret

/-- **A protocol over an oracle as a quantum package.** Its state is the state of the protocol,
it owns the coin register, and each activation is the quantum program of the oracle program of
the protocol, with the queries answered by `g`. -/
@[reducible] def protQPkg (P : OProt τ E O Q A) (J : QIface) (g : Q → QProg D (coinRegs D) J A) :
    QPkg D J (QIface.oneShot E O) where
  S := τ
  init := P.init
  regs := coinRegs D
  regs_disjoint := coinRegs_pairwise
  oracle e := fun t => (fun p => (p.2, p.1)) <$> qprogOfAdv g (P.step t e)

/-- Unfolding lemma of the oracles of `protQPkg`. -/
theorem protQPkg_oracle_run (P : OProt τ E O Q A) (J : QIface)
    (g : Q → QProg D (coinRegs D) J A) (e : E) (t : τ) :
    ((protQPkg P J g).oracle e).run t = (fun p => (p.2, p.1)) <$> qprogOfAdv g (P.step t e) :=
  rfl

/-- **The semantics of an embedded protocol is the classical lift of its activations.** -/
theorem protQPkg_sem_run (P : OProt τ E O Q A) (J : QIface) (g : Q → QProg D (coinRegs D) J A)
    (impl : QImpl D T J) (e : E) (t : τ) (s : T) :
    ((protQPkg P J g).sem impl e).run (t, s) =
      (fun x => (x.1.2, (x.1.1, x.2))) <$>
        (interpAdv (liftStHom pmfHom T) (fun q => run (g q) impl) (P.step t e)).run s := by
  rw [QPkg.sem_run, protQPkg_oracle_run, run_map, StateT.run_map, run_qprogOfAdv]
  simp only [Functor.map_map]

/-- The run of the call of an imported query is the implementation of the query. -/
theorem run_callQ (impl : QImpl D T (QIface.oneShot Q A)) (q : Q) :
    run (callQ Q A q) impl = impl q := by
  simp only [callQ, run_call, run_ret, bind_pure]

end Prot

/-! ## GameLang packages and games -/

section Pkg

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-- **A GameLang package as a quantum package**: the protocol of its context `Pkg.den` over its
imported oracle, embedded by `protQPkg`. -/
def Pkg.toQPkg (ρ : ParamVal) (enc : ExportEnc S I) (P : Pkg S Imp I) :
    QPkg D (QIface.oneShot Imp.Q Imp.A) (QIface.oneShot (CvCall I) (CvOut I)) :=
  protQPkg (P.den ρ enc).prot _ (callQ Imp.Q Imp.A)

/-- The import oracle of a game has no query. -/
instance (S : CvSig) : IsEmpty (ImpSig.empty S).Q := inferInstanceAs (IsEmpty Empty)

/-- **A GameLang game as a quantum package without imports**: the protocol of its context over
the oracle without queries, embedded by `protQPkg`. -/
def Pkg.toQGame (ρ : ParamVal) (enc : ExportEnc S I) (G : Game S I) :
    QPkg D QIface.empty (QIface.oneShot (CvCall I) (CvOut I)) :=
  protQPkg (G.den ρ enc).prot QIface.empty fun q => isEmptyElim q

/-- **The quantum semantics of a GameLang game is the classical lift of its denotation**: an
activation is the classical draw from the probability mass function of the activation of the
protocol of `Pkg.den` over the oracle without queries. -/
theorem Pkg.toQGame_sem_run (ρ : ParamVal) (enc : ExportEnc S I) (G : Game S I) (a : CvCall I)
    (c : CvConf (G.den ρ enc).skel) :
    ((G.toQGame (D := D) ρ enc).sem emptyImpl a).run (c, ()) =
      (fun x => (x.2, (x.1, ()))) <$>
        pmfLift ((OracleAdv.run (noOracle Unit) ((G.den ρ enc).prot.step c a) ()).map
          Prod.fst) := by
  unfold Pkg.toQGame
  erw [protQPkg_sem_run, interpAdv_of_isEmpty _ _ (noOracle Unit) ()]
  simp only [liftStHom_app, pmfHom_app, StateT.run_lift, bind_pure_comp, Functor.map_map]

end Pkg

/-! ## The embedding commutes with linking -/

section Link

variable {τ υ σ E O Q A Q' A' T : Type}

/-- The quantum program of a simulated oracle program runs as the quantum program of the oracle
program against the semantics of the embedded simulator. -/
theorem run_qprogOfAdv_simulate (R : OProt υ Q A Q' A') (J : QIface)
    (g : Q' → QProg D (coinRegs D) J A') (impl : QImpl D T J) {α : Type} (X : OracleAdv Q A α)
    (u : υ) (s : T) :
    (run (qprogOfAdv g (OracleAdv.simulate R.impl X u)) impl).run s =
      (fun x => ((x.1, x.2.1), x.2.2)) <$>
        (run (qprogOfAdv (callQ Q A) X) ((protQPkg R J g).sem impl)).run (u, s) := by
  induction X generalizing u s with
  | ret a => simp only [OracleAdv.simulate, qprogOfAdv, run_ret, StateT.run_pure, map_pure]
  | rand p k ih =>
    simp only [OracleAdv.simulate, qprogOfAdv, run_op, StateT.run_bind, StateT.run_lift,
      bind_assoc, pure_bind, ih, map_bind]
  | query q k ih =>
    simp only [OracleAdv.simulate, OProt.impl, qprogOfAdv_bind, qprogOfAdv, run_bind, run_callQ,
      run_ret, StateT.run_bind, bind_assoc, pure_bind, map_bind, ih]
    erw [QPkg.sem_run, protQPkg_oracle_run, run_map, StateT.run_map]
    simp only [bind_map_left]

/-- **The embedding commutes with linking.** The semantics of the embedded link `P.link R`
simulates the semantics of the embedded `P` against the semantics of the embedded `R`, along the
reassociation of the states, as `QPkg.sem_link` does for the quantum link. -/
theorem protQPkg_link (P : OProt τ E O Q A) (R : OProt υ Q A Q' A') (J : QIface)
    (g : Q' → QProg D (coinRegs D) J A') (impl : QImpl D T J) :
    QImpl.Simulates (fun st : τ × (υ × T) => ((st.1, st.2.1), st.2.2))
      ((protQPkg P _ (callQ Q A)).sem ((protQPkg R J g).sem impl))
      ((protQPkg (P.link R) J g).sem impl) := by
  rintro e ⟨t, u, s⟩
  erw [QPkg.sem_run, QPkg.sem_run, protQPkg_oracle_run, protQPkg_oracle_run]
  simp only [run_map, StateT.run_map, OProt.link, qprogOfAdv_bind, qprogOfAdv, run_bind, run_ret,
    run_qprogOfAdv_simulate, map_bind, Functor.map_map, map_pure, bind_pure_comp]
  rfl

/-- **The embedded link is the quantum link.** The embedded link `P.link R` and the quantum link
of the embedded `P` and `R` have the same semantics. -/
theorem protQPkg_link_sem (P : OProt τ E O Q A) (R : OProt υ Q A Q' A') (J : QIface)
    (g : Q' → QProg D (coinRegs D) J A') (impl : QImpl D T J) (e : E) (st : (τ × υ) × T) :
    ((protQPkg (P.link R) J g).sem impl e).run st =
      (((protQPkg P _ (callQ Q A)).link (protQPkg R J g) (regsDisjoint_coinRegs _)).sem impl
        e).run st := by
  obtain ⟨⟨t, u⟩, s⟩ := st
  have h₁ := protQPkg_link P R J g impl e (t, (u, s))
  have h₂ := QPkg.sem_link (protQPkg P _ (callQ Q A)) (protQPkg R J g)
    (regsDisjoint_coinRegs _) impl e (t, (u, s))
  dsimp only at h₁ h₂
  rw [h₁, h₂]

/-- Simulations compose. -/
theorem simulates_trans {I : QIface} {T₁ T₂ T₃ : Type} {f : T₁ → T₂} {f' : T₂ → T₃}
    {i₁ : QImpl D T₁ I} {i₂ : QImpl D T₂ I} {i₃ : QImpl D T₃ I}
    (h : QImpl.Simulates f i₁ i₂) (h' : QImpl.Simulates f' i₂ i₃) :
    QImpl.Simulates (f' ∘ f) i₁ i₃ := by
  intro q t
  rw [Function.comp_apply, h' q (f t), h q t, Functor.map_map]
  rfl

/-- **Link of GameLang packages.** The embedding of `Pkg.link` of `P₁` and `P₂` through the
import encoding `N` simulates the embedded `P₁` against the embedded `N` against the embedded
`P₂`, along the reassociation of the states. -/
theorem Pkg.link_toQPkg {S : CvSig} {Imp Imp₂ : ImpSig S} {I I₂ : CvIface} (ρ : ParamVal)
    (enc₁ : ExportEnc S I) (P₁ : Pkg S Imp I) (enc₂ : ExportEnc S I₂) (P₂ : Pkg S Imp₂ I₂)
    (N : OProt σ Imp.Q Imp.A (CvCall I₂) (CvOut I₂))
    (impl : QImpl D T (QIface.oneShot Imp₂.Q Imp₂.A)) :
    QImpl.Simulates
      (fun st : CvConf (P₁.den ρ enc₁).skel × (σ × (CvConf (P₂.den ρ enc₂).skel × T)) =>
        ((st.1, (st.2.1, st.2.2.1)), st.2.2.2))
      ((P₁.toQPkg ρ enc₁).sem ((protQPkg N _ (callQ _ _)).sem ((P₂.toQPkg ρ enc₂).sem impl)))
      ((protQPkg (Pkg.link ρ enc₁ P₁ enc₂ P₂ N) _ (callQ _ _)).sem impl) :=
  simulates_trans
    (QPkg.sem_simulates (P₁.toQPkg ρ enc₁) (protQPkg_link N (P₂.den ρ enc₂).prot _ _ impl))
    (protQPkg_link (P₁.den ρ enc₁).prot (N.link (P₂.den ρ enc₂).prot) _ _ impl)

end Link

/-! ## Transfer of passes at distance `0` -/

section Transfer

variable {I : QIface} {hon : Type}

/-- The game of an adversary linked with a package without imports is the run of the adversary
against the semantics of the package. -/
theorem play_link_eq (A : QPkg D I (QIface.main hon)) (G : QPkg D QIface.empty I)
    (h : RegsDisjoint A.regs G.regs) (x : hon) :
    (A.link G h).play x = Prod.fst <$> (A.sem (G.sem emptyImpl) x).run (A.init, (G.init, ())) := by
  have e := QPkg.sem_link A G h emptyImpl x (A.init, (G.init, ()))
  refine (congrArg (Prod.fst <$> ·) e).trans ?_
  rw [Functor.map_map]
  rfl

/-- **Transfer at distance `0`.** If the semantics of `G'` simulates the semantics of `G` from the
image of the initial state, every quantum adversary package has the same game against `G` and
against `G'`. -/
theorem play_link_eq_of_simulates (A : QPkg D I (QIface.main hon)) (G G' : QPkg D QIface.empty I)
    (f : G.S × Unit → G'.S × Unit) (hf : f (G.init, ()) = (G'.init, ()))
    (hsim : QImpl.Simulates f (G.sem emptyImpl) (G'.sem emptyImpl))
    (h : RegsDisjoint A.regs G.regs) (h' : RegsDisjoint A.regs G'.regs) (x : hon) :
    (A.link G h).play x = (A.link G' h').play x := by
  rw [play_link_eq, play_link_eq]
  have e := QPkg.sem_simulates A hsim x (A.init, (G.init, ()))
  simp only [Prod.map_apply, id_eq, hf] at e
  rw [e, Functor.map_map]
  rfl

/-- **Transfer at distance `0`, as an advantage bound.** -/
theorem qGameAdvBound_zero_of_simulates (A : QPkg D I (QIface.main hon))
    (G G' : QPkg D QIface.empty I) (f : G.S × Unit → G'.S × Unit)
    (hf : f (G.init, ()) = (G'.init, ()))
    (hsim : QImpl.Simulates f (G.sem emptyImpl) (G'.sem emptyImpl))
    (h : RegsDisjoint A.regs G.regs) (h' : RegsDisjoint A.regs G'.regs) :
    QGameAdvBound (fun x => (A.link G h).play x) (fun x => (A.link G' h').play x) 0 :=
  QGameAdvBound.mk fun x ρ => by
    rw [play_link_eq_of_simulates A G G' f hf hsim h h' x, CatCrypt.Quantum.absDiff_self]

/-- A simulation of packages against the semantics of `K` is a simulation of their links with
`K`. -/
theorem simulates_link {J E : QIface} {T : Type} (P P' : QPkg D J E) (K : QPkg D I J)
    (f : P.S → P'.S) (impl : QImpl D T I)
    (hsim : QImpl.Simulates (Prod.map f id) (P.sem (K.sem impl)) (P'.sem (K.sem impl)))
    (h : RegsDisjoint P.regs K.regs) (h' : RegsDisjoint P'.regs K.regs) :
    QImpl.Simulates (fun st : (P.S × K.S) × T => ((f st.1.1, st.1.2), st.2))
      ((P.link K h).sem impl) ((P'.link K h').sem impl) := by
  rintro q ⟨⟨t, k⟩, s⟩
  have e₁ := QPkg.sem_link P K h impl q (t, (k, s))
  have e₂ := QPkg.sem_link P' K h' impl q (f t, (k, s))
  have e₃ := hsim q (t, (k, s))
  dsimp only [Prod.map_apply, id_eq] at e₁ e₂ e₃ ⊢
  rw [e₂, e₃, e₁]
  simp only [Functor.map_map]
  rfl

variable {τ τ₂ E O Q A T : Type}

/-- **A state map commuting with the oracle programs** of two protocols is a simulation of the
embedded packages against every implementation of their imports. -/
theorem protQPkg_simulates_of_step (P : OProt τ E O Q A) (P₂ : OProt τ₂ E O Q A) (φ : τ → τ₂)
    (hstep : ∀ t e, P₂.step (φ t) e = (P.step t e).bind fun p => .ret (φ p.1, p.2))
    (J : QIface) (g : Q → QProg D (coinRegs D) J A) (impl : QImpl D T J) :
    QImpl.Simulates (Prod.map φ id) ((protQPkg P J g).sem impl) ((protQPkg P₂ J g).sem impl) := by
  rintro e ⟨t, s⟩
  erw [protQPkg_sem_run, protQPkg_sem_run, hstep, interpAdv_bind]
  simp only [interpAdv, bind_pure_comp, StateT.run_map, id_eq, Functor.map_map]
  rfl

/-- **A state map commuting with the probability mass functions** of two protocols whose
programs make no query is a simulation of the embedded packages against every implementation. -/
theorem protQPkg_simulates_of_run [IsEmpty Q] (P : OProt τ E O Q A) (P₂ : OProt τ₂ E O Q A)
    (φ : τ → τ₂) (O₀ : Unit → Q → PMF (A × Unit))
    (hstep : ∀ t e, (OracleAdv.run O₀ (P₂.step (φ t) e) ()).map Prod.fst =
      (OracleAdv.run O₀ (P.step t e) ()).map fun x => (φ x.1.1, x.1.2))
    (J : QIface) (g : Q → QProg D (coinRegs D) J A) (impl : QImpl D T J) :
    QImpl.Simulates (Prod.map φ id) ((protQPkg P J g).sem impl) ((protQPkg P₂ J g).sem impl) := by
  rintro e ⟨t, s⟩
  erw [protQPkg_sem_run, protQPkg_sem_run, interpAdv_of_isEmpty _ _ O₀ (),
    interpAdv_of_isEmpty _ _ O₀ (), hstep]
  have hc : (fun x : (τ × O) × Unit => (φ x.1.1, x.1.2)) = (fun p => (φ p.1, p.2)) ∘ Prod.fst :=
    rfl
  rw [hc, ← PMF.map_comp, liftStHom_app, liftStHom_app, pmfHom_app, pmfHom_app, pmfLift_map]
  simp only [StateT.run_lift, id_eq, bind_pure_comp, Functor.map_map]
  rfl

end Transfer

/-! ## The passes `swap` and `inline` against quantum adversaries -/

section Passes

variable {S : CvSig} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)

/-- The configuration of the protocol of a game as a configuration of the protocol of the game
with its bodies mapped. -/
def mapBodyConf (G : Game S I) (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S))
    (c : CvConf (G.den ρ enc).skel) : CvConf ((G.mapBody T).den ρ enc).skel :=
  ⟨c.st, c.used, c.log, c.stopped⟩

/-- **The protocol of a game with its bodies mapped** has the probability mass functions of the
protocol of the game, when the call programs of the two games have equal runs. -/
theorem prot_step_run_mapBody (G : Game S I) (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S))
    (hstep : ∀ (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b,
      G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      Sim ρ id id (G.callProg ρ st.started ι xs (enc.arg o a) b)
        (G.callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, []) (st.mem, []))
    (c : CvConf (G.den ρ enc).skel) (a : CvCall I) :
    (OracleAdv.run (noOracle Unit) (((G.mapBody T).den ρ enc).prot.step
        (mapBodyConf ρ enc G T c) a) ()).map Prod.fst =
      (OracleAdv.run (noOracle Unit) ((G.den ρ enc).prot.step c a) ()).map
        fun x => (mapBodyConf ρ enc G T x.1.1, x.1.2) := by
  have havail : ((G.mapBody T).den ρ enc).avail c.st a.1 a.2.1 =
      (G.den ρ enc).avail c.st a.1 a.2.1 := by
    change ((G.mapBody T).inst? ρ c.st.avail a.1 (enc.idx a.1 a.2.1)).isSome =
      (G.inst? ρ c.st.avail a.1 (enc.idx a.1 a.2.1)).isSome
    rw [Pkg.inst?_mapBody, Option.isSome_map]
  have hacc : ((G.mapBody T).den ρ enc).acc c.st a.1 a.2.1 a.2.2 =
      (G.den ρ enc).acc c.st a.1 a.2.1 a.2.2 := by
    change (G.mapBody T).guardOk ρ c.st.mem c.st.avail a.1 (enc.idx a.1 a.2.1) (enc.arg a.1 a.2.2) =
      G.guardOk ρ c.st.mem c.st.avail a.1 (enc.idx a.1 a.2.1) (enc.arg a.1 a.2.2)
    rw [Pkg.guardOk_mapBody]
  have hb : ((G.mapBody T).den ρ enc).skel.blocked (mapBodyConf ρ enc G T c) a =
      (G.den ρ enc).skel.blocked c a := by
    change (c.stopped || c.used a.1 a.2.1 || !((G.mapBody T).den ρ enc).avail c.st a.1 a.2.1 ||
        !((G.mapBody T).den ρ enc).acc c.st a.1 a.2.1 a.2.2) =
      (c.stopped || c.used a.1 a.2.1 || !(G.den ρ enc).avail c.st a.1 a.2.1 ||
        !(G.den ρ enc).acc c.st a.1 a.2.1 a.2.2)
    rw [havail, hacc]
  unfold CvCtx.prot
  dsimp only
  rw [hb]
  split
  · erw [OracleAdv.run_ret, OracleAdv.run_ret]
    simp only [PMF.pure_map]
  · erw [run_bind_ret, run_bind_ret]
    rw [PMF.map_comp, PMF.map_comp]
    have hd := Pkg.den_body_mapBody ρ enc G T id id id c.st a.1 a.2.1 a.2.2 rfl
      fun ι xs b hi => hstep c.st a.1 a.2.1 a.2.2 ι xs b hi
    have hk := congrArg (PMF.map fun z =>
      ((G.mapBody T).den ρ enc).skel.ans (mapBodyConf ρ enc G T c) a (z.1.1, z.2)) hd
    rw [PMF.map_comp, PMF.map_comp] at hk
    exact hk.symm

/-- **Passes proved by `Pkg.indist_mapBody` with the identity memory map**: the embedded game
with its bodies mapped simulates the embedded game. -/
theorem Pkg.toQGame_simulates_mapBody (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S))
    (hstep : ∀ (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b,
      G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      Sim ρ id id (G.callProg ρ st.started ι xs (enc.arg o a) b)
        (G.callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, []) (st.mem, [])) :
    QImpl.Simulates (Prod.map (mapBodyConf ρ enc G T) id) ((G.toQGame (D := D) ρ enc).sem emptyImpl)
      (((G.mapBody T).toQGame ρ enc).sem emptyImpl) :=
  protQPkg_simulates_of_run _ _ _ (noOracle Unit) (prot_step_run_mapBody ρ enc G T hstep) _ _ _

/-- **`swap` against quantum adversaries.** A game and the game `swap p` returns have the same
game against every quantum adversary package. -/
theorem swap_quantum {G G' : Game S I} (p : Path) (h : swap p G = some G') {hon : Type}
    (A : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) (x : hon) :
    (A.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x =
      (A.link (G'.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x := by
  unfold swap at h
  split_ifs at h
  cases h
  exact play_link_eq_of_simulates A _ _ _ rfl
    (Pkg.toQGame_simulates_mapBody ρ enc G _ fun _ _ _ _ ι _ b _ =>
      sim_bind_same ρ _ (fun _ _ => sim_write ((Body.leq_swapAt p b ι).sim _)) _) _ _ x

variable {Imp : ImpSig S}

/-- **`inline` against quantum adversaries.** The embedded package linked with the stateless
import `f` is simulated by the embedded package that `inline q f` returns, against every
implementation of the remaining imports. -/
theorem inline_quantum {q : Imp.Op} (Dc : CallDec Imp q) (f : Side S Imp.Op)
    {P : Pkg S Imp I} (hP : P.inlineOk q f = true) {J : QIface}
    (g : Imp.Q → QProg D (coinRegs D) J Imp.A) {T : Type} (impl : QImpl D T J) :
    QImpl.Simulates (Prod.map (fun x => P.inlineConf ρ f enc x.1) id)
      ((protQPkg ((P.den ρ enc).prot.link (OProt.ofImpl (Dc.impl f))) J g).sem impl)
      ((protQPkg ((P.inline q f).den ρ enc).prot J g).sem impl) := by
  have hf : f.keys = [] := by
    simp only [Pkg.inlineOk, Bool.and_eq_true, List.isEmpty_iff] at hP
    exact hP.1.1
  refine protQPkg_simulates_of_step _ _ _ (fun x e => ?_) J g impl
  obtain ⟨c, u⟩ := x
  dsimp only
  rw [Pkg.prot_step_inline ρ Dc f hf enc P hP c e]
  exact (OProt.link_ofImpl_step _ _ c u e fun p => (P.inlineConf ρ f enc p.1, p.2)).symm

/-- **`inline` against quantum adversaries, at the game.** With every quantum package `K`
implementing the remaining imports, every quantum adversary package has the same game against
the embedded package linked with the stateless import `f` and against the embedded package that
`inline q f` returns. -/
theorem inline_quantum_play {q : Imp.Op} (Dc : CallDec Imp q) (f : Side S Imp.Op)
    {P : Pkg S Imp I} {P' : Pkg S (Imp.erase q) I} (h : inline q f P = some P') {hon : Type}
    (K : QPkg D QIface.empty (QIface.oneShot Imp.Q Imp.A))
    (A : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon))
    (hA : RegsDisjoint A.regs (coinRegs D ∪ K.regs)) (x : hon) :
    (A.link ((protQPkg ((P.den ρ enc).prot.link (OProt.ofImpl (Dc.impl f))) _
        (callQ Imp.Q Imp.A)).link K (regsDisjoint_coinRegs _)) hA).play x =
      (A.link ((P'.toQPkg ρ enc).link K (regsDisjoint_coinRegs _)) hA).play x := by
  unfold inline at h
  split at h
  · rename_i hP
    cases h
    exact play_link_eq_of_simulates A _ _
      (fun st : ((CvConf (P.den ρ enc).skel × Unit) × K.S) × Unit =>
        ((P.inlineConf ρ f enc st.1.1.1, st.1.2), st.2)) rfl
      (simulates_link _ _ K _ emptyImpl (inline_quantum ρ enc Dc f hP _ _) _ _) _ _ x
  · cases h

end Passes

/-! ## Classical bounds against quantum adversaries with classical queries -/

section Adversary

variable {X Y hon : Type}

/-- The register of the whole system. -/
def sysReg (D : ℕ) : QReg D where
  dim := D
  lift _ C := C

/-- **A quantum adversary with a classical interface** (`BehavioralLift`) as a quantum package:
each query applies the instrument of the adversary to the whole system. -/
@[reducible] def advQPkg (A : X → CPComp D Y) : QPkg D QIface.empty (QIface.oneShot X Y) where
  S := Unit
  init := ()
  regs := {sysReg D}
  regs_disjoint := Set.pairwise_singleton _ _
  oracle x := fun s => .op ⟨sysReg D, rfl⟩ (A x) fun y => .ret (y, s)

/-- **A family of game trees calling the adversary** as a quantum package: on the honest input
`x`, the quantum program of the tree `T x`. -/
def treeQPkg (T : hon → OracleAdv X Y Bool) : QPkg D (QIface.oneShot X Y) (QIface.main hon) :=
  protQPkg ⟨(), fun _ x => (T x).bind fun b => .ret ((), b)⟩ _ (callQ X Y)

/-- The game of a family of trees linked with a quantum adversary is the run `interpQ` of the
tree with the adversary. -/
theorem play_treeQPkg (T : hon → OracleAdv X Y Bool) (A : X → CPComp D Y) (x : hon) :
    ((treeQPkg T).link (advQPkg A) (regsDisjoint_coinRegs _)).play x = interpQ A (T x) := by
  have hA : (fun q => run (callQ X Y q) ((advQPkg A).sem emptyImpl)) =
      fun q => (StateT.lift (A q) : StateT (Unit × Unit) (CPComp D) Y) := by
    funext q
    rw [run_callQ]
    refine StateT.ext fun st => ?_
    erw [QPkg.sem_run]
    change _ <$> (run (.op ⟨sysReg D, rfl⟩ (A q) fun y => .ret (y, st.1)) emptyImpl).run st.2 = _
    erw [run_op]
    simp only [StateT.run_lift, StateT.run_bind, bind_assoc, pure_bind, map_bind]
    refine congrArg (A q >>= ·) (funext fun a => ?_)
    erw [run_ret, StateT.run_pure, map_pure]
  rw [play_link_eq _ _ (regsDisjoint_coinRegs _)]
  unfold treeQPkg
  erw [protQPkg_sem_run, hA, interpAdv_bind, interpAdv_liftSt, interpAdv_pmfHom]
  simp only [interpAdv, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
    map_bind, map_pure]
  exact bind_pure _

/-- **Classical bounds hold against quantum adversaries with classical queries.** If the gap of
the trees `T₀ x` and `T₁ x` is at most `ε` against every classical stateful oracle, then the
embedded games linked with every quantum adversary `A : X → CPComp D Y` satisfy
`QGameAdvBound ε`. -/
theorem qGameAdvBound_treeQPkg_of_cGap_le (T₀ T₁ : hon → OracleAdv X Y Bool) {ε : ℝ≥0∞}
    (hcl : ∀ x (σ : Type) (O : σ → X → SDistr (Y × σ)) (s : σ), cGap O s (T₀ x) (T₁ x) ≤ ε)
    (A : X → CPComp D Y) :
    QGameAdvBound (fun x => ((treeQPkg T₀).link (advQPkg A) (regsDisjoint_coinRegs _)).play x)
      (fun x => ((treeQPkg T₁).link (advQPkg A) (regsDisjoint_coinRegs _)).play x) ε := by
  refine QGameAdvBound.mk fun x ρ => ?_
  rw [play_treeQPkg, play_treeQPkg]
  have h := qGap_le_of_cGap_le (P₀ := T₀ x) (P₁ := T₁ x) (Q₀ := T₀ x) (Q₁ := T₀ x) (ε := ε)
    (fun σ O s => by
      rw [show cGap O s (T₀ x) (T₀ x) = 0 from CatCrypt.Quantum.absDiff_self _, zero_add]
      exact hcl x σ O s) A ρ
  unfold qGap at h
  rw [CatCrypt.Quantum.absDiff_self, zero_add] at h
  simpa only [outProb_true_eq_prTrue_Q, CPComp.prTrue_def] using h

end Adversary

end CatCrypt.GameLang

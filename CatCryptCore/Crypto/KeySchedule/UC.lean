/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.TLS
public import CatCryptCore.Crypto.KeySchedule.Modular
public import CatCryptCore.Crypto.UCChannel
public import CatCryptCore.Crypto.UCSimulator
public import CatCryptCore.Crypto.UCTransparentLevel
public import CatCryptCore.Crypto.Messaging.CKACorrupt

/-!
# The modular bound of a key schedule as a realization

The modular bound `ks_modular_gen` of a key-derivation graph (Theorem C.1 of Brzuska,
Delignat-Lavaud, Egger, Fournet, Kohbrok, Kohlweiss, IACR ePrint 2021/467, "BDEFKK") for a
protocol `P` over the interface of the key schedule: the system of `P` over the real game
realizes the system of `P` over the ideal game, at the bound `ksBound` of the reduction of the
environment against `P`.

The ideal game is the package of the output keys under the simulator `ksSim`. A protocol over an
oracle interface runs with a subroutine system (`OProt.withSub`), which makes it a simulator
(`OProt.toSimulator`) for the equality views; over the oracle system of a keyed game it is the
system of the protocol over the game at distance `0`, the key of the game being drawn at the
first query in place of the first activation. The functionality of the key schedule is the
oracle system of the package of the output keys `outPkg`, and its simulator for `P` is `P` linked
with `ksSim`.

The hops of the proof are squares of the level of realization `realizesLevel`: one square per
hop of a chain of configurations, pasted vertically along the chain. The step of Lemma D.4 of
BDEFKK is one square from `Gcore^D` down to the ideal game; its grade is at the adversaries
`advI i` of the reduction, which are not reductions of an environment against `P`, so that
square is not a pasting of the squares of the second chain.

## Main definitions

* `OProt.sysOracle`, `OProt.withSub`, `OProt.toSimulator` — a protocol over an oracle interface
  running with a subroutine system, and as a simulator.
* `ksSimulator` — the simulator of the key schedule for a protocol.

## Main results

* `Sys.DelayedDraw.oprotWithSub` — a delayed draw of the subroutine is a delayed draw of the
  protocol over it.
* `OProt.realizes_withSub_oracle` — the system of a protocol over a keyed game realizes the
  protocol running with the oracle system of the game, at distance `0`.
* `ks_modular_adv_sys`, `ks_realizes_sys` — the modular bound for a protocol over the key
  schedule.
* `ks_realizes` — the real system realizes the package of the output keys behind `ksSimulator`.
* `ks_hop_sq`, `ks_chain_sq`, `ks_tail_sq`, `ks_resalt_sq`, `ks_chain_squares` — the hops as
  squares of `realizesLevel` and their pasting.
* `tls_ks_modular_adv_sys`, `tls_ks_realizes`, `tls_ks_chain_squares` — the instances at TLS 1.3.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.NonUniform CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.Messaging (OracleAdv.runSP OracleAdv.runSP_eq_liftPMF)
open CatCrypt.Crypto.CryptoVerifLogic (sampleFrom_ofPMF_eq_liftPMF)
open scoped ENNReal

/-! ## A protocol over an oracle interface running with a subroutine system -/

namespace OProt

variable {υ τ E O Q A : Type}

/-- The steps of the system `X` as an oracle with computations in `SPComp`: the answer and the
next state. -/
noncomputable def sysOracle (X : Sys τ Q A) (t : τ) (q : Q) : SPComp (A × τ) :=
  SPComp.bind (X.step t q) fun x => SPComp.pure (x.2, x.1)

/-- **The protocol `R` running with the subroutine system `X`**: each query of a program of `R`
is an activation of `X`. -/
noncomputable def withSub (R : OProt υ E O Q A) (X : Sys τ Q A) : Sys (υ × τ) E O where
  init := (R.init, X.init)
  step t e :=
    SPComp.bind (OracleAdv.runSP (sysOracle X) (R.step t.1 e) t.2) fun x =>
      SPComp.pure ((x.1.1, x.2), x.1.2)

/-- **A protocol over an oracle interface as a simulator** from the subroutine interface
`(Q, A)` to the interface `(E, O)`, for the equality views: every event and every output is
public. -/
noncomputable def toSimulator (R : OProt υ E O Q A) :
    Simulator E O Q A PubView.eqView PubView.eqView where
  St τ := υ × τ
  withSub X := R.withSub X
  isOpaque X _ := Sys.opaque_eqView (R.withSub X)

end OProt

/-! ## Delayed draws under a protocol -/

namespace Sys

variable {K υ τ τ' E O Q A α : Type}

/-- The invariant of a delayed draw holds at the possible outcomes of a program run with the
drawing subroutine. -/
theorem DelayedDraw.runSP_pres {X : Sys τ Q A} {W : K → Sys τ' Q A} {μ : PMF K}
    {Inv : τ → Prop} {D : τ → SDistr (K × τ')} (h : DelayedDraw X W μ Inv D) :
    ∀ (B : OracleAdv Q A α) (x : τ), Inv x →
      ∀ p, IsOutcome (OracleAdv.runSP (OProt.sysOracle X) B x) p → Inv p.2 := by
  intro B
  induction B with
  | ret a =>
    intro x hx p hp
    rw [← isOutcome_pure hp]
    exact hx
  | rand p k ih =>
    intro x hx q hq
    obtain ⟨b, -, hq⟩ := isOutcome_bind hq
    exact ih b x hx q hq
  | query d k ih =>
    intro x hx q hq
    obtain ⟨y, hy, hq⟩ := isOutcome_bind hq
    obtain ⟨z, hz, hy⟩ := isOutcome_bind hy
    rw [← isOutcome_pure hy] at hq
    exact ih _ _ (h.pres x d hx z hz) q hq

/-- **A delayed draw under a program.** A program run with a subroutine that delays the draw of
a key, followed by the draw, is the draw followed by the program run with the subroutine with
the key drawn. -/
theorem DelayedDraw.runSP {X : Sys τ Q A} {W : K → Sys τ' Q A} {μ : PMF K}
    {Inv : τ → Prop} {D : τ → SDistr (K × τ')} (h : DelayedDraw X W μ Inv D) :
    ∀ (B : OracleAdv Q A α) (x : τ), Inv x →
      SPComp.bind (OracleAdv.runSP (OProt.sysOracle X) B x)
          (fun p => SPComp.map (fun kt => (kt.1, p.1, kt.2)) (sampleFrom (D p.2))) =
        SPComp.bind (sampleFrom (D x)) fun kt =>
          SPComp.map (fun p => (kt.1, p))
            (OracleAdv.runSP (OProt.sysOracle (W kt.1)) B kt.2) := by
  have hc : ∀ x, SPComp.IsPure (sampleFrom (D x)) := fun _ => sampleFrom_isPure _
  have hX : ∀ x g, Inv x → ∀ (F : (K × τ') × A → SPComp (K × α × τ')),
      SPComp.bind (X.step x g) (fun q => SPComp.bind (sampleFrom (D q.1)) fun kt =>
        F (kt, q.2)) =
      SPComp.bind (sampleFrom (D x)) fun kt =>
        SPComp.bind ((W kt.1).step kt.2 g) fun p => F ((kt.1, p.1), p.2) := by
    intro x g hx F
    have := congrArg (fun c => SPComp.bind c F) (h.step x g hx)
    simpa only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind] using this
  intro B
  induction B with
  | ret a =>
    intro x _
    simp only [OracleAdv.runSP, SPComp.map, SPComp.pure_bind]
  | rand p k ih =>
    intro x hx
    have ih' := fun b => ih b x hx
    simp only [SPComp.map] at ih'
    simp only [OracleAdv.runSP, SPComp.bind_assoc, SPComp.map, ih']
    exact SPComp.isPure_bind_comm_left _ _ _ (liftPMF_isPure p)
  | query d k ih =>
    intro x hx
    refine Eq.trans ?_ ((hX x d hx fun y => SPComp.map (fun p => (y.1.1, p))
      (OracleAdv.runSP (OProt.sysOracle (W y.1.1)) (k y.2) y.1.2)).trans ?_)
    · simp only [OracleAdv.runSP, OProt.sysOracle, SPComp.bind_assoc, SPComp.pure_bind]
      refine bind_congr_isOutcome fun q hq => ?_
      exact ih _ _ (h.pres x d hx q hq)
    · simp only [OracleAdv.runSP, OProt.sysOracle, SPComp.map, SPComp.bind_assoc,
        SPComp.pure_bind]

/-- **A delayed draw under a protocol.** A protocol running with a subroutine that delays the
draw of a key delays it against the protocol running with the subroutines with the key drawn at
the start. -/
theorem DelayedDraw.oprotWithSub {X : Sys τ Q A} {W : K → Sys τ' Q A} {μ : PMF K}
    {Inv : τ → Prop} {D : τ → SDistr (K × τ')} (h : DelayedDraw X W μ Inv D)
    (R : OProt υ E O Q A) :
    DelayedDraw (R.withSub X) (fun k => R.withSub (W k)) μ (fun t => Inv t.2)
      (fun t => (D t.2).bind fun kt => SDistr.pure (kt.1, (t.1, kt.2))) where
  init_inv := h.init_inv
  init := by
    simp only [OProt.withSub, h.init, SDistr.bind_assoc, SDistr.pure_bind]
  mass t := by
    rw [← isLossless_sampleFrom_iff, ← sampleFrom_bind_sampleFrom]
    exact Unary.lossless_bind ((isLossless_sampleFrom_iff _).mpr (h.mass _)) fun _ =>
      (isLossless_sampleFrom_iff _).mpr (SDistr.mass_pure _)
  pres t e ht q hq := by
    simp only [OProt.withSub] at hq
    obtain ⟨p, hp, hq⟩ := isOutcome_bind hq
    rw [← isOutcome_pure hq]
    exact h.runSP_pres _ _ ht p hp
  step t e ht := by
    have hd := congrArg
      (fun c => SPComp.bind c fun x => SPComp.pure ((x.1, (x.2.1.1, x.2.2)), x.2.1.2))
      (h.runSP (R.step t.1 e) t.2 ht)
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind] at hd
    simp only [OProt.withSub, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind,
      ← sampleFrom_bind_sampleFrom, sampleFrom_pure, hd]

end Sys

/-! ## A protocol running with the oracle system of a keyed game -/

namespace OProt

variable {υ E O Q A ζ : Type}

/-- With the key fixed, a step of the protocol running with the oracle system of a keyed game is
a step of the protocol over the game. -/
theorem withSub_withKey_step (R : OProt υ E O Q A) (G : KeyedGame Q A) (k : G.Key)
    (t : υ × (Unit × G.State)) (e : E) :
    SPComp.map (fun p => ((p.1.1, p.1.2.2), p.2))
        ((R.withSub ((OProt.oracle.keyed G).withKey k)).step t e) =
      ((R.keyed G).withKey k).step (t.1, t.2.2) e := by
  obtain ⟨u, ⟨⟩, s⟩ := t
  have hO : ∀ (s : Unit × G.State) (d : Q),
      sysOracle ((OProt.oracle.keyed G).withKey k) s d =
        liftPMF ((G.oracle k s.2 d).map (Prod.map id fun s' => ((), s'))) := by
    intro s d
    simp only [sysOracle, KeyedSys.withKey_step, OProt.keyed, OProt.plugStep, OProt.oracle,
      OracleAdv.run_query, OracleAdv.run_ret, sampleFrom_ofPMF_eq_liftPMF,
      liftPMF_bind_pure, PMF.map_comp]
    congr 1
    simp only [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rfl
  have hrun : OracleAdv.runSP (sysOracle ((OProt.oracle.keyed G).withKey k)) (R.step u e)
      ((), s) = liftPMF ((OracleAdv.run (G.oracle k) (R.step u e) s).map
        (Prod.map id fun s' => ((), s'))) := by
    rw [OracleAdv.runSP_eq_liftPMF _ _ hO,
      OracleAdv.run_map_state (G.oracle k)
        (fun (s : Unit × G.State) d => (G.oracle k s.2 d).map (Prod.map id fun s' => ((), s')))
        (fun s' => ((), s')) (fun _ _ => rfl)]
  simp only [withSub]
  rw [hrun]
  simp only [KeyedSys.withKey_step, OProt.keyed, OProt.plugStep, sampleFrom_ofPMF_eq_liftPMF,
    SPComp.map, liftPMF_bind_pure, PMF.map_comp]
  rfl

/-- **The view of a protocol running with the oracle system of a keyed game** is its view over
the game: the key drawn at the first query is the key drawn at the first activation. -/
theorem view_withSub_oracle (R : OProt υ E O Q A) (G : KeyedGame Q A) (Z : Strat ζ E O) :
    view (R.withSub (OProt.oracle.sys G)) Z = view (R.sys G) Z := by
  have h₁ : view (R.sys G) Z =
      SPComp.bind (sampleFrom (ofPMF G.keyDist)) fun k => view ((R.keyed G).withKey k) Z :=
    KeyedSys.view_lazy (R.keyed G) G.keyDist (fun _ _ _ h => by simp [OProt.keyed] at h) Z
  have h₂ := ((KeyedSys.delayedDraw_lazy (OProt.oracle.keyed G) G.keyDist
    (fun _ _ _ h => by simp [OProt.keyed] at h)).oprotWithSub R).view_eq Z
  rw [h₁]
  refine h₂.trans ?_
  congr 1
  funext k
  exact view_eq_of_stepMap _ _ (fun t => (t.1, t.2.2)) rfl
    (fun t e => withSub_withKey_step R G k t e) Z

/-- **The system of a protocol over a keyed game realizes the protocol running with the oracle
system of the game**, at distance `0`. -/
theorem realizes_withSub_oracle (R : OProt υ E O Q A) (G : KeyedGame Q A) :
    Realizes (R.sys G) (R.withSub (OProt.oracle.sys G)) fun _ _ => 0 := by
  intro ζ
  have hv : (view (R.sys G) : Strat ζ E O → SPComp ζ) = view (R.withSub (OProt.oracle.sys G)) :=
    funext fun Z => (view_withSub_oracle R G Z).symm
  rw [hv]
  exact DistC.refl _

end OProt

end CatCrypt.Crypto.UCTransparent

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete CatCrypt.Refinement.WRPGradedLevel
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.TLS.KeySchedule (KSName Par)
open scoped ENNReal

section Graph

variable {N L SH SQ SA W A Hs Sec : Type}
variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
variable {τ E O ζ : Type}

/-! ## The modular bound for a protocol over the key schedule -/

/-- **The modular bound at an environment.** For every protocol `P` over the interface of the
key schedule and every environment `Z`, the advantage of `Z` between the systems of `P` over the
real and over the ideal game is at most `ksBound` at the reduction `P.reduction Z`. -/
theorem ks_modular_adv_sys (I : KDInst N L SH SQ SA W A Hs Sec)
    (P : OProt τ E O (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec))
    (Z : Env (Strat ζ E O) ζ) :
    adv (P.sys (gks I (cfgReal I))) (P.sys (gksIdeal I)) Z ≤ ksBound I (P.reduction Z) :=
  (P.adv_sys _ _ Z).trans_le (ks_modular_gen I _)

/-- **The modular bound as a realization** (BDEFKK Theorem C.1 for a graph, at one level, for a
protocol over the key schedule): the system of `P` over the real game realizes the system of
`P` over the ideal game, with bound `ksBound` at the reduction of the environment against
`P`. -/
theorem ks_realizes_sys (I : KDInst N L SH SQ SA W A Hs Sec)
    (P : OProt τ E O (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec)) :
    Realizes (P.sys (gks I (cfgReal I))) (P.sys (gksIdeal I))
      fun _ Z => ksBound I (P.reduction Z) :=
  (Realizes.ofOracleGame P _ _).mono fun _ _ => ks_modular_gen I _

/-! ## The simulator -/

/-- **The simulator of the key schedule for the protocol `P`**: `P` linked with `ksSim`, running
with a subroutine system of the interface of the package of the output keys. Its views are the
equality views. -/
noncomputable def ksSimulator (I : KDInst N L SH SQ SA W A Hs Sec)
    (P : OProt τ E O (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec)) :
    Simulator E O (OQ I) (OA I) PubView.eqView PubView.eqView :=
  (P.link (ksSim I)).toSimulator

/-- **A protocol over the key schedule realizes the package of the output keys behind the
simulator** (composition lemma): the realization `ks_realizes_sim` of the key schedule behind
`ksSim`, in the context of the protocol `P`. Ideal functionality: the oracle system of
`outPkg I`. Real world: `P` over the real key-schedule game. Simulator: `ksSimulator I P`, which
runs `P` and `ksSim`. For every environment `Z` the distance is at most
`ksBound I (P.reduction Z)`. It is proved from the game bound `ks_realizes_sys`, not from
`ks_realizes_sim`: an `OProt` has no reduction of environments over the oracle interface, since
its adversaries live in `Type 1` and make unboundedly many queries per activation. -/
theorem ks_realizes (I : KDInst N L SH SQ SA W A Hs Sec)
    (P : OProt τ E O (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec)) :
    RealizesSim (P.sys (gks I (cfgReal I))) (OProt.oracle.sys (outPkg I)) (ksSimulator I P)
      fun _ Z => ksBound I (P.reduction Z) := by
  have h₁ : Realizes (P.sys (gksIdeal I)) ((P.link (ksSim I)).sys (outPkg I)) fun _ _ => 0 :=
    fun ζ => (OProt.link_realizes P (ksSim I) (outPkg I) ζ).symm
  have h := (ks_realizes_sys I P).trans
    (h₁.trans (OProt.realizes_withSub_oracle (P.link (ksSim I)) (outPkg I)))
  exact h.mono fun ζ Z => by simp

/-! ## The hops as squares of the level of realization -/

/-- **A hop as a square**: from `P` over the game at the configuration `seq i` down to `P` over
the game at `seq (i + 1)`, at the term of the hop at the reduction. -/
theorem ks_hop_sq (I : KDInst N L SH SQ SA W A Hs Sec)
    (P : OProt τ E O (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec))
    (seq : ℕ → Cfg N) (C : ℕ → N → Bool) (i : ℕ) :
    (realizesLevel E O).Sq (a := ()) (b := ())
      (fun _ Z => hopTerm I seq C i (P.reduction Z))
      ⟨_, P.sys (gks I (seq i))⟩ ⟨_, P.sys (gks I (seq (i + 1)))⟩ :=
  (Realizes.ofOracleGame P _ _).mono fun _ _ => le_of_eq (hop_eq I _ _ (C i) _)

/-- **A chain of configurations as a vertical chain of squares**: the squares of its hops paste
to a square from the first game down to the last, at the sum of the terms. -/
theorem ks_chain_sq (I : KDInst N L SH SQ SA W A Hs Sec)
    (P : OProt τ E O (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec))
    (seq : ℕ → Cfg N) (C : ℕ → N → Bool) (n : ℕ) :
    (realizesLevel E O).Sq (a := ()) (b := ())
      (∑ i ∈ Finset.range n, fun _ Z => hopTerm I seq C i (P.reduction Z))
      ⟨_, P.sys (gks I (seq 0))⟩ ⟨_, P.sys (gks I (seq n))⟩ :=
  (realizesLevel E O).vchain_finset (a := ()) (b := ())
    (fun i => ⟨_, P.sys (gks I (seq i))⟩)
    (fun i _ Z => hopTerm I seq C i (P.reduction Z)) n fun i _ => ks_hop_sq I P seq C i

/-- **The simulation square** (BDEFKK Lemmas C.4 and C.5): from `P` over the game at the last
configuration down to `P` over the ideal game, at grade `0`. -/
theorem ks_sim_sq (I : KDInst N L SH SQ SA W A Hs Sec)
    (P : OProt τ E O (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec)) :
    (realizesLevel E O).Sq (a := ()) (b := ()) 0
      ⟨_, P.sys (gks I (cfgIdeal I))⟩ ⟨_, P.sys (gksIdeal I)⟩ :=
  (Realizes.ofOracleGame P _ _).mono fun _ _ => by
    simp only [KeyedGame.advantage, sim_accept_eq, absDiff_self, Pi.zero_apply, le_refl]

/-- **The second phase as pasted squares**: the squares of the second chain and the simulation
square paste to a square from `P` over `Gcore^Resalt` down to `P` over the ideal game, at
`tailBound` of the reduction. -/
theorem ks_tail_sq (I : KDInst N L SH SQ SA W A Hs Sec)
    (P : OProt τ E O (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec)) :
    (realizesLevel E O).Sq (a := ()) (b := ())
      (fun _ Z => tailBound I (P.reduction Z))
      ⟨_, P.sys (gks I (cfgResalt I))⟩ ⟨_, P.sys (gksIdeal I)⟩ :=
  (realizesLevel E O).mono
    ((realizesLevel E O).vcomp
      (ks_chain_sq I P (seqOf I.G (secondHops I) (cfgResalt I)) (namesOf I.G (secondHops I))
        (secondHops I).length)
      (ks_sim_sq I P))
    (fun ζ Z => by
      simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply, add_zero, tailBound, le_refl])

/-- **The square of Lemma D.4 of BDEFKK**: from `P` over `Gcore^D` down to `P` over the ideal
game, at the maximum over `i` of `tailBound` at the adversary `advI i` of the reduction. -/
theorem ks_resalt_sq (I : KDInst N L SH SQ SA W A Hs Sec)
    (P : OProt τ E O (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec)) :
    (realizesLevel E O).Sq (a := ()) (b := ())
      (fun _ Z => max (tailBound I (advI false (P.reduction Z)))
        (tailBound I (advI true (P.reduction Z))))
      ⟨_, P.sys (gks I (cfgD I))⟩ ⟨_, P.sys (gksIdeal I)⟩ :=
  (Realizes.ofOracleGame P _ _).mono fun _ _ =>
    (resalt_le I _).trans (max_le_max (tail_le I _) (tail_le I _))

/-- **The hop chain of the modular bound as pasted squares**: the squares of the first chain
paste to a square from `P` over the real game down to `P` over `Gcore^D`, and that square pastes
with the square of Lemma D.4 to the square from the real game down to the ideal game at
`ksBound` of the reduction. -/
theorem ks_chain_squares (I : KDInst N L SH SQ SA W A Hs Sec)
    (P : OProt τ E O (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec)) :
    (realizesLevel E O).Sq (a := ()) (b := ())
      (fun _ Z => ksBound I (P.reduction Z))
      ⟨_, P.sys (gks I (cfgReal I))⟩ ⟨_, P.sys (gksIdeal I)⟩ :=
  (realizesLevel E O).mono
    ((realizesLevel E O).vcomp
      (ks_chain_sq I P (seqOf I.G (firstHops I) (cfgReal I)) (namesOf I.G (firstHops I))
        (firstHops I).length)
      (ks_resalt_sq I P))
    (fun ζ Z => by
      simp only [Pi.add_apply, Finset.sum_apply, ksBound, le_refl])

end Graph

/-! ## TLS 1.3 -/

section TLS

variable {SH SQ SA W A Hs Sec : Type}
variable [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]
variable {τ E O ζ : Type}

/-- **Theorem C.1 of BDEFKK for TLS 1.3 at an environment**: for every protocol `P` over the
interface of the key schedule of TLS 1.3 and every environment `Z`, the advantage of `Z` between
the systems of `P` over the real and over the ideal game is at most `ksBound` at
`P.reduction Z`. -/
theorem tls_ks_modular_adv_sys (π : Par SH SQ SA W A Hs Sec)
    (P : OProt τ E O (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec))
    (Z : Env (Strat ζ E O) ζ) :
    adv (P.sys (gks (tlsInst π) (cfgReal (tlsInst π)))) (P.sys (gksIdeal (tlsInst π))) Z ≤
      ksBound (tlsInst π) (P.reduction Z) :=
  ks_modular_adv_sys (tlsInst π) P Z

/-- **A protocol over the key schedule of TLS 1.3 realizes the package of its output keys behind
the simulator** (composition lemma): `tls_ks_realizes_sim` in the context of the protocol `P`.
Ideal functionality: the oracle system of `outPkg (tlsInst π)`. Real world: `P` over the real
key-schedule game of TLS 1.3. Simulator: `ksSimulator (tlsInst π) P`. For every environment `Z`
the distance is at most `ksBound (tlsInst π) (P.reduction Z)`. -/
theorem tls_ks_realizes (π : Par SH SQ SA W A Hs Sec)
    (P : OProt τ E O (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec)) :
    RealizesSim (P.sys (gks (tlsInst π) (cfgReal (tlsInst π))))
      (OProt.oracle.sys (outPkg (tlsInst π))) (ksSimulator (tlsInst π) P)
      fun _ Z => ksBound (tlsInst π) (P.reduction Z) :=
  ks_realizes (tlsInst π) P

/-- **The hop chain of TLS 1.3 as pasted squares**: the three squares of the first chain and the
square of Lemma D.4, from `P` over the real game down to `P` over the ideal game. -/
theorem tls_ks_chain_squares (π : Par SH SQ SA W A Hs Sec)
    (P : OProt τ E O (HQ KSName String SH SQ W A Hs Sec) (HA KSName SH SA A Hs Sec)) :
    (realizesLevel E O).Sq (a := ()) (b := ())
      (fun _ Z => ksBound (tlsInst π) (P.reduction Z))
      ⟨_, P.sys (gks (tlsInst π) (cfgReal (tlsInst π)))⟩
      ⟨_, P.sys (gksIdeal (tlsInst π))⟩ :=
  ks_chain_squares (tlsInst π) P

end TLS

end CatCrypt.Crypto.KeySchedule

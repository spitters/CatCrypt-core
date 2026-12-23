/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCPad
public import CatCryptCore.Crypto.KeySchedule.UCSim

/-!
# The key schedule under a multi-call hybrid

The realization of the key schedule alone (`ks_realizes_sim`) transfers to the key schedule
under a multi-call hybrid `π` through the padded interface of `CatCryptCore.Crypto.UCPad`. The
padded oracle systems have the views of the protocol `OProt.pad` over the game: padding commutes
with the delayed draw of the key of the game (`OProt.view_pad_sys`, `OProt.view_pad_withSub`).
The padded realization is proved from the game bound `ks_realizes_sys` at `OProt.pad`.

## Main results

* `OProt.view_pad_sys`, `OProt.view_pad_withSub`: the views of padded oracle systems.
* `OProt.isQueryBound_pad_reduction`: the reduction of an environment against `OProt.pad` asks
  at most one query per round.
* `ks_realizes_sim_pad`: the real key schedule realizes the package of its output keys behind
  its simulator, at the padded interface.
* `ks_realizes_under`: the same under a multi-call hybrid.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.Messaging (OracleAdv.runSP OracleAdv.runSP_eq_liftPMF)
open CatCrypt.Crypto.CryptoVerifLogic (sampleFrom_ofPMF_eq_liftPMF)
open scoped ENNReal

namespace OProt

variable {υ ζ Q A Q' A' : Type}

/-- With the key fixed, the padded oracle system of a keyed game and the protocol `OProt.pad`
over the game have the same steps. -/
theorem pad_withKey_step (G : KeyedGame Q A) (k : G.Key) (t : Unit × G.State)
    (e : Option Q) :
    (((OProt.oracle (Q := Q) (A := A)).keyed G).withKey k).pad.step t e =
      (((OProt.pad (Q := Q) (A := A)).keyed G).withKey k).step t e := by
  rcases e with _ | q
  · simp only [Sys.pad, KeyedSys.withKey_step, OProt.keyed, OProt.plugStep, OProt.pad,
      OracleAdv.run_ret, sampleFrom_ofPMF_eq_liftPMF, ← liftPMF_pure, SPComp.pure_bind]
  · simp only [Sys.pad, KeyedSys.withKey_step, OProt.keyed, OProt.plugStep, OProt.pad,
      OProt.oracle, OracleAdv.run_ret, OracleAdv.run_query, sampleFrom_ofPMF_eq_liftPMF,
      SPComp.map, liftPMF_bind_pure]
    congr 1
    simp [← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind]

/-- **The view of the padded oracle system of a keyed game** is its view as the protocol
`OProt.pad` over the game: the key drawn at the first query is the key drawn at the first
activation. -/
theorem view_pad_sys (G : KeyedGame Q A) (Z : Strat ζ (Option Q) (Option A)) :
    view (OProt.oracle.sys G).pad Z = view (OProt.pad.sys G) Z := by
  have hD := (KeyedSys.delayedDraw_lazy (OProt.oracle.keyed G) G.keyDist
    (fun _ _ _ h => by simp [OProt.keyed] at h)).pad
  refine (hD.view_eq Z).trans ?_
  rw [OProt.sys, KeyedSys.view_lazy _ _ (fun _ _ _ h => by simp [OProt.keyed] at h)]
  congr 1
  funext k
  refine view_eq_of_stepMap _ _ id ?_ ?_ Z
  · rfl
  · intro t e
    exact (SPComp.map_id _).trans (pad_withKey_step G k t e)

/-- A program run with the oracle system of a keyed game with the key fixed is its run against the
oracle of the game, with the trivial state added. -/
theorem runSP_sysOracle_withKey {α : Type} (G : KeyedGame Q A) (k : G.Key) (B : OracleAdv Q A α)
    (s : G.State) :
    OracleAdv.runSP (sysOracle ((OProt.oracle.keyed G).withKey k)) B ((), s) =
      liftPMF ((OracleAdv.run (G.oracle k) B s).map (Prod.map id fun s' => ((), s'))) := by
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
  rw [OracleAdv.runSP_eq_liftPMF _ _ hO,
    OracleAdv.run_map_state (G.oracle k)
      (fun (s : Unit × G.State) d => (G.oracle k s.2 d).map (Prod.map id fun s' => ((), s')))
      (fun s' => ((), s')) (fun _ _ => rfl)]

/-- **The view of the padded protocol over the oracle system of a keyed game** is the view of
`OProt.pad` over the game seen through the protocol: the key drawn at the first query is the key
drawn at the first activation, and padding does not draw. -/
theorem view_pad_withSub (R : OProt υ Q A Q' A') (G : KeyedGame Q' A')
    (Z : Strat ζ (Option Q) (Option A)) :
    view (R.withSub (OProt.oracle.sys G)).pad Z = view (OProt.pad.sys (G.over R)) Z := by
  have hD := ((KeyedSys.delayedDraw_lazy (OProt.oracle.keyed G) G.keyDist
    (fun _ _ _ h => by simp [OProt.keyed] at h)).oprotWithSub R).pad
  refine (hD.view_eq Z).trans ?_
  rw [OProt.sys, KeyedSys.view_lazy _ _ (fun _ _ _ h => by simp [OProt.keyed] at h)]
  congr 1
  funext k
  refine view_eq_of_stepMap _ _ (fun x => ((), (x.1, x.2.2))) ?_ ?_ Z
  · rfl
  · rintro ⟨u, ⟨⟩, s⟩ e
    rcases e with _ | q
    · simp only [Sys.pad, SPComp.map, SPComp.pure_bind]
      simp only [KeyedSys.withKey, OProt.keyed, OProt.plugStep, OProt.pad,
        sampleFrom_ofPMF_eq_liftPMF, liftPMF_bind_pure]
      erw [OracleAdv.run_ret, PMF.pure_map, ← liftPMF_pure]
      rfl
    · have hrun := runSP_sysOracle_withKey G k (R.step u q) s
      simp only [Sys.pad, OProt.withSub, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, hrun,
        liftPMF_bind_pure]
      simp only [KeyedSys.withKey_step, OProt.keyed, OProt.plugStep, OProt.pad, KeyedGame.over,
        OracleAdv.run_query, OracleAdv.run_ret, sampleFrom_ofPMF_eq_liftPMF, liftPMF_bind_pure]
      congr 1
      simp [OracleAdv.simOracle, OProt.impl, OracleAdv.run_bind, ← PMF.bind_pure_comp,
        PMF.bind_bind, PMF.pure_bind]

/-- **Queries of the reduction against `OProt.pad`**: at most one query per round. -/
theorem isQueryBound_pad_reduction (Z : Env (Strat ζ (Option Q) (Option A)) ζ) :
    ((OProt.pad (Q := Q) (A := A)).reduction Z).IsQueryBound Z.input.rounds := by
  have h := isQueryBound_reduce (OProt.pad (Q := Q) (A := A)) Z.input Z.dist (m := 1)
    (fun _ e => by cases e <;> simp [OProt.pad, OracleAdv.IsQueryBound]) Z.input.rounds Z.input.init
    () Z.heap
  rwa [Nat.mul_one] at h

end OProt

end CatCrypt.Crypto.UCTransparent

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete
open scoped ENNReal

section Graph

variable {N L SH SQ SA W A Hs Sec σ E O : Type}
variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N]

/-- **The key schedule realizes the package of its output keys behind its simulator, at the padded
interface.** The padded oracle system of the real key-schedule game realizes the padded
`ksSim I` over the padded oracle system of `outPkg I`, with bound `ksBound` at the reduction of
the environment against `OProt.pad`. It is proved from the game bound `ks_realizes_sys` at
`OProt.pad`. -/
theorem ks_realizes_sim_pad (I : KDInst N L SH SQ SA W A Hs Sec) :
    Realizes (OProt.oracle.sys (gks I (cfgReal I))).pad
      ((ksSim I).withSub (OProt.oracle.sys (outPkg I))).pad
      fun _ Z => ksBound I (OProt.pad.reduction Z) := by
  intro ζ
  have hl : (view (OProt.oracle.sys (gks I (cfgReal I))).pad :
      Strat ζ _ _ → SPComp ζ) = view (OProt.pad.sys (gks I (cfgReal I))) :=
    funext fun Z => OProt.view_pad_sys _ Z
  have hr : (view ((ksSim I).withSub (OProt.oracle.sys (outPkg I))).pad :
      Strat ζ _ _ → SPComp ζ) = view (OProt.pad.sys (gksIdeal I)) :=
    funext fun Z => OProt.view_pad_withSub (ksSim I) (outPkg I) Z
  rw [hl, hr]
  exact ks_realizes_sys I OProt.pad ζ

/-- **The key schedule under a multi-call hybrid.** A multi-call hybrid `π` over the interface of
the key schedule, running with the real key-schedule game, realizes `π` running with the package
of the output keys behind `ksSim I`. The bound is `ksBound` at the reduction of the reduced
environment of the padded protocol, which asks the queries of `π` and no others. -/
theorem ks_realizes_under (I : KDInst N L SH SQ SA W A Hs Sec)
    (π : MultiHybrid σ E O (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec))
    (a₀ : HA N SH SA A Hs Sec) :
    Realizes (π.withSub (OProt.oracle.sys (gks I (cfgReal I))))
      (π.withSub ((ksSim I).withSub (OProt.oracle.sys (outPkg I))))
      fun _ Z => ksBound I (OProt.pad.reduction ((π.pad a₀).reduceEnv none Z)) :=
  (π.realizes_withSub_pad a₀ (ks_realizes_sim_pad I)).mono fun _ _ => le_rfl

end Graph

end CatCrypt.Crypto.KeySchedule

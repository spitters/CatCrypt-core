/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Erase
public import CatCryptCore.GameLang.Pass.MapBody

/-!
# Realization from a simulation of the calls, on an invariant over configurations

The generic realization lemmas of the game language (`Pkg.realizes_mapBody` in core
`Pass/Exact.lean`, `Pkg.realizes_gameE` in core `Pass/Erase.lean`) take an invariant over the
states of the denotation (`DenSt`), kept by every call of the denotation. The denotation lets an
instance run again, so such an invariant cannot say that the arrays an instance defines are
undefined before its call, nor that the facts over array reads of the available sites hold
(`Pkg.DenArrInv`, core `WF.lean`). The system of a game consumes instances (`CvConf.used`,
`CvGame.blocked`), and `CvGame.realizes_of_map_conf` hands its premises a configuration and the
fact that the call is not blocked. The forms here take an invariant over configurations and
need it kept only by unblocked calls, in the form of `Pkg.confInv_step` (`GameLang/ConfInv.lean`).

## Main results

* `Pkg.realizes_gameE_conf` — a game erasing variables at the end of each call and the game with
  its bodies mapped realize each other at distance `0` from a simulation of the call programs on
  an invariant over configurations; its form without erasure, `Pkg.realizes_mapBody_conf`, is in
  core `Pass/Exact.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {I : CvIface}

section Realize

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Realization between erased games, on configurations.** The game erasing `XL` and the game
with its bodies mapped by `T` erasing `XR` realize each other with bound `0` when, on the
configurations of an invariant kept by the unblocked calls of the first, the call programs of
the two games at an unblocked call are simulated from a memory and its image under `F`, the
first erasing `XL` before `F` and the second erasing `XR`; the guards hold equally at a memory
and its image; and `F` keeps the initial memory. -/
theorem Pkg.realizes_gameE_conf (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (XL XR : List Var)
    (F : Mem S → Mem S) (Inv : CvConf (G.gameE ρ enc XL) → Prop)
    (h0 : Inv (G.gameE ρ enc XL).sys.init) (hF0 : F G.initMem = G.initMem)
    (hnone : ∀ c, Inv c → F (c.st.1.mem.erase XL) = (F c.st.1.mem).erase XR)
    (hguard : ∀ c, Inv c → ∀ o ĩ vs,
      G.guardOk ρ (F c.st.1.mem) c.st.1.avail o ĩ vs = G.guardOk ρ c.st.1.mem c.st.1.avail o ĩ vs)
    (hkeep : ∀ c (a : CvCall I), Inv c → (G.gameE ρ enc XL).blocked c a = false →
      ∀ r ∈ ((OracleAdv.run (noOracle Unit) ((G.denE ρ enc XL).body c.st.1 a.1 a.2.1 a.2.2)
        c.st.2).map fun x => ((x.1.1, x.2), x.1.2)).support,
      Inv ((G.gameE ρ enc XL).ans c a r).1)
    (hstep : ∀ c (a : CvCall I) ι xs b, Inv c → (G.gameE ρ enc XL).blocked c a = false →
      G.inst? ρ c.st.1.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b) →
      Sim ρ (fun m => F (m.erase XL)) (Mem.erase XR)
        (G.callProg ρ c.st.1.started ι xs (enc.arg a.1 a.2.2) b)
        (G.callProg ρ c.st.1.started ι xs (enc.arg a.1 a.2.2) (T b)) (c.st.1.mem, [])
        (F c.st.1.mem, [])) :
    Realizes (G.gameE ρ enc XL).sys ((G.mapBody T).gameE ρ enc XR).sys fun _ _ => 0 := by
  refine CvGame.realizes_of_map_conf Inv
    (fun s => (({ s.1 with mem := F s.1.mem } : DenSt S), s.2)) h0 ?_ ?_ ?_ ?_ ?_
  · change (({ G.initSt with mem := F G.initMem } : DenSt S), ()) = ((G.mapBody T).initSt, ())
    rw [hF0]
    rfl
  · intro c o i _
    change ((G.mapBody T).inst? ρ c.st.1.avail o (enc.idx o i)).isSome =
      (G.inst? ρ c.st.1.avail o (enc.idx o i)).isSome
    rw [Pkg.inst?_mapBody, Option.isSome_map]
  · exact hkeep
  · rintro ⟨⟨st, ⟨⟩⟩, used, log, stopped⟩ ⟨o, i, a⟩ hc hb
    change PMF.map _ (PMF.map _ (OracleAdv.run _ ((G.denE ρ enc XL).body st o i a) ())) =
      PMF.map _ (OracleAdv.run _ (((G.mapBody T).denE ρ enc XR).body
        { st with mem := F st.mem } o i a) ())
    refine (congrArg (PMF.map _) (congrArg (PMF.map _)
      (Pkg.run_denE_body ρ enc XL G st o i a))).trans ?_
    refine Eq.trans ?_ (congrArg (PMF.map _)
      (Pkg.run_denE_body ρ enc XR (G.mapBody T) { st with mem := F st.mem } o i a)).symm
    refine ((congrArg (PMF.map _) (PMF.map_comp _ _ _)).trans (PMF.map_comp _ _ _)).trans
      (Eq.trans ?_ (PMF.map_comp _ _ _).symm)
    exact Pkg.den_body_mapBody ρ enc G T F (fun m => F (m.erase XL)) (Mem.erase XR) st o i a
      (hnone _ hc) fun ι xs b hi => hstep _ ⟨o, i, a⟩ ι xs b hc hb hi
  · intro c o i a hc
    change (G.mapBody T).guardOk ρ (F c.st.1.mem) c.st.1.avail o (enc.idx o i) (enc.arg o a) =
      G.guardOk ρ c.st.1.mem c.st.1.avail o (enc.idx o i) (enc.arg o a)
    rw [Pkg.guardOk_mapBody, hguard _ hc]

end Realize

end CatCrypt.GameLang

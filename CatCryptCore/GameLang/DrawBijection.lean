/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.QuantumHybrid
public import CatCryptCore.GameLang.Pass.DrawBijTSwap

/-!
# Change of variables in a draw, against quantum adversaries

The classical pass `drawBij` with `drawBij_sound` is in `CatCryptCore.GameLang.Pass.DrawBij`, and
its instance at the T transform (`tSwapPerm`, `drawBij_tSwap_sound`) in
`CatCryptCore.GameLang.Pass.DrawBijTSwap`.

Against quantum adversary packages, a body map simulated under a memory map on an invariant gives
equal games (`Pkg.toQGame_play_mapBody_mem`), the form of `Pkg.toQGame_play_mapBody_lower` with a
memory map, and the pass gives equal games against every quantum adversary package
(`drawBij_quantum`).

## Main definitions

* `mapMemConf` — a configuration of the protocol of a game with its memory mapped.

## Main results

* `prot_step_run_mapBody_mem`, `Pkg.toQGame_play_mapBody_mem` — body maps simulated under a
  memory map against quantum adversaries.
* `drawBij_quantum` — the pass against quantum adversaries.
* `drawBij_tSwap_quantum` — the instance at the T transform against quantum adversaries.

## References

* [Hofheinz, Hövelmanns, Kiltz, A Modular Analysis of the Fujisaki–Okamoto Transformation,
  TCC 2017], §4.1, Theorem 4.4

Search words: GameLang, change of variables, bijection, T transform, quantum adversary,
memory map.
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

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Body maps simulated under a memory map against quantum adversaries -/

section Quantum

variable {D : ℕ} (ρ : ParamVal) (enc : ExportEnc S I)

/-- The configuration of the protocol of a game as a configuration of the protocol of the game
with its bodies mapped by `T`, with its memory mapped by `F`. -/
def mapMemConf (G : Game S I) (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S))
    (F : Mem S → Mem S) (c : CvConf (G.den ρ enc).skel) : CvConf ((G.mapBody T).den ρ enc).skel :=
  ⟨{ c.st with mem := F c.st.mem }, c.used, c.log, c.stopped⟩

/-- **The protocol of a game with its bodies mapped** has the probability mass function of the
protocol of the game, up to the memory map `F`, at a configuration where the guards hold equally
at the memory and its image and the call programs are simulated under `F`. -/
theorem prot_step_run_mapBody_mem (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (F : Mem S → Mem S)
    (c : CvConf (G.den ρ enc).skel) (a : CvCall I)
    (hguard : ∀ o ĩ vs,
      G.guardOk ρ (F c.st.mem) c.st.avail o ĩ vs = G.guardOk ρ c.st.mem c.st.avail o ĩ vs)
    (hstep : ∀ ι xs b, G.inst? ρ c.st.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b) →
      Sim ρ F id (G.callProg ρ c.st.started ι xs (enc.arg a.1 a.2.2) b)
        (G.callProg ρ c.st.started ι xs (enc.arg a.1 a.2.2) (T b)) (c.st.mem, [])
        (F c.st.mem, [])) :
    (OracleAdv.run (noOracle Unit) (((G.mapBody T).den ρ enc).prot.step
        (mapMemConf ρ enc G T F c) a) ()).map Prod.fst =
      (OracleAdv.run (noOracle Unit) ((G.den ρ enc).prot.step c a) ()).map
        fun x => (mapMemConf ρ enc G T F x.1.1, x.1.2) := by
  have havail : ((G.mapBody T).den ρ enc).avail { c.st with mem := F c.st.mem } a.1 a.2.1 =
      (G.den ρ enc).avail c.st a.1 a.2.1 := by
    change ((G.mapBody T).inst? ρ c.st.avail a.1 (enc.idx a.1 a.2.1)).isSome =
      (G.inst? ρ c.st.avail a.1 (enc.idx a.1 a.2.1)).isSome
    rw [Pkg.inst?_mapBody, Option.isSome_map]
  have hacc : ((G.mapBody T).den ρ enc).acc { c.st with mem := F c.st.mem } a.1 a.2.1 a.2.2 =
      (G.den ρ enc).acc c.st a.1 a.2.1 a.2.2 := by
    change (G.mapBody T).guardOk ρ (F c.st.mem) c.st.avail a.1 (enc.idx a.1 a.2.1)
        (enc.arg a.1 a.2.2) =
      G.guardOk ρ c.st.mem c.st.avail a.1 (enc.idx a.1 a.2.1) (enc.arg a.1 a.2.2)
    rw [Pkg.guardOk_mapBody, hguard]
  have hb : ((G.mapBody T).den ρ enc).skel.blocked (mapMemConf ρ enc G T F c) a =
      (G.den ρ enc).skel.blocked c a := by
    change (c.stopped || c.used a.1 a.2.1 ||
        !((G.mapBody T).den ρ enc).avail { c.st with mem := F c.st.mem } a.1 a.2.1 ||
        !((G.mapBody T).den ρ enc).acc { c.st with mem := F c.st.mem } a.1 a.2.1 a.2.2) =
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
    have hd := Pkg.den_body_mapBody ρ enc G T F F id c.st a.1 a.2.1 a.2.2 rfl hstep
    have hk := congrArg (PMF.map fun z =>
      ((G.mapBody T).den ρ enc).skel.ans (mapMemConf ρ enc G T F c) a (z.1.1, z.2)) hd
    rw [PMF.map_comp, PMF.map_comp] at hk
    exact hk.symm

/-- **A body map simulated under a memory map on an invariant, against quantum adversaries.** A
game and the game with its bodies mapped by `T` have the same game against every quantum
adversary package when `F` keeps the initial memory and, on the states of an invariant kept by
the calls, the guards hold equally at a memory and its image under `F` and the call programs are
simulated under `F` (the hypotheses of `Pkg.indist_mapBody`). -/
theorem Pkg.toQGame_play_mapBody_mem (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (F : Mem S → Mem S)
    (Inv : DenSt S → Prop) (h0 : Inv G.initSt) (hF0 : F G.initMem = G.initMem)
    (hguard : ∀ st, Inv st → ∀ o ĩ vs,
      G.guardOk ρ (F st.mem) st.avail o ĩ vs = G.guardOk ρ st.mem st.avail o ĩ vs)
    (hkeep : ∀ st o i a r, Inv st → ((G.den ρ enc).body st o i a).Returns r → Inv r.1)
    (hstep : ∀ (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b, Inv st →
      G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      Sim ρ F id (G.callProg ρ st.started ι xs (enc.arg o a) b)
        (G.callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, []) (F st.mem, []))
    {hon : Type} (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon))
    (x : hon) :
    (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x =
      (Ad.link ((G.mapBody T).toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x :=
  protQPkg_play_eq_of_run_on (G.den ρ enc).prot ((G.mapBody T).den ρ enc).prot
    (mapMemConf ρ enc G T F) (fun c => Inv c.st) h0
    (by
      unfold mapMemConf
      rw [show (G.den ρ enc).prot.init.st.mem = G.initMem from rfl, hF0]
      rfl)
    (fun c a x hc hx => prot_returns_keep ρ enc G Inv hkeep c a x hc hx) (noOracle Unit)
    (fun c a hc => prot_step_run_mapBody_mem ρ enc G T F c a (hguard c.st hc)
      fun ι xs b hi => hstep c.st a.1 a.2.1 a.2.2 ι xs b hc hi)
    _ Ad x

variable {x : Var} {t : S.Ty} {f : S.Fn} {e : Equiv.Perm (S.Car t)}
  (he : (S.dist t).map e = S.dist t)
  (hf : ∀ v, S.interp f [v] = permVal t e v) (hd : permVal t e S.dfltVal = S.dfltVal)

include he hf hd in
/-- **The change of variables against quantum adversaries.** A game and the game
`drawBij x t f` returns have the same game against every quantum adversary package. -/
theorem drawBij_quantum {G G' : Game S I} (h : drawBij x t f G = some G') {hon : Type}
    (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) (y : hon) :
    (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play y =
      (Ad.link (G'.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play y := by
  simp only [drawBij, Bool.and_eq_true] at h
  split_ifs at h with hc
  cases h
  exact Pkg.toQGame_play_mapBody_mem ρ enc G _ (mapArr x (permVal t e.symm)) (fun _ => True)
    trivial (mapArr_initMem _ G) (fun st _ o ĩ vs => drawBij_guardOk ρ _ G hc.2 st o ĩ vs)
    (fun _ _ _ _ _ _ _ => trivial)
    (fun st o i a ι xs b _ hi => drawBij_callProg ρ he hf hd G hc.1 hc.2 st o _ _ ι xs b hi) Ad y

end Quantum

/-! ## The change of variables of the T transform -/

section TTransform

variable {m n : ℕ} {R : Type} (eR : R ≃ Fin n) (xs : Fin m)
  {t : S.Ty} (c : S.Car t ≃ R × (Fin m → Fin n))
  (ρ : ParamVal) (enc : ExportEnc S I) {x : Var} {f : S.Fn}

/-- **The change of variables of the T transform in GameLang, against quantum adversaries.** -/
theorem drawBij_tSwap_quantum {D : ℕ} [Fintype (S.Car t)] [Nonempty (S.Car t)]
    (hdist : S.dist t = PMF.uniformFintype (S.Car t))
    (hf : ∀ v, S.interp f [v] = permVal t (tSwapPerm eR xs c) v)
    (hd : permVal t (tSwapPerm eR xs c) S.dfltVal = S.dfltVal)
    {G G' : Game S I} (h : drawBij x t f G = some G') {hon : Type}
    (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) (y : hon) :
    (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play y =
      (Ad.link (G'.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play y :=
  drawBij_quantum ρ enc (by rw [hdist]; exact tSwapPerm_map_uniform eR xs c) hf hd h Ad y

end TTransform

end CatCrypt.GameLang

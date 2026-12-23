/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.WRPUpToStep
public import CatCryptCore.Refinement.WRPGradedLevelHom
public import CatCryptCore.GameLang.QuantumHybrid

/-!
# Passes of the game language against quantum adversaries through a map of levels

The level of quantum games `qGameLevel d hon` has the game families `hon → CPComp d Bool` as
programs and `QGameAdvBound G G' ε` as the square of grade `ε`; its laws are the identity bound,
monotonicity in `ε` and `qGameAdvBound_trans`. It is registered with `@[graded_level]`, so that
`wrp_upto_vcomp`, `wrp_steps_upto` and `wrp_hybrid_upto` apply at a goal `QGameAdvBound G G' ε`.

A simulation of protocols on an invariant (`ProtSimOn`) is a state map, sending the initial state
to the initial state, that commutes with the probability mass functions of the activations at the
states of an invariant kept by the activations. It is the hypothesis under which the embedded
protocols `protQPkg` have equal games against every quantum adversary package
(`ProtSimOn.play_eq`). Simulations on invariants paste vertically (`ProtSimOn.trans`). The level
`gameSimLevel S I ρ enc` has the games of the game language as programs and the simulation of
their protocols as the square at every grade. The map of graded levels `gameSimToQGame ρ enc Ad`
(core `Refinement/WRPGradedLevelHom.lean`) sends a game to the games of the quantum adversary
package `Ad` against the embedded game, and a square of simulations to an advantage bound of the
same grade, so that a pass proved by a simulation has its quantum bound as an image.

## Main definitions

* `ProtSimOn O₀ P P₂`: a simulation of protocols on an invariant.
* `qGameLevel d hon`: the level of quantum games.
* `gameSimLevel S I ρ enc`: the level of simulations of games.
* `gameSimToQGame ρ enc Ad`: the map of graded levels from `gameSimLevel` to `qGameLevel`.

## Main results

* `ProtSimOn.refl`, `ProtSimOn.trans`: identity and vertical pasting of simulations.
* `ProtSimOn.play_eq`: a simulation of protocols without queries gives equal games of the
  embedded packages against every quantum adversary package.
* `gameSimLevel_sq_toQGame`: a square of `gameSimLevel` is a square of `qGameLevel` between the
  games of a quantum adversary package against the embedded games, at the same grade.
* `swap_simSq`, `mapBody_lower_simSq`: the passes `swap` and the body maps with equal lowerings
  on an invariant give squares of `gameSimLevel`.
* `swap_qGameAdvBound`, `Examples.toQGame_qGameAdvBound_mapBody_lower`: their quantum bounds as
  images of those squares.

## Search words

quantum game, advantage bound, graded level, map of levels, simulation, invariant, quantum
adversary, embedding, game hop, hybrid argument, pass soundness, GameLang
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.GameLang

open CatCrypt.Prob CatCrypt.Crypto CatCrypt.Quantum
open CatCrypt.Quantum.QuantumPackage CatCrypt.Quantum.QuantumPackage.QProg
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCMonad.CPCompUC CatCrypt.Refinement.WRPGradedLevel
open scoped ENNReal ComplexOrder

variable {D : ℕ}

/-! ## The level of quantum games -/

/-- **The level of quantum games**: a program is a family `hon → CPComp d Bool` of games, and
the square of grade `ε` from `G` down to `G'` is `QGameAdvBound G G' ε`. -/
def qGameLevel (d : ℕ) (hon : Type) :
    GradedLevel (fun _ _ : Unit => hon → CPComp d Bool) ℝ≥0∞ :=
  ⟨fun e G G' => QGameAdvBound G G' e,
    fun _ => ⟨fun _ _ => (CatCrypt.Quantum.absDiff_self _).le⟩,
    fun h hle => ⟨fun x ρ => (h.bound x ρ).trans hle⟩,
    fun h₁ h₂ => QGameHops.qGameAdvBound_trans h₁ h₂⟩

attribute [graded_level] qGameLevel

/-! ## Simulations of protocols on an invariant -/

section ProtSim

variable {τ τ₂ τ₃ E O Q A : Type}

/-- **A simulation of protocols on an invariant**: a state map `φ` sending the initial state of
`P` to the initial state of `P₂`, and an invariant `Inv` of the initial state of `P`, kept by the
activations of `P` (on the support of their probability mass functions), such that at the states
of `Inv` the probability mass function of the activation of `P₂` at `φ t` is the image under `φ`
of the probability mass function of the activation of `P` at `t`. -/
def ProtSimOn (O₀ : Unit → Q → PMF (A × Unit)) (P : OProt τ E O Q A) (P₂ : OProt τ₂ E O Q A) :
    Prop :=
  ∃ (φ : τ → τ₂) (Inv : τ → Prop), Inv P.init ∧ φ P.init = P₂.init ∧
    (∀ t e x, Inv t → x ∈ (OracleAdv.run O₀ (P.step t e) ()).support → Inv x.1.1) ∧
    ∀ t e, Inv t → (OracleAdv.run O₀ (P₂.step (φ t) e) ()).map Prod.fst =
      (OracleAdv.run O₀ (P.step t e) ()).map fun x => (φ x.1.1, x.1.2)

variable {O₀ : Unit → Q → PMF (A × Unit)}

/-- **A protocol simulates itself** along the identity. -/
theorem ProtSimOn.refl (P : OProt τ E O Q A) : ProtSimOn O₀ P P :=
  ⟨fun t => t, fun _ => True, trivial, rfl, fun _ _ _ _ _ => trivial, fun _ _ _ => rfl⟩

/-- **Simulations on invariants compose**: along the composite of the state maps, on the states
of the first invariant whose image satisfies the second. -/
theorem ProtSimOn.trans {P₁ : OProt τ E O Q A} {P₂ : OProt τ₂ E O Q A} {P₃ : OProt τ₃ E O Q A}
    (h₁ : ProtSimOn O₀ P₁ P₂) (h₂ : ProtSimOn O₀ P₂ P₃) : ProtSimOn O₀ P₁ P₃ := by
  obtain ⟨φ₁, I₁, h0₁, hφ₁, hk₁, hs₁⟩ := h₁
  obtain ⟨φ₂, I₂, h0₂, hφ₂, hk₂, hs₂⟩ := h₂
  have hk₁₂ : ∀ t e x, I₁ t → I₂ (φ₁ t) →
      x ∈ (OracleAdv.run O₀ (P₁.step t e) ()).support → I₂ (φ₁ x.1.1) := by
    intro t e x ht ht' hx
    have hm : (φ₁ x.1.1, x.1.2) ∈
        ((OracleAdv.run O₀ (P₂.step (φ₁ t) e) ()).map Prod.fst).support := by
      rw [hs₁ t e ht, PMF.support_map]
      exact ⟨x, hx, rfl⟩
    rw [PMF.support_map] at hm
    obtain ⟨y, hy, hyx⟩ := hm
    have hI := hk₂ _ e y ht' hy
    rw [hyx] at hI
    exact hI
  refine ⟨fun t => φ₂ (φ₁ t), fun t => I₁ t ∧ I₂ (φ₁ t), ⟨h0₁, by rw [hφ₁]; exact h0₂⟩,
    (congrArg φ₂ hφ₁).trans hφ₂, fun t e x ht hx => ⟨hk₁ t e x ht.1 hx, hk₁₂ t e x ht.1 ht.2 hx⟩,
    fun t e ht => ?_⟩
  rw [hs₂ _ e ht.2]
  have hc : (fun x : (τ₂ × O) × Unit => (φ₂ x.1.1, x.1.2)) =
      (fun p : τ₂ × O => (φ₂ p.1, p.2)) ∘ Prod.fst := rfl
  rw [hc, ← PMF.map_comp, hs₁ t e ht.1, PMF.map_comp]
  rfl

/-- **The probability mass functions of a restriction** are those of the protocol, when the
activations keep the invariant on the support of their probability mass functions. -/
theorem protRestrict_run_of_support (P : OProt τ E O Q A) (Inv : τ → Prop) (h0 : Inv P.init)
    (hkeep : ∀ t e x, Inv t → x ∈ (OracleAdv.run O₀ (P.step t e) ()).support → Inv x.1.1)
    (t : {t // Inv t}) (e : E) {β : Type} (F : τ × O → β) :
    (OracleAdv.run O₀ ((protRestrict P Inv h0).step t e) ()).map (fun x => F (x.1.1.1, x.1.2)) =
      (OracleAdv.run O₀ (P.step t.1 e) ()).map fun x => F x.1 := by
  change (OracleAdv.run O₀ ((P.step t.1 e).bind _) ()).map _ = _
  rw [run_bind_ret, PMF.map_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine pmf_bind_congr_on_support _ fun x hx => ?_
  simp only [Function.comp_apply, clampInv_val Inv _ _ (hkeep t.1 e x t.2 hx)]

/-- **Transfer at distance `0` from a simulation on an invariant.** For protocols whose programs
make no query, every quantum adversary package has the same game against the embedded `P` and
the embedded `P₂`. -/
theorem ProtSimOn.play_eq [IsEmpty Q] {P : OProt τ E O Q A} {P₂ : OProt τ₂ E O Q A}
    (h : ProtSimOn O₀ P P₂) (g : Q → QProg D (coinRegs D) QIface.empty A) {hon : Type}
    (Ad : QPkg D (QIface.oneShot E O) (QIface.main hon)) (x : hon) :
    (Ad.link (protQPkg P QIface.empty g) (regsDisjoint_coinRegs_right _)).play x =
      (Ad.link (protQPkg P₂ QIface.empty g) (regsDisjoint_coinRegs_right _)).play x := by
  obtain ⟨φ, Inv, h0, hφ0, hkeep, hstep⟩ := h
  rw [← play_link_eq_of_simulates Ad (protQPkg (protRestrict P Inv h0) QIface.empty g) _ _ rfl
      (protQPkg_simulates_of_run _ _ _ O₀
        (fun t e => (protRestrict_run_of_support P Inv h0 hkeep t e id).symm) _ g emptyImpl)
      (regsDisjoint_coinRegs_right _) (regsDisjoint_coinRegs_right _) x]
  exact play_link_eq_of_simulates Ad _ _ _ (Prod.ext hφ0 rfl)
    (protQPkg_simulates_of_run _ _ _ O₀
      (fun t e => (hstep t.1 e t.2).trans
        (protRestrict_run_of_support P Inv h0 hkeep t e fun y => (φ y.1, y.2)).symm)
      _ g emptyImpl)
    (regsDisjoint_coinRegs_right _) (regsDisjoint_coinRegs_right _) x

end ProtSim

/-! ## The level of simulations of games and its map to quantum games -/

section Games

variable {S : CvSig} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)

/-- **The level of simulations of games**: a program is a game, and the square of every grade
from `G` down to `G'` is a simulation on an invariant of the protocol of `G` by the protocol of
`G'`, over the oracle without queries. -/
def gameSimLevel (S : CvSig) (I : CvIface) (ρ : ParamVal) (enc : ExportEnc S I) :
    GradedLevel (fun _ _ : Unit => Game S I) ℝ≥0∞ where
  Sq _ G G' := ProtSimOn (noOracle Unit) (G.den ρ enc).prot (G'.den ρ enc).prot
  id := fun _ => ProtSimOn.refl _
  mono h _ := h
  vcomp h₁ h₂ := h₁.trans h₂

/-- **A square of simulations is a square of quantum games**: the games of a quantum adversary
package against the embedded games have advantage at most the grade of the square. -/
theorem gameSimLevel_sq_toQGame {G G' : Game S I} {ε : ℝ≥0∞}
    (h : (gameSimLevel S I ρ enc).Sq (a := ()) (b := ()) ε G G') {hon : Type}
    (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) :
    (qGameLevel D hon).Sq (a := ()) (b := ()) ε
      (fun x => (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x)
      (fun x => (Ad.link (G'.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x) :=
  QGameAdvBound.mk fun x σ => by
    have e : (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x =
        (Ad.link (G'.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x :=
      ProtSimOn.play_eq h _ Ad x
    rw [e, CatCrypt.Quantum.absDiff_self]
    exact zero_le

/-- **`swap` is a square of simulations** of grade `0`. -/
theorem swap_simSq {G G' : Game S I} (p : Path) (h : swap p G = some G') :
    (gameSimLevel S I ρ enc).Sq (a := ()) (b := ()) 0 G G' := by
  unfold swap at h
  split_ifs at h
  cases h
  exact ⟨mapBodyConf ρ enc G _, fun _ => True, trivial, rfl, fun _ _ _ _ _ => trivial,
    fun c a _ => prot_step_run_mapBody ρ enc G _ (fun _ _ _ _ ι _ b _ =>
      sim_bind_same ρ _ (fun _ _ => sim_write ((Body.leq_swapAt p b ι).sim _)) _) c a⟩

/-- **Body maps with equal lowerings on an invariant are squares of simulations** of grade `0`
(the hypotheses of `Pkg.indist_mapBody_lower`). -/
theorem mapBody_lower_simSq (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S))
    (Inv : DenSt S → Prop) (h0 : Inv G.initSt)
    (hkeep : ∀ st o i a r, Inv st → ((G.den ρ enc).body st o i a).Returns r → Inv r.1)
    (hlow : ∀ (st : DenSt S) (o : I.Orc) ĩ ι xs b, Inv st →
      G.inst? ρ st.avail o ĩ = some (ι, xs, b) → (T b).lower ρ ι = b.lower ρ ι) :
    (gameSimLevel S I ρ enc).Sq (a := ()) (b := ()) 0 G (G.mapBody T) :=
  ⟨mapBodyConf ρ enc G T, fun c => Inv c.st, h0, rfl,
    fun c a x hc hx => prot_returns_keep ρ enc G Inv hkeep c a x.1 hc
      (OracleAdv.returns_of_mem_support_run _ _ _ _ hx),
    fun c a hc => prot_step_run_mapBody_at ρ enc G T c a fun ι xs b hi => by
      refine sim_bind_same ρ _ (fun _ s => sim_write ?_) _
      rw [hlow c.st a.1 _ ι xs b hc hi]
      rfl⟩

/-- **The map from simulations of games to quantum games** at a quantum adversary package `Ad`:
a game is sent to the family of games of `Ad` against the embedded game, grades are kept, and a
square of simulations is sent to the advantage bound `gameSimLevel_sq_toQGame`. -/
def gameSimToQGame {hon : Type}
    (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) :
    GradedLevel.Hom (gameSimLevel S I ρ enc) (qGameLevel D hon) where
  obj _ := ()
  map G := fun x => (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x
  grade e := e
  grade_mono := monotone_id
  sq h := gameSimLevel_sq_toQGame ρ enc h Ad

/-- **`swap` against quantum adversaries, as an advantage bound**: the image under
`gameSimToQGame` of the square of simulations of `swap`. -/
theorem swap_qGameAdvBound {G G' : Game S I} (p : Path) (h : swap p G = some G') {hon : Type}
    (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) :
    QGameAdvBound (fun x => (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x)
      (fun x => (Ad.link (G'.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x) 0 :=
  (gameSimToQGame ρ enc Ad).sq (swap_simSq ρ enc p h)

end Games

/-! ## Examples -/

namespace Examples

variable {S : CvSig} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)

/-- `Pkg.toQGame_qGameAdvBound_mapBody_lower` as the image of the square of simulations
`mapBody_lower_simSq`. -/
theorem toQGame_qGameAdvBound_mapBody_lower (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S))
    (Inv : DenSt S → Prop) (h0 : Inv G.initSt)
    (hkeep : ∀ st o i a r, Inv st → ((G.den ρ enc).body st o i a).Returns r → Inv r.1)
    (hlow : ∀ (st : DenSt S) (o : I.Orc) ĩ ι xs b, Inv st →
      G.inst? ρ st.avail o ĩ = some (ι, xs, b) → (T b).lower ρ ι = b.lower ρ ι)
    {hon : Type} (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) :
    QGameAdvBound (fun x => (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x)
      (fun x => (Ad.link ((G.mapBody T).toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x)
      0 :=
  (gameSimToQGame ρ enc Ad).sq (mapBody_lower_simSq ρ enc G T Inv h0 hkeep hlow)

/-- Two quantum hops chained by `wrp_hybrid_upto` over `qGameLevel`. -/
theorem qGame_hybrid_two {d : ℕ} {hon : Type} (F M H : hon → CPComp d Bool) {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : QGameAdvBound F M ε₁) (h₂ : QGameAdvBound M H ε₂) :
    QGameAdvBound F H (ε₁ + ε₂) := by
  wrp_hybrid_upto [M]

/-- A `swap` followed by a body map with equal lowerings, against a quantum adversary package:
the two images chained by `wrp_hybrid_upto` over `qGameLevel`. -/
theorem swap_then_mapBody_lower {G G' : Game S I} (p : Path) (h : swap p G = some G')
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S))
    (Inv : DenSt S → Prop) (h0 : Inv G'.initSt)
    (hkeep : ∀ st o i a r, Inv st → ((G'.den ρ enc).body st o i a).Returns r → Inv r.1)
    (hlow : ∀ (st : DenSt S) (o : I.Orc) ĩ ι xs b, Inv st →
      G'.inst? ρ st.avail o ĩ = some (ι, xs, b) → (T b).lower ρ ι = b.lower ρ ι)
    {hon : Type} (Ad : QPkg D (QIface.oneShot (CvCall I) (CvOut I)) (QIface.main hon)) :
    QGameAdvBound (fun x => (Ad.link (G.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x)
      (fun x => (Ad.link ((G'.mapBody T).toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x)
      0 := by
  have h₁ := swap_qGameAdvBound ρ enc p h Ad
  have h₂ := toQGame_qGameAdvBound_mapBody_lower ρ enc G' T Inv h0 hkeep hlow Ad
  wrp_hybrid_upto [fun x => (Ad.link (G'.toQGame ρ enc) (regsDisjoint_coinRegs_right _)).play x]

end Examples

end CatCrypt.GameLang

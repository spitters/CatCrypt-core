/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.ForMathlib.CategoryTheory.KleisliPMFMarkov
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import CatCryptCore.Crypto.CoParaSecEmul

/-!
# Secure emulation over the Kleisli category of `PMF` with the product

The Kleisli category of `PMF` with the product as tensor has the one-point type as unit, so a
state of an object is a distribution on it, and a backdoored state is a joint distribution of an
honest value and a leak. With the acceptance probability of a bit as observation, secure
emulation in this category has content: the one-time pad over a finite group emulates the
message source without leak at grade `0`, and with a constant key it does not.

## Main definitions

* `pmfObs`: the observation of states of `Bool` by the probability of `true`.
* `pmfDist`: the stabilised test distance of `pmfObs`.
* `msgKey`, `msgOnly`, `otp`: the resources and the protocol of the one-time pad.

## Main results

* `pmfObs_dist`: the test distance of two distributions is the supremum over distinguishers of
  the difference of the acceptance probabilities.
* `otp_secEmulC`: the one-time pad is a secure emulation at grade `0`.
* `otp_constKey_not_secEmulC`: with a constant key and a message source that is not a point
  mass it is not.

## References

* P. Farshim, M. Karvonen, F. Knispel, M. Kohlweiss, P. Wadler, *UC, Categorically*,
  arXiv 2608.04521, Definition III.4.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open CategoryTheory MonoidalCategory CatCrypt.Category

namespace CatCrypt.Crypto.CoParaSecEmulPMF

/-- The Kleisli category of `PMF` on types of universe `0`. -/
abbrev KlPMF : Type 1 := KleisliCat.{0, 0} PMF

/-- The observation of the states of `Bool` by the probability of `true`. -/
noncomputable def pmfObs : StateObs.{0} KlPMF where
  Ω := KleisliCat.mk PMF Bool
  X := ℝ
  obs s :=
    let p : PMF Bool := s PUnit.unit
    (p true).toReal

/-- The stabilised test distance of the acceptance probability. -/
noncomputable def pmfDist : HomDist KlPMF := pmfObs.homDist

/-- The test distance of two distributions is the supremum, over distinguishers, of the
difference of the acceptance probabilities. -/
theorem pmfObs_dist {X : Type} (p q : PMF X) :
    pmfObs.dist (A := KleisliCat.mk PMF X) (fun _ => p) (fun _ => q) =
      ⨆ D : X → PMF Bool, edist ((p.bind D) true).toReal ((q.bind D) true).toReal := by
  simp only [StateObs.dist, pmfObs]
  rfl

/-- Two states of a type at test distance `0` are the same distribution. -/
theorem pmfObs_apply_eq_of_dist_eq_zero {X : Type} (r s : 𝟙_ KlPMF ⟶ KleisliCat.mk PMF X)
    (h : pmfObs.dist r s = 0) : r PUnit.unit = s PUnit.unit := by
  classical
  have hx : ∀ (x : X) (p : PMF X),
      (p.bind fun y => PMF.pure (decide (y = x))) true = p x := by
    intro x p
    simp only [PMF.bind_apply, PMF.pure_apply]
    rw [tsum_eq_single x (fun b hb => by simp [hb])]
    simp
  refine PMF.ext fun (x : X) => ?_
  have hK : edist
      ((((r PUnit.unit : PMF X).bind fun y : X => PMF.pure (decide (y = x))) true).toReal : ℝ)
      (((s PUnit.unit : PMF X).bind fun y : X => PMF.pure (decide (y = x))) true).toReal ≤ 0 :=
    (pmfObs.le_dist r s (fun y => PMF.pure (decide (y = x)))).trans h.le
  erw [hx, hx, edist_le_zero] at hK
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 hK

variable (G : Type) [AddGroup G]

/-- The resource of the one-time pad: a message from the source `μ` and a key from `κ`, with
no leak. -/
noncomputable def msgKey (μ κ : PMF G) :
    CoPara1 (C := KlPMF) (CoParaObj.mk (𝟙_ KlPMF)) (CoParaObj.mk (KleisliCat.mk PMF (G × G))) where
  param := 𝟙_ KlPMF
  proc := fun _ => μ.bind fun m => κ.bind fun k => PMF.pure ((m, k), PUnit.unit)

/-- The ideal resource: a message from the source `μ`, with no leak. -/
noncomputable def msgOnly (μ : PMF G) :
    CoPara1 (C := KlPMF) (CoParaObj.mk (𝟙_ KlPMF)) (CoParaObj.mk (KleisliCat.mk PMF G)) where
  param := 𝟙_ KlPMF
  proc := fun _ => μ.bind fun m => PMF.pure (m, PUnit.unit)

/-- The one-time pad: deliver the message and leak the ciphertext `m + k`. -/
noncomputable def otp :
    CoPara1 (C := KlPMF) (CoParaObj.mk (KleisliCat.mk PMF (G × G)))
      (CoParaObj.mk (KleisliCat.mk PMF G)) where
  param := KleisliCat.mk PMF G
  proc := fun mk => PMF.pure (mk.1, mk.1 + mk.2)

/-- The one-time pad emulates the message source without leak from the message source with a
translation-invariant key (the uniform key of a finite group), at grade `0`; the simulator draws
a ciphertext from the key distribution. -/
theorem otp_secEmulC (μ κ : PMF G) (hκ : ∀ m : G, κ.map (m + ·) = κ) :
    SecEmulC pmfDist 0 (msgKey G μ κ) (otp G) (msgOnly G μ) := by
  refine secEmulC_iff_coPara2ε.2
    ⟨⟨fun _ => κ.bind fun c => PMF.pure (c, PUnit.unit), le_of_eq ?_⟩⟩
  have hm : ∀ m : G, (κ.bind fun c => PMF.pure (m, c, PUnit.unit)) =
      κ.bind fun k => PMF.pure (m, m + k, PUnit.unit) := by
    intro m
    have := congrArg (fun p => p.bind fun c => PMF.pure (m, c, PUnit.unit)) (hκ m)
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply] at this
    exact this.symm
  have h : (msgOnly G μ).proc ≫ (KleisliCat.mk PMF G) ◁
      (fun _ => κ.bind fun c => PMF.pure (c, PUnit.unit) : 𝟙_ KlPMF ⟶ _) =
      ((msgKey G μ κ).hcomp (otp G)).proc := by
    funext u
    have hw : ∀ a : G, (KleisliCat.mk PMF G ◁
        (fun _ => κ.bind fun c => PMF.pure (c, PUnit.unit) : 𝟙_ KlPMF ⟶ _)) (a, PUnit.unit) =
        (κ.bind fun c => PMF.pure (c, PUnit.unit)).bind fun y => PMF.pure (a, y) := fun _ => rfl
    simp only [msgOnly, msgKey, otp, CoPara1.hcomp, KleisliCat.comp_apply, hw,
      KleisliCat.whiskerRight_def, KleisliCat.associator_hom_eq, KleisliCat.whiskerRightPMF,
      KleisliCat.assocHomPMF, PMF.bind_bind, PMF.pure_bind]
    exact congrArg _ (funext hm)
  exact (congrArg (fun t => pmfDist.dist t _) h).trans (pmfDist.dist_self _)

/-- Non-degeneracy: with the constant key `0` and a message source that is not a point mass,
secure emulation at grade `0` fails; the test compares the message with the leak. -/
theorem otp_constKey_not_secEmulC (μ : PMF G) (hμ : ∀ g : G, μ g ≠ 1) :
    ¬ SecEmulC pmfDist 0 (msgKey G μ (PMF.pure 0)) (otp G) (msgOnly G μ) := by
  classical
  intro h
  obtain ⟨η⟩ := secEmulC_iff_coPara2ε.1 h
  have h0 := η.dist_le
  have heq := pmfObs_apply_eq_of_dist_eq_zero _ _
    (nonpos_iff_eq_zero.1 ((StateObs.homDist_state pmfObs _ _).symm.trans_le h0))
  have hsupp := congrArg PMF.support heq
  simp only [msgKey, otp, CoPara1.hcomp, KleisliCat.whiskerRight_def,
    KleisliCat.associator_hom_eq, msgOnly, KleisliCat.whiskerLeft_def, KleisliCat.comp_apply,
    PMF.bind_bind, PMF.pure_bind, KleisliCat.whiskerLeftPMF, PMF.support_bind,
    PMF.mem_support_iff, ne_eq, PMF.support_pure, KleisliCat.whiskerRightPMF, add_zero,
    KleisliCat.assocHomPMF] at hsupp
  obtain ⟨c, hc⟩ := (η.reparam PUnit.unit).support_nonempty
  have key : ∀ m, μ m ≠ 0 → c = (m, PUnit.unit) := by
    intro m hm
    have := Set.ext_iff.1 hsupp (m, c)
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at this
    obtain ⟨i, -, h'⟩ := this.1 ⟨m, hm, c, (PMF.mem_support_iff _ _).1 hc, rfl⟩
    have e1 : m = i := congrArg Prod.fst h'
    subst e1
    exact congrArg Prod.snd h'
  obtain ⟨g, hg⟩ := μ.support_nonempty
  refine hμ g ((PMF.apply_eq_one_iff μ g).2 ?_)
  ext m
  simp only [PMF.mem_support_iff, Set.mem_singleton_iff]
  constructor
  · intro hm
    exact congrArg Prod.fst ((key m hm).symm.trans (key g hg))
  · rintro rfl
    exact hg

end CatCrypt.Crypto.CoParaSecEmulPMF

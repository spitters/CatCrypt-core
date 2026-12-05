/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.Node

/-!
# The hash node of a key-derivation graph

The hash node (BDEFKK Lemma D.2) in a module of its own, so that the kernel check of its proof
is separate from the rest of `Node.lean`.

## Main results

* `hash_node_le` — the hash node (BDEFKK Lemma D.2).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.TLS.KeySchedule (Pat patAct HsSource SrcReps findColl hasColl findColl_spec
  absDiff_run_le_bad absDiff_le_bad map_le_map_fun map_le_map_of)
open CatCrypt.Crypto.Assumptions (HashScheme CR_Search_Adversary CR_Search_Advantage)
open CatCrypt.Crypto.CryptoVerifLogic (collProb)
open CatCrypt.Crypto.PRPPRF (rfOracle keyedOracle)
open scoped ENNReal

variable {N L SH SQ SA W A Hs Sec : Type}
variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] [Fintype N]

/-- The collision test of the hash node: a hashed argument of the list differs from `a` and has
the same hash. -/
def hnColl (I : KDInst N L SH SQ SA W A Hs Sec) (l : List A) (a : A) : Bool :=
  l.any fun a' => decide (a' ≠ a) && decide (I.th a' = I.th a)

/-- The game of the hash node with the collision-free hash: the components `hashOr` behind the
latch, over the layer of no name. -/
noncomputable def hnAlt (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) :
    KeyedGame (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) :=
  (latch (KeyedGame.isum fun i => reOracle (comp I g i) (hashOr I g i)) endA deadA).over
    (layer I noN)

/-- The bad event of the hash node: the list of hashed arguments holds a collision. -/
def hnBad (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (s : (modG I g noN).State) :
    Bool :=
  hasColl I.th ((s.2.2 .hash).2 : List A)

/-- The trigger of the hash node: a hash query before the end whose argument collides with a
hashed one. -/
def hnTrig (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (s : (modG I g noN).State)
    (d : HQ N L SH SQ W A Hs Sec) : Bool :=
  s.2.1.isNone &&
    match d with
    | ⟨.hash, .hash a⟩ => hnColl I (s.2.2 .hash).2 a
    | _ => false

/-- The step of the hash node rewrites the modular game as `hnAlt`. -/
theorem hnAlt_eq (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) :
    modG I (Hop.apply I.G .hash g) noN = hnAlt I g := by
  unfold modG hub hnAlt
  rw [comp_hash]

/-- The initial state is not bad. -/
theorem hn_init (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) :
    hnBad I g (modG I g noN).init = false := by
  rfl

/-- A bad state stays bad. -/
theorem hn_mono (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (k : (modG I g noN).Key) (s : (modG I g noN).State) (d : HQ N L SH SQ W A Hs Sec)
    (hs : hnBad I g s = true) :
    ∀ x ∈ ((modG I g noN).oracle k s d).support, hnBad I g x.2 = true := by
  intro x hx
  rcases modG_noN_hlist I g k s d x hx with h | ⟨a, -, -, -, h⟩
  · simp only [hnBad, h]
    exact hs
  · simp only [hnBad, h, hasColl]
    simp only [hnBad] at hs
    simp [hs]

/-- Off the trigger the two games answer alike. -/
theorem hn_off_oracle (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (k : (modG I g noN).Key) (s : (modG I g noN).State) (d : HQ N L SH SQ W A Hs Sec)
    (hs : hnBad I g s = false) (ht : hnTrig I g s d = false) :
    (hnAlt I g).oracle k s d = (modG I g noN).oracle k s d := by
  obtain ⟨⟨⟩, lt, st⟩ := s
  cases lt with
  | some b =>
    exact (modK_oracle_some I (fun i => reOracle (comp I g i) (hashOr I g i)) k b st
      d).trans (modK_oracle_some I (comp I g) k b st d).symm
  | none =>
    obtain ⟨j, q⟩ := d
    refine (modK_oracle_none I (fun i => reOracle (comp I g i) (hashOr I g i)) k st j
      q).trans (Eq.trans ?_ (modK_oracle_none I (comp I g) k st j q).symm)
    cases j with
    | hash =>
      cases q with
      | hash a =>
        have hc : hnColl I (st .hash).2 a = false := by simpa [hnTrig] using ht
        simp only [lazyStep]
        congr 1
        refine congrArg _ (funext fun w => ?_)
        congr 1
        exact hashPkg_oracle_noColl I.th true g.c _ a hc
      | _ => rfl
    | key n => rfl
    | src n => rfl

/-- Off the trigger a not bad state stays not bad. -/
theorem hn_off_bad (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N)
    (k : (modG I g noN).Key) (s : (modG I g noN).State) (d : HQ N L SH SQ W A Hs Sec)
    (hs : hnBad I g s = false) (ht : hnTrig I g s d = false) :
    ∀ x ∈ ((modG I g noN).oracle k s d).support, hnBad I g x.2 = false := by
  intro x hx
  rcases modG_noN_hlist I g k s d x hx with h | ⟨a, rfl, hd, -, h⟩
  · simp only [hnBad, h]
    exact hs
  · have hc : hnColl I (s.2.2 .hash).2 a = false := by simpa [hnTrig, hd] using ht
    simp only [hnBad] at hs
    simp only [hnColl] at hc
    simp only [hnBad, h, hasColl, hc, hs, Bool.or_self]

/-- On the trigger a not bad state becomes bad. -/
theorem hn_on (I : KDInst N L SH SQ SA W A Hs Sec) (g : Cfg N) (hcg : g.c = false)
    (k : (modG I g noN).Key) (s : (modG I g noN).State) (d : HQ N L SH SQ W A Hs Sec)
    (hs : hnBad I g s = false) (ht : hnTrig I g s d = true) :
    ∀ x ∈ ((modG I g noN).oracle k s d).support, hnBad I g x.2 = true := by
  intro x hx
  obtain ⟨⟨⟩, lt, st⟩ := s
  cases lt with
  | some b => simp [hnTrig] at ht
  | none =>
    obtain ⟨j, q⟩ := d
    cases j with
    | hash =>
      cases q with
      | hash a =>
        have hc : hnColl I (st .hash).2 a = true := by simpa [hnTrig] using ht
        have e := modK_oracle_none I (comp I g) k st .hash (.hash a)
        unfold modG hub at hx
        rw [e] at hx
        obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
        simp only [lazyStep, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
          Set.mem_image] at hr
        obtain ⟨_, _, y, hy, rfl⟩ := hr
        have h2 : (y.2 : List A) = a :: (st .hash).2 :=
          hashPkg_false_support I.th g.c hcg _ a y hy
        simp only [hnBad, Function.update_self]
        rw [h2]
        simp only [hnColl] at hc
        simp only [hasColl, hc, Bool.true_or]
      | _ => simp [hnTrig] at ht
    | key n => simp [hnTrig] at ht
    | src n => simp [hnTrig] at ht

/-- **The hash node** (BDEFKK Lemma D.2): the step to the collision-free hash is bounded by the
collision search advantage of the hash at `hashAdv`. The two games agree until the abort of the
hash (`absDiff_run_le_bad`), and then the list of hashed arguments, the state of the component
`.hash`, holds a colliding pair (`findColl_spec`). -/
theorem hash_node_le [Fintype Hs] [Nonempty Hs] (I : KDInst N L SH SQ SA W A Hs Sec)
    (g : Cfg N) (X : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    KeyedGame.advantage (modG I g noN) (modG I (Hop.apply I.G .hash g) noN) X ≤
      CR_Search_Advantage (hashScheme I) (hashAdv I g X) := by
  cases hcg : g.c
  · rw [hnAlt_eq]
    exact (absDiff_run_le_bad (modG I g noN).keyDist (fun k => (modG I g noN).oracle k)
      (fun k => (hnAlt I g).oracle k) (hnBad I g) (hnTrig I g) (modG I g noN).init
      (hn_init I g) (fun k s d hs => hn_mono I g k s d hs)
      (fun k s d hs ht => ⟨hn_off_oracle I g k s d hs ht, hn_off_bad I g k s d hs ht⟩)
      (fun k s d hs ht => hn_on I g hcg k s d hs ht) X).trans (hashColl_le_cr I g X)
  · have e : Hop.apply I.G .hash g = g := by
      cases g
      simp_all [Hop.apply]
    rw [e]
    simp [KeyedGame.advantage]

end CatCrypt.Crypto.KeySchedule

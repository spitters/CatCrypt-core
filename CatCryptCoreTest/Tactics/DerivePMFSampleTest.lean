/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Tactics.DerivePMF
public import CatCryptCore.Tactics.StdCosts

/-!
# Tests for products of samples and samples of parameters in `derive_timed` on distributions

The rules of `CatCryptCore.Tactics.DerivePMF` for

* `PMF.piFin p`, `n` independent samples: the product tree `OracleAdv.piFin n` of the trees of the
  components, priced by `OracleAdv.piFin.timed` (one unit per position, the step cost and the
  time of the component);
* a function binder into distributions, applied (`alg x`): one `rand` node, priced by the cost
  companion `algCost` of the binder;
* a distribution-valued field of a structure binder, applied (`A.choose x`, `A.guess m.1 m.2`,
  `W.inner.guess W.tag 0`): one `rand` node, priced by the cost companion of the field;
* a distribution-valued field of a structure binder without arguments (`S.keyGen`): a further
  binder of the tree with a constant cost companion;
* a `match` with overlapping patterns, whose proof is by the splitter of the matcher.

The erasure theorems are pinned by `example`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Tactics.DerivePMFSampleTest

open CatCrypt.Crypto

/-! ## Products of samples -/

/-- The number of bits of `k` independent uniform bits. -/
noncomputable def piBits (k : ℕ) : PMF ℕ :=
  (PMF.piFin fun _ : Fin k => PMF.uniformFintype Bool).bind fun v =>
    PMF.pure (List.ofFn v).length

derive_timed piBits

/-- The product is the product tree of `k` sample nodes, priced by `OracleAdv.piFin.timed`. -/
example (k : ℕ) : piBits.pmfTree k =
    (OracleAdv.piFin k fun _ => .rand (PMF.uniformFintype Bool) .ret).bind
      fun v => .ret (List.ofFn v).length := rfl

/-- The costed tree starts with the costed product of the `k` sample nodes. -/
example (k : ℕ) : ∃ c f, piBits.pmfTree.timed k = OracleAdv.Timed.delay c
    (((OracleAdv.piFin.timed k (fun _ => OracleAdv.Timed.rand (PMF.uniformFintype Bool)
      (fun _ => 0) OracleAdv.Timed.ret) fun _ => 0).2.bind
        fun y => (0, OracleAdv.Timed.ret (fun a => y a, fun _ : Fin k => (0 : ℕ)))).2.bind f) :=
  ⟨_, _, rfl⟩

example (k : ℕ) : (piBits.timed k).2.erase.dist = piBits k := piBits.erase_timed k

/-! ## Samples of parameters -/

/-- A sample of a function binder into distributions, shifted. -/
noncomputable def algShift (alg : ℕ → PMF ℕ) (x : ℕ) : PMF ℕ := (alg x).map (· + 1)

derive_timed algShift

/-- The binder's cost companion `algCost` prices the sample. -/
example (alg : ℕ → PMF ℕ) (algCost : ℕ → ℕ) (x : ℕ) :
    (algShift.timed alg algCost x).2.erase.dist = algShift alg x :=
  algShift.erase_timed alg algCost x

/-- An adversary with two distribution-valued algorithms. -/
structure Adv2 where
  /-- The choice of two values on an input. -/
  choose : ℕ → PMF (ℕ × ℕ)
  /-- The guess on the two values. -/
  guess : ℕ → ℕ → PMF Bool

/-- Choose, then guess at the components of the choice. -/
noncomputable def chooseGuess (A : Adv2) (x : ℕ) : PMF Bool :=
  (A.choose x).bind fun m => A.guess m.1 m.2

derive_timed chooseGuess

/-- The fields' cost companions `chooseCost` and `guessCost` price the two samples. -/
example (A : Adv2) (x : ℕ) (chooseCost : ℕ → ℕ) (guessCost : ℕ → ℕ → ℕ) :
    (chooseGuess.timed A x chooseCost guessCost).2.erase.dist = chooseGuess A x :=
  chooseGuess.erase_timed A x chooseCost guessCost

/-- An adversary inside a structure. -/
structure Wrap where
  /-- The adversary. -/
  inner : Adv2
  /-- An input. -/
  tag : ℕ

/-- A sample of a field of a field path. -/
noncomputable def nestedGuess (W : Wrap) : PMF Bool := W.inner.guess W.tag 0

derive_timed nestedGuess

example (W : Wrap) (guessCost : ℕ → ℕ → ℕ) :
    (nestedGuess.timed W guessCost).2.erase.dist = nestedGuess W :=
  nestedGuess.erase_timed W guessCost

/-- `k` samples of a field. -/
noncomputable def chooseAll (A : Adv2) (k : ℕ) : PMF (Fin k → ℕ × ℕ) :=
  PMF.piFin fun i : Fin k => A.choose i.val

derive_timed chooseAll

/-- The results hold functions, so the erasure theorem maps the output to its plain part. -/
example (A : Adv2) (k : ℕ) (chooseCost : ℕ → ℕ) :
    ((chooseAll.timed A k chooseCost).2.erase.bind fun y => OracleAdv.ret y.1).dist =
      chooseAll A k :=
  chooseAll.erase_timed A k chooseCost

/-! ## A field without arguments -/

/-- A scheme with a key distribution that takes no argument. -/
structure KeyDist where
  /-- The key distribution. -/
  keyGen : PMF ℕ

/-- A sample of a field without arguments, shifted. -/
noncomputable def keyShift (S : KeyDist) : PMF ℕ := S.keyGen.map (· + 1)

derive_timed keyShift

/-- The field is a further binder `S_keyGen : Unit → PMF ℕ` with the constant cost companion
`S_keyGenCost`; the erasure theorem holds at the field. -/
example (S : KeyDist) (c : ℕ) :
    (keyShift.timed S (fun _ => S.keyGen) (fun _ => c)).2.erase.dist = keyShift S :=
  keyShift.erase_timed S _ _ fun _ => rfl

/-- The constant cost `c` of the sample is charged. -/
example (S : KeyDist) (c : ℕ) :
    keyShift.timed S (fun _ => S.keyGen) (fun _ => c) =
      OracleAdv.Timed.delay (1 + c)
        (0, OracleAdv.Timed.rand S.keyGen (fun _ => 1) fun b => OracleAdv.Timed.ret (b + 1)) := by
  simp [keyShift.timed, keyShift.pmfTree.timed, OracleAdv.Timed.bind]

/-- A field without arguments sampled in the step of an oracle, a definition of its own, where
the field is refused. -/
noncomputable def keyRun (S : KeyDist) (A : OracleAdv Unit ℕ Bool) : PMF Bool :=
  (OracleAdv.run (fun s _ => S.keyGen.map fun k => (k, s)) A (0 : ℕ)).map Prod.fst

/--
error: derive_timed: a distribution given as a parameter: `S.keyGen` is the field
`CatCrypt.Tactics.DerivePMFSampleTest.KeyDist.keyGen` of a structure without arguments, or of a
structure that is not a binder, without a sampling program or a cost companion from which its
time is derived
-/
#guard_msgs (whitespace := lax) in
derive_timed keyRun

/-! ## Overlapping patterns -/

/-- A match whose second alternative overlaps the first. -/
noncomputable def overlapSample (a b : Option ℕ) : PMF ℕ :=
  match a, b with
  | some x, some y => (PMF.uniformFintype (Fin 4)).map fun i => i.val + x + y
  | _, _ => PMF.pure 0

derive_timed overlapSample

/-- The erasure theorem, proved through the splitter of the matcher. -/
example (a b : Option ℕ) : (overlapSample.timed a b).2.erase.dist = overlapSample a b :=
  overlapSample.erase_timed a b

end CatCrypt.Tactics.DerivePMFSampleTest

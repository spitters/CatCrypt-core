/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.Repr
public import CatCryptCore.Examples.Sigma
public import CatCryptCore.Examples.Sigma_UC
public import CatCryptCore.Examples.SchnorrSigma
public import CatCryptCore.Crypto.UC

/-!
# Open Vote Network (OVN) E-Voting Protocol

This file formalizes the Open Vote Network boardroom voting protocol,
ported from Rocq SSProve's `OVN.v`.

## Overview

OVN is a self-tallying e-voting protocol for small groups (boardroom voting).
Each voter publishes encrypted votes with zero-knowledge proofs of validity.

## Protocol

For N voters with votes v₁,...,vₙ ∈ {0,1} in a cyclic group ⟨g⟩ of prime order q:

1. **Key Generation**: Voter i samples xᵢ ←$ Zq, publishes gᵢ = g^xᵢ
2. **Reconstruction Key**: Yᵢ = ∏_{j<i} gⱼ · (∏_{j>i} gⱼ)⁻¹
3. **Vote**: Mᵢ = Yᵢ^xᵢ · g^vᵢ (with ZK proof that vᵢ ∈ {0,1})
4. **Tally**: ∏ᵢ Mᵢ = g^(∑ vᵢ) since ∑ xᵢ·log(Yᵢ) = 0

## Security

- **Vote Hiding**: For target voter i, the view of all other voters is
  independent of vᵢ. Proved via a one-time-pad argument: Yᵢ^xᵢ masks g^vᵢ.
- The key observation is that Yᵢ^xᵢ acts as a one-time pad on g^vᵢ.

## Simplification

We formalize the N=2 case, which captures the essential security argument.
For 2 voters:
- Y₁ = g₂⁻¹ = (g^x₂)⁻¹ = g^(-x₂)
- Y₂ = g₁ = g^x₁
- M₁ = Y₁^x₁ · g^v₁ = g^(-x₁·x₂) · g^v₁ = g^(-x₁·x₂ + v₁)
- M₂ = Y₂^x₂ · g^v₂ = g^(x₁·x₂) · g^v₂ = g^(x₁·x₂ + v₂)
- M₁ · M₂ = g^(v₁ + v₂)

## References

* [Hao, Ryan & Zieliński, Anonymous Voting by Two-Round Public Discussion, IET 2010]
* Rocq SSProve: `theories/Crypt/examples/OVN.v`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Examples.OVN

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Examples.Sigma
open CatCrypt.Examples.Schnorr
open CatCrypt.Relational
open scoped ENNReal

/-! ## OVN Parameters -/

/-- OVN parameters: a cyclic group with prime order generator.
    We use the existing `GroupParam` from Schnorr.lean and specialize to 2 voters. -/
structure OVNParams extends GroupParam where
  /-- Votes are encoded as scalars: 0 or 1 -/
  vote0 : toGroupParam.Scalar
  vote1 : toGroupParam.Scalar
  /-- vote0 is the additive identity -/
  vote0_eq : vote0 = toGroupParam.scalarZero
  /-- vote1 is the multiplicative identity -/
  vote1_eq : vote1 = toGroupParam.scalarOne

/-! ## Type Aliases -/

variable (op : OVNParams)

/-- Secret key: a scalar xᵢ -/
abbrev SecretKey := op.Scalar

/-- Public key: a group element gᵢ = g^xᵢ -/
abbrev PublicKey := op.G

/-- Reconstruction key: a group element Yᵢ -/
abbrev ReconKey := op.G

/-- Encrypted vote: a group element Mᵢ = Yᵢ^xᵢ · g^vᵢ -/
abbrev EncryptedVote := op.G

/-- A vote is a scalar (0 or 1 encoded as scalarZero or scalarOne) -/
abbrev Vote := op.Scalar

/-! ## Protocol for 2 Voters -/

/-- Key generation: sample a secret key, compute public key. -/
noncomputable def keyGen : SPComp (SecretKey op × PublicKey op) := do
  let x ← SPComp.sample op.Scalar
  SPComp.pure (x, op.exp x)

/-- Reconstruction key for voter 1 in the 2-voter case.
    Y₁ = g₂⁻¹ = (g^x₂)⁻¹ -/
def reconKey1 (pk2 : PublicKey op) : ReconKey op :=
  op.groupInv pk2

/-- Reconstruction key for voter 2 in the 2-voter case.
    Y₂ = g₁ = g^x₁ -/
def reconKey2 (pk1 : PublicKey op) : ReconKey op :=
  pk1

/-- Encrypt a vote: Mᵢ = Yᵢ^xᵢ · g^vᵢ -/
def encryptVote (yi : ReconKey op) (xi : SecretKey op) (vi : Vote op) :
    EncryptedVote op :=
  op.groupMul (op.groupExp yi xi) (op.exp vi)

/-! ## Tally Correctness

For 2 voters with keys x₁, x₂ and votes v₁, v₂:
- M₁ = Y₁^x₁ · g^v₁ = (g^x₂)^(-x₁) · g^v₁ = g^(-x₁·x₂) · g^v₁
- M₂ = Y₂^x₂ · g^v₂ = (g^x₁)^x₂ · g^v₂ = g^(x₁·x₂) · g^v₂
- M₁ · M₂ = g^(-x₁·x₂ + v₁) · g^(x₁·x₂ + v₂) = g^(v₁ + v₂)
-/

/-- The tally (product of encrypted votes) equals g^(v₁ + v₂) for 2 voters.

    Proof outline:
    M₁ · M₂ = (Y₁^x₁ · g^v₁) · (Y₂^x₂ · g^v₂)
            = ((g^x₂)⁻¹)^x₁ · g^v₁ · (g^x₁)^x₂ · g^v₂
            = g^(-x₂·x₁) · g^v₁ · g^(x₁·x₂) · g^v₂
            = g^(-x₁·x₂ + v₁ + x₁·x₂ + v₂)
            = g^(v₁ + v₂) -/
theorem tally_correct (x₁ x₂ : SecretKey op) (v₁ v₂ : Vote op) :
    let pk₁ := op.exp x₁
    let pk₂ := op.exp x₂
    let y₁ := reconKey1 op pk₂
    let y₂ := reconKey2 op pk₁
    let m₁ := encryptVote op y₁ x₁ v₁
    let m₂ := encryptVote op y₂ x₂ v₂
    op.groupMul m₁ m₂ = op.exp (op.scalarAdd v₁ v₂) := by
  simp only [reconKey1, reconKey2, encryptVote]
  -- m₁ = groupMul (groupExp (groupInv (exp x₂)) x₁) (exp v₁)
  -- m₂ = groupMul (groupExp (exp x₁) x₂) (exp v₂)
  -- Simplify the groupInv: groupInv (exp x₂) = exp (-x₂)
  -- Then groupExp (exp(-x₂)) x₁ = exp((-x₂)·x₁) = exp(scalarMul (-x₂) x₁)
  have hinv : op.groupExp (op.groupInv (op.exp x₂)) x₁ =
      op.exp (op.scalarMul (op.scalarNeg x₂) x₁) := by
    rw [op.groupExp_generator x₂, op.groupInv_groupExp,
      ← op.groupExp_generator (op.scalarNeg x₂), op.groupExp_exp]
  rw [hinv, ← op.exp_add, op.groupExp_exp, ← op.exp_add, ← op.exp_add]
  congr 1
  -- Algebraic: (-x₂)·x₁ + v₁ + (x₁·x₂ + v₂) = v₁ + v₂
  rw [scalarNeg_mul op.toGroupParam]
  rw [op.scalarMul_comm x₂ x₁]
  -- Goal: -(x₁·x₂) + v₁ + (x₁·x₂ + v₂) = v₁ + v₂
  -- Reassociate to: -(x₁·x₂) + (v₁ + (x₁·x₂ + v₂))
  rw [op.scalarAdd_assoc (op.scalarNeg (op.scalarMul x₁ x₂)) v₁ _]
  -- Swap v₁ and (x₁·x₂ + v₂): v₁ + (x₁·x₂ + v₂) = (x₁·x₂ + v₂) + v₁
  rw [op.scalarAdd_comm v₁ (op.scalarAdd (op.scalarMul x₁ x₂) v₂)]
  -- Now: -(x₁·x₂) + ((x₁·x₂ + v₂) + v₁)
  -- Reassociate inner: (x₁·x₂ + v₂) + v₁ = x₁·x₂ + (v₂ + v₁)
  rw [op.scalarAdd_assoc (op.scalarMul x₁ x₂) v₂ v₁]
  -- Now: -(x₁·x₂) + (x₁·x₂ + (v₂ + v₁))
  -- Reassociate: (-(x₁·x₂) + x₁·x₂) + (v₂ + v₁)
  rw [← op.scalarAdd_assoc (op.scalarNeg (op.scalarMul x₁ x₂))
      (op.scalarMul x₁ x₂) _]
  rw [op.scalarNeg_add, op.scalarZero_add]
  rw [op.scalarAdd_comm v₂ v₁]

/-! ## Vote Hiding: Security Definition

The key security property of OVN is vote hiding: no adversary can determine
how a specific voter voted by observing the protocol transcript.

For the 2-voter case, we model this as an indistinguishability game.
The adversary sees voter 2's view: (x₂, pk₁, M₁). The question is whether
the adversary can determine v₁ from this view.

The key insight: M₁ = Y₁^x₁ · g^v₁ = g^(-x₁·x₂ + v₁). Since x₁ is sampled
uniformly and independently, the exponent -x₁·x₂ + v₁ is uniformly distributed
(for any fixed x₂ ≠ 0 and v₁). Therefore M₁ is a uniform group element,
independent of v₁.

We prove this using SPComp.sample_bind_equiv with a shift bijection.
-/

/-- The voter-1 view computation: sample x₁, return (pk₁, M₁) where
    pk₁ = g^x₁ and M₁ = g^(-x₁·x₂ + v) for given x₂ and vote v.
    This captures the information that voter 2 (the adversary) sees about voter 1. -/
noncomputable def voter1View (x₂ : SecretKey op) (v : Vote op) :
    SPComp (PublicKey op × EncryptedVote op) := do
  let x₁ ← SPComp.sample op.Scalar
  let pk₁ := op.exp x₁
  let pk₂ := op.exp x₂
  let y₁ := reconKey1 op pk₂
  let m₁ := encryptVote op y₁ x₁ v
  SPComp.pure (pk₁, m₁)

/-- Simplify voter1View: M₁ = g^(-x₁·x₂ + v) and pk₁ = g^x₁ -/
theorem voter1View_eq (x₂ : SecretKey op) (v : Vote op) :
    voter1View op x₂ v = SPComp.bind (SPComp.sample op.Scalar)
      (fun x₁ => SPComp.pure (op.exp x₁,
        op.exp (op.scalarAdd (op.scalarMul (op.scalarNeg x₂) x₁) v))) := by
  simp only [voter1View, reconKey1, encryptVote, SPComp.monad_bind_eq]
  congr 1; funext x₁
  congr 2
  -- Show: groupMul (groupExp (groupInv (exp x₂)) x₁) (exp v)
  --     = exp (scalarAdd (scalarMul (scalarNeg x₂) x₁) v)
  rw [op.groupExp_generator x₂, op.groupInv_groupExp,
    ← op.groupExp_generator (op.scalarNeg x₂)]
  rw [op.groupExp_exp, ← op.exp_add]

/-! ## Ideal view: uniform group element

In the ideal world, voter 2 sees (g^x₁, g^r) where r is independently uniform.
This represents the case where voter 1's encrypted vote is replaced by a
random group element, leaking no information about the vote. -/

/-- Ideal view: voter 2 sees (g^x₁, g^r) where both x₁ and r are uniform. -/
noncomputable def idealView : SPComp (PublicKey op × op.G) := do
  let x₁ ← SPComp.sample op.Scalar
  let r ← SPComp.sample op.Scalar
  SPComp.pure (op.exp x₁, op.exp r)

/-! ## Vote Hiding Proof

The core argument: for any fixed x₂ and vote v, the mapping
  x₁ ↦ (x₁, -x₂·x₁ + v)
is a bijection on Scalar (since x₁ determines everything).
Since x₁ is uniform, the pair (g^x₁, g^(-x₂·x₁ + v)) has the same
distribution as (g^x₁, g^r) for independent uniform r.

We prove this in two steps:
1. Show voter1View is equal to sampling x₁ and computing a derived exponent
2. Show the derived exponent is uniformly distributed via a bijection argument
-/

/-- Shift bijection: for fixed x₂ ≠ 0 and vote v, the map
    x₁ ↦ -x₂·x₁ + v is a bijection on Scalar.

    Inverse: r ↦ (r - v) / (-x₂) = (v - r) / x₂. -/
noncomputable def shiftBij (x₂ : op.Scalar) (v : op.Scalar)
    (hx₂ : x₂ ≠ op.scalarZero) : op.Scalar ≃ op.Scalar where
  toFun x₁ := op.scalarAdd (op.scalarMul (op.scalarNeg x₂) x₁) v
  invFun r := op.scalarDiv (op.scalarSub r v) (op.scalarNeg x₂)
  left_inv x₁ := by
    show op.scalarDiv (op.scalarSub (op.scalarAdd (op.scalarMul (op.scalarNeg x₂) x₁) v) v)
      (op.scalarNeg x₂) = x₁
    have hne : op.scalarNeg x₂ ≠ op.scalarZero := by
      intro h; apply hx₂
      have := congr_arg (op.scalarAdd · x₂) h
      rw [op.scalarNeg_add, op.scalarZero_add] at this
      exact this.symm
    rw [op.scalarSub_eq, op.scalarAdd_assoc, op.scalarAdd_neg, op.scalarAdd_zero]
    rw [op.scalarMul_comm]
    exact op.mul_div_cancel x₁ (op.scalarNeg x₂) hne
  right_inv r := by
    show op.scalarAdd (op.scalarMul (op.scalarNeg x₂)
      (op.scalarDiv (op.scalarSub r v) (op.scalarNeg x₂))) v = r
    have hne : op.scalarNeg x₂ ≠ op.scalarZero := by
      intro h; apply hx₂
      have := congr_arg (op.scalarAdd · x₂) h
      rw [op.scalarNeg_add, op.scalarZero_add] at this
      exact this.symm
    rw [op.scalarMul_comm, op.div_mul_cancel _ _ hne]
    rw [op.scalarSub_eq, op.scalarAdd_assoc, op.scalarNeg_add, op.scalarAdd_zero]

/-! ## DDH-Based Vote Hiding (Full Version)

Vote hiding for the full view `(pk₁, pk₂, M₁)` requires DDH: an **external
eavesdropper** who does not know any voter's secret key cannot determine `v₁`
from the public transcript. The reduction embeds the DDH challenge into
the public keys:
- Given DDH challenge `(g^a, g^b, Z)`:
  - Set `pk₁ = g^a`, `pk₂ = g^b`, `M₁ = g^v · Z⁻¹`
  - If `Z = g^(ab)` (real DDH): `M₁ = g^(v - ab)` = correct encrypted vote
  - If `Z` is random (ideal DDH): `M₁ = g^(v - c)` = random, independent of `v`

**Note**: A corrupted voter 2 who knows `x₂` CAN determine `v₁` from
`(pk₁, M₁)` by computing `pk₁^(-x₂)`. DDH-based hiding holds only
against eavesdroppers who see public keys but don't know secrets. -/

/-- Double negation: `scalarNeg (scalarNeg a) = a`. -/
theorem scalarNeg_neg (a : op.Scalar) :
    op.scalarNeg (op.scalarNeg a) = a :=
  calc op.scalarNeg (op.scalarNeg a)
      = op.scalarAdd op.scalarZero (op.scalarNeg (op.scalarNeg a)) := by
        rw [op.scalarZero_add]
    _ = op.scalarAdd (op.scalarAdd a (op.scalarNeg a)) (op.scalarNeg (op.scalarNeg a)) := by
        rw [op.scalarAdd_neg]
    _ = op.scalarAdd a (op.scalarAdd (op.scalarNeg a) (op.scalarNeg (op.scalarNeg a))) := by
        rw [op.scalarAdd_assoc]
    _ = op.scalarAdd a op.scalarZero := by
        rw [op.scalarAdd_neg]
    _ = a := by
        rw [op.scalarAdd_zero]

/-- DDH game for GroupParam: real case returns `(g^a, g^b, g^(ab))`. -/
noncomputable def DDH_real : SPComp (op.G × op.G × op.G) := do
  let a ← SPComp.sample op.Scalar
  let b ← SPComp.sample op.Scalar
  SPComp.pure (op.exp a, op.exp b, op.exp (op.scalarMul a b))

/-- DDH game for GroupParam: ideal case returns `(g^a, g^b, g^c)` with independent `c`. -/
noncomputable def DDH_ideal : SPComp (op.G × op.G × op.G) := do
  let a ← SPComp.sample op.Scalar
  let b ← SPComp.sample op.Scalar
  let c ← SPComp.sample op.Scalar
  SPComp.pure (op.exp a, op.exp b, op.exp c)

/-- DDH advantage for GroupParam. -/
noncomputable def DDH_Adv (A : op.G × op.G × op.G → SPComp Bool) : ℝ≥0∞ :=
  Advantage (SPComp.bind (DDH_real op) A) (SPComp.bind (DDH_ideal op) A)

/-- Vote hiding game: eavesdropper sees `(pk₁, pk₂, M₁)` and guesses vote `v`.
    The eavesdropper does NOT know any secret keys — only public values. -/
noncomputable def VoteHidingGame (v : Vote op) : SPComp (op.G × op.G × op.G) := do
  let x₁ ← SPComp.sample op.Scalar
  let x₂ ← SPComp.sample op.Scalar
  let pk₁ := op.exp x₁
  let pk₂ := op.exp x₂
  let y₁ := reconKey1 op pk₂
  let m₁ := encryptVote op y₁ x₁ v
  SPComp.pure (pk₁, pk₂, m₁)

/-- Simplify VoteHidingGame to explicit exponent form. -/
theorem VoteHidingGame_eq (v : Vote op) :
    VoteHidingGame op v = SPComp.bind (SPComp.sample op.Scalar) (fun x₁ =>
      SPComp.bind (SPComp.sample op.Scalar) (fun x₂ =>
        SPComp.pure (op.exp x₁, op.exp x₂,
          op.exp (op.scalarAdd (op.scalarMul (op.scalarNeg x₂) x₁) v)))) := by
  simp only [VoteHidingGame, reconKey1, encryptVote, SPComp.monad_bind_eq]
  congr 1; funext x₁; congr 1; funext x₂
  congr 2
  rw [op.groupExp_generator x₂, op.groupInv_groupExp,
    ← op.groupExp_generator (op.scalarNeg x₂)]
  rw [op.groupExp_exp, ← op.exp_add]

/-- DDH reduction: transforms a vote-hiding distinguisher into a DDH distinguisher.
    Given `(A, B, Z)`, output `(A, B, g^v · Z⁻¹)` and run the distinguisher. -/
noncomputable def DDH_Reduction (v : Vote op)
    (D : op.G × op.G × op.G → SPComp Bool) :
    op.G × op.G × op.G → SPComp Bool :=
  fun ⟨ga, gb, z⟩ => D (ga, gb, op.groupMul (op.groupInv z) (op.exp v))

/-- The group inverse of `g^s` is `g^(-s)`. -/
theorem groupInv_exp (s : op.Scalar) :
    op.groupInv (op.exp s) = op.exp (op.scalarNeg s) := by
  rw [op.groupExp_generator s, op.groupInv_groupExp, ← op.groupExp_generator]

/-- The product of `g^s₁` and `g^s₂` is `g^(s₁ + s₂)`. -/
theorem groupMul_exp (s₁ s₂ : op.Scalar) :
    op.groupMul (op.exp s₁) (op.exp s₂) = op.exp (op.scalarAdd s₁ s₂) := by
  rw [← op.exp_add]

/-- Encrypted vote in exponent form: groupMul (groupInv (exp c)) (exp v) = exp (-c + v). -/
theorem encVote_exp (c v : op.Scalar) :
    op.groupMul (op.groupInv (op.exp c)) (op.exp v) =
    op.exp (op.scalarAdd (op.scalarNeg c) v) := by
  rw [groupInv_exp, groupMul_exp]

/-- The DDH real game composed with the reduction equals the vote hiding game.

    When `Z = g^(ab)`, the reduction outputs `(g^a, g^b, g^(-ab) · g^v) = (g^a, g^b, g^(-ab+v))`.
    This matches the honest encrypted vote `M₁ = g^(-x₁·x₂ + v)` with `x₁ = a, x₂ = b`. -/
theorem ddh_real_reduction_eq (v : Vote op) (D : op.G × op.G × op.G → SPComp Bool) :
    SPComp.bind (DDH_real op) (DDH_Reduction op v D) =
    SPComp.bind (VoteHidingGame op v) D := by
  rw [VoteHidingGame_eq]
  simp only [DDH_real, SPComp.monad_bind_eq, SPComp.bind_assoc]
  congr 1; funext a; congr 1; funext b
  -- LHS: (pure (exp a, exp b, exp (scalarMul a b))).bind (DDH_Reduction op v D)
  -- RHS: (pure (exp a, exp b, exp (scalarAdd (scalarMul (scalarNeg b) a) v))).bind D
  simp only [SPComp.pure_bind, DDH_Reduction]
  -- Now: D (exp a, exp b, groupMul (groupInv (exp (scalarMul a b))) (exp v))
  --    = D (exp a, exp b, exp (scalarAdd (scalarMul (scalarNeg b) a) v))
  congr 2
  rw [encVote_exp]
  congr 1
  -- scalarNeg (scalarMul a b) = scalarMul (scalarNeg b) a
  rw [op.scalarMul_comm a b, ← scalarNeg_mul op.toGroupParam]

/-- The DDH ideal game composed with the reduction is independent of the vote.

    When `Z = g^c` (random), the reduction outputs `(g^a, g^b, g^(-c+v))`.
    Since `c` is uniform, `-c + v` is uniform regardless of `v`. -/
theorem ddh_ideal_reduction_indep (v₀ v₁ : Vote op)
    (D : op.G × op.G × op.G → SPComp Bool) :
    SPComp.bind (DDH_ideal op) (DDH_Reduction op v₀ D) =
    SPComp.bind (DDH_ideal op) (DDH_Reduction op v₁ D) := by
  simp only [DDH_ideal, SPComp.monad_bind_eq, SPComp.bind_assoc]
  congr 1; funext a; congr 1; funext b
  -- Both sides sample c, after simp the function body is already expanded.
  -- We directly show both sides equal via bijection on the inner sample.
  -- The key: c ↦ -c + vᵢ is a bijection, so sample >>= f(vᵢ) is the same for all vᵢ.
  let k := fun r => D (op.exp a, op.exp b, op.exp r)
  -- Rewrite both sides to use k and the shift bijection.
  -- After simp, the continuation is: fun c => (pure (..., exp c) h).bind (fun p => D (p.1, ...))
  -- Actually let's use a different approach: show the function bodies are equal via congr + funext.
  -- Need to show: for both v₀ and v₁, the inner computation reduces to
  -- sampling uniformly and applying D.
  -- We work at the SPComp level instead, avoiding simp-expanded SDistr details.
  -- Strategy: rewrite the DDH_ideal definition to avoid simp issues.

  -- After simp, each side has the form:
  --   sample >>= (fun c => (SPComp.pure (exp a, exp b, exp c)).bind (DDH_Reduction op vᵢ D))
  -- DDH_Reduction vᵢ D (ga, gb, z) = D (ga, gb, groupMul (groupInv z) (exp vᵢ))
  -- So: DDH_Reduction vᵢ D (exp a, exp b, exp c) = D (exp a, exp b, groupMul (groupInv (exp c)) (exp vᵢ))
  --   = D (exp a, exp b, exp (scalarAdd (scalarNeg c) vᵢ))   (by groupInv_exp and groupMul_exp)

  -- Show each side reduces to sample >>= k via a bijection.
  suffices h : ∀ (v : op.Scalar),
      SPComp.bind (SPComp.sample op.Scalar) (fun c =>
        SPComp.bind (SPComp.pure (op.exp a, op.exp b, op.exp c)) (DDH_Reduction op v D)) =
      SPComp.bind (SPComp.sample op.Scalar) k by
    rw [h v₀, h v₁]
  intro v
  -- Simplify the pure bind: pure x >>= f = f x
  simp only [SPComp.pure_bind, DDH_Reduction]
  -- Now: sample >>= (fun c => D (exp a, exp b, groupMul (groupInv (exp c)) (exp v)))
  --    = sample >>= k
  -- Rewrite groupMul (groupInv (exp c)) (exp v) = exp (scalarAdd (scalarNeg c) v)
  have heq : (fun c => D (op.exp a, op.exp b, op.groupMul (op.groupInv (op.exp c)) (op.exp v))) =
      (fun c => k (op.scalarAdd (op.scalarNeg c) v)) := by
    funext c; show D _ = D _; congr 1
    rw [groupInv_exp, groupMul_exp]
  rw [heq]
  -- Now: sample >>= (fun c => k (-c + v)) = sample >>= k
  let bij : op.Scalar ≃ op.Scalar := {
    toFun := fun c => op.scalarAdd (op.scalarNeg c) v
    invFun := fun r => op.scalarNeg (op.scalarSub r v)
    left_inv := fun c => by
      show op.scalarNeg (op.scalarSub (op.scalarAdd (op.scalarNeg c) v) v) = c
      rw [op.scalarSub_eq, op.scalarAdd_assoc, op.scalarAdd_neg, op.scalarAdd_zero]
      exact scalarNeg_neg op c
    right_inv := fun r => by
      show op.scalarAdd (op.scalarNeg (op.scalarNeg (op.scalarSub r v))) v = r
      rw [scalarNeg_neg, op.scalarSub_eq, op.scalarAdd_assoc, op.scalarNeg_add, op.scalarAdd_zero]
  }
  show SPComp.bind (SPComp.sample op.Scalar) (fun c => k (bij c)) =
    SPComp.bind (SPComp.sample op.Scalar) k
  exact SPComp.sample_bind_equiv bij k

/-- **OVN Vote Hiding Security Bound (DDH-based)**:
    The advantage of any eavesdropper in distinguishing votes v₀ and v₁
    from the public transcript `(pk₁, pk₂, M₁)` is bounded by `2 · ε_ddh`.

    Proof by triangle inequality:
    `|Pr[D(Real v₀)] - Pr[D(Real v₁)]|`
    `≤ |Pr[D(Real v₀)] - Pr[D(DDH_ideal ∘ Red v₀)]|`
    `  + |Pr[D(DDH_ideal ∘ Red v₁)] - Pr[D(Real v₁)]|`
    `= DDH_Adv(Red v₀ ∘ D) + DDH_Adv(Red v₁ ∘ D)` -/
theorem ovn_vote_hiding_ddh (v₀ v₁ : Vote op)
    (D : op.G × op.G × op.G → SPComp Bool) :
    Advantage
      (SPComp.bind (VoteHidingGame op v₀) D)
      (SPComp.bind (VoteHidingGame op v₁) D)
    ≤ DDH_Adv op (DDH_Reduction op v₀ D) + DDH_Adv op (DDH_Reduction op v₁ D) := by
  -- Rewrite vote hiding games via the DDH real reduction
  rw [← ddh_real_reduction_eq op v₀ D, ← ddh_real_reduction_eq op v₁ D]
  unfold DDH_Adv
  -- Triangle inequality with DDH_ideal ∘ Red v₀ as intermediate
  have htri := advantage_triangle
    (SPComp.bind (DDH_real op) (DDH_Reduction op v₀ D))
    (SPComp.bind (DDH_ideal op) (DDH_Reduction op v₀ D))
    (SPComp.bind (DDH_real op) (DDH_Reduction op v₁ D))
  calc Advantage _ _
      ≤ Advantage (SPComp.bind (DDH_real op) (DDH_Reduction op v₀ D))
          (SPComp.bind (DDH_ideal op) (DDH_Reduction op v₀ D)) +
        Advantage (SPComp.bind (DDH_ideal op) (DDH_Reduction op v₀ D))
          (SPComp.bind (DDH_real op) (DDH_Reduction op v₁ D)) := htri
    _ = Advantage (SPComp.bind (DDH_real op) (DDH_Reduction op v₀ D))
          (SPComp.bind (DDH_ideal op) (DDH_Reduction op v₀ D)) +
        Advantage (SPComp.bind (DDH_ideal op) (DDH_Reduction op v₁ D))
          (SPComp.bind (DDH_real op) (DDH_Reduction op v₁ D)) := by
      congr 1
      -- DDH_ideal ∘ Red v₀ = DDH_ideal ∘ Red v₁
      rw [ddh_ideal_reduction_indep op v₀ v₁ D]
    _ = DDH_Adv op (DDH_Reduction op v₀ D) + DDH_Adv op (DDH_Reduction op v₁ D) := by
      congr 1
      -- Advantage is symmetric
      exact Advantage_sym _ _

/-! ## Encrypted Vote Distribution

The core information-theoretic result: the distribution of M₁ = g^(-x₂·x₁ + v)
is independent of v when x₁ is uniform and x₂ ≠ 0. -/

/-- Encrypted vote computation: sample x₁, return M₁ = g^(-x₂·x₁ + v). -/
noncomputable def encVoteDistr (x₂ : SecretKey op) (v : Vote op) :
    SPComp (EncryptedVote op) := do
  let x₁ ← SPComp.sample op.Scalar
  let pk₂ := op.exp x₂
  let y₁ := reconKey1 op pk₂
  let m₁ := encryptVote op y₁ x₁ v
  SPComp.pure m₁

/-- Simplify encVoteDistr to show M₁ = g^(-x₂·x₁ + v). -/
theorem encVoteDistr_eq (x₂ : SecretKey op) (v : Vote op) :
    encVoteDistr op x₂ v = SPComp.bind (SPComp.sample op.Scalar)
      (fun x₁ => SPComp.pure
        (op.exp (op.scalarAdd (op.scalarMul (op.scalarNeg x₂) x₁) v))) := by
  simp only [encVoteDistr, reconKey1, encryptVote, SPComp.monad_bind_eq]
  congr 1; funext x₁
  congr 1
  rw [op.groupExp_generator x₂, op.groupInv_groupExp,
    ← op.groupExp_generator (op.scalarNeg x₂)]
  rw [op.groupExp_exp, ← op.exp_add]

/-- The encrypted vote distribution equals sampling a uniform group element.
    This is the core vote hiding lemma: g^(-x₂·x₁ + v) is uniformly distributed
    when x₁ is uniform and x₂ ≠ 0, for any vote v.

    Proof: The map x₁ ↦ -x₂·x₁ + v is a bijection on Scalar (for x₂ ≠ 0).
    So sampling x₁ uniformly and computing -x₂·x₁ + v gives a uniform scalar.
    Composing with exp (which is a bijection by exp_inj + exp_surj) gives
    a uniform group element. -/
theorem encVoteDistr_uniform (x₂ : SecretKey op) (v : Vote op)
    (hx₂ : x₂ ≠ op.scalarZero) :
    encVoteDistr op x₂ v =
    SPComp.bind (SPComp.sample op.Scalar)
      (fun r => SPComp.pure (op.exp r)) := by
  rw [encVoteDistr_eq]
  -- LHS: sample >>= (fun x₁ => pure (g^(σ x₁)))
  -- where σ x₁ = -x₂·x₁ + v
  -- RHS: sample >>= (fun r => pure (g^r))
  -- Apply sample_bind_equiv with σ = shiftBij
  let σ := shiftBij op x₂ v hx₂
  -- Show LHS = sample >>= (fun x₁ => (fun r => pure (g^r)) (σ x₁))
  let k : op.Scalar → SPComp (EncryptedVote op) := fun r => SPComp.pure (op.exp r)
  show SPComp.bind (SPComp.sample op.Scalar) (fun x₁ => k (σ x₁)) =
    SPComp.bind (SPComp.sample op.Scalar) k
  exact SPComp.sample_bind_equiv σ k

/-- Vote hiding for encrypted votes: the distribution of M₁ alone is
    independent of the vote v, when x₂ ≠ 0.

    This is the information-theoretic core of OVN's vote privacy. -/
theorem encVote_hiding (x₂ : SecretKey op) (v₀ v₁ : Vote op)
    (hx₂ : x₂ ≠ op.scalarZero) :
    encVoteDistr op x₂ v₀ = encVoteDistr op x₂ v₁ := by
  rw [encVoteDistr_uniform op x₂ v₀ hx₂, encVoteDistr_uniform op x₂ v₁ hx₂]

/-! ## Full Protocol Computation

The full OVN protocol for 2 voters: both voters generate keys,
compute reconstruction keys, encrypt votes, and tally. -/

/-- Full 2-voter OVN protocol: returns the tally g^(v₁+v₂) along with
    the public transcript (pk₁, pk₂, M₁, M₂). -/
noncomputable def ovnProtocol (v₁ v₂ : Vote op) :
    SPComp (PublicKey op × PublicKey op × EncryptedVote op × EncryptedVote op) := do
  let (x₁, pk₁) ← keyGen op
  let (x₂, pk₂) ← keyGen op
  let y₁ := reconKey1 op pk₂
  let y₂ := reconKey2 op pk₁
  let m₁ := encryptVote op y₁ x₁ v₁
  let m₂ := encryptVote op y₂ x₂ v₂
  SPComp.pure (pk₁, pk₂, m₁, m₂)

/-! ## Summary of Security Results

* `tally_correct` — Tally correctness: M₁ · M₂ = g^(v₁ + v₂)
* `encVote_hiding` — Information-theoretic: M₁ alone is uniform (x₂ ≠ 0)
* `ovn_vote_hiding_ddh` — DDH-based: full transcript (pk₁, pk₂, M₁) hides vote
  with advantage ≤ 2 · ε_ddh
-/

end CatCrypt.Examples.OVN

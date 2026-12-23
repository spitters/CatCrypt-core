/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ElectionGuard.NIZK.ChaumPedersen

/-!
# Schnorr Proof of Knowledge for ElectionGuard

Schnorr proofs of knowledge of the discrete logarithm of a guardian key commitment `K = g^x`,
over the election parameters `EGParams`, in public-key form: the verifier checks the commitment
`K` and the transcript only.

## Protocol

1. Prover samples u, sends commitment R = g^u
2. Challenge c (the Fiat-Shamir hash in the non-interactive protocol; an argument here)
3. Response v = u + c · x
4. Verify: g^v = R · K^c

## Main definitions

* `SchnorrProof`, `schnorrVerify`, `schnorrProve`, `schnorrSimulate` — proofs, verifier, honest
  prover, simulator.
* `egSchnorrSigma` — the protocol as core `dlogSigma` over `EGParams.toGroupParam`.

## Main statements

* `egSchnorrSigma_verify_iff`, `egSchnorrSigma_commit_respond`, `egSchnorrSigma_simulate`,
  `egSchnorrSigma_extract` — the components of `egSchnorrSigma` are the functions above.
* `schnorr_complete` — completeness.
* `schnorr_extract` — special soundness, with the extractor `cpExtractor`.
* `schnorrSimulate_verify`, `schnorrSimulate_shift`, `schnorr_hvzk` — the simulated transcript is
  accepted, it is the honest transcript at the response `u + c·x`, and the honest and simulated
  transcripts have the same distribution.

Completeness, special soundness, acceptance of the simulator and the shift are corollaries of
the core theorems of `linearSigma` through the component theorems of `egSchnorrSigma`.

## References

* [ElectionGuard 2.1 Spec, §3.3.2 — Guardian key generation]
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.ElectionGuard.NIZK.EGSchnorr

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.ElectionGuard
open CatCrypt.Crypto.ElectionGuard.NIZK.ChaumPedersen
open scoped ENNReal

variable {G : Type} (eg : EGParams G)

/-- A Schnorr proof `(R, v)`. -/
structure SchnorrProof where
  /-- Commitment R = g^u -/
  R : G
  /-- Response v = u + c·x -/
  v : eg.Exp

/-- Schnorr verification of the commitment `K` against the challenge `c`: `g^v = R · K^c`. -/
def schnorrVerify (K : G) (c : eg.Exp) (proof : SchnorrProof eg) : Prop :=
  eg.pow proof.v = eg.mul proof.R (eg.gexp K c)

/-- The honest Schnorr proof with witness `x`, nonce `u` and challenge `c`. -/
noncomputable def schnorrProve (x u c : eg.Exp) : SchnorrProof eg where
  R := eg.pow u
  v := eg.expAdd u (eg.expMul c x)

/-- The simulated proof for challenge `c` and response `v`: `(g^v · K^{-c}, v)`. -/
noncomputable def schnorrSimulate (K : G) (v c : eg.Exp) : SchnorrProof eg :=
  ⟨eg.mul (eg.pow v) (eg.gexp K (eg.expNeg c)), v⟩

end CatCrypt.Crypto.ElectionGuard.NIZK.EGSchnorr

/-! ## Schnorr as the linear Σ-protocol of the discrete-logarithm relation

`egSchnorrSigma eg` is core `dlogSigma` at the group parameters `eg.toGroupParam`: its
statements are guardian keys `K`, its witnesses, nonces and responses are vectors of one
exponent and its commitments are vectors of one group element. Its commitment, response,
verifier, simulator, extractor and relation are those of `schnorrProve`, `schnorrVerify`,
`schnorrSimulate`, `cpExtractor` and `K = g^x`. -/

namespace CatCrypt.Crypto.ElectionGuard.NIZK.EGSchnorr

open CatCrypt.Crypto.ElectionGuard CatCrypt.Crypto.FiatShamirROM
open CatCrypt.Crypto.ElectionGuard.NIZK.ChaumPedersen (cpExtractor expAddEquiv)
open CatCrypt.Core
open scoped ENNReal

variable {G : Type} (eg : EGParams G)

/-- The Schnorr Σ-protocol: core `dlogSigma` over `eg.toGroupParam`, with uniform key
generation. -/
noncomputable abbrev egSchnorrSigma : Sigma := dlogSigma eg.toGroupParam

/-- The relation of `egSchnorrSigma` at the witness `x` is `K = g^x`. -/
theorem egSchnorrSigma_rel_iff (K : G) (x : eg.Exp) :
    (egSchnorrSigma eg).rel K (fun _ => x) ↔ K = eg.pow x :=
  (dlogRelation_holds_iff (gp := eg.toGroupParam) K fun _ => x).trans eq_comm

/-- The honest commitment and response of `egSchnorrSigma` with witness `x` and nonce `u` are
those of `schnorrProve`. -/
theorem egSchnorrSigma_commit_respond (K : G) (x u c : eg.Exp) :
    ((egSchnorrSigma eg).commit K (fun _ => x) (fun _ => u),
      (egSchnorrSigma eg).respond K (fun _ => x) (fun _ => u) c) =
      (fun _ => (schnorrProve eg x u c).R, fun _ => (schnorrProve eg x u c).v) :=
  Prod.ext (dlogRelation_map (gp := eg.toGroupParam) K _) rfl

/-- The verifier of `egSchnorrSigma` on constant vectors is `schnorrVerify`. -/
theorem egSchnorrSigma_verify_iff (K : G) (c : eg.Exp) (π : SchnorrProof eg) :
    (egSchnorrSigma eg).verify K (fun _ => π.R) c (fun _ => π.v) = true ↔
      schnorrVerify eg K c π :=
  dlogSigma_verify_iff (gp := eg.toGroupParam) K π.R c π.v

/-- The simulator of `egSchnorrSigma` at the response `v` gives the commitment of
`schnorrSimulate`. -/
theorem egSchnorrSigma_simulate (K : G) (v c : eg.Exp) :
    (egSchnorrSigma eg).simulate K c (fun _ => v) =
      (fun _ => (schnorrSimulate eg K v c).R, fun _ => v) := by
  refine Prod.ext (funext fun _ => ?_) rfl
  change eg.mul ((dlogRelation eg.toGroupParam K).map (fun _ => v) 0) (eg.inv (eg.gexp K c)) =
    eg.mul (eg.pow v) (eg.gexp K (eg.expNeg c))
  exact congrArg₂ eg.mul (congrFun (dlogRelation_map (gp := eg.toGroupParam) K _) 0)
    (eg.toGroupParam.groupInv_groupExp K c)

/-- The extractor of `egSchnorrSigma` is `cpExtractor` (unfolding lemma of `linearSigma`'s
extractor at constant vectors). -/
theorem egSchnorrSigma_extract (K : G) (a : Fin 1 → G) (c c' v v' : eg.Exp) :
    (egSchnorrSigma eg).extract K a c (fun _ => v) c' (fun _ => v') =
      fun _ => cpExtractor eg v v' c c' := rfl

/-- Completeness of `egSchnorrSigma`. -/
theorem egSchnorrSigma_complete : (egSchnorrSigma eg).Complete := dlogSigma_complete _

/-- Special soundness of `egSchnorrSigma`. -/
theorem egSchnorrSigma_specialSound : (egSchnorrSigma eg).SpecialSound :=
  dlogSigma_specialSound _

/-- Perfect honest-verifier zero knowledge of `egSchnorrSigma`. -/
theorem egSchnorrSigma_perfectHVZK : (egSchnorrSigma eg).PerfectHVZK := dlogSigma_perfectHVZK _


/-! ## The protocol properties as corollaries of `linearSigma` -/

/-- Completeness: the honest proof for `K = g^x` is accepted (`linearSigma_complete`). -/
theorem schnorr_complete (x u c : eg.Exp) :
    schnorrVerify eg (eg.pow x) c (schnorrProve eg x u c) := by
  have hv := egSchnorrSigma_complete eg (eg.pow x) (fun _ => x)
    ((egSchnorrSigma_rel_iff eg _ x).2 rfl) (fun _ => u) c
  have hc := (Prod.mk.inj (egSchnorrSigma_commit_respond eg (eg.pow x) x u c)).1
  refine (egSchnorrSigma_verify_iff eg (eg.pow x) c (schnorrProve eg x u c)).1 ?_
  rw [← hc]
  exact hv

/-- Special soundness: two accepting proofs with the same commitment and distinct challenges
give the discrete logarithm `cpExtractor` of `K` (`linearSigma_specialSound`). -/
theorem schnorr_extract {K : G} {c₁ c₂ : eg.Exp} {π₁ π₂ : SchnorrProof eg}
    (h₁ : schnorrVerify eg K c₁ π₁) (h₂ : schnorrVerify eg K c₂ π₂) (hR : π₁.R = π₂.R)
    (hne : c₁ ≠ c₂) : K = eg.pow (cpExtractor eg π₁.v π₂.v c₁ c₂) := by
  have h₁' := (egSchnorrSigma_verify_iff eg K c₁ π₁).2 h₁
  have h₂' := (egSchnorrSigma_verify_iff eg K c₂ π₂).2 h₂
  rw [hR] at h₁'
  exact (egSchnorrSigma_rel_iff eg K _).1
    (egSchnorrSigma_specialSound eg K _ c₁ _ c₂ _ h₁' h₂' hne)

/-- The simulated proof is accepted, for every commitment `K` (`linearSigma_simVerifies`). -/
theorem schnorrSimulate_verify (K : G) (v c : eg.Exp) :
    schnorrVerify eg K c (schnorrSimulate eg K v c) := by
  have hs : (egSchnorrSigma eg).SimVerifies := linearSigma_simVerifies _ _
  have hv := hs K c (fun _ => v)
  rw [egSchnorrSigma_simulate] at hv
  exact (egSchnorrSigma_verify_iff eg K c _).1 hv

/-- For `K = g^x`, the simulated proof at the response `u + c·x` is the honest proof with
nonce `u` (`simCommit_respond`). -/
theorem schnorrSimulate_shift (x u c : eg.Exp) :
    schnorrSimulate eg (eg.pow x) (eg.expAdd u (eg.expMul c x)) c = schnorrProve eg x u c := by
  have h := ((congrArg Prod.fst (egSchnorrSigma_simulate eg (eg.pow x) _ c)).symm.trans
    (simCommit_respond (dlogRelation eg.toGroupParam (eg.pow x)) (fun _ => x) (fun _ => u)
      ((egSchnorrSigma_rel_iff eg _ x).2 rfl) c)).trans
    (dlogRelation_map (gp := eg.toGroupParam) (eg.pow x) fun _ => u)
  exact congrArg (fun R => SchnorrProof.mk R (eg.expAdd u (eg.expMul c x))) (congrFun h 0)

/-- Honest-verifier zero knowledge: for `K = g^x`, the honest proof with a uniform nonce and the
simulated proof with a uniform response have the same distribution. -/
theorem schnorr_hvzk (x c : eg.Exp) :
    SPComp.bind (SPComp.sample eg.Exp) (fun u => SPComp.pure (schnorrProve eg x u c)) =
      SPComp.bind (SPComp.sample eg.Exp)
        (fun v => SPComp.pure (schnorrSimulate eg (eg.pow x) v c)) := by
  rw [← SPComp.sample_bind_equiv (expAddEquiv eg (eg.expMul c x))
    (fun v => SPComp.pure (schnorrSimulate eg (eg.pow x) v c))]
  congr 1
  funext u
  exact congrArg SPComp.pure (schnorrSimulate_shift eg x u c).symm

end CatCrypt.Crypto.ElectionGuard.NIZK.EGSchnorr

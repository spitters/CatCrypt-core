/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ElectionGuard.NIZK.ChaumPedersen
public import CatCryptCore.Crypto.ElectionGuard.Encryption

/-!
# Cramer-Damgård-Schoenmakers (CDS) 0-or-1 Proof for ElectionGuard

The disjunctive proof that a ciphertext `ct = (α, β)` under the public key `K` encrypts 0 or 1,
in public-key form over `EGParams`: the statement is `(K, ct)` and the relation is
`∃ σ ∈ {0, 1}, ∃ ξ, ct = egEncAt K σ ξ`.

The proof is two Chaum–Pedersen transcripts: branch 0 on `(K, α, β)` and branch 1 on
`(K, α, β · K⁻¹)`; the branch challenges sum to the master challenge. The prover runs the
honest protocol on the branch of its vote and simulates the other branch.

## Main definitions

* `adjustedBeta` — `β · (K^σ₀)⁻¹`.
* `zeroOneRel` — the 0-or-1 relation on `(K, ct)`.
* `cdsProve`, `cdsVerify`, `cdsSimulate` — prover, verifier against a given master challenge,
  simulator.

* `cdsSigma` — the protocol as core `orSigma` of two `cpSigma`, on the statement `cdsStmt`.

## Main statements

* `cdsSigma_verify_iff`, `cdsSigma_commit_respond_zero`, `cdsSigma_commit_respond_one`,
  `cdsSigma_simulate` — the components of `cdsSigma` are the functions above.
* `cdsProve_verify` — completeness (from `orSigma_complete`).
* `cdsVerify_extract` — special soundness: two accepting transcripts with the same commitments
  and distinct master challenges give a witness of the 0-or-1 relation (from
  `orSigma_specialSound`).
* `cdsSimulate_verify`, `cdsProve_zero_eq_simulate`, `cdsProve_one_eq_simulate` — the simulated
  transcript is accepted, and the honest transcript is the simulated one at a reparametrisation
  of its random choices.
* `cdsSigma_statHVZKAt` — perfect HVZK of `cdsSigma` at every pair of its relation, as
  statistical HVZK at distance `0`.
* `cdsSigma_commitBoundAt` — each commitment of `cdsSigma` has probability at most `1/|Exp|`.
* `cds_soundness` — the secret-key form: an adjusted relation forces `σ ∈ {0, 1}`.

## References

* [Cramer, Damgård & Schoenmakers, Proofs of Partial Knowledge, CRYPTO '94]
* [ElectionGuard 2.1 Spec, §3.3.5]
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.ElectionGuard.NIZK.CDS

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.ElectionGuard
open CatCrypt.Crypto.ElectionGuard.Encryption
open CatCrypt.Crypto.ElectionGuard.NIZK.ChaumPedersen
open CatCrypt.Examples.OT.CyclicGroupRing (expAdd_cancel_right expSub_add expZero_add)
open scoped ENNReal

variable {G : Type} (eg : EGParams G)

/-! ## CDS Challenge Splitting -/

/-- CDS challenge split: given master challenge c and known sub-challenge cᵢ,
    the other is c - cᵢ. -/
noncomputable def cdsSplit (c cKnown : eg.Exp) : eg.Exp :=
  eg.expAdd c (eg.expNeg cKnown)

/-- The two sub-challenges sum to the master challenge. -/
theorem cdsSplit_sum (c c₀ : eg.Exp) :
    eg.expAdd c₀ (cdsSplit eg c c₀) = c := by
  change eg.expAdd c₀ (eg.expAdd c (eg.expNeg c₀)) = c
  rw [← eg.expAdd_assoc, eg.expAdd_comm c₀ c, eg.expAdd_assoc,
      eg.expAdd_neg, eg.expAdd_zero]

/-- Splitting twice returns the known sub-challenge: `c - (c - x) = x`. -/
theorem cdsSplit_cdsSplit (c x : eg.Exp) : cdsSplit eg c (cdsSplit eg c x) = x := by
  apply expAdd_cancel_right (CGR := eg.toCyclicGroupRing) _ _ (cdsSplit eg c x)
  rw [cdsSplit_sum]
  exact expSub_add (CGR := eg.toCyclicGroupRing) c _

/-! ## The 0-or-1 proof over the public key -/

/-- The adjusted second component `β · (K^σ₀)⁻¹`. -/
noncomputable def adjustedBeta (K β : G) (σ₀ : eg.Exp) : G :=
  eg.mul β (eg.inv (eg.gexp K σ₀))

/-- On an encryption of `σ`, the adjustment by `σ` leaves `K^ξ`. -/
theorem adjustedBeta_egEncAt (K : G) (σ ξ : eg.Exp) :
    adjustedBeta eg K (egEncAt eg K σ ξ).2 σ = eg.gexp K ξ := by
  simp only [adjustedBeta, egEncAt]
  rw [gexp_add, eg.mul_comm (eg.gexp K σ), eg.mul_assoc, eg.mul_inv, eg.mul_one]

/-- The 0-or-1 relation on `(K, ct)`: `σ ∈ {0, 1}` and `ct = egEncAt K σ ξ`. -/
def zeroOneRel (K : G) (ct : @Ciphertext G) (σ ξ : eg.Exp) : Prop :=
  (σ = eg.expZero ∨ σ = eg.expOne) ∧ ct = egEncAt eg K σ ξ

/-- A CDS transcript: the branch-0 and branch-1 Chaum–Pedersen transcripts. -/
abbrev CDSTranscript := CPTranscript eg × CPTranscript eg

/-- Verification against the master challenge `c`: the branch challenges sum to `c`, branch 0
satisfies the verification equations on `(K, α, β)` and branch 1 on `(K, α, β · K⁻¹)`. -/
def cdsVerify (K : G) (ct : @Ciphertext G) (c : eg.Exp) (π : CDSTranscript eg) : Prop :=
  eg.expAdd π.1.c π.2.c = c ∧ cpVerifyEq eg K ct.1 ct.2 π.1 ∧
    cpVerifyEq eg K ct.1 (adjustedBeta eg K ct.2 eg.expOne) π.2

open Classical in
/-- The honest prover for the vote `σ` with nonce `ξ`: the branch of the vote is the honest
Chaum–Pedersen transcript with nonce `u` and challenge `c - cSim`, the other branch is
simulated with challenge `cSim` and response `vSim`. -/
noncomputable def cdsProve (K : G) (ct : @Ciphertext G) (σ ξ u cSim vSim c : eg.Exp) :
    CDSTranscript eg :=
  if σ = eg.expZero then
    (cpProve eg K ξ u (cdsSplit eg c cSim),
      cpSimulate eg K ct.1 (adjustedBeta eg K ct.2 eg.expOne) vSim cSim)
  else
    (cpSimulate eg K ct.1 ct.2 vSim cSim, cpProve eg K ξ u (cdsSplit eg c cSim))

/-- The simulator: both branches simulated, branch 1 with challenge `c₁` and response `v₁`,
branch 0 with challenge `c - c₁` and response `v₀`. -/
noncomputable def cdsSimulate (K : G) (ct : @Ciphertext G) (c c₁ v₀ v₁ : eg.Exp) :
    CDSTranscript eg :=
  (cpSimulate eg K ct.1 ct.2 v₀ (cdsSplit eg c c₁),
    cpSimulate eg K ct.1 (adjustedBeta eg K ct.2 eg.expOne) v₁ c₁)

end CatCrypt.Crypto.ElectionGuard.NIZK.CDS

/-! ## CDS as the OR composition of two Chaum–Pedersen Σ-protocols

`cdsSigma eg gen₀ gen₁ gen` is core `orSigma` of `cpSigma eg gen₀` and `cpSigma eg gen₁`, with
the identity on challenges and the additive group of the exponents. The 0-or-1 statement
`(K, ct)` is the pair `cdsStmt K ct` of the DLEQ statements of the two branches; a transcript
`π` is the commitments `cdsCom π` and the response `cdsResp π`. Its verifier, honest prover and
simulator are `cdsVerify`, `cdsProve` and `cdsSimulate`. -/

namespace CatCrypt.Crypto.ElectionGuard.NIZK.CDS

open CatCrypt.Crypto.ElectionGuard CatCrypt.Crypto.FiatShamirROM CatCrypt.Examples
open CatCrypt.Crypto.ElectionGuard.Encryption
open CatCrypt.Crypto.ElectionGuard.NIZK.ChaumPedersen
open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Examples.OT.CyclicGroupRing (expAdd_cancel_right expSub_add expZero_add)
open scoped ENNReal

variable {G : Type} (eg : EGParams G)

/-- The additive group of the exponents of `eg`: that of the scalar ring of
`eg.toGroupParam`. -/
noncomputable abbrev expAddCommGroup : AddCommGroup eg.Exp :=
  (GroupParam.scalarCommRing eg.toGroupParam).toAddCommGroup

/-- The CDS Σ-protocol: the OR composition of two Chaum–Pedersen Σ-protocols. -/
noncomputable abbrev cdsSigma (gen₀ gen₁ : PMF ((G × G × G) × (Fin 1 → eg.Exp)))
    (gen : PMF (((G × G × G) × (G × G × G)) × ((Fin 1 → eg.Exp) ⊕ (Fin 1 → eg.Exp)))) :
    Sigma :=
  @orSigma (cpSigma eg gen₀) (cpSigma eg gen₁) (expAddCommGroup eg) (Equiv.refl _) gen

/-- The OR statement of `(K, ct)`: branch 0 on `(K, α, β)`, branch 1 on `(K, α, β · K⁻¹)`. -/
noncomputable def cdsStmt (K : G) (ct : @Ciphertext G) : (G × G × G) × (G × G × G) :=
  ((K, ct.1, ct.2), (K, ct.1, adjustedBeta eg K ct.2 eg.expOne))

/-- The commitments of a CDS transcript. -/
def cdsCom (π : CDSTranscript eg) : (Fin 2 → G) × (Fin 2 → G) := (π.1.com, π.2.com)

/-- The response of a CDS transcript: the branch-0 challenge and the two branch responses. -/
def cdsResp (π : CDSTranscript eg) : eg.Exp × (Fin 1 → eg.Exp) × (Fin 1 → eg.Exp) :=
  (π.1.c, fun _ => π.1.v, fun _ => π.2.v)

/-- The prover randomness of `cdsSigma` for the nonce `u`, the simulated challenge `cSim` and
the simulated response `vSim`. -/
def cdsRand (u cSim vSim : eg.Exp) :
    eg.Exp × ((Fin 1 → eg.Exp) × (Fin 1 → eg.Exp)) × ((Fin 1 → eg.Exp) × (Fin 1 → eg.Exp)) :=
  (cSim, (fun _ => u, fun _ => vSim), (fun _ => vSim, fun _ => u))

variable (gen₀ gen₁ : PMF ((G × G × G) × (Fin 1 → eg.Exp)))
  (gen : PMF (((G × G × G) × (G × G × G)) × ((Fin 1 → eg.Exp) ⊕ (Fin 1 → eg.Exp))))

/-- A witness for branch 0 of `cdsStmt K ct` is a nonce of an encryption of 0. -/
theorem cdsSigma_rel_zero_iff (K : G) (ct : @Ciphertext G) (ξ : eg.Exp) :
    (cdsSigma eg gen₀ gen₁ gen).rel (cdsStmt eg K ct) (.inl fun _ => ξ) ↔
      ct = egEncAt eg K eg.expZero ξ := by
  refine (cpSigma_rel_iff eg gen₀ K ct.1 ct.2 ξ).trans ?_
  rw [dleqRel, egEncAt, CatCrypt.Examples.OT.CyclicGroupRing.expZero_add
    (CGR := eg.toCyclicGroupRing), Prod.ext_iff]

/-- A witness for branch 1 of `cdsStmt K ct` is a nonce of an encryption of 1. -/
theorem cdsSigma_rel_one_iff (K : G) (ct : @Ciphertext G) (ξ : eg.Exp) :
    (cdsSigma eg gen₀ gen₁ gen).rel (cdsStmt eg K ct) (.inr fun _ => ξ) ↔
      ct = egEncAt eg K eg.expOne ξ := by
  refine (cpSigma_rel_iff eg gen₁ K ct.1 _ ξ).trans ⟨fun ⟨h₁, h₂⟩ => Prod.ext h₁ ?_, ?_⟩
  · rw [eq_mul_of_mul_inv_eq eg h₂, egEncAt, eg.expAdd_comm, gexp_add]
    rfl
  · rintro rfl
    exact ⟨rfl, adjustedBeta_egEncAt eg K eg.expOne ξ⟩

/-- The verifier of `cdsSigma`: `cdsVerify` holds exactly when the branch challenges sum to the
master challenge and `cdsSigma` accepts the commitments and response of the transcript. -/
theorem cdsSigma_verify_iff (K : G) (ct : @Ciphertext G) (c : eg.Exp) (π : CDSTranscript eg) :
    cdsVerify eg K ct c π ↔ eg.expAdd π.1.c π.2.c = c ∧
      (cdsSigma eg gen₀ gen₁ gen).verify (cdsStmt eg K ct) (cdsCom eg π) c (cdsResp eg π) =
        true := by
  let _i : AddCommGroup eg.Exp := expAddCommGroup eg
  change _ ↔ _ ∧ ((cpSigma eg gen₀).verify (K, ct.1, ct.2) π.1.com π.1.c (fun _ => π.1.v) &&
    (cpSigma eg gen₁).verify (K, ct.1, adjustedBeta eg K ct.2 eg.expOne) π.2.com (c - π.1.c)
      (fun _ => π.2.v)) = true
  rw [Bool.and_eq_true, cpSigma_verify_iff]
  constructor
  · rintro ⟨hs, h0, h1⟩
    have h2 : c - π.1.c = π.2.c := by
      rw [← hs]
      exact add_sub_cancel_left π.1.c π.2.c
    rw [h2]
    exact ⟨hs, h0, (cpSigma_verify_iff eg gen₁ _ _ _ π.2).2 h1⟩
  · rintro ⟨hs, h0, h1⟩
    have h2 : c - π.1.c = π.2.c := by
      rw [← hs]
      exact add_sub_cancel_left π.1.c π.2.c
    rw [h2] at h1
    exact ⟨hs, h0, (cpSigma_verify_iff eg gen₁ _ _ _ π.2).1 h1⟩

/-- For a vote 0, the honest commitments and response of `cdsSigma` are those of `cdsProve`. -/
theorem cdsSigma_commit_respond_zero (K : G) (ct : @Ciphertext G) (ξ u cSim vSim c : eg.Exp) :
    ((cdsSigma eg gen₀ gen₁ gen).commit (cdsStmt eg K ct) (.inl fun _ => ξ)
        (cdsRand eg u cSim vSim),
      (cdsSigma eg gen₀ gen₁ gen).respond (cdsStmt eg K ct) (.inl fun _ => ξ)
        (cdsRand eg u cSim vSim) c) =
      (cdsCom eg (cdsProve eg K ct eg.expZero ξ u cSim vSim c),
        cdsResp eg (cdsProve eg K ct eg.expZero ξ u cSim vSim c)) := by
  simp only [cdsProve, ↓reduceIte]
  refine Prod.ext (Prod.ext (α := Fin 2 → G) (β := Fin 2 → G) ?_ ?_) rfl
  · exact cpSigma_map eg K ct.1 ct.2 u
  · change ((cpSigma eg gen₁).simulate (K, ct.1, adjustedBeta eg K ct.2 eg.expOne) cSim
      (fun _ => vSim)).1 = _
    exact congrArg Prod.fst (cpSigma_simulate eg gen₁ K ct.1 _ vSim cSim)

/-- For a vote 1 (with `1 ≠ 0`), the honest commitments and response of `cdsSigma` are those of
`cdsProve`. -/
theorem cdsSigma_commit_respond_one (h10 : eg.expOne ≠ eg.expZero) (K : G)
    (ct : @Ciphertext G) (ξ u cSim vSim c : eg.Exp) :
    ((cdsSigma eg gen₀ gen₁ gen).commit (cdsStmt eg K ct) (.inr fun _ => ξ)
        (cdsRand eg u cSim vSim),
      (cdsSigma eg gen₀ gen₁ gen).respond (cdsStmt eg K ct) (.inr fun _ => ξ)
        (cdsRand eg u cSim vSim) c) =
      (cdsCom eg (cdsProve eg K ct eg.expOne ξ u cSim vSim c),
        cdsResp eg (cdsProve eg K ct eg.expOne ξ u cSim vSim c)) := by
  simp only [cdsProve, h10, ↓reduceIte]
  refine Prod.ext (Prod.ext (α := Fin 2 → G) (β := Fin 2 → G) ?_ ?_) rfl
  · change ((cpSigma eg gen₀).simulate (K, ct.1, ct.2) cSim (fun _ => vSim)).1 = _
    exact congrArg Prod.fst (cpSigma_simulate eg gen₀ K ct.1 ct.2 vSim cSim)
  · exact cpSigma_map eg K ct.1 _ u

/-- The simulator of `cdsSigma` with branch-0 challenge `c - c₁` gives `cdsSimulate`. -/
theorem cdsSigma_simulate (K : G) (ct : @Ciphertext G) (c c₁ v₀ v₁ : eg.Exp) :
    (cdsSigma eg gen₀ gen₁ gen).simulate (cdsStmt eg K ct) c
        (cdsSplit eg c c₁, fun _ => v₀, fun _ => v₁) =
      (cdsCom eg (cdsSimulate eg K ct c c₁ v₀ v₁),
        cdsResp eg (cdsSimulate eg K ct c c₁ v₀ v₁)) := by
  let _i : AddCommGroup eg.Exp := expAddCommGroup eg
  have h : c - cdsSplit eg c c₁ = c₁ := sub_sub_cancel c c₁
  refine Prod.ext (Prod.ext (α := Fin 2 → G) (β := Fin 2 → G) ?_ ?_) rfl
  · change ((cpSigma eg gen₀).simulate (K, ct.1, ct.2) (cdsSplit eg c c₁) (fun _ => v₀)).1 = _
    exact congrArg Prod.fst (cpSigma_simulate eg gen₀ K ct.1 ct.2 v₀ (cdsSplit eg c c₁))
  · change ((cpSigma eg gen₁).simulate (K, ct.1, adjustedBeta eg K ct.2 eg.expOne)
      (c - cdsSplit eg c c₁) (fun _ => v₁)).1 = _
    rw [h]
    exact congrArg Prod.fst (cpSigma_simulate eg gen₁ _ _ _ v₁ c₁)

/-- Completeness of `cdsSigma`. -/
theorem cdsSigma_complete : (cdsSigma eg gen₀ gen₁ gen).Complete := by
  exact @orSigma_complete (cpSigma eg gen₀) (cpSigma eg gen₁) (expAddCommGroup eg) _ gen
    (linearSigma_complete _ _) (linearSigma_complete _ _)
    (linearSigma_simVerifies _ _) (linearSigma_simVerifies _ _)

/-- Special soundness of `cdsSigma`. -/
theorem cdsSigma_specialSound : (cdsSigma eg gen₀ gen₁ gen).SpecialSound := by
  exact @orSigma_specialSound (cpSigma eg gen₀) (cpSigma eg gen₁) (expAddCommGroup eg) _ gen
    (linearSigma_specialSound _ _) (linearSigma_specialSound _ _)

/-- Honest-verifier zero knowledge of `cdsSigma` at every pair of its relation. -/
theorem cdsSigma_relHVZK : (cdsSigma eg gen₀ gen₁ gen).RelHVZK := by
  exact @orSigma_relHVZK (cpSigma eg gen₀) (cpSigma eg gen₁) (expAddCommGroup eg) _ gen
    (linearSigma_relHVZK _ _) (linearSigma_relHVZK _ _)

/-- **Perfect HVZK of `cdsSigma`** at every pair of its relation, as statistical HVZK at
distance `0`, the hypothesis of the Fiat–Shamir zero-knowledge bounds. -/
theorem cdsSigma_statHVZKAt {x : (cdsSigma eg gen₀ gen₁ gen).Stmt}
    {w : (cdsSigma eg gen₀ gen₁ gen).Wit} (h : (cdsSigma eg gen₀ gen₁ gen).rel x w) :
    (cdsSigma eg gen₀ gen₁ gen).StatHVZKAt x w 0 :=
  (cdsSigma_relHVZK eg gen₀ gen₁ gen).statHVZKAt h

/-- **Commitment bound of `cdsSigma`.** At every statement and witness, each commitment has
probability at most `1/|Exp|`: the commitment of the branch the prover knows is a Chaum–Pedersen
commitment on a uniform nonce. -/
theorem cdsSigma_commitBoundAt (x : (cdsSigma eg gen₀ gen₁ gen).Stmt)
    (w : (cdsSigma eg gen₀ gen₁ gen).Wit) :
    (cdsSigma eg gen₀ gen₁ gen).CommitBoundAt x w (1 / Fintype.card eg.Exp) := by
  rcases w with w₀ | w₁
  · exact @orSigma_commitBoundAt_inl (cpSigma eg gen₀) (cpSigma eg gen₁) (expAddCommGroup eg) _
      gen x w₀ _ (cpSigma_commitBoundAt eg gen₀ x.1 w₀)
  · exact @orSigma_commitBoundAt_inr (cpSigma eg gen₀) (cpSigma eg gen₁) (expAddCommGroup eg) _
      gen x w₁ _ (cpSigma_commitBoundAt eg gen₁ x.2 w₁)


/-! ## Completeness and special soundness as corollaries of `orSigma` -/

/-- Completeness: the honest transcript is accepted (`orSigma_complete`). -/
theorem cdsProve_verify {K : G} {ct : @Ciphertext G} {σ ξ : eg.Exp} (hr : zeroOneRel eg K ct σ ξ)
    (u cSim vSim c : eg.Exp) : cdsVerify eg K ct c (cdsProve eg K ct σ ξ u cSim vSim c) := by
  let g₀ : PMF ((G × G × G) × (Fin 1 → eg.Exp)) := PMF.pure ((K, ct.1, ct.2), fun _ => ξ)
  let g : PMF (((G × G × G) × (G × G × G)) × ((Fin 1 → eg.Exp) ⊕ (Fin 1 → eg.Exp))) :=
    PMF.pure (cdsStmt eg K ct, .inl fun _ => ξ)
  obtain ⟨hσ, hct⟩ := hr
  by_cases h0 : σ = eg.expZero
  · subst h0
    have hv := cdsSigma_complete eg g₀ g₀ g _ _
      ((cdsSigma_rel_zero_iff eg g₀ g₀ g K ct ξ).2 hct) (cdsRand eg u cSim vSim) c
    have hc := Prod.mk.inj (cdsSigma_commit_respond_zero eg g₀ g₀ g K ct ξ u cSim vSim c)
    refine (cdsSigma_verify_iff eg g₀ g₀ g K ct c _).2 ⟨?_, ?_⟩
    · simp only [cdsProve, ↓reduceIte]
      exact expSub_add (CGR := eg.toCyclicGroupRing) c cSim
    · exact (congrArg₂ (fun (a : (Fin 2 → G) × (Fin 2 → G))
        (z : eg.Exp × (Fin 1 → eg.Exp) × (Fin 1 → eg.Exp)) =>
          (cdsSigma eg g₀ g₀ g).verify (cdsStmt eg K ct) a c z) hc.1 hc.2).symm.trans hv
  · have h1 : σ = eg.expOne := hσ.resolve_left h0
    have h10 : eg.expOne ≠ eg.expZero := fun h => h0 (h1.trans h)
    subst h1
    have hv := cdsSigma_complete eg g₀ g₀ g _ _
      ((cdsSigma_rel_one_iff eg g₀ g₀ g K ct ξ).2 hct) (cdsRand eg u cSim vSim) c
    have hc := Prod.mk.inj (cdsSigma_commit_respond_one eg g₀ g₀ g h10 K ct ξ u cSim vSim c)
    refine (cdsSigma_verify_iff eg g₀ g₀ g K ct c _).2 ⟨?_, ?_⟩
    · simp only [cdsProve, h10, ↓reduceIte]
      exact cdsSplit_sum eg c cSim
    · exact (congrArg₂ (fun (a : (Fin 2 → G) × (Fin 2 → G))
        (z : eg.Exp × (Fin 1 → eg.Exp) × (Fin 1 → eg.Exp)) =>
          (cdsSigma eg g₀ g₀ g).verify (cdsStmt eg K ct) a c z) hc.1 hc.2).symm.trans hv

/-- Special soundness: two accepting transcripts with the same commitments and distinct master
challenges give a witness of the 0-or-1 relation (`orSigma_specialSound`). -/
theorem cdsVerify_extract {K : G} {ct : @Ciphertext G} {c c' : eg.Exp} {π π' : CDSTranscript eg}
    (h : cdsVerify eg K ct c π) (h' : cdsVerify eg K ct c' π') (ha₀ : π.1.a = π'.1.a)
    (hb₀ : π.1.b = π'.1.b) (ha₁ : π.2.a = π'.2.a) (hb₁ : π.2.b = π'.2.b) (hc : c ≠ c') :
    ∃ σ ξ, zeroOneRel eg K ct σ ξ := by
  let g₀ : PMF ((G × G × G) × (Fin 1 → eg.Exp)) :=
    PMF.pure ((K, ct.1, ct.2), fun _ => eg.expZero)
  let g : PMF (((G × G × G) × (G × G × G)) × ((Fin 1 → eg.Exp) ⊕ (Fin 1 → eg.Exp))) :=
    PMF.pure (cdsStmt eg K ct, .inl fun _ => eg.expZero)
  have hv := ((cdsSigma_verify_iff eg g₀ g₀ g K ct c π).1 h).2
  have hv' := ((cdsSigma_verify_iff eg g₀ g₀ g K ct c' π').1 h').2
  have hcom : cdsCom eg π = cdsCom eg π' := by
    simp only [cdsCom, CPTranscript.com, ha₀, hb₀, ha₁, hb₁]
  have hv₁ := (congrArg (fun (a : (Fin 2 → G) × (Fin 2 → G)) =>
    (cdsSigma eg g₀ g₀ g).verify (cdsStmt eg K ct) a c (cdsResp eg π)) hcom).symm.trans hv
  have hw := cdsSigma_specialSound eg g₀ g₀ g _ _ c _ c' _ hv₁ hv' hc
  have hconst : ∀ w : Fin 1 → eg.Exp, w = fun _ => w 0 :=
    fun w => funext fun i => congrArg w (Subsingleton.elim i 0)
  have key : ∀ x : (Fin 1 → eg.Exp) ⊕ (Fin 1 → eg.Exp),
      (cdsSigma eg g₀ g₀ g).rel (cdsStmt eg K ct) x → ∃ σ ξ, zeroOneRel eg K ct σ ξ := by
    rintro (w | w) hx
    · rw [hconst w] at hx
      exact ⟨eg.expZero, w 0, Or.inl rfl, (cdsSigma_rel_zero_iff eg g₀ g₀ g K ct (w 0)).1 hx⟩
    · rw [hconst w] at hx
      exact ⟨eg.expOne, w 0, Or.inr rfl, (cdsSigma_rel_one_iff eg g₀ g₀ g K ct (w 0)).1 hx⟩
  exact key _ hw

/-- The simulated transcript is accepted, for every statement. -/
theorem cdsSimulate_verify (K : G) (ct : @Ciphertext G) (c c₁ v₀ v₁ : eg.Exp) :
    cdsVerify eg K ct c (cdsSimulate eg K ct c c₁ v₀ v₁) :=
  ⟨expSub_add (CGR := eg.toCyclicGroupRing) c c₁,
    (cpSimulate_verify eg _ _ _ _ _).2, (cpSimulate_verify eg _ _ _ _ _).2⟩

/-- For a vote 0, the honest transcript is the simulated one with branch-1 challenge `cSim`,
branch-0 response `u + (c - cSim)·ξ` and branch-1 response `vSim`. -/
theorem cdsProve_zero_eq_simulate (K : G) (ξ u cSim vSim c : eg.Exp) :
    let ct := egEncAt eg K eg.expZero ξ
    cdsProve eg K ct eg.expZero ξ u cSim vSim c =
      cdsSimulate eg K ct c cSim (eg.expAdd u (eg.expMul (cdsSplit eg c cSim) ξ)) vSim := by
  intro ct
  simp only [cdsProve, ↓reduceIte, cdsSimulate]
  refine Prod.ext (cpSimulate_shift eg (x₁ := ct.1) (x₂ := ct.2) ⟨rfl, ?_⟩ u _).symm rfl
  simp only [ct, egEncAt, expZero_add (CGR := eg.toCyclicGroupRing)]

/-- For a vote 1 (with `1 ≠ 0`), the honest transcript is the simulated one with branch-1
challenge `c - cSim`, branch-0 response `vSim` and branch-1 response `u + (c - cSim)·ξ`. -/
theorem cdsProve_one_eq_simulate (h10 : eg.expOne ≠ eg.expZero) (K : G)
    (ξ u cSim vSim c : eg.Exp) :
    let ct := egEncAt eg K eg.expOne ξ
    cdsProve eg K ct eg.expOne ξ u cSim vSim c =
      cdsSimulate eg K ct c (cdsSplit eg c cSim) vSim
        (eg.expAdd u (eg.expMul (cdsSplit eg c cSim) ξ)) := by
  intro ct
  simp only [cdsProve, h10, ↓reduceIte, cdsSimulate, cdsSplit_cdsSplit]
  exact Prod.ext rfl
    (cpSimulate_shift eg ⟨rfl, adjustedBeta_egEncAt eg K eg.expOne ξ⟩ u _).symm

/-! ## Honest-verifier zero knowledge in distribution -/

/-- The honest CDS transcript for the vote `σ` with nonce `ξ` on `egEncAt K σ ξ`: a uniform
master challenge `c`, then uniform prover randomness `u`, `cSim`, `vSim`. -/
noncomputable def cdsProveS (K : G) (σ ξ : eg.Exp) : SPComp (CDSTranscript eg) :=
  SPComp.bind (SPComp.sample eg.Exp) fun c =>
    SPComp.bind (SPComp.sample eg.Exp) fun u =>
      SPComp.bind (SPComp.sample eg.Exp) fun cSim =>
        SPComp.bind (SPComp.sample eg.Exp) fun vSim =>
          SPComp.pure (cdsProve eg K (egEncAt eg K σ ξ) σ ξ u cSim vSim c)

/-- The simulated CDS transcript on the statement `(K, ct)`: a uniform master challenge `c`, then
uniform `c₁`, `v₀`, `v₁`. -/
noncomputable def cdsSimS (K : G) (ct : @Ciphertext G) : SPComp (CDSTranscript eg) :=
  SPComp.bind (SPComp.sample eg.Exp) fun c =>
    SPComp.bind (SPComp.sample eg.Exp) fun c₁ =>
      SPComp.bind (SPComp.sample eg.Exp) fun v₀ =>
        SPComp.bind (SPComp.sample eg.Exp) fun v₁ =>
          SPComp.pure (cdsSimulate eg K ct c c₁ v₀ v₁)

/-- The simulated CDS transcript is heap-independent. -/
theorem cdsSimS_isPure (K : G) (ct : @Ciphertext G) : SPComp.IsPure (cdsSimS eg K ct) :=
  SPComp.bind_isPure (SPComp.sample_isPure _) fun _ =>
    SPComp.bind_isPure (SPComp.sample_isPure _) fun _ =>
      SPComp.bind_isPure (SPComp.sample_isPure _) fun _ =>
        SPComp.bind_isPure (SPComp.sample_isPure _) fun _ => SPComp.pure_isPure _

/-- **Honest-verifier zero knowledge of the CDS proof.** For a vote `σ ∈ {0, 1}` (with `1 ≠ 0`)
and every nonce `ξ`, the honest transcript on `egEncAt K σ ξ` and the simulated transcript on the
same statement have the same distribution. -/
theorem cds_hvzk (h10 : eg.expOne ≠ eg.expZero) (K : G) {σ : eg.Exp}
    (hσ : σ = eg.expZero ∨ σ = eg.expOne) (ξ : eg.Exp) :
    cdsProveS eg K σ ξ = cdsSimS eg K (egEncAt eg K σ ξ) := by
  unfold cdsProveS cdsSimS
  congr 1
  funext c
  rcases hσ with rfl | rfl
  · simp only [cdsProve_zero_eq_simulate]
    rw [SPComp.isPure_bind_comm _ _ _ (SPComp.sample_isPure _) (SPComp.sample_isPure _)]
    congr 1
    funext cSim
    exact SPComp.sample_bind_equiv (expAddEquiv eg (eg.expMul (cdsSplit eg c cSim) ξ))
      (fun v₀ => SPComp.bind (SPComp.sample eg.Exp) fun v₁ =>
        SPComp.pure (cdsSimulate eg K (egEncAt eg K eg.expZero ξ) c cSim v₀ v₁))
  · simp only [cdsProve_one_eq_simulate eg h10]
    have hsplit : ∀ u : eg.Exp,
        SPComp.bind (SPComp.sample eg.Exp) (fun cSim =>
          SPComp.bind (SPComp.sample eg.Exp) fun vSim =>
            SPComp.pure (cdsSimulate eg K (egEncAt eg K eg.expOne ξ) c (cdsSplit eg c cSim) vSim
              (eg.expAdd u (eg.expMul (cdsSplit eg c cSim) ξ)))) =
        SPComp.bind (SPComp.sample eg.Exp) (fun c₁ =>
          SPComp.bind (SPComp.sample eg.Exp) fun vSim =>
            SPComp.pure (cdsSimulate eg K (egEncAt eg K eg.expOne ξ) c c₁ vSim
              (eg.expAdd u (eg.expMul c₁ ξ)))) := fun u =>
      SPComp.sample_bind_equiv
        (Function.Involutive.toPerm (cdsSplit eg c) (cdsSplit_cdsSplit eg c))
        (fun c₁ => SPComp.bind (SPComp.sample eg.Exp) fun vSim =>
          SPComp.pure (cdsSimulate eg K (egEncAt eg K eg.expOne ξ) c c₁ vSim
            (eg.expAdd u (eg.expMul c₁ ξ))))
    simp only [hsplit]
    rw [SPComp.isPure_bind_comm _ _ _ (SPComp.sample_isPure _) (SPComp.sample_isPure _)]
    congr 1
    funext c₁
    rw [SPComp.isPure_bind_comm _ _ _ (SPComp.sample_isPure _) (SPComp.sample_isPure _)]
    congr 1
    funext v₀
    exact SPComp.sample_bind_equiv (expAddEquiv eg (eg.expMul c₁ ξ))
      (fun v₁ => SPComp.pure (cdsSimulate eg K (egEncAt eg K eg.expOne ξ) c c₁ v₀ v₁))

/-! ## Secret-key form

From `g^{s(σ+ξ)} = g^{sσ₀} · g^{sξ}` (the adjusted statement for σ₀ ∈ {0,1}), injectivity of
`pow` and cancellation of `sξ` give `sσ = sσ₀`, and since `s ≠ 0` the bijection `expMul s`
gives `σ = σ₀`. -/

/-- Multiplicative cancellation: `s · a = s · b → a = b` when `s ≠ 0`. -/
theorem expMul_cancel_left (s a b : eg.Exp) (hs : s ≠ eg.expZero)
    (h : eg.expMul s a = eg.expMul s b) : a = b := by
  have ha : eg.expDiv (eg.expMul a s) s = a := eg.mul_div_cancel a s hs
  have hb : eg.expDiv (eg.expMul b s) s = b := eg.mul_div_cancel b s hs
  rw [← ha, ← hb]
  congr 1
  rw [eg.expMul_comm' a s, eg.expMul_comm' b s]
  exact h

/-- If the adjusted DLEQ relation holds for σ₀, then σ = σ₀.
    From `g^{s(σ+ξ)} = g^{sσ₀} · g^{sξ}`, derive `σ = σ₀`. -/
theorem adjusted_implies_eq (s ξ σ σ₀ : eg.Exp) (hs : s ≠ eg.expZero)
    (h : eg.pow (eg.expMul s (eg.expAdd σ ξ))
       = eg.mul (eg.pow (eg.expMul s σ₀)) (eg.pow (eg.expMul s ξ))) :
    σ = σ₀ := by
  rw [← eg.pow_add] at h
  have h2 := eg.pow_bij.1 h
  rw [eg.expMul_add] at h2
  have h4 := @expAdd_cancel_right G eg.toCyclicGroupRing
    (eg.expMul s σ) (eg.expMul s σ₀) (eg.expMul s ξ) h2
  exact expMul_cancel_left eg s σ σ₀ hs h4

/-- CDS soundness in secret-key form: if at least one adjusted relation holds and s ≠ 0, then
σ ∈ {0,1}. -/
theorem cds_soundness (s ξ σ : eg.Exp) (hs : s ≠ eg.expZero)
    (h : eg.pow (eg.expMul s (eg.expAdd σ ξ))
        = eg.mul (eg.pow (eg.expMul s eg.expZero)) (eg.pow (eg.expMul s ξ))
      ∨ eg.pow (eg.expMul s (eg.expAdd σ ξ))
        = eg.mul (eg.pow (eg.expMul s eg.expOne)) (eg.pow (eg.expMul s ξ))) :
    σ = eg.expZero ∨ σ = eg.expOne := by
  rcases h with h0 | h1
  · exact Or.inl (adjusted_implies_eq eg s ξ σ eg.expZero hs h0)
  · exact Or.inr (adjusted_implies_eq eg s ξ σ eg.expOne hs h1)

end CatCrypt.Crypto.ElectionGuard.NIZK.CDS

/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ElectionGuard.NIZK.GroupParam
public import CatCryptCore.Crypto.FiatShamirROM.LinearRelation
public import CatCryptCore.Crypto.ElectionGuard.Group
public import CatCryptCore.Examples.Sigma
public import CatCryptCore.Crypto.Advantage

/-!
# Chaum-Pedersen DLEQ Proof for ElectionGuard

The Chaum-Pedersen proof of discrete-log equality over the election parameters `EGParams`, in
public-key form: the statement is a triple `(h, x₁, x₂)` of group elements, and the relation is
`∃ w, x₁ = g^w ∧ x₂ = h^w`. In ElectionGuard it proves a partial decryption `Mᵢ = α^{sᵢ}`
against the guardian key `Kᵢ = g^{sᵢ}` (statement `(α, Kᵢ, Mᵢ)`), and it is the branch proof of
the 0-or-1 proof in `NIZK/CDS.lean`.

## Protocol (§3.3.5 of the spec)

1. **Commit**: the prover samples `u` and sends `(a, b) = (g^u, h^u)`.
2. **Challenge**: `c` (the Fiat–Shamir hash in the non-interactive protocol; an argument here).
3. **Response**: `v = u + c·w`.
4. **Verify**: `g^v = a · x₁^c` and `h^v = b · x₂^c`.

## Main definitions

* `CPTranscript` — a transcript `(a, b, c, v)`.
* `dleqRel` — the relation `x₁ = g^w ∧ x₂ = h^w`.
* `cpProve`, `cpVerifyEq`, `cpVerify`, `cpSimulate` — prover, verification equations, verifier
  against a given challenge, simulator.
* `cpExtractor` — the witness `(v₁ - v₂)/(c₁ - c₂)`.
* `cpSigma` — the protocol as core `dleqSigma` over `EGParams.toGroupParam`.

## Main statements

* `cpSigma_verify_iff`, `cpSigma_commit_respond`, `cpSigma_simulate`, `cpSigma_extract` — the
  components of `cpSigma` are the functions above.
* `cpProve_verify` — completeness.
* `cpVerifyEq_extract` — special soundness: two accepting transcripts with the same commitment
  and distinct challenges give a witness.
* `cpSimulate_verify`, `cpSimulate_shift`, `cp_hvzk` — the simulated transcript is accepted, it
  is the honest transcript at the response `u + c·w`, and the honest and simulated transcripts
  have the same distribution.
* `cpExtractor_correct` — the extractor on two responses with the same nonce.
* `cpSigma_commitBoundAt` — each commitment of `cpSigma` has probability at most `1/|Exp|`.

Completeness, special soundness, acceptance of the simulator and the shift are corollaries of
`linearSigma_complete`, `linearSigma_specialSound`, `linearSigma_simVerifies` and
`simCommit_respond` through the component theorems of `cpSigma`.

## References

* [Chaum & Pedersen, Wallet Databases with Observers, CRYPTO '92]
* [ElectionGuard 2.1 Spec, §3.3.5]
-/

@[expose] public section
set_option autoImplicit false


namespace CatCrypt.Crypto.ElectionGuard.NIZK.ChaumPedersen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.ElectionGuard
open CatCrypt.Examples.OT.CyclicGroupRing
  (expAdd_cancel_right expAdd_cancel_left neg_expMul expMul_neg expAdd_mul expSub_add
    elemPow_add)
open scoped ENNReal

variable {G : Type} (eg : EGParams G)

/-! ## Group and exponent identities -/

/-- `a - b ≠ 0` for distinct exponents. -/
theorem expAdd_expNeg_ne_zero {a b : eg.Exp} (hab : a ≠ b) :
    eg.expAdd a (eg.expNeg b) ≠ eg.expZero := by
  intro h0
  apply hab
  calc a = eg.expAdd a (eg.expAdd (eg.expNeg b) b) := by
          rw [eg.expAdd_comm (eg.expNeg b), eg.expAdd_neg, eg.expAdd_zero]
    _ = eg.expAdd (eg.expAdd a (eg.expNeg b)) b := (eg.expAdd_assoc _ _ _).symm
    _ = b := by rw [h0, eg.expAdd_comm, eg.expAdd_zero]

/-- `g^a` is the generator raised to `a`. -/
theorem gexp_gen (a : eg.Exp) : eg.gexp eg.gen a = eg.pow a := by
  rw [← eg.pow_one, EGParams.gexp,
    CatCryptCore.Examples.CyclicGroupDDH.CyclicGroup.elemPow_pow (CG := eg.toCyclicGroup),
    eg.expOne_mul]

/-- `y^{a+b} = y^a · y^b`. -/
theorem gexp_add (y : G) (a b : eg.Exp) :
    eg.gexp y (eg.expAdd a b) = eg.mul (eg.gexp y a) (eg.gexp y b) :=
  elemPow_add (CGR := eg.toCyclicGroupRing) y a b

/-- `x · z⁻¹ = y` gives `x = y · z`. -/
theorem eq_mul_of_mul_inv_eq {x y z : G} (h : eg.mul x (eg.inv z) = y) : x = eg.mul y z := by
  rw [← h, eg.mul_assoc, eg.mul_comm (eg.inv z), eg.mul_inv, eg.mul_one]

/-! ## Special Soundness

Given two accepting transcripts (a, b, c₁, v₁) and (a, b, c₂, v₂) with c₁ ≠ c₂:
  g^{v₁} = a · α^{c₁}  and  g^{v₂} = a · α^{c₂}
  ⟹ g^{v₁-v₂} = α^{c₁-c₂}
  ⟹ α = g^{(v₁-v₂)/(c₁-c₂)}

So ξ = (v₁-v₂) · (c₁-c₂)⁻¹. -/

/-- The extractor for Chaum-Pedersen special soundness.
    Given v₁, v₂, c₁, c₂ with c₁ ≠ c₂, extract ξ = (v₁-v₂)/(c₁-c₂). -/
noncomputable def cpExtractor (v₁ v₂ c₁ c₂ : eg.Exp) : eg.Exp :=
  eg.expDiv (eg.expAdd v₁ (eg.expNeg v₂)) (eg.expAdd c₁ (eg.expNeg c₂))

/-- The extractor recovers the witness from two transcripts with the same u. -/
theorem cpExtractor_correct (u c₁ c₂ ξ : eg.Exp) (hne : c₁ ≠ c₂) :
    let v₁ := eg.expAdd u (eg.expMul c₁ ξ)
    let v₂ := eg.expAdd u (eg.expMul c₂ ξ)
    cpExtractor eg v₁ v₂ c₁ c₂ = ξ := by
  simp only [cpExtractor]
  have hne_sub : eg.expAdd c₁ (eg.expNeg c₂) ≠ eg.expZero := expAdd_expNeg_ne_zero eg hne
  -- the numerator `(u + c₁ξ) - (u + c₂ξ)` is `(c₁ - c₂)ξ`, by right cancellation of `u + c₂ξ`
  have hnum : eg.expAdd (eg.expAdd u (eg.expMul c₁ ξ))
      (eg.expNeg (eg.expAdd u (eg.expMul c₂ ξ)))
    = eg.expMul (eg.expAdd c₁ (eg.expNeg c₂)) ξ := by
    apply @expAdd_cancel_right G eg.toCyclicGroupRing _ _
      (eg.expAdd u (eg.expMul c₂ ξ))
    rw [eg.expAdd_assoc, eg.expAdd_comm (eg.expNeg _) _, eg.expAdd_neg, eg.expAdd_zero]
    rw [@expAdd_mul G eg.toCyclicGroupRing, @neg_expMul G eg.toCyclicGroupRing,
        eg.expAdd_assoc (eg.expMul c₁ ξ)]
    have hcancel : eg.expAdd (eg.expNeg (eg.expMul c₂ ξ))
        (eg.expAdd u (eg.expMul c₂ ξ)) = u := by
      rw [← eg.expAdd_assoc, eg.expAdd_comm (eg.expNeg _) u, eg.expAdd_assoc,
          eg.expAdd_comm (eg.expNeg (eg.expMul c₂ ξ)) (eg.expMul c₂ ξ),
          eg.expAdd_neg, eg.expAdd_zero]
    rw [hcancel, eg.expAdd_comm]
  rw [hnum, eg.expMul_comm']
  exact eg.mul_div_cancel _ _ hne_sub

/-! ## The protocol over public group elements -/

/-- A Chaum–Pedersen transcript `(a, b, c, v)`: commitments, challenge, response. -/
structure CPTranscript where
  /-- First commitment `g^u`. -/
  a : G
  /-- Second commitment `h^u`. -/
  b : G
  /-- Challenge. -/
  c : eg.Exp
  /-- Response `u + c·w`. -/
  v : eg.Exp

/-- The DLEQ relation on the statement `(h, x₁, x₂)`: `x₁ = g^w` and `x₂ = h^w`. -/
def dleqRel (h x₁ x₂ : G) (w : eg.Exp) : Prop :=
  x₁ = eg.pow w ∧ x₂ = eg.gexp h w

/-- The honest transcript with witness `w`, nonce `u` and challenge `c`. -/
noncomputable def cpProve (h : G) (w u c : eg.Exp) : CPTranscript eg :=
  ⟨eg.pow u, eg.gexp h u, c, eg.expAdd u (eg.expMul c w)⟩

/-- The verification equations `g^v = a · x₁^c` and `h^v = b · x₂^c`. -/
def cpVerifyEq (h x₁ x₂ : G) (π : CPTranscript eg) : Prop :=
  eg.pow π.v = eg.mul π.a (eg.gexp x₁ π.c) ∧ eg.gexp h π.v = eg.mul π.b (eg.gexp x₂ π.c)

/-- Verification against the challenge `c`: the transcript carries `c` and satisfies the
verification equations. -/
def cpVerify (h x₁ x₂ : G) (c : eg.Exp) (π : CPTranscript eg) : Prop :=
  c = π.c ∧ cpVerifyEq eg h x₁ x₂ π

/-- The simulated transcript for challenge `c` and response `v`:
`(g^v · x₁^{-c}, h^v · x₂^{-c}, c, v)`. -/
noncomputable def cpSimulate (h x₁ x₂ : G) (v c : eg.Exp) : CPTranscript eg :=
  ⟨eg.mul (eg.pow v) (eg.gexp x₁ (eg.expNeg c)), eg.mul (eg.gexp h v) (eg.gexp x₂ (eg.expNeg c)),
    c, v⟩

end CatCrypt.Crypto.ElectionGuard.NIZK.ChaumPedersen

/-! ## Chaum–Pedersen as the linear Σ-protocol of the DLEQ relation

`cpSigma eg gen` is core `dleqSigma` at the group parameters `eg.toGroupParam`: its statements
are triples `(h, x₁, x₂)`, its witnesses, nonces and responses are vectors of one exponent and
its commitments are pairs. Its commitment, response, verifier, simulator, extractor and
relation are those of `cpProve`, `cpVerifyEq`, `cpSimulate`, `cpExtractor` and `dleqRel`. -/

namespace CatCrypt.Crypto.ElectionGuard.NIZK.ChaumPedersen

open CatCrypt.Crypto.ElectionGuard CatCrypt.Crypto.FiatShamirROM
open CatCrypt.Core
open CatCrypt.Examples.OT.CyclicGroupRing (expSub_add)
open scoped ENNReal

variable {G : Type} (eg : EGParams G)

/-- The commitment pair `![a, b]` of a transcript. -/
def CPTranscript.com (π : CPTranscript eg) : Fin 2 → G := ![π.a, π.b]

/-- The Chaum–Pedersen Σ-protocol: core `dleqSigma` over `eg.toGroupParam`, with generator
`gen` of statement–witness pairs. -/
noncomputable abbrev cpSigma (gen : PMF ((G × G × G) × (Fin 1 → eg.Exp))) : Sigma :=
  dleqSigma eg.toGroupParam gen

variable (gen : PMF ((G × G × G) × (Fin 1 → eg.Exp)))

/-- The relation of `cpSigma` at the witness `w` is `dleqRel`. -/
theorem cpSigma_rel_iff (h x₁ x₂ : G) (w : eg.Exp) :
    (cpSigma eg gen).rel (h, x₁, x₂) (fun _ => w) ↔ dleqRel eg h x₁ x₂ w :=
  (dleqRelation_holds_iff (gp := eg.toGroupParam) h x₁ x₂ fun _ => w).trans
    ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩

/-- The linear map of the DLEQ relation over `eg.toGroupParam` at the exponent `v`. -/
theorem cpSigma_map (h x₁ x₂ : G) (v : eg.Exp) :
    (dleqRelation eg.toGroupParam h x₁ x₂).map (fun _ => v) = ![eg.pow v, eg.gexp h v] := by
  funext i
  fin_cases i
  · change eg.mul (eg.gexp eg.gen v) eg.one = eg.pow v
    rw [eg.mul_one, gexp_gen]
  · change eg.mul (eg.gexp h v) eg.one = eg.gexp h v
    rw [eg.mul_one]

/-- The honest commitment and response of `cpSigma` with witness `w` and nonce `u` are those
of `cpProve`. -/
theorem cpSigma_commit_respond (h x₁ x₂ : G) (w u c : eg.Exp) :
    ((cpSigma eg gen).commit (h, x₁, x₂) (fun _ => w) (fun _ => u),
      (cpSigma eg gen).respond (h, x₁, x₂) (fun _ => w) (fun _ => u) c) =
      ((cpProve eg h w u c).com, fun _ => (cpProve eg h w u c).v) :=
  Prod.ext (cpSigma_map eg h x₁ x₂ u) rfl

/-- The verifier of `cpSigma` accepts the commitments, challenge and response of `π` exactly when
`π` satisfies the verification equations. -/
theorem cpSigma_verify_iff (h x₁ x₂ : G) (π : CPTranscript eg) :
    (cpSigma eg gen).verify (h, x₁, x₂) π.com π.c (fun _ => π.v) = true ↔
      cpVerifyEq eg h x₁ x₂ π := by
  change decide (_ = _) = true ↔ _
  rw [decide_eq_true_iff, cpSigma_map]
  exact ⟨fun hf => ⟨congrFun hf 0, congrFun hf 1⟩, fun ⟨h0, h1⟩ => funext fun i => by
    fin_cases i
    exacts [h0, h1]⟩

/-- The simulator of `cpSigma` at the response `v` gives the commitments of `cpSimulate`. -/
theorem cpSigma_simulate (h x₁ x₂ : G) (v c : eg.Exp) :
    (cpSigma eg gen).simulate (h, x₁, x₂) c (fun _ => v) =
      ((cpSimulate eg h x₁ x₂ v c).com, fun _ => v) := by
  refine Prod.ext ?_ rfl
  change (dleqRelation eg.toGroupParam h x₁ x₂).simCommit c (fun _ => v) = _
  have hinv (x : G) : eg.inv (eg.gexp x c) = eg.gexp x (eg.expNeg c) :=
    eg.toGroupParam.groupInv_groupExp x c
  funext i
  fin_cases i
  · change eg.mul ((dleqRelation eg.toGroupParam h x₁ x₂).map (fun _ => v) 0)
      (eg.inv (eg.gexp x₁ c)) = eg.mul (eg.pow v) (eg.gexp x₁ (eg.expNeg c))
    rw [cpSigma_map, hinv]
    rfl
  · change eg.mul ((dleqRelation eg.toGroupParam h x₁ x₂).map (fun _ => v) 1)
      (eg.inv (eg.gexp x₂ c)) = eg.mul (eg.gexp h v) (eg.gexp x₂ (eg.expNeg c))
    rw [cpSigma_map, hinv]
    rfl

/-- The extractor of `cpSigma` is `cpExtractor` (unfolding lemma of `linearSigma`'s extractor
at constant vectors). -/
theorem cpSigma_extract (s : G × G × G) (a : Fin 2 → G) (c c' v v' : eg.Exp) :
    (cpSigma eg gen).extract s a c (fun _ => v) c' (fun _ => v') =
      fun _ => cpExtractor eg v v' c c' := rfl

/-- Completeness of `cpSigma`. -/
theorem cpSigma_complete : (cpSigma eg gen).Complete := linearSigma_complete _ _

/-- Special soundness of `cpSigma`. -/
theorem cpSigma_specialSound : (cpSigma eg gen).SpecialSound := linearSigma_specialSound _ _

/-- Perfect honest-verifier zero knowledge of `cpSigma`, for a generator supported on the
relation. -/
theorem cpSigma_perfectHVZK (hgen : ∀ s w, (s, w) ∈ gen.support → (cpSigma eg gen).rel s w) :
    (cpSigma eg gen).PerfectHVZK :=
  linearSigma_perfectHVZK _ _ hgen

/-- **Commitment bound of `cpSigma`.** At every statement and witness, each commitment has
probability at most `1/|Exp|` under a uniform nonce `u`: its first component `g^u` determines
`u`. -/
theorem cpSigma_commitBoundAt (s : G × G × G) (w : Fin 1 → eg.Exp) :
    (cpSigma eg gen).CommitBoundAt s w (1 / Fintype.card eg.Exp) := by
  classical
  intro a
  obtain ⟨h, x₁, x₂⟩ := s
  refine le_trans (MeasureTheory.measure_mono
    (μ := (PMF.uniformFintype (Fin 1 → eg.Exp)).toOuterMeasure)
    (t := {u : Fin 1 → eg.Exp | eg.pow (u 0) = a 0}) fun u hu => ?_) ?_
  · have hu0 : (fun _ => u 0 : Fin 1 → eg.Exp) = u := funext fun i => by
      fin_cases i
      rfl
    have hu' : (dleqRelation eg.toGroupParam h x₁ x₂).map (fun _ => u 0) = a := by
      rw [hu0]
      exact hu
    rw [cpSigma_map] at hu'
    exact congrFun hu' 0
  · rw [PMF.toOuterMeasure_uniformFintype_apply]
    have hc : Fintype.card (Fin 1 → eg.Exp) = Fintype.card eg.Exp := by simp
    have h1 : Fintype.card {u : Fin 1 → eg.Exp | eg.pow (u 0) = a 0} ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun u v => Subtype.ext (funext fun i => by
        fin_cases i
        exact eg.pow_bij.1 (u.2.trans v.2.symm))
    rw [hc]
    gcongr
    exact_mod_cast h1


/-- Two transcripts with the same commitment pair, challenge and response are equal. -/
theorem CPTranscript.eq_of_com {π π' : CPTranscript eg} (h : π.com = π'.com) (hc : π.c = π'.c)
    (hv : π.v = π'.v) : π = π' := by
  obtain ⟨a, b, c, v⟩ := π
  obtain ⟨a', b', c', v'⟩ := π'
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [CPTranscript.com, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 hc hv
  subst h0 h1 hc hv
  rfl

/-! ## The protocol properties as corollaries of `linearSigma` -/

/-- Completeness: the honest transcript is accepted (`linearSigma_complete`). -/
theorem cpProve_verify {h x₁ x₂ : G} {w : eg.Exp} (hw : dleqRel eg h x₁ x₂ w) (u c : eg.Exp) :
    cpVerify eg h x₁ x₂ c (cpProve eg h w u c) := by
  let gen : PMF ((G × G × G) × (Fin 1 → eg.Exp)) := PMF.pure ((h, x₁, x₂), fun _ => w)
  have hv := cpSigma_complete eg gen (h, x₁, x₂) (fun _ => w)
    ((cpSigma_rel_iff eg gen h x₁ x₂ w).2 hw) (fun _ => u) c
  have hc := (Prod.mk.inj (cpSigma_commit_respond eg gen h x₁ x₂ w u c)).1
  refine ⟨rfl, (cpSigma_verify_iff eg gen h x₁ x₂ (cpProve eg h w u c)).1 ?_⟩
  rw [← hc]
  exact hv

/-- Special soundness: two transcripts satisfying the verification equations with the same
commitments and distinct challenges give the witness `cpExtractor` (`linearSigma_specialSound`).
-/
theorem cpVerifyEq_extract {h x₁ x₂ : G} {π₁ π₂ : CPTranscript eg}
    (h₁ : cpVerifyEq eg h x₁ x₂ π₁) (h₂ : cpVerifyEq eg h x₁ x₂ π₂) (ha : π₁.a = π₂.a)
    (hb : π₁.b = π₂.b) (hc : π₁.c ≠ π₂.c) :
    dleqRel eg h x₁ x₂ (cpExtractor eg π₁.v π₂.v π₁.c π₂.c) := by
  let gen : PMF ((G × G × G) × (Fin 1 → eg.Exp)) :=
    PMF.pure ((h, x₁, x₂), fun _ => eg.expZero)
  have h₁' := (cpSigma_verify_iff eg gen h x₁ x₂ π₁).2 h₁
  have h₂' := (cpSigma_verify_iff eg gen h x₁ x₂ π₂).2 h₂
  have hcom : π₁.com = π₂.com := by rw [CPTranscript.com, CPTranscript.com, ha, hb]
  rw [hcom] at h₁'
  have hw := cpSigma_specialSound eg gen (h, x₁, x₂) π₂.com π₁.c (fun _ => π₁.v) π₂.c
    (fun _ => π₂.v) h₁' h₂' hc
  exact (cpSigma_rel_iff eg gen h x₁ x₂ _).1 hw

/-- The simulated transcript is accepted, for every statement (`linearSigma_simVerifies`). -/
theorem cpSimulate_verify (h x₁ x₂ : G) (v c : eg.Exp) :
    cpVerify eg h x₁ x₂ c (cpSimulate eg h x₁ x₂ v c) := by
  let gen : PMF ((G × G × G) × (Fin 1 → eg.Exp)) :=
    PMF.pure ((h, x₁, x₂), fun _ => eg.expZero)
  have hs : (cpSigma eg gen).SimVerifies := linearSigma_simVerifies _ _
  have hv := hs (h, x₁, x₂) c (fun _ => v)
  rw [cpSigma_simulate] at hv
  exact ⟨rfl, (cpSigma_verify_iff eg gen h x₁ x₂ _).1 hv⟩

/-- On a true statement, the simulated transcript at the response `u + c·w` is the honest
transcript with nonce `u` (`simCommit_respond`). -/
theorem cpSimulate_shift {h x₁ x₂ : G} {w : eg.Exp} (hw : dleqRel eg h x₁ x₂ w) (u c : eg.Exp) :
    cpSimulate eg h x₁ x₂ (eg.expAdd u (eg.expMul c w)) c = cpProve eg h w u c := by
  let gen : PMF ((G × G × G) × (Fin 1 → eg.Exp)) := PMF.pure ((h, x₁, x₂), fun _ => w)
  refine CPTranscript.eq_of_com eg ?_ rfl rfl
  exact ((congrArg Prod.fst (cpSigma_simulate eg gen h x₁ x₂ _ c)).symm.trans
    (simCommit_respond (dleqRelation eg.toGroupParam h x₁ x₂) (fun _ => w) (fun _ => u)
      ((cpSigma_rel_iff eg gen h x₁ x₂ w).2 hw) c)).trans (cpSigma_map eg h x₁ x₂ u)

/-- Translation `u ↦ u + k` of exponents. -/
noncomputable def expAddEquiv (k : eg.Exp) : eg.Exp ≃ eg.Exp where
  toFun u := eg.expAdd u k
  invFun v := eg.expAdd v (eg.expNeg k)
  left_inv u := by
    change eg.expAdd (eg.expAdd u k) (eg.expNeg k) = u
    rw [eg.expAdd_assoc, eg.expAdd_neg, eg.expAdd_zero]
  right_inv v := expSub_add (CGR := eg.toCyclicGroupRing) v k

/-- Honest-verifier zero knowledge: on a true statement, the honest transcript with a uniform
nonce and the simulated transcript with a uniform response have the same distribution. -/
theorem cp_hvzk {h x₁ x₂ : G} {w : eg.Exp} (hw : dleqRel eg h x₁ x₂ w) (c : eg.Exp) :
    SPComp.bind (SPComp.sample eg.Exp) (fun u => SPComp.pure (cpProve eg h w u c)) =
      SPComp.bind (SPComp.sample eg.Exp) (fun v => SPComp.pure (cpSimulate eg h x₁ x₂ v c)) := by
  rw [← SPComp.sample_bind_equiv (expAddEquiv eg (eg.expMul c w))
    (fun v => SPComp.pure (cpSimulate eg h x₁ x₂ v c))]
  congr 1
  funext u
  exact congrArg SPComp.pure (cpSimulate_shift eg hw u c).symm


end CatCrypt.Crypto.ElectionGuard.NIZK.ChaumPedersen

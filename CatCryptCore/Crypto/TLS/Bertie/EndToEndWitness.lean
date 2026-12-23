/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.EndToEnd

/-!
# A witness of the end-to-end bound of TLS 1.3 over Bertie

`tls_bertie_e2e_spec_num` at one-byte records, one connection, one sequence number, the store
of the three public constants, the KEM operations of the extraction under the contract
(`kemThreaded`), an adversary that returns `true` without a query, and a record schedule that
returns `true` without a query. The adversary asks no query and draws no scalar, so the query
bound is `n = 0` and the scalar bound is `nd = 0`; the hypotheses of the theorem hold, and the
numeric remainder of the bound is `4 · 3² / 2^256 + 0 · 2^-126 < 1`. The other terms of the
bound are advantages of the reductions of the statement at this adversary.

## Main results

* `WitnessBound`: the bound at this instance.
* `tls_bertie_e2e_witness`, `tls_bertie_e2e_spec_num_witness`: the bound, from the general
  statement and from its numeric form, with the remainder below `1`.
-/

@[expose] public section

set_option autoImplicit false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.EndToEndWitness

open CatCrypt.Core CatCrypt.Prob CatCrypt.NonUniform CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.AKE.RecordView
open CatCrypt.Crypto.TLS.Bertie
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleHub CatCrypt.Crypto.TLS.Bertie.HandleBytes
open CatCrypt.Crypto.TLS.Bertie.RecordBound CatCrypt.Crypto.TLS.Bertie.RecordLink
open CatCrypt.Crypto.TLS.Bertie.RecordMulti CatCrypt.Crypto.TLS.Bertie.RecordMultiLink
open CatCrypt.Crypto.TLS.Bertie.E2E
open CatCrypt.Crypto.TLS.Bertie.SurfaceDeps CatCrypt.Crypto.TLS.Bertie.SurfaceDepsFin
open CatCrypt.Crypto.TLS.Bertie.RecordSpecFin
open CatCrypt.Crypto.TLS.KeySchedule (KSName sodhReps)
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.ECC
open Spec
open scoped ENNReal

/-- The encoding of the one-point transcript: the empty array. -/
def wEncTr : Unit → Array Int := fun _ => #[]

/-- One-byte records are within the record limit. -/
theorem wPlen : (1 : ℕ) ≤ 16384 := by norm_num

/-- The outputs of the key schedule that the witness reads: every name. -/
def wO : KSName → Bool := fun _ => true

/-- **The witness operations**: the KEM operations of the extraction under the contract at the
provider `bStepL rngSpec`, the guard without reads and the specification encodings. -/
noncomputable def wT :=
  kemThreaded (bertieEncFin wEncTr) (Libcrux_specs.sha256 #[]) (fun _ => False) rngSpec

/-- The adversary of the witness: it returns `true` and asks no query. -/
def wAdv {In Out : Type} : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) Bool := .ret true

/-- The record schedule of the witness: it returns `true` and asks no query. -/
def wSch (_ : Bool) :
    OracleAdv (ℕ × RecQ (Vector UInt8 1) (BN (1 + 17))) (RecA (Vector UInt8 1) (BN (1 + 17)))
      Bool :=
  .ret true

/-- The output bit of the witness: the bit of the record schedule. -/
def wDist (_ : Bool) (v : Bool) : Bool := v

open Classical in
/-- The end-to-end bound at one-byte records, one connection, one sequence number, the operations
`wT`, the adversary `wAdv`, the record schedule `wSch`, the query bound `0` and the scalar bound
`0`. -/
def WitnessBound : Prop :=
    absDiff ((recRealBytesQ 1 (recEncFin 1 wPlen) () 1 wSch wDist a032 wT wAdv () store0) true)
        ((hubIdealQ (g25519DHGroup B9) (ksFin wEncTr id) (bertieEncFin wEncTr) zero32 a032
          (PMF.uniformFintype B32) wO).accept
          (recRedQ 1 (aesGcmRecFin 1) tkFin nceFin () 1 wSch wDist (some 1)
            (bytesRedQ a032 wT wAdv ()))) ≤
      tlsT45Bound (bertiePar (g25519DHGroup B9) (ksFin wEncTr id) zero32 a032
            (PMF.uniformFintype B32) wO)
          (sodhReps (g25519DHGroup B9) (ksFin wEncTr id).ext (PMF.uniformFintype B32))
          ((nameLQ (bertieEncFin wEncTr) a032).simRed
            (recRedQ 1 (aesGcmRecFin 1) tkFin nceFin () 1 wSch wDist Option.none
              (bytesRedQ a032 wT wAdv ()))) +
        4 * (((0 + 2 * 1 : ℕ) : ℝ≥0∞) + 1) ^ 2 / 2 ^ 256 +
        ∑ i ∈ Finset.range 1, recBound (aesGcmRecFin 1) tkFin nceFin () 1
          (recSchQ 1 (aesGcmRecFin 1) tkFin nceFin () 1 wSch
            (outDist (hubIdealQ (g25519DHGroup B9) (ksFin wEncTr id) (bertieEncFin wEncTr)
              zero32 a032 (PMF.uniformFintype B32) wO) (readRedQ 1 (bytesRedQ a032 wT wAdv ()))) i)
          (recDistQ 1 (aesGcmRecFin 1) tkFin nceFin () 1 wSch wDist i) +
        ((0 : ℕ) : ℝ≥0∞) * (2 ^ 126 : ℝ≥0∞)⁻¹

/-- `tls_bertie_e2e` at the specification dependencies and the witness instance: the bound
holds, and its numeric remainder `4 · 3² / 2^256 + 0 · 2^-126` is below `1`. -/
theorem tls_bertie_e2e_witness :
    WitnessBound ∧
      4 * (((0 + 2 * 1 : ℕ) : ℝ≥0∞) + 1) ^ 2 / 2 ^ 256 + ((0 : ℕ) : ℝ≥0∞) * (2 ^ 126 : ℝ≥0∞)⁻¹ <
        1 := by
  unfold WitnessBound
  refine ⟨(tls_bertie_e2e (bertieHomFin wEncTr id) wEnc_exp _ rfl rngSpec drawKem_rngSpec
    drawKem_rngSpec zero32 a032 wO ⟨rfl, rfl⟩ (fun _ h => h.elim) (fun _ h => h.elim) (bertieRecordHomFin 1 wPlen wEncTr padlen_trailing)
    nceFin 1 (fun iv => nceFin_injOn iv 1 (by norm_num)) rfl (nonceEncFin 1 wPlen 1)
    (by norm_num) 1 wSch wDist wT wAdv () (n := 0) trivial (nd := 0) trivial store0
    (kRel_store0 wEncTr)).trans ?_, ?_⟩
  · rw [freshTermQ, card_B32]
    simp only [Nat.cast_zero, zero_mul, zero_add, add_zero]
    exact le_of_eq (by ring_nf)
  · norm_num [ENNReal.div_lt_iff]

/-- `tls_bertie_e2e_spec_num` at the witness instance: the bound holds, and its numeric
remainder is below `1`. -/
theorem tls_bertie_e2e_spec_num_witness :
    WitnessBound ∧
      4 * (((0 + 2 * 1 : ℕ) : ℝ≥0∞) + 1) ^ 2 / 2 ^ 256 + ((0 : ℕ) : ℝ≥0∞) * (2 ^ 126 : ℝ≥0∞)⁻¹ <
        1 :=
  ⟨tls_bertie_e2e_spec_num 1 wPlen wEncTr id wO ⟨rfl, rfl⟩ 1 (by norm_num) 1 wSch wDist
    wT wAdv () (n := 0) trivial (nd := 0) trivial, tls_bertie_e2e_witness.2⟩

end CatCrypt.Crypto.TLS.Bertie.EndToEndWitness

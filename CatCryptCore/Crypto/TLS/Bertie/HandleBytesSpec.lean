/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleBytesNu
public import CatCryptCore.Crypto.TLS.Bertie.SurfaceDepsFin

/-!
# The key-schedule bound at the extracted Bertie key operations, at the specification dependencies

`bertie_ks_bytes_nu` at the instance of `SurfaceDepsFin`: X25519 on `g25519DHGroup B9` with the
signed clamped scalars `signedE` as coin map, HKDF-SHA256 of libcrux-specs, secrets and transcript
hashes of type `B32`, the generator `rngSpec`, and the store `store0` of the three public
constants as the initial store of the extraction. The bound is the bound of Theorem 4.5 of
Brzuska, Delignat-Lavaud, Egger, Fournet, Kohbrok, Kohlweiss, *Key-schedule security for the
TLS 1.3 standard* (BDEFKK) at the reduction, plus `q · Δ25519` for the scalars drawn by the
reduction, where `Δ25519 ≤ 2^-126` bounds the distance of a signed clamped scalar from uniform.

## Main results

* `bertie_ks_bytes_spec` — the bound with the term `q * Δ25519`
* `bertie_ks_bytes_spec_num` — the bound with the term `q * 2^-126`
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.HandleBytesSpec

open CatCrypt.Crypto.OracleAdv (AllQ)

open CatCrypt.Crypto CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Core CatCrypt.Prob CatCrypt.NonUniform
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleHub CatCrypt.Crypto.TLS.Bertie.HandleBytes
open CatCrypt.Crypto.TLS.Bertie.SurfaceDeps CatCrypt.Crypto.TLS.Bertie.SurfaceDepsFin
open CatCrypt.Crypto.TLS.KeySchedule (KSName sodhReps)
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.ECC
open scoped ENNReal
open Spec

variable {Tr : Type} (encTr : Tr → Array Int) (hello : Tr → Tr)

open Classical in
/-- **The key-schedule bound at the extracted Bertie key operations at the specification
dependencies** (BDEFKK, Theorem 4.5). For operations `op` under the contract `ThreadedViaP` at
the provider `bStepL rngSpec` and every adversary `Adv` whose reduction `bytesRed T Adv l` draws
at most `q` scalars, the probability that `Adv` outputs `true` against the extracted operations
from the store `store0` of the public constants differs from the acceptance of the reduction in
the ideal key-schedule game by at most the bound of Theorem 4.5 at X25519, HKDF-SHA256 and
uniform 32-byte keys, plus `q * Δ25519`. -/
theorem bertie_ks_bytes_spec {In Out L₁ L₂ : Type} (O : KSName → Bool)
    {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngSpec)
      (LPGuard (bertieEncFin encTr) (Libcrux_specs.sha256 #[]) fun n => O (nm n) = true) rd op)
    (Adv : OracleAdv In Out Bool) (l : L₂) {q : ℕ}
    (hq : (bytesRed T Adv l).IsQueryBoundBy kemDraws q) :
    absDiff
        (((OracleAdv.run
          (fun (t : L₁ × BSt) i => (op i t.1 t.2).map fun x => (x.1.1, (x.1.2, x.2)))
          Adv (rd (store0, []) l, (store0, []))).map Prod.fst) true)
        ((hubIdealB (g25519DHGroup B9) (ksFin encTr hello) (bertieEncFin encTr) zero32 a032
          (PMF.uniformFintype B32) O).accept (bytesRed T Adv l)) ≤
      tlsT45Bound (bertiePar (g25519DHGroup B9) (ksFin encTr hello) zero32 a032
            (PMF.uniformFintype B32) O)
          (sodhReps (g25519DHGroup B9) (ksFin encTr hello).ext (PMF.uniformFintype B32))
          ((nameLG (bertieEncFin encTr) a032).simRed
            ((secL (bertieEncFin encTr)).simRed (bytesRed T Adv l))) +
        q * Δ25519 := by
  refine (bertie_ks_bytes_nu (bertieHomFin encTr hello) wEnc_exp _ rfl rngSpec
    drawKem_rngSpec drawKem_rngSpec zero32 a032 (PMF.uniformFintype B32) O T Adv l hq store0
    (kRel_store0 encTr)).trans ?_
  rw [add_comm, tvDist_map_uniform]
  gcongr
  exact tvDist_signedClamp_le

open Classical in
/-- **The key-schedule bound at the specification dependencies, numeric form.** The bound of
`bertie_ks_bytes_spec` with `q * 2^-126` in place of `q * Δ25519`. -/
theorem bertie_ks_bytes_spec_num {In Out L₁ L₂ : Type} (O : KSName → Bool)
    {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngSpec)
      (LPGuard (bertieEncFin encTr) (Libcrux_specs.sha256 #[]) fun n => O (nm n) = true) rd op)
    (Adv : OracleAdv In Out Bool) (l : L₂) {q : ℕ}
    (hq : (bytesRed T Adv l).IsQueryBoundBy kemDraws q) :
    absDiff
        (((OracleAdv.run
          (fun (t : L₁ × BSt) i => (op i t.1 t.2).map fun x => (x.1.1, (x.1.2, x.2)))
          Adv (rd (store0, []) l, (store0, []))).map Prod.fst) true)
        ((hubIdealB (g25519DHGroup B9) (ksFin encTr hello) (bertieEncFin encTr) zero32 a032
          (PMF.uniformFintype B32) O).accept (bytesRed T Adv l)) ≤
      tlsT45Bound (bertiePar (g25519DHGroup B9) (ksFin encTr hello) zero32 a032
            (PMF.uniformFintype B32) O)
          (sodhReps (g25519DHGroup B9) (ksFin encTr hello).ext (PMF.uniformFintype B32))
          ((nameLG (bertieEncFin encTr) a032).simRed
            ((secL (bertieEncFin encTr)).simRed (bytesRed T Adv l))) +
        q * (2 ^ 126 : ℝ≥0∞)⁻¹ := by
  refine (bertie_ks_bytes_spec encTr hello O T Adv l hq).trans ?_
  gcongr
  exact Δ25519_le

end CatCrypt.Crypto.TLS.Bertie.HandleBytesSpec

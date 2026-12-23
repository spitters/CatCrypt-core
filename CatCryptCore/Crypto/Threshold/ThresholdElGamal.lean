/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Threshold.ThresholdKEM
public import CatCryptCore.Examples.ShamirSecretSharing
public import CatCryptCore.Examples.CyclicGroupModule
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Tactics.StdCosts
public import CatCryptCore.Tactics.StdCostsPoly
import CatCryptCore.Tactics.AutoTime
public import CatCryptCore.Tactics.AutoTime.Basic

/-!
# Threshold ElGamal (t-of-n) with Shamir shares

Threshold ElGamal KEM over a group of prime order `p`, written additively as a
`ZMod p`-module `M` with generator `g`, with the secret key Shamir-shared among `n`
parties by a polynomial of degree `D` (threshold `t = D + 1`).

## Architecture

**Key generation** (a trusted dealer, with Feldman commitments for VSS): sample `s` and a polynomial
`f` of degree `≤ D` with `f(0) = s`; party `i` holds `f(xᵢ)`; `pk = s • g`. The
Feldman commitments are `aₖ • g` for the coefficients `aₖ` of `f`.

**Encapsulation**: `c = r • g`, key `K = r • pk`.

**Partial decryption**: party `i` publishes `f(xᵢ) • c`; any `t` of them combine
by Lagrange interpolation in the exponent to `s • c = K`.

## Simulation of the corrupted view

For `d ≤ D` corrupted parties with nonzero evaluation points `rp`, let `L` be the
polynomial of degree `d` with `L(0) = 1` and `L(rp j) = 0` (`vanishPoly`). Every
sharing polynomial decomposes as `f = f₀ + s · L` with `f₀(0) = 0`, and
`f ↦ f₀` is a translation of the free coefficients. Hence:

* the corrupted shares `f(rp j) = f₀(rp j)` are Shamir shares of `0`;
* every decryption share is `f(x) • c = f₀(x) • c + L(x) • K` (Shoup and Gennaro,
  TDH1: interpolation in the exponent through `K` and the corrupted shares);
* every Feldman commitment is `aₖ • g = a₀ₖ • g + Lₖ • pk`.

The simulator samples `f₀` and computes the corrupted view from `(pk, c, K)`, resp.
from `pk` alone for the DKG. The simulation is perfect (`telgamal_view_eq`,
`feldman_view_eq`), so the UC statements hold at error `0` with a simulator that
sees neither `s` nor the honest shares.

## Main Results

* `telgamal_scheme` -- t-of-n threshold ElGamal as a `ThresholdKEMShared`
* `telgamalSim` -- the decryption simulator from `(pk, c, K)`
* `telgamal_view_eq` / `telgamal_uc_secure` -- perfect simulation of `d ≤ t - 1`
  corrupted parties' view, UC emulation at error `0`
* `feldmanKeyGen` / `feldmanSim` -- Feldman VSS key generation and its simulator
  from the public key
* `feldman_view_eq` / `telgamal_dkg_uc_secure` -- perfect simulation of the
  corrupted view of dealer key generation with Feldman commitments, UC emulation at
  error `0`
* `ThresholdKEMShared.cpaAdvantage` -- threshold CPA: real or random key next to
  the public key, the ciphertext and the corrupted key shares
* `telgamal_tcpa_eq_ddh` / `telgamal_tcpa_le_ddh` -- threshold CPA of threshold
  ElGamal equals the DDH advantage of `tcpaDDHRed` in the cyclic group generated
  by `g`; `tcpaDDHRed.tree.timeBound_timed` bounds the time of the reduction
* `pedersenKeyGen` / `pedersenSim` / `pedersen_view_eq` / `pedersen_dkg_uc_secure`
  -- the semi-honest multi-dealer Pedersen DKG, perfect simulation of the
  corrupted view from the public key, UC emulation at error `0`
* `telgamalSim.tree.timeBound_timed` / `feldmanSim.tree.timeBound_timed` -- the costed
  simulators take one sample each; their views are costed closures
* `pedersenSim.tree.timeBound_timed` -- the costed Pedersen simulator takes time at most
  `5 * n + 7`, the operations of the group at one unit each

## References

* Shamir -- *How to Share a Secret*. CACM 1979.
* Desmedt, Frankel -- *Threshold Cryptosystems*. CRYPTO 1989.
* Feldman -- *A Practical Scheme for Non-interactive Verifiable Secret Sharing*.
  FOCS 1987.
* Pedersen -- *A Threshold Cryptosystem without a Trusted Party*. EUROCRYPT 1991.
* Shoup, Gennaro -- *Securing Threshold Cryptosystems against Chosen Ciphertext
  Attack*. J. Cryptology 15(2), 2002.
* Gennaro, Jarecki, Krawczyk, Rabin -- *Secure Distributed Key Generation for
  Discrete-Log Based Cryptosystems*. J. Cryptology 20(1), 2007.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Threshold.ThresholdKEMShared

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

variable {PK Key CT Share DShare : Type} {n t d : Nat}

/-- Threshold CPA, real game for the corrupted parties `C`: key generation,
    encapsulation under the public key, and the view `(pk, ct, K, shares of C)`
    with the encapsulated key `K`. -/
noncomputable def cpaReal (K : ThresholdKEMShared PK Key CT Share DShare n t)
    (C : Fin d → Fin n) : SPComp (PK × CT × Key × (Fin d → Share)) :=
  SPComp.bind K.dkg (fun ks =>
    SPComp.bind (K.encaps ks.1) (fun ck =>
      SPComp.pure (ks.1, ck.1, ck.2, fun j => ks.2 (C j))))

/-- Threshold CPA, ideal game: the view of `cpaReal` with the key replaced by a
    sample of `randKey`. -/
noncomputable def cpaIdeal (K : ThresholdKEMShared PK Key CT Share DShare n t)
    (C : Fin d → Fin n) (randKey : SPComp Key) : SPComp (PK × CT × Key × (Fin d → Share)) :=
  SPComp.bind K.dkg (fun ks =>
    SPComp.bind (K.encaps ks.1) (fun ck =>
      SPComp.bind randKey (fun k =>
        SPComp.pure (ks.1, ck.1, k, fun j => ks.2 (C j)))))

/-- Threshold CPA advantage of the distinguisher `A` against the corrupted parties
    `C`: real against random key, next to the public key, the ciphertext and the
    key shares of `C`. -/
noncomputable def cpaAdvantage (K : ThresholdKEMShared PK Key CT Share DShare n t)
    (C : Fin d → Fin n) (randKey : SPComp Key)
    (A : PK × CT × Key × (Fin d → Share) → SPComp Bool) : ℝ≥0∞ :=
  AdvantageA (K.cpaReal C) (K.cpaIdeal C randKey) A

end CatCrypt.Crypto.Threshold.ThresholdKEMShared

namespace CatCrypt.Crypto.Threshold.ThresholdElGamalN

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Threshold
open CatCrypt.Examples.ShamirSecretSharing
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] {D d : ℕ}

/-! ## Decomposition of a sharing polynomial -/

/-- Free coefficients of the vanishing polynomial `vanishPoly rp`, of length `D`. -/
noncomputable def vanishCoeffs (D : ℕ) (rp : Fin d → ZMod p) : Fin D → ZMod p :=
  fun i => (vanishPoly rp).coeff ((i : ℕ) + 1)

/-- Every share decomposes as a share of `0` with the translated free
    coefficients `a - s • vanishCoeffs D rp` plus `s` times the vanishing
    polynomial at the evaluation point. -/
theorem shareVal_eq_zero_add (rp : Fin d → ZMod p) (hrp : ∀ j, rp j ≠ 0) (hd : d ≤ D)
    (s : ZMod p) (a : Fin D → ZMod p) (q : ZMod p) :
    shareVal s a q =
      shareVal 0 (a - s • vanishCoeffs D rp) q + s * (vanishPoly rp).eval q := by
  have hf := freeSum (d := D) (vanishPoly rp) ((vanishPoly_natDegree_le rp).trans hd) q
  rw [vanishPoly_coeff_zero rp hrp] at hf
  simp only [shareVal, vanishCoeffs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hf]
  ring

variable {M : Type} [AddCommGroup M] [Module (ZMod p) M] {n : ℕ}

/-! ## Threshold ElGamal as a `ThresholdKEMShared` -/

variable (D) in
/-- Dealer key generation: `pk = s • g` and party `i` holds `f(pt i)` for a
    uniformly random polynomial `f` of degree `≤ D` with `f(0) = s`. -/
noncomputable def telgamalDkg (pt : Fin n → ZMod p) (g : M) : SPComp (M × (Fin n → ZMod p)) :=
  SPComp.bind (SPComp.sample (ZMod p)) (fun s =>
    SPComp.bind (SPComp.sample (Fin D → ZMod p)) (fun a =>
      SPComp.pure (s • g, fun i => shareVal s a (pt i))))

/-- ElGamal encapsulation: ciphertext `r • g`, key `r • pk`. -/
noncomputable def telgamalEncaps (g pk : M) : SPComp (M × M) :=
  SPComp.bind (SPComp.sample (ZMod p)) (fun r => SPComp.pure (r • g, r • pk))

/-- Partial decryption of party `i`: `f(pt i) • c`. -/
def telgamalPartDec (x : ZMod p) (c : M) : M := x • c

variable (D) in
/-- t-of-n threshold ElGamal (`t = D + 1`). Decapsulation combines the decryption
    shares of all parties by Lagrange interpolation at `0` in the exponent. -/
noncomputable def telgamal_scheme (pt : Fin n → ZMod p) (g : M) :
    ThresholdKEMShared M M M (ZMod p) M n (D + 1) where
  dkg := telgamalDkg D pt g
  encaps := telgamalEncaps (p := p) g
  threshDecaps := fun sh c => SPComp.pure (some (∑ i,
    (Lagrange.basis Finset.univ pt i).eval 0 • telgamalPartDec (sh i) c))
  partDec := telgamalPartDec

variable (D) in
/-- Decryption simulator for the corrupted parties `C`: samples a sharing of `0`,
    returns its values at the corrupted points and the decryption shares
    `f₀(pt i) • c + L(pt i) • K`, where `L = vanishPoly (pt ∘ C)`. It uses only the
    ciphertext `c` and the key `K`. -/
noncomputable def telgamalSim (pt : Fin n → ZMod p) (C : Fin d → Fin n) (_pk c K : M) :
    SPComp ((Fin d → ZMod p) × (Fin n → M)) :=
  SPComp.bind (SPComp.sample (Fin D → ZMod p)) (fun a =>
    SPComp.pure (fun j => shareVal 0 a (pt (C j)),
      fun i => shareVal 0 a (pt i) • c + (vanishPoly (fun j => pt (C j))).eval (pt i) • K))

/-- **Perfect simulation of threshold ElGamal decryption.** For `d ≤ t - 1`
    corrupted parties at nonzero evaluation points, the real view (key shares of
    the corrupted parties and the decryption shares of all parties) equals the
    view produced by `telgamalSim` from the ciphertext and the key. -/
theorem telgamal_view_eq (pt : Fin n → ZMod p) (g : M) (C : Fin d → Fin n)
    (hpt : ∀ j, pt (C j) ≠ 0) (hd : d ≤ D) :
    (telgamal_scheme D pt g).realView C =
      (telgamal_scheme D pt g).idealView (telgamalSim D pt C) := by
  simp only [ThresholdKEMShared.realView, ThresholdKEMShared.idealView, telgamal_scheme,
    telgamalDkg, telgamalEncaps, telgamalSim, telgamalPartDec, SPComp.bind_assoc,
    SPComp.pure_bind, CatCrypt.Relational.dead_sample]
  congr 1; funext s
  rw [SPComp.isPure_bind_comm (SPComp.sample (ZMod p)) (SPComp.sample (Fin D → ZMod p)) _
    (SPComp.sample_isPure _) (SPComp.sample_isPure _)]
  rw [← SPComp.sample_bind_equiv (Equiv.addRight (s • vanishCoeffs D (fun j => pt (C j))))]
  congr 1; funext a; congr 1; funext r
  simp only [Equiv.coe_addRight]
  have hdec := fun q => (shareVal_eq_zero_add (fun j => pt (C j)) hpt hd s
    (a + s • vanishCoeffs D (fun j => pt (C j))) q).trans (by rw [add_sub_cancel_right])
  congr 1
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
  · funext j
    simp only
    rw [hdec, vanishPoly_eval_pt (fun j => pt (C j)) j, mul_zero, add_zero]
  · funext i
    simp only
    rw [hdec, add_smul, mul_smul, smul_comm s _ (r • g), smul_comm r s g]

/-- Threshold ElGamal (t-of-n) UC emulation at error `0` against `d ≤ t - 1`
    corrupted parties, with the simulator `telgamalSim`. -/
theorem telgamal_uc_secure (pt : Fin n → ZMod p) (g : M) (C : Fin d → Fin n)
    (hpt : ∀ j, pt (C j) ≠ 0) (hd : d ≤ D) (V : Type) :
    UCEmulates 0 (ThresholdKEMSpec M M M (ZMod p) M n d V)
      (threshold_kem_real (telgamal_scheme D pt g) C)
      (threshold_kem_ideal (telgamal_scheme D pt g) (telgamalSim D pt C)) :=
  threshold_kem_uc _ C _ V (telgamal_view_eq pt g C hpt hd)

/-! ## Threshold CPA from DDH -/

open CatCryptCore.Examples.CyclicGroupDDH

variable (p) in
/-- The uniform key of threshold ElGamal: `k • g` for a uniform `k : ZMod p`. -/
noncomputable def telgamalRandKey (g : M) : SPComp M :=
  SPComp.bind (SPComp.sample (ZMod p)) (fun k => SPComp.pure (k • g))

variable (D) in
/-- The DDH reduction of threshold CPA: on the triple `(X, Y, Z)` it samples a
    sharing of `0` of degree `≤ D` and runs `A` on the public key `X`, the
    ciphertext `Y`, the key `Z` and the shares of `0` at the corrupted points. -/
noncomputable def tcpaDDHRed (pt : Fin n → ZMod p) (C : Fin d → Fin n)
    (A : M × M × M × (Fin d → ZMod p) → SPComp Bool) (t : M × M × M) : SPComp Bool :=
  SPComp.bind (SPComp.sample (Fin D → ZMod p)) (fun a =>
    A (t.1, t.2.1, t.2.2, fun j => shareVal 0 a (pt (C j))))

/-- **Threshold CPA of threshold ElGamal equals DDH.** For `d ≤ t - 1` corrupted
    parties at nonzero evaluation points and every distinguisher `A`, the threshold
    CPA advantage equals the DDH advantage of `tcpaDDHRed D pt C A` in the cyclic
    group generated by `g`. -/
theorem telgamal_tcpa_eq_ddh (pt : Fin n → ZMod p) (g : M)
    (hg : Function.Bijective (fun a : ZMod p => a • g)) (C : Fin d → Fin n)
    (hpt : ∀ j, pt (C j) ≠ 0) (hd : d ≤ D) (A : M × M × M × (Fin d → ZMod p) → SPComp Bool) :
    (telgamal_scheme D pt g).cpaAdvantage C (telgamalRandKey p g) A =
      @DDH_Advantage M (CyclicGroup.ofModule g hg) (tcpaDDHRed D pt C A) := by
  have hdec : ∀ (s : ZMod p) (a : Fin D → ZMod p) (j : Fin d),
      shareVal s (a + s • vanishCoeffs D (fun j => pt (C j))) (pt (C j)) =
        shareVal 0 a (pt (C j)) := by
    intro s a j
    rw [shareVal_eq_zero_add (fun j => pt (C j)) hpt hd s, add_sub_cancel_right,
      vanishPoly_eval_pt (fun j => pt (C j)) j, mul_zero, add_zero]
  have hreal : ((telgamal_scheme D pt g).cpaReal C).bind A =
      (@DDH_real M (CyclicGroup.ofModule g hg)).bind (tcpaDDHRed D pt C A) := by
    rw [ofModule_DDH_real_bind]
    simp only [ThresholdKEMShared.cpaReal, telgamal_scheme, telgamalDkg, telgamalEncaps,
      tcpaDDHRed, SPComp.bind_assoc, SPComp.pure_bind]
    congr 1; funext s
    rw [← SPComp.sample_bind_equiv (Equiv.addRight (s • vanishCoeffs D (fun j => pt (C j))))]
    simp only [Equiv.coe_addRight, hdec]
    rw [SPComp.isPure_bind_comm (SPComp.sample (Fin D → ZMod p)) (SPComp.sample (ZMod p)) _
      (SPComp.sample_isPure _) (SPComp.sample_isPure _)]
    congr 1; funext r; congr 1; funext a
    rw [smul_smul, mul_comm r s]
  have hideal : ((telgamal_scheme D pt g).cpaIdeal C (telgamalRandKey p g)).bind A =
      (@DDH_ideal M (CyclicGroup.ofModule g hg)).bind (tcpaDDHRed D pt C A) := by
    rw [ofModule_DDH_ideal_bind]
    simp only [ThresholdKEMShared.cpaIdeal, telgamal_scheme, telgamalDkg, telgamalEncaps,
      telgamalRandKey, tcpaDDHRed, SPComp.bind_assoc, SPComp.pure_bind]
    congr 1; funext s
    rw [← SPComp.sample_bind_equiv (Equiv.addRight (s • vanishCoeffs D (fun j => pt (C j))))]
    simp only [Equiv.coe_addRight, hdec]
    rw [SPComp.isPure_bind_comm_left (SPComp.sample (Fin D → ZMod p)) (SPComp.sample (ZMod p)) _
      (SPComp.sample_isPure _)]
    congr 1; funext r
    rw [SPComp.isPure_bind_comm (SPComp.sample (Fin D → ZMod p)) (SPComp.sample (ZMod p)) _
      (SPComp.sample_isPure _) (SPComp.sample_isPure _)]
  simp only [ThresholdKEMShared.cpaAdvantage, DDH_Advantage, AdvantageA, hreal, hideal]

/-- **Threshold CPA of threshold ElGamal from DDH**: the bound form of
    `telgamal_tcpa_eq_ddh`, with the reduction `tcpaDDHRed`. -/
theorem telgamal_tcpa_le_ddh (pt : Fin n → ZMod p) (g : M)
    (hg : Function.Bijective (fun a : ZMod p => a • g)) (C : Fin d → Fin n)
    (hpt : ∀ j, pt (C j) ≠ 0) (hd : d ≤ D) (A : M × M × M × (Fin d → ZMod p) → SPComp Bool) :
    (telgamal_scheme D pt g).cpaAdvantage C (telgamalRandKey p g) A ≤
      @DDH_Advantage M (CyclicGroup.ofModule g hg) (tcpaDDHRed D pt C A) :=
  (telgamal_tcpa_eq_ddh pt g hg C hpt hd A).le

derive_reduction tcpaDDHRed (adv := A)

omit [AddCommGroup M] [Module (ZMod p) M] in
/-- **Time of the threshold CPA reduction.** With the costed distinguisher `A` of time at
    most `T` and call cost at most `a`, the costed reduction has time at most `T + a + 1`:
    one sample of the free coefficients of a sharing of `0` and one call of `A`; the
    shares are a closure of cost zero. -/
theorem tcpaDDHRed.tree.timeBound_timed (pt : Fin n → ZMod p) (ptCost : Fin n → ℕ)
    (C : Fin d → Fin n) (CCost : Fin d → ℕ)
    (A : M × M × M × (Fin d → ZMod p) → SPTree.Timed Bool)
    (ACost : M × M × M × (Fin d → ZMod p) → ℕ) {T a : ℕ}
    (hA : ∀ x, (A x).time ≤ T) (hAc : ∀ x, ACost x ≤ a) (t : M × M × M) :
    SPTree.Timed.stepTime (tcpaDDHRed.tree.timed D pt ptCost C CCost A ACost t) ≤
      T + a + 2 := by
  simp only [SPTree.Timed.stepTime, tcpaDDHRed.tree.timed]
  simp only [SPTree.Timed.time_sample]
  have hs : (Finset.univ.sup fun b : Fin D → ZMod p =>
      1 + ACost (t.1, t.2.1, t.2.2, fun j => shareVal 0 b (pt (C j))) +
        (A (t.1, t.2.1, t.2.2, fun j => shareVal 0 b (pt (C j)))).time) ≤ T + a + 1 :=
    Finset.sup_le fun b _ => by
      have := hA (t.1, t.2.1, t.2.2, fun j => shareVal 0 b (pt (C j)))
      have := hAc (t.1, t.2.1, t.2.2, fun j => shareVal 0 b (pt (C j)))
      omega
  omega

/-! ## Dealer key generation with Feldman commitments -/

variable (p D n) in
/-- DKG configuration of Feldman VSS: shares in `ZMod p`, public key in `M`, and
    the broadcast commitments to the free coefficients in `Fin D → M`. -/
noncomputable abbrev telgamal_dkg_config (M : Type) (hn : n ≥ 1) (htn : D + 1 ≤ n) : DKGConfig where
  n := n
  t := D + 1
  PK := M
  SK := ZMod p
  Aux := Fin D → M
  hn := hn
  htn := htn

variable (D) in
/-- Feldman VSS key generation: `pk = s • g`, shares `f(pt i)` and the commitments
    `aₖ • g` to the free coefficients of `f`. -/
noncomputable def feldmanKeyGen (pt : Fin n → ZMod p) (g : M) (hn : n ≥ 1) (htn : D + 1 ≤ n) :
    SPComp (DKGOutput (telgamal_dkg_config p D n M hn htn)) :=
  SPComp.bind (SPComp.sample (ZMod p)) (fun s =>
    SPComp.bind (SPComp.sample (Fin D → ZMod p)) (fun a =>
      SPComp.pure ⟨s • g, fun i => shareVal s a (pt i), fun k => a k • g⟩))

variable (D) in
/-- Simulator of Feldman key generation for the corrupted parties `C`, from the public key: a
    sharing `f₀` of `0`, its values at the corrupted points, and the commitments
    `a₀ₖ • g + Lₖ • pk`, where `Lₖ` are the free coefficients of
    `L = vanishPoly (pt ∘ C)`. -/
noncomputable def feldmanSim (pt : Fin n → ZMod p) (g : M) (C : Fin d → Fin n) (pk : M) :
    SPComp ((Fin D → M) × (Fin d → ZMod p)) :=
  SPComp.bind (SPComp.sample (Fin D → ZMod p)) (fun a =>
    SPComp.pure (fun k => a k • g + vanishCoeffs D (fun j => pt (C j)) k • pk,
      fun j => shareVal 0 a (pt (C j))))

/-- **Perfect simulation of Feldman key generation by a dealer.** For `d ≤ t - 1` corrupted parties
    at nonzero evaluation points, the real view (public key, commitments,
    corrupted shares) equals the view produced by `feldmanSim` from the public
    key. -/
theorem feldman_view_eq (pt : Fin n → ZMod p) (g : M) (hn : n ≥ 1) (htn : D + 1 ≤ n)
    (C : Fin d → Fin n) (hpt : ∀ j, pt (C j) ≠ 0) (hd : d ≤ D) :
    dkg_real (telgamal_dkg_config p D n M hn htn) (feldmanKeyGen D pt g hn htn) C =
      dkg_ideal (telgamal_dkg_config p D n M hn htn) (feldmanKeyGen D pt g hn htn)
        (feldmanSim D pt g C) := by
  funext u
  simp only [dkg_real, dkg_ideal, F_DKG, feldmanKeyGen, feldmanSim, SPComp.bind_assoc,
    SPComp.pure_bind, CatCrypt.Relational.dead_sample]
  congr 1; funext s
  rw [← SPComp.sample_bind_equiv (Equiv.addRight (s • vanishCoeffs D (fun j => pt (C j))))]
  congr 1; funext a
  simp only [Equiv.coe_addRight]
  have hdec := fun q => (shareVal_eq_zero_add (fun j => pt (C j)) hpt hd s
    (a + s • vanishCoeffs D (fun j => pt (C j))) q).trans (by rw [add_sub_cancel_right])
  congr 2
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]
    rw [smul_comm s]
  · funext j
    simp only
    rw [hdec, vanishPoly_eval_pt (fun j => pt (C j)) j, mul_zero, add_zero]

/-- UC security at error `0` of threshold ElGamal key generation by a trusted dealer with
    Feldman commitments, against `d ≤ t - 1` corrupted parties, with the simulator `feldmanSim` from the public key. -/
theorem telgamal_dkg_uc_secure (pt : Fin n → ZMod p) (g : M) (hn : n ≥ 1) (htn : D + 1 ≤ n)
    (C : Fin d → Fin n) (hpt : ∀ j, pt (C j) ≠ 0) (hd : d ≤ D) (V : Type) :
    DKGUCSecure (telgamal_dkg_config p D n M hn htn) 0 V (feldmanKeyGen D pt g hn htn) C
      (feldmanSim D pt g C) :=
  dkg_uc_of_view_eq (telgamal_dkg_config p D n M hn htn) V (feldmanKeyGen D pt g hn htn) C
    (feldmanSim D pt g C) (feldman_view_eq pt g hn htn C hpt hd)

/-! ## Multi-dealer Pedersen DKG -/

/-- A uniform vector equals a uniform vector whose coordinate `h` is replaced by an
    independent uniform value. -/
theorem sample_pi_bind_update {ι R γ : Type} [Fintype ι] [DecidableEq ι] [Fintype R]
    [Nonempty R] (h : ι) (H : (ι → R) → SPComp γ) :
    SPComp.bind (SPComp.sample (ι → R)) H =
      SPComp.bind (SPComp.sample R) (fun x =>
        SPComp.bind (SPComp.sample (ι → R)) (fun ρ => H (Function.update ρ h x))) := by
  have hinv : Function.Involutive (fun q : R × (ι → R) => (q.2 h, Function.update q.2 h q.1)) := by
    intro q; simp
  have hprod : ∀ K : R × (ι → R) → SPComp γ,
      SPComp.bind (SPComp.sample (R × (ι → R))) K =
        SPComp.bind (SPComp.sample R) (fun x =>
          SPComp.bind (SPComp.sample (ι → R)) (fun ρ => K (x, ρ))) := by
    intro K
    simp only [SPComp.sample_prod_eq, SPComp.bind_assoc, SPComp.pure_bind]
  rw [← hprod (fun q => H (Function.update q.2 h q.1)),
    ← SPComp.sample_bind_equiv hinv.toPerm (fun q => H (Function.update q.2 h q.1)), hprod]
  simp only [Function.Involutive.coe_toPerm, Function.update_idem, Function.update_eq_self,
    CatCrypt.Relational.dead_sample]

/-- The sum of the first components of a uniform vector over a nonempty index type is
    uniform. -/
theorem sample_pi_bind_sum {ι X γ : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    (h : ι) (G : ZMod p → SPComp γ) :
    SPComp.bind (SPComp.sample (ι → ZMod p × X)) (fun ρ => G (∑ i, (ρ i).1)) =
      SPComp.bind (SPComp.sample (ZMod p)) G := by
  have hsum : ∀ (x : ZMod p × X) (ρ : ι → ZMod p × X),
      ∑ i, (Function.update ρ h x i).1 = x.1 + ∑ i ∈ Finset.univ.erase h, (ρ i).1 := by
    intro x ρ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have htr : ∀ S : ZMod p, SPComp.bind (SPComp.sample (ZMod p)) (fun x => G (x + S)) =
      SPComp.bind (SPComp.sample (ZMod p)) G :=
    fun S => SPComp.sample_bind_equiv (Equiv.addRight S) G
  rw [sample_pi_bind_update h]
  simp only [hsum, SPComp.sample_prod_eq, SPComp.bind_assoc, SPComp.pure_bind, CatCrypt.Relational.dead_sample]
  rw [SPComp.isPure_bind_comm_left (SPComp.sample (ZMod p)) (SPComp.sample (ι → ZMod p × X)) _
    (SPComp.sample_isPure _)]
  simp only [htr, CatCrypt.Relational.dead_sample]

variable (p D n) in
/-- DKG configuration of the multi-dealer Pedersen DKG: public key in `M`; the local
    output of party `j` is the vector of the shares it received from every dealer and
    its own dealing coins (secret and free coefficients); the broadcast data are the
    Feldman commitments `(sᵢ • g, aᵢₖ • g)` of every dealer `i`. -/
noncomputable abbrev pedersen_dkg_config (M : Type) (hn : n ≥ 1) (htn : D + 1 ≤ n) :
    DKGConfig where
  n := n
  t := D + 1
  PK := M
  SK := (Fin n → ZMod p) × (ZMod p × (Fin D → ZMod p))
  Aux := Fin n → M × (Fin D → M)
  hn := hn
  htn := htn

variable (D) in
/-- Semi-honest multi-dealer Pedersen DKG: every party `i` deals a uniform secret `sᵢ`
    with a uniform polynomial of degree `≤ D` (Feldman VSS), party `j` receives
    `fᵢ(pt j)` from every dealer `i`, the commitments of all dealers are broadcast, and
    the public key is the sum `∑ᵢ sᵢ • g` of the committed secrets. -/
noncomputable def pedersenKeyGen (pt : Fin n → ZMod p) (g : M) (hn : n ≥ 1) (htn : D + 1 ≤ n) :
    SPComp (DKGOutput (pedersen_dkg_config p D n M hn htn)) :=
  SPComp.bind (SPComp.sample (Fin n → ZMod p × (Fin D → ZMod p))) (fun ρ =>
    SPComp.pure ⟨∑ i, (ρ i).1 • g, fun j => (fun i => shareVal (ρ i).1 (ρ i).2 (pt j), ρ j),
      fun i => ((ρ i).1 • g, fun k => (ρ i).2 k • g)⟩)

/-- The key share of a party of the Pedersen DKG: the sum of the shares it received. -/
def pedersenShare (x : (Fin n → ZMod p) × (ZMod p × (Fin D → ZMod p))) : ZMod p :=
  ∑ i, x.1 i

/-- The key share of party `j` is the Shamir share at `pt j` of the joint secret
    `∑ᵢ sᵢ` with the summed polynomial, the secret whose public key is `∑ᵢ sᵢ • g`. -/
theorem pedersenShare_eq (pt : Fin n → ZMod p) (ρ : Fin n → ZMod p × (Fin D → ZMod p))
    (j : Fin n) :
    pedersenShare (fun i => shareVal (ρ i).1 (ρ i).2 (pt j), ρ j) =
      shareVal (∑ i, (ρ i).1) (∑ i, (ρ i).2) (pt j) := by
  simp only [pedersenShare, shareVal, Finset.sum_add_distrib, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

variable (D) in
/-- Simulator of the Pedersen DKG for the corrupted parties `C` with an honest party
    `h`, from the public key `pk`: it runs every dealer other than `h` as in the protocol and
    simulates dealer `h` with `feldmanSim` at `pk - ∑_{i ≠ h} sᵢ • g`. -/
noncomputable def pedersenSim (pt : Fin n → ZMod p) (g : M) (C : Fin d → Fin n) (h : Fin n)
    (pk : M) :
    SPComp ((Fin n → M × (Fin D → M)) ×
      (Fin d → (Fin n → ZMod p) × (ZMod p × (Fin D → ZMod p)))) :=
  SPComp.bind (SPComp.sample (Fin n → ZMod p × (Fin D → ZMod p))) (fun ρ =>
    SPComp.bind (feldmanSim D pt g C (pk - ∑ i ∈ Finset.univ.erase h, (ρ i).1 • g)) (fun v =>
      SPComp.pure (fun i => if i = h then (pk - ∑ i ∈ Finset.univ.erase h, (ρ i).1 • g, v.1)
          else ((ρ i).1 • g, fun k => (ρ i).2 k • g),
        fun j => (fun i => if i = h then v.2 j else shareVal (ρ i).1 (ρ i).2 (pt (C j)),
          ρ (C j)))))

/-- **Perfect simulation of the multi-dealer Pedersen DKG** (semi-honest, static
    corruption). For `d ≤ t - 1` corrupted parties `C` at nonzero evaluation points
    and an honest party `h`, the corrupted view (public key, commitments of all
    dealers, the shares received by `C` and their dealing coins) equals the view
    produced by `pedersenSim` from the public key. Rushing adversaries, which bias
    the public key (Gennaro, Jarecki, Krawczyk, Rabin), are not covered by this
    model: every dealer follows the protocol. -/
theorem pedersen_view_eq (pt : Fin n → ZMod p) (g : M) (hn : n ≥ 1) (htn : D + 1 ≤ n)
    (C : Fin d → Fin n) (h : Fin n) (hh : ∀ j, C j ≠ h) (hpt : ∀ j, pt (C j) ≠ 0)
    (hd : d ≤ D) :
    dkg_real (pedersen_dkg_config p D n M hn htn) (pedersenKeyGen D pt g hn htn) C =
      dkg_ideal (pedersen_dkg_config p D n M hn htn) (pedersenKeyGen D pt g hn htn)
        (pedersenSim D pt g C h) := by
  funext u
  have hI : dkg_ideal (pedersen_dkg_config p D n M hn htn) (pedersenKeyGen D pt g hn htn)
      (pedersenSim D pt g C h) u =
      SPComp.bind (SPComp.sample (ZMod p)) (fun σ =>
        SPComp.bind (pedersenSim D pt g C h (σ • g)) (fun v =>
          SPComp.pure (Sum.inr (σ • g, v.1, v.2)))) := by
    rw [← sample_pi_bind_sum (X := Fin D → ZMod p) h]
    simp only [dkg_ideal, F_DKG, pedersenKeyGen, SPComp.bind_assoc, SPComp.pure_bind,
      Finset.sum_smul]
  rw [hI]
  simp only [dkg_real, F_DKG, pedersenKeyGen, pedersenSim, feldmanSim, SPComp.bind_assoc,
    SPComp.pure_bind]
  rw [sample_pi_bind_update h]
  simp only [SPComp.sample_prod_eq, SPComp.bind_assoc, SPComp.pure_bind]
  rw [SPComp.isPure_bind_comm (SPComp.sample (ZMod p))
    (SPComp.sample (Fin n → ZMod p × (Fin D → ZMod p))) _ (SPComp.sample_isPure _)
    (SPComp.sample_isPure _)]
  conv_lhs =>
    arg 2; ext y
    rw [SPComp.isPure_bind_comm (SPComp.sample (Fin D → ZMod p))
      (SPComp.sample (Fin n → ZMod p × (Fin D → ZMod p))) _ (SPComp.sample_isPure _)
      (SPComp.sample_isPure _)]
  rw [SPComp.isPure_bind_comm (SPComp.sample (ZMod p))
    (SPComp.sample (Fin n → ZMod p × (Fin D → ZMod p))) _ (SPComp.sample_isPure _)
    (SPComp.sample_isPure _)]
  congr 1; funext ρ
  have hc : ∀ y : ZMod p,
      (y + ∑ i ∈ Finset.univ.erase h, (ρ i).1) • g - ∑ i ∈ Finset.univ.erase h, (ρ i).1 • g =
        y • g := by
    intro y; rw [add_smul, Finset.sum_smul, add_sub_cancel_right]
  conv_rhs =>
    rw [← SPComp.sample_bind_equiv (Equiv.addRight (∑ i ∈ Finset.univ.erase h, (ρ i).1))]
  congr 1; funext y
  conv_lhs =>
    rw [← SPComp.sample_bind_equiv (Equiv.addRight (y • vanishCoeffs D (fun j => pt (C j))))]
  congr 1; funext a
  simp only [Equiv.coe_addRight, hc]
  congr 1
  simp only [Sum.inr.injEq, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), Function.update_self, add_smul]
    congr 1
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  · funext i
    by_cases hi : i = h
    · subst hi
      simp only [Function.update_self, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        add_smul, mul_smul]
      congr 1; funext k; rw [smul_comm]
    · simp only [Function.update_of_ne hi, ite_eq_right hi]
  · funext j
    refine Prod.ext ?_ ?_
    · funext i
      by_cases hi : i = h
      · subst hi
        simp only [Function.update_self, ↓reduceIte]
        rw [shareVal_eq_zero_add (fun j => pt (C j)) hpt hd, add_sub_cancel_right,
          vanishPoly_eval_pt (fun j => pt (C j)) j, mul_zero, add_zero]
      · simp only [Function.update_of_ne hi, ite_eq_right hi]
    · exact Function.update_of_ne (hh j) _ _

/-- Pedersen DKG UC security at error `0` against `d ≤ t - 1` corrupted parties with
    an honest party `h`, with the simulator `pedersenSim` from the public key. -/
theorem pedersen_dkg_uc_secure (pt : Fin n → ZMod p) (g : M) (hn : n ≥ 1) (htn : D + 1 ≤ n)
    (C : Fin d → Fin n) (h : Fin n) (hh : ∀ j, C j ≠ h) (hpt : ∀ j, pt (C j) ≠ 0)
    (hd : d ≤ D) (V : Type) :
    DKGUCSecure (pedersen_dkg_config p D n M hn htn) 0 V (pedersenKeyGen D pt g hn htn) C
      (pedersenSim D pt g C h) :=
  dkg_uc_of_view_eq (pedersen_dkg_config p D n M hn htn) V (pedersenKeyGen D pt g hn htn) C
    (pedersenSim D pt g C h) (pedersen_view_eq pt g hn htn C h hh hpt hd)

/-! ## Time of the simulators

The polynomial operations of the simulators are priced in the word model of `ZMod p` (one unit
per field operation): a power `x ^ n` by square and multiply, `2 * Nat.log2 n + 2`; the
evaluation of a polynomial and a coefficient read by their costs registered in
`CatCryptCore.Tactics.StdCostsPoly`; and the vanishing polynomial `vanishPoly rp`, registered
here, the product of the `d` factors `X - rp j` (a degree-`k` polynomial times a linear factor
costs `2 * (k + 1)`), the inverse of the product of the `-rp j` and the scaling. -/

timed_cost CatCrypt.Examples.ShamirSecretSharing.vanishPoly := fun (p : ℕ) [Fact p.Prime]
  (d : ℕ) (_rp : Fin d → ZMod p) (rpCost : Fin d → ℕ) =>
  d * (d + 1) + 2 * d + 2 + ∑ j, rpCost j

derive_reduction telgamalSim

derive_reduction feldmanSim

derive_reduction pedersenSim

/-- **Time of the decryption simulator.** The costed `telgamalSim` has time at most `1`:
    one sample of the free coefficients of a sharing of `0`; the corrupted shares and the
    decryption shares are costed closures, built at no cost, whose companions price their
    evaluation (field and module operations at one unit each). -/
theorem telgamalSim.tree.timeBound_timed (pt : Fin n → ZMod p) (ptCost : Fin n → ℕ)
    (C : Fin d → Fin n) (CCost : Fin d → ℕ) (pk c K : M) :
    SPTree.Timed.stepTime (telgamalSim.tree.timed D pt ptCost C CCost pk c K) ≤ 1 := by
  time_bound

/-- **Time of the Feldman key-generation simulator.** The costed `feldmanSim` has time at most `1`:
    one sample of the free coefficients of a sharing of `0`; the commitments and the
    corrupted shares are costed closures, built at no cost. -/
theorem feldmanSim.tree.timeBound_timed (pt : Fin n → ZMod p) (ptCost : Fin n → ℕ) (g : M)
    (C : Fin d → Fin n) (CCost : Fin d → ℕ) (pk : M) :
    SPTree.Timed.stepTime (feldmanSim.tree.timed D pt ptCost g C CCost pk) ≤ 1 := by
  time_bound

/-- **Time of the Pedersen DKG simulator.** With the operations of `M` at one unit each, the
costed `pedersenSim` has time at most `5 * n + 7`: the sample of the dealers' sharings, the
public key of the simulated dealer `h` (a sum over the `n - 1` other dealers, the removal of
`h` from the `n` parties and their enumeration), and the call of `feldmanSim`, bounded by its
time theorem; the views are costed closures, built at no cost. -/
theorem pedersenSim.tree.timeBound_timed (pt : Fin n → ZMod p) (ptCost : Fin n → ℕ) (g : M)
    (C : Fin d → Fin n) (CCost : Fin d → ℕ) (h : Fin n) (pk : M) :
    SPTree.Timed.stepTime (pedersenSim.tree.timed D pt ptCost g C CCost h pk) ≤
      5 * n + 7 := by
  simp only [SPTree.Timed.stepTime, pedersenSim.tree.timed, SPTree.Timed.time_sample]
  have herase : Finset.erase.timedCost (Fin n) Finset.univ h = n := by
    simp [Finset.erase.timedCost]
  have huniv := Finset.univ.timedCost_fin n
  refine (Nat.add_le_add_left (Nat.add_le_add_left
    (Finset.sup_le (a := 5 * n + 6) fun b _ => ?_) 1) 0).trans (by omega)
  have hsum : Finset.sum.timedCost (Fin n) M (Finset.univ.erase h) (fun i => (b i).1 • g)
      (fun _ => 2) ≤ 3 * n :=
    (Finset.sum.timedCost_le _ _ _ (k := 2) fun _ => le_rfl).trans
      (Nat.mul_le_mul_left _ (Finset.card_erase_le.trans (by simp)))
  have hF := feldmanSim.tree.timeBound_timed (D := D) pt ptCost g C CCost
    (pk - ∑ i ∈ Finset.univ.erase h, (b i).1 • g)
  simp only [SPTree.Timed.stepTime] at hF
  rw [Nat.add_assoc]
  refine (Nat.add_le_add_left (SPTree.Timed.stepTime_bind_le _ _ 0 fun _ => ?_) _).trans ?_
  · simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret]
  · omega

end CatCrypt.Crypto.Threshold.ThresholdElGamalN

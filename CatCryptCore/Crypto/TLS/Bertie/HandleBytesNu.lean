/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleBytes
public import CatCryptCore.Crypto.TLS.Bertie.HandleHubNu

/-!
# The key-schedule bound at the extracted Bertie key operations, at an arbitrary coin map

`bertie_ks_bytes_nu` is `bertie_ks_bytes` without the hypothesis that the image of the uniform
coins under the coin map is the uniform distribution of scalars. The bound gains the term `n * d`,
where `n` bounds the scalars drawn by the reduction `bytesRed T Adv l` and `d` is the total
variation distance of the image of the uniform coins from the uniform scalars. The extra hop is
`mStepP_accept_dist_le` between `run_pub` and `hub_link_model`.

## Main results

* `bertie_ks_bytes_nu` — the bound at the extracted operations
* `bertie_ks_bytes_nu_of_count` — the same bound from a count of all queries of the reduction
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.HandleBytes

open CatCrypt.Crypto.OracleAdv (AllQ)

open CatCrypt.Crypto CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Core CatCrypt.Prob CatCrypt.NonUniform
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleHub
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.XDijkstra (Couples Couples_pure Couples_same)
open CatCrypt.Crypto.TLS.KeySchedule (KSName KSF Par bertieLab sodhSource sodhReps xpdPrnt)
open CatCrypt.Crypto.KeySchedule
open Spec

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}
variable [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs]
  [DecidableEq Sec] [BertieDeps]
variable [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}
  [Fintype Sec] [Nonempty Sec] [Fintype Hs] [Nonempty Hs]

/-- **The key-schedule bound at the extracted Bertie key operations, at an arbitrary coin map.**
As `bertie_ks_bytes`, without the hypothesis that the coins map to uniform scalars: when the
reduction draws at most `n` scalars, the bound gains `n` times the total variation distance of
the image of the uniform coins from the uniform scalars. -/
theorem bertie_ks_bytes_nu {In Out L₁ L₂ : Type} [Fintype S] [Nonempty S]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (zero : Sec) (a0 : Hs)
    (u : PMF Sec) (O : KSName → Bool)
    {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE fun n => O (nm n) = true) rd op)
    (Adv : OracleAdv In Out Bool) (l : L₂)
    {n : ℕ} (hn : (bytesRed T Adv l).IsQueryBoundBy kemDraws n)
    (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    absDiff
        (((OracleAdv.run
          (fun (t : L₁ × BSt) i => (op i t.1 t.2).map fun x => (x.1.1, (x.1.2, x.2)))
          Adv (rd (m₀, []) l, (m₀, []))).map Prod.fst) true)
        ((hubIdealB G ks e zero a0 u O).accept (bytesRed T Adv l)) ≤
      n * tvDist (ofPMF ((PMF.uniformFintype S).map f)) (ofPMF (PMF.uniformFintype Sc)) +
        tlsT45Bound (bertiePar G ks zero a0 u O) (sodhReps G ks.ext u)
          ((nameLG e a0).simRed ((secL e).simRed (bytesRed T Adv l))) := by
  have h1 := bertie_game_link hH hwE dE hdE rngK hkg hen T Adv l (m₀, [])
    ((⟨fun _ => Option.none, Option.none⟩ : KSt W Sec), []) ⟨hm₀, [], rfl, rfl⟩
  have h2 := run_pub G ks e ((PMF.uniformFintype S).map f) (handleForm T Adv l)
    ((⟨fun _ => Option.none, Option.none⟩ : KSt W Sec), [])
  have h3 := hub_link_model (G := G) (ks := ks) dE zero a0 u O (bytesRed T Adv l)
    (allQ_bytesRed O T Adv l)
  have h4 := hub_t45 G ks e zero a0 u O (bytesRed T Adv l)
  have hop := mStepP_accept_dist_le G ks e ((PMF.uniformFintype S).map f)
    (PMF.uniformFintype Sc) (bytesRed T Adv l) hn
    ((⟨fun _ => Option.none, Option.none⟩ : KSt W Sec), [])
  rw [h1]
  change absDiff (((OracleAdv.run (mStepL G ks e ((PMF.uniformFintype S).map f))
    (handleForm T Adv l) _).map Prod.fst) true) _ ≤ _
  rw [h2]
  change absDiff (((OracleAdv.run (mStepP G ks e ((PMF.uniformFintype S).map f))
    (bytesRed T Adv l) _).map Prod.fst) true) _ ≤ _
  rw [h3] at hop
  exact (absDiff_triangle _ _ _).trans (add_le_add hop h4)

/-- The bound of `bertie_ks_bytes_nu` from a count of all queries of the reduction. -/
theorem bertie_ks_bytes_nu_of_count {In Out L₁ L₂ : Type} [Fintype S] [Nonempty S]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (zero : Sec) (a0 : Hs)
    (u : PMF Sec) (O : KSName → Bool)
    {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE fun n => O (nm n) = true) rd op)
    (Adv : OracleAdv In Out Bool) (l : L₂)
    {n : ℕ} (hn : (bytesRed T Adv l).IsQueryBound n)
    (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    absDiff
        (((OracleAdv.run
          (fun (t : L₁ × BSt) i => (op i t.1 t.2).map fun x => (x.1.1, (x.1.2, x.2)))
          Adv (rd (m₀, []) l, (m₀, []))).map Prod.fst) true)
        ((hubIdealB G ks e zero a0 u O).accept (bytesRed T Adv l)) ≤
      n * tvDist (ofPMF ((PMF.uniformFintype S).map f)) (ofPMF (PMF.uniformFintype Sc)) +
        tlsT45Bound (bertiePar G ks zero a0 u O) (sodhReps G ks.ext u)
          ((nameLG e a0).simRed ((secL e).simRed (bytesRed T Adv l))) :=
  bertie_ks_bytes_nu hH hwE dE hdE rngK hkg hen zero a0 u O T Adv l (isQueryBoundBy_kemDraws hn)
    m₀ hm₀

end CatCrypt.Crypto.TLS.Bertie.HandleBytes

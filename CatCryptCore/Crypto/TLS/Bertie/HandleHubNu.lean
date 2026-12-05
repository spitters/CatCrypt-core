/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleHub
public import CatCryptCore.Crypto.SamplerCertOracle
public import CatCryptCore.GameLang.Pass.CollOverKeyed

/-!
# The scalar distribution of Bertie's key interface

The step `mStepP` of the real packages draws one scalar from a distribution `ν` at each KEM query
that generates a key or encapsulates, and is a function of the state at every other query. An
adversary whose queries of these two kinds number at most `q` therefore accepts against `mStepP`
at `ν₁` and at `ν₂` with probabilities that differ by at most `q` times the total variation
distance of `ν₁` and `ν₂`. With `hub_link` this bounds the distance of the provider of the
extraction from the key-schedule game `hubNB` when the image of the uniform coins under the coin
map is not the uniform distribution of scalars, as under the clamping of X25519.

## Main definitions

* `kemDraws` — the number of scalars that a query of the key interface draws
* `isQueryBoundBy_kemDraws`, `tvDist_map_uniform` — the bound from a count of all queries, and
  the distance at the distributions of `SDistr`

## Main results

* `tvDist_run_le_by` — the hybrid over the queries at a charge: step distances of at most
  `cost d * ε` give runs at distance at most `n * ε` for an adversary of charge at most `n`
* `mStepP_tvDist_le` — one step at `ν₁` and `ν₂` is at distance at most `kemDraws q` times the
  distance of `ν₁` and `ν₂`
* `mStepP_accept_dist_le` — the acceptance against `mStepP` at `ν₁` and `ν₂`
* `hub_link_nu` — the provider of the extraction against `hubNB`, at an arbitrary coin map
* `hub_t45_nu` — the provider of the extraction against the ideal key-schedule game
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.HandleHub

open CatCrypt.Crypto CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Core CatCrypt.Prob CatCrypt.NonUniform
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.Crypto.TLS.KeySchedule (KSName sodhReps)
open CatCrypt.Crypto.KeySchedule
open Spec
open scoped ENNReal

/-! ## The step of the real packages at two scalar distributions -/

/-- The number of scalars that a query of the key interface draws: one at the generation of a
KEM key and at an encapsulation, none at the other queries. -/
def kemDraws : PQG → ℕ
  | .inl (.inr .gen) => 1
  | .inl (.inr (.encap _)) => 1
  | _ => 0

/-- An adversary with at most `n` queries draws at most `n` scalars. -/
theorem isQueryBoundBy_kemDraws {α : Type} {B : OracleAdv PQG PAB α} {n : ℕ}
    (h : B.IsQueryBound n) : B.IsQueryBoundBy kemDraws n :=
  h.isQueryBoundBy_one.of_cost_le fun d => by
    unfold kemDraws
    split <;> omega

/-- The distance of the image of the uniform coins under `f` from the uniform scalars, at the
distributions of `SDistr`. -/
theorem tvDist_map_uniform {S Sc : Type} [Fintype S] [Nonempty S] [Fintype Sc] [Nonempty Sc]
    (f : S → Sc) :
    tvDist (ofPMF ((PMF.uniformFintype S).map f)) (ofPMF (PMF.uniformFintype Sc)) =
      tvDist ((SDistr.uniform S).bind (SDistr.pure ∘ f)) (SDistr.uniform Sc) := by
  rw [CatCrypt.GameLang.ofPMF_map_eq_bind_pure, ofPMF_uniformFintype, ofPMF_uniformFintype]
  rfl

section Step

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type} [Field Sc]

/-- **One step at two scalar distributions.** The answers of `mStepP` at `ν₁` and at `ν₂` are at
distance at most the number of scalars the query draws times the distance of `ν₁` and `ν₂`. -/
theorem mStepP_tvDist_le (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (ν₁ ν₂ : PMF Sc) (st : PSt Sc W Sec)
    (q : PQG) :
    tvDist (ofPMF (mStepP G ks e ν₁ st q)) (ofPMF (mStepP G ks e ν₂ st q)) ≤
      kemDraws q * tvDist (ofPMF ν₁) (ofPMF ν₂) := by
  rcases q with (q | (_ | pk | ⟨i, ct⟩)) | n
  · simp [mStepOn, tvDist_self]
  · simpa [kemDraws, mStepOn] using (StepDraws.map StepDraws.sample
      (fun a => ((.inl (.inr (mKemStep G e st a .gen).1) : PAB),
        (mKemStep G e st a .gen).2))) ν₁ ν₂
  · simpa [kemDraws, mStepOn] using (StepDraws.map StepDraws.sample
      (fun a => ((.inl (.inr (mKemStep G e st a (.encap pk)).1) : PAB),
        (mKemStep G e st a (.encap pk)).2))) ν₁ ν₂
  · simp [mStepOn, mKemStep, PMF.map, PMF.bind_const, Function.comp_def, tvDist_self]
  · simp [mStepOn, tvDist_self]

/-- **The acceptance against the real packages at two scalar distributions**. An
adversary of the key interface whose queries draw at most `n` scalars outputs `true` against
`mStepP` at `ν₁` and at `ν₂` with probabilities that differ by at most `n` times the total
variation distance of `ν₁` and `ν₂`. -/
theorem mStepP_accept_dist_le (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (ν₁ ν₂ : PMF Sc) (B : OracleAdv PQG PAB Bool)
    {n : ℕ} (hB : B.IsQueryBoundBy kemDraws n) (st : PSt Sc W Sec) :
    absDiff (((OracleAdv.run (mStepP G ks e ν₁) B st).map Prod.fst) true)
        (((OracleAdv.run (mStepP G ks e ν₂) B st).map Prod.fst) true) ≤
      n * tvDist (ofPMF ν₁) (ofPMF ν₂) := by
  refine (absDiff_apply_true_le _ _).trans ?_
  simp only [PMF.map, StepDraws.ofPMF_bind]
  refine (tvDist_bind_le _ _ _).trans ?_
  exact tvDist_run_le_by _ _ kemDraws _ (mStepP_tvDist_le G ks e ν₁ ν₂) B n hB st

end Step

/-! ## The provider of the extraction at an arbitrary coin map -/

section Link

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}
variable [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs]
  [DecidableEq Sec] [BertieDeps]

/-- **The link of the provider of the extraction to the key-schedule game, at an arbitrary coin
map.** Every adversary of the key interface with queries in `HGuardG` whose queries draw at
most `n` scalars outputs `true` against the provider of the extraction with a probability that
differs from its acceptance in `hubNB` by at most `n` times the total variation distance of the
image of the uniform coins under `f` from the uniform scalars. -/
theorem hub_link_nu [Inhabited Rng] [Fintype C] [Nonempty C] [Fintype S] [Nonempty S]
    {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
    {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} (hH : BertieHom G f Sg ks e)
    (hwE : WExpResp G e) (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE)
    (rngK : S → Rng) (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (zero : Sec) (a0 : Hs) (u : PMF Sec) (O : KSName → Bool) (B : OracleAdv PQG PAB Bool)
    (hB : OracleAdv.AllQ (HGuardG e dE O) B) {n : ℕ} (hn : B.IsQueryBoundBy kemDraws n)
    (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    absDiff (((OracleAdv.run (bStepP rngK) B (m₀, [])).map Prod.fst) true)
        ((hubNB G ks e zero a0 u O).accept B) ≤
      n * tvDist (ofPMF ((PMF.uniformFintype S).map f)) (ofPMF (PMF.uniformFintype Sc)) := by
  have h1 := run_fst_eq_of_coupledOn (G := HGuardG e dE O) (PRel f e) (bStepP rngK)
    (mStepP G ks e ((PMF.uniformFintype S).map f))
    (fun s₁ s₂ q hq hR =>
      pStepSim hH hwE dE hdE rngK hkg hen s₁ s₂ q (pGuard_of_hGuard e dE O q hq) hR)
    B hB (m₀, []) (⟨fun _ => Option.none, Option.none⟩, []) ⟨hm₀, [], rfl, rfl⟩
  rw [h1, ← hub_link_model dE zero a0 u O B hB]
  exact mStepP_accept_dist_le G ks e _ _ B hn _

/-- **The provider of the extraction against the ideal key-schedule game** (BDEFKK,
Theorem 4.5). The acceptance of an adversary `B` of the key interface against the provider of
the extraction differs from its acceptance in `hubIdealB` by at most the distance of the scalar
distributions at the scalars `B` draws plus the bound of `tls_ks_t45` at the reduction
`(nameLG e a0).simRed ((secL e).simRed B)`. -/
theorem hub_t45_nu [Fintype Sec] [Nonempty Sec] [Fintype Hs] [Nonempty Hs] [Inhabited Rng]
    [Fintype C] [Nonempty C] [Fintype S] [Nonempty S]
    {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
    {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} (hH : BertieHom G f Sg ks e)
    (hwE : WExpResp G e) (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE)
    (rngK : S → Rng) (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (zero : Sec) (a0 : Hs) (u : PMF Sec) (O : KSName → Bool) (B : OracleAdv PQG PAB Bool)
    (hB : OracleAdv.AllQ (HGuardG e dE O) B) {n : ℕ} (hn : B.IsQueryBoundBy kemDraws n)
    (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    absDiff (((OracleAdv.run (bStepP rngK) B (m₀, [])).map Prod.fst) true)
        ((hubIdealB G ks e zero a0 u O).accept B) ≤
      n * tvDist (ofPMF ((PMF.uniformFintype S).map f)) (ofPMF (PMF.uniformFintype Sc)) +
        tlsT45Bound (bertiePar G ks zero a0 u O) (sodhReps G ks.ext u)
          ((nameLG e a0).simRed ((secL e).simRed B)) :=
  (absDiff_triangle _ ((hubNB G ks e zero a0 u O).accept B) _).trans
    (add_le_add (hub_link_nu hH hwE dE hdE rngK hkg hen zero a0 u O B hB hn m₀ hm₀)
      (hub_t45 G ks e zero a0 u O B))

end Link

end CatCrypt.Crypto.TLS.Bertie.HandleHub

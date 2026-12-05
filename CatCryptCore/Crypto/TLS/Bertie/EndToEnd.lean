/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.SurfaceDeps
public import CatCryptCore.Crypto.AKE.TLSStack

/-!
# TLS 1.3 over Bertie, end to end

`tls_bertie_e2e` collects three facts about the extracted Bertie handshake and record layer,
at hom records `BertieHom` and `BertieRecordHom` and the data hypotheses `BertieData`:

* the TLS 1.3 handshake over the group `G` with uniform scalars, followed by Bertie's record
  layer, realizes the secure channel `F_SCImp` with the simulator `tlsChanSim` and the bound
  `tlsStackBound` (EUF-CMA, gap Diffie–Hellman, collision, PRG and AEAD terms of explicit
  reductions);
* the system of the game of the extracted handshake realizes the real handshake with fixed
  key derivation at the bound `rounds · tvDist`, the statistical distance of the coin map;
* the view of Bertie's record layer is the real record view of core `RecordView`.

## Main results

* `tls_bertie_e2e`: the three facts above, for the extracted Bertie handshake and record layer.
-/

@[expose] public section

set_option autoImplicit false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.Assumptions (AEADDef)
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.X3DHSquare (fixedKDF)
open CatCrypt.Crypto.AKE.RecordView
open CatCrypt.Crypto.AKE.TLSStack
open CatCrypt.Crypto.Messaging.SignalStackUC
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open Spec
open scoped ENNReal

section Generic

variable {S Sc W VK SK Sig Sec Hs Rng C : Type} [Field Sc] [Inhabited Rng] [Fintype C]
  [Nonempty C] {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme (TrF W VK Sig Sec) VK SK Sig}
  {ks : TlsKS W (TrF W VK Sig Sec) Hs Sec}
  {e : BertieEnc S W (TrF W VK Sig Sec) Hs VK SK Sig Sec Rng C}
  {E : BertieSess S W VK Sig Sec Rng C}
  {Pt Ct N Hd Kt V : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [DecidableEq Hd]

/-- **TLS 1.3 over Bertie, end to end.** Under the hom records `BertieHom` and `BertieRecordHom`,
the data hypotheses `BertieData`, a nonce function `nce` injective below `L` that Bertie's
`derive_iv_ctr` computes, and the record header of Bertie:

1. the TLS 1.3 handshake `tlsRealOf (tlsDHAlg G Sg trsFree)` followed by Bertie's record layer
   realizes the secure channel `F_SCImp` with the simulator `tlsChanSim` and the bound
   `tlsStackBound`;
2. the system of the game of the extracted handshake realizes the real handshake with the fixed
   key derivation `tlsHSpecBertie ks` at the bound `rounds · tvDist`, the statistical distance
   of the image of the uniform coins under `f` from the uniform scalars;
3. the view of Bertie's record layer is the real record view `recRealView`. -/
theorem tls_bertie_e2e [Fintype S] [Nonempty S] [Fintype Sc] [Nonempty Sc] [SampleableType W]
    [DecidableEq (TrF W VK Sig Sec)] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
    [Inhabited Sec] {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {er : BertieRecEnc Pt Ct N Hd Kt} (hT : BertieHom G f Sg ks e) (hD : BertieData G f ks e E)
    (hR : BertieRecordHom D hd tk e er) (P : Finset PartyId) (nce : N → ℕ → N) (L : ℕ)
    (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L)) (hnE : NonceEnc er nce L)
    (hhd : er.hd hd = recHdr (er.plen + 17)) (hL : L < 2 ^ 64)
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) :
    RealizesSim
        ((tlsRealOf (tlsDHAlg G Sg trsFree)).seq (keyLayer (bertieRecordView e er hd L Sch)))
        (F_SCImp srvImp (bertieRecordView e er hd L Sch) (recIdealView L Sch))
        (tlsChanSim (tlsDHAlg G Sg trsFree))
        (tlsStackBound G Sg trsFree P D tk nce hd L Sch) ∧
      Realizes ((OProt.oracle (Q := TOEv W (TrF W VK Sig Sec) Sig Sec)
          (A := TOOut W VK SK Sig Sec)).sys (tlsBertieGame e E (tlsHSpecBertie ks) Sg))
        (tlsRealOfK (fixedKDF (tlsHSpecBertie ks)) (tlsDHAlg G Sg trsFree))
        (fun _ Z => Z.input.rounds *
          tvDist ((SDistr.uniform S).bind (SDistr.pure ∘ f)) (SDistr.uniform Sc)) ∧
      ∀ k, bertieRecordView e er hd L Sch k = recRealView D tk nce hd L Sch k := by
  have hv := bertie_record_view hT hR nce L hhd hnE hL Sch
  refine ⟨?_, SurfaceDeps.tlsBertieSys_realizes hT hD, hv⟩
  rw [show bertieRecordView e er hd L Sch = recRealView D tk nce hd L Sch from funext hv]
  exact tls_stack_realizes_FSC G Sg trsFree trInj_trsFree P D tk nce hd L hn Sch

end Generic

end CatCrypt.Crypto.TLS.Bertie

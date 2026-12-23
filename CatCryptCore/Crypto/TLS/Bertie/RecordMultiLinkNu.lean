/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.RecordMultiLink
public import CatCryptCore.Crypto.TLS.Bertie.HandleHubNu

/-!
# TLS 1.3 over Bertie, end to end, at an arbitrary coin map

The key operations run under the contract with reads at a read set `R` of output names other
than `CAT` and `SAT`. `bertie_e2e` composes `rec_link_q` with `bertie_record_multi` under the
hypothesis that uniform coins map to uniform scalars. `bertie_e2e_nu` drops that hypothesis:
`rec_link_q_nu` factors the link through the model game `recModelQ` at a scalar distribution,
and the hop between two scalar distributions costs the scalars drawn by the handle form times
their total variation distance.

## Main definitions

* `drawsQ`, `modelTailQ`, `recModelQ` - the scalar count of a query and the model game at a scalar
  distribution

## Main results

* `rec_link_model`, `model_link_hub` - the two halves of the link through the model game
* `recModelQ_dist_le` - the model game at two scalar distributions
* `rec_link_q_nu`, `bertie_e2e`, `bertie_e2e_nu` - the link and the end-to-end bound
-/

@[expose] public section

set_option autoImplicit false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.E2E

open CatCrypt.Crypto.OracleAdv (AllQ)

open CatCrypt.Core CatCrypt.Prob CatCrypt.NonUniform CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.AKE.RecordView
open CatCrypt.Crypto.AKE.TLSSquare (TKey)
open CatCrypt.Crypto.TLS.Bertie
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleHub CatCrypt.Crypto.TLS.Bertie.HandleBytes
open CatCrypt.Crypto.TLS.Bertie.RecordBound CatCrypt.Crypto.TLS.Bertie.RecordLink
open CatCrypt.Crypto.TLS.Bertie.RecordMulti CatCrypt.Crypto.TLS.Bertie.RecordMultiLink
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.XDijkstra (Couples Couples_pure Couples_same Couples_bind)
open CatCrypt.Crypto.TLS.KeySchedule (KSName KSF Par bertieLab sodhSource sodhReps xpdPrnt)
open CatCrypt.Crypto.KeySchedule
open Spec
open scoped ENNReal

section General

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}
variable {Pt Ct N Hd Kt V β : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd]
  [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} {In Out L₁ L₂ : Type} {R : TLSnames → Prop}

/-- The number of scalars that a query of the link interface with opens draws: one at the
generation of a KEM key and at an encapsulation, none at the other queries. -/
def drawsQ : LQG ⊕ Unit → ℕ
  | .inl (.inl (.inr .gen)) => 1
  | .inl (.inl (.inr (.encap _))) => 1
  | _ => 0

/-- The output bit of the model game after the first phase: the record schedule against the
real record modes at the write keys and IVs of the recorded secrets of the connections
`0, …, q - 1`. -/
noncomputable def modelTailQ (q : ℕ) (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool) (y : β × PSt Sc W Sec × Mon Hs × List (Sec × Sec)) : PMF Bool :=
  (multiView D nce hd L
    (modesOf ((y.2.2.2.take q).map fun cs => (tk cs.1, tk cs.2))) (Sch y.1)).map (dist y.1)

/-- **The model game with `q` connections at the scalar distribution `ν`**: an adversary of
the link interface with opens runs against the model provider with the monitor, then the record
schedule runs against the real record modes at the recorded secrets. -/
noncomputable def recModelQ (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (ν : PMF Sc) (q : ℕ)
    (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V) (dist : β → V → Bool) (a0 : Hs)
    (X : OracleAdv (LQG ⊕ Unit) (LAG ⊕ Bool) β) : PMF Bool :=
  (OracleAdv.run (monStep e a0 (mStepL G ks e ν) kkM) X
      (((⟨fun _ => Option.none, Option.none⟩ : KSt W Sec), []),
        ((Option.none, Option.none), []), [])).bind
    (modelTailQ q D tk nce hd L Sch dist)

set_option linter.concreteInstances false in
set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
omit [SampleableType N] [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd]
  [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Sec] in
/-- **The link, first half.** For key operations under the contract at the read set `R`, the
game at the extracted code with `q` connections is the model game at the image of the uniform
coins under the coin map. -/
theorem rec_link_model [Fintype S] [Nonempty S]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x) (a0 : Hs)
    {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {er : BertieRecEnc Pt Ct N Hd Kt} (hR : BertieRecordHom D hd tk e er) (nce : N → ℕ → N)
    (L : ℕ) (hhd : er.hd hd = recHdr (er.plen + 17)) (hnE : NonceEnc er nce L)
    (hL : L < 2 ^ 64) (q : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool)
    {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂) (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    recRealBytesQ q er hd L Sch dist a0 T Adv l m₀ =
      recModelQ G ks e ((PMF.uniformFintype S).map f) q D tk nce hd L Sch dist a0
        (handleFormQ T Adv l) := by
  have c1 := bytes_model_coupled hH hwE dE hdE rngK hkg hen a0 hR (handleFormQ T Adv l)
    (allQ_handleFormQ T Adv l) (m₀, [])
    ((⟨fun _ => Option.none, Option.none⟩ : KSt W Sec), []) ⟨hm₀, [], rfl, rfl⟩
    ((Option.none, Option.none), []) []
  unfold recRealBytesQ recModelQ
  refine bind_eq_of_couples c1 _ _ fun x y h => ?_
  have hs := schemeView_sim (bertieRec_sim hR nce L hhd hnE hL)
    ((y.2.2.2.take q).map fun cs => (tk cs.1, tk cs.2)) (Sch y.1)
  rw [List.map_map] at hs
  unfold modelTailQ
  rw [h.1, h.2.2.2, ← List.map_take]
  exact congrArg (PMF.map (dist y.1)) (hs.trans (schemeView_recModel D nce hd L _ _))

set_option linter.concreteInstances false in
set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
omit [SampleableType N] [SampleableType Kt] [DecidableEq Hd] [Fintype C] [Nonempty C] in
/-- **The link, second half.** For key operations under the contract at a read set `R` whose
names have output keys, the model game at uniform scalars, at the handle form of the adversary,
outputs `true` with the probability of the acceptance of `recRedQ` at `bytesRedQ` in the real
key-schedule game with connections. -/
theorem model_link_hub [Fintype S] [Nonempty S] (dE : Bytes_T) (zero : Sec) (a0 : Hs)
    (u : PMF Sec) (O : KSName → Bool) (hO : O .CAT = true ∧ O .SAT = true)
    (hRO : ∀ n, R n → O (nm n) = true)
    (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (q : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V) (dist : β → V → Bool)
    {rngK : S → Rng} {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂) :
    (recModelQ G ks e (PMF.uniformFintype Sc) q D tk nce hd L Sch dist a0
        (handleFormQ T Adv l)) true =
      (hubNQ G ks e zero a0 u O).accept
        (recRedQ q D tk nce hd L Sch dist Option.none (bytesRedQ a0 T Adv l)) := by
  rw [accept_recRedQ, outDist_hubNQ, PMF.bind_bind]
  refine congrArg (fun p : PMF Bool => p true) ?_
  have c2 := model_hub_coupled (G := G) (ks := ks) (e := e) dE zero a0 u O hRO
    (handleFormQ T Adv l) (allQ_handleFormQ T Adv l)
    (((⟨fun _ => Option.none, Option.none⟩ : KSt W Sec), []),
      ((Option.none, Option.none), []), [])
    (((Option.none, Option.none), []), (), (hubNQ G ks e zero a0 u O).init)
    (by
      refine ⟨rfl, hubRel_init G ks e zero a0 u O, ?_, List.Forall₂.nil, List.Forall₂.nil⟩
      exact And.intro (fun g h => by cases h) (fun g h => by cases h))
  have e2 := bind_eq_of_couples c2
    (fun y => (multiView D nce hd L
      (modesOf ((y.2.2.2.take q).map fun cs => (tk cs.1, tk cs.2))) (Sch y.1)).map (dist y.1))
    (fun y => ((OracleAdv.run (oQ G ks e zero a0 u O) (readConns q) y.2.2.2).map fun z =>
      (y.1, z.1)).bind (tailQ q D tk nce hd L Sch dist Option.none))
    (by
      rintro ⟨o, st, m, kl⟩ ⟨o', m', ⟨⟩, qs, ⟨⟩, ⟨⟩, d, s⟩ ⟨ho, hm, ⟨hd', hI⟩, hC, hN⟩
      obtain rfl : d = Option.none := hd'
      obtain rfl : o = o' := ho
      obtain ⟨l', s', hrun, -, hl, hj⟩ := oQ_readConns (e := e) zero a0 u O hO qs q s hN
      simp only []
      rw [hrun]
      erw [PMF.pure_map, PMF.pure_bind]
      simp only [tailQ, viewQ, modeOf_reads tk l' kl q _ hl hj]
      rw [PMF.bind_const])
  unfold recModelQ modelTailQ
  exact e2

omit [Fintype Sec] [Nonempty Sec] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Sec]
  [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
set_option linter.concreteInstances false in
set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
/-- **One step of the model provider with the monitor at two scalar distributions.** The
answers at `ν₁` and at `ν₂` are at distance at most the number of scalars the query draws times
the distance of `ν₁` and `ν₂`. -/
theorem monStep_model_tvDist_le (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs) (ν₁ ν₂ : PMF Sc)
    (x : PSt Sc W Sec × Mon Hs × List (Sec × Sec)) (d : LQG ⊕ Unit) :
    tvDist (ofPMF (monStep e a0 (mStepL G ks e ν₁) kkM x d))
        (ofPMF (monStep e a0 (mStepL G ks e ν₂) kkM x d)) ≤
      drawsQ d * tvDist (ofPMF ν₁) (ofPMF ν₂) := by
  rcases d with ((q | (_ | pk | ⟨i, ct⟩)) | n) | ⟨⟩
  · simp [monStep, mStepOn, tvDist_self]
  · simpa [drawsQ, monStep, mStepOn, PMF.map_comp, Function.comp_def] using
      (StepDraws.map StepDraws.sample
      (fun a => ((.inl (.inl (.inr (mKemStep G e x.1 a .gen).1)) : LAG ⊕ Bool),
        ((mKemStep G e x.1 a .gen).2,
          monL e a0 x.2.1 (.inl (.inr .gen)) (.inl (.inr (mKemStep G e x.1 a .gen).1)),
          x.2.2)))) ν₁ ν₂
  · simpa [drawsQ, monStep, mStepOn, PMF.map_comp, Function.comp_def] using
      (StepDraws.map StepDraws.sample
      (fun a => ((.inl (.inl (.inr (mKemStep G e x.1 a (.encap pk)).1)) : LAG ⊕ Bool),
        ((mKemStep G e x.1 a (.encap pk)).2,
          monL e a0 x.2.1 (.inl (.inr (.encap pk)))
            (.inl (.inr (mKemStep G e x.1 a (.encap pk)).1)),
          x.2.2)))) ν₁ ν₂
  · simp [monStep, mStepOn, mKemStep, PMF.map, PMF.bind_const, Function.comp_def, tvDist_self]
  · simp [monStep, mStepOn, tvDist_self]
  · simp [monStep, tvDist_self]

set_option linter.concreteInstances false in
set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
omit [SampleableType N] [SampleableType Kt] [DecidableEq Hd] [Fintype Sec] [Nonempty Sec]
  [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Sec] [BertieDeps] [Inhabited Rng]
  [Fintype C] [Nonempty C] in
/-- **The model game at two scalar distributions.** For an adversary of the link interface with
opens whose queries draw at most `n` scalars, the model games at `ν₁` and at `ν₂` output `true`
with probabilities that differ by at most `n` times the distance of `ν₁` and `ν₂`. -/
theorem recModelQ_dist_le (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (ν₁ ν₂ : PMF Sc) (q : ℕ)
    (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V) (dist : β → V → Bool) (a0 : Hs)
    (X : OracleAdv (LQG ⊕ Unit) (LAG ⊕ Bool) β) {n : ℕ} (hX : X.IsQueryBoundBy drawsQ n) :
    absDiff ((recModelQ G ks e ν₁ q D tk nce hd L Sch dist a0 X) true)
        ((recModelQ G ks e ν₂ q D tk nce hd L Sch dist a0 X) true) ≤
      n * tvDist (ofPMF ν₁) (ofPMF ν₂) := by
  refine (absDiff_apply_true_le _ _).trans ?_
  simp only [recModelQ, StepDraws.ofPMF_bind]
  refine (tvDist_bind_le _ _ _).trans ?_
  exact tvDist_run_le_by _ _ drawsQ _ (monStep_model_tvDist_le G ks e a0 ν₁ ν₂) X n hX _

set_option linter.concreteInstances false in
set_option linter.unusedDecidableInType false in
omit [SampleableType N] [SampleableType Kt] [DecidableEq Hd] in
/-- **The link with `q` connections at a read set and an arbitrary coin map.** As `rec_link_q`
without the hypothesis that uniform coins map to uniform scalars: for key operations under the
contract at a read set `R` whose names have output keys, when the handle form of the adversary
draws at most `nd` scalars, the game at the extracted code and the acceptance of `recRedQ` at
`bytesRedQ` in the real key-schedule game differ by at most `nd` times the total variation
distance of the image of the uniform coins from the uniform scalars. -/
theorem rec_link_q_nu [Fintype S] [Nonempty S]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (zero : Sec) (a0 : Hs)
    (u : PMF Sec) (O : KSName → Bool) (hO : O .CAT = true ∧ O .SAT = true)
    (hRO : ∀ n, R n → O (nm n) = true)
    {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {er : BertieRecEnc Pt Ct N Hd Kt} (hR : BertieRecordHom D hd tk e er) (nce : N → ℕ → N)
    (L : ℕ) (hhd : er.hd hd = recHdr (er.plen + 17)) (hnE : NonceEnc er nce L)
    (hL : L < 2 ^ 64) (q : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool)
    {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂)
    {nd : ℕ} (hnd : (handleFormQ T Adv l).IsQueryBoundBy drawsQ nd) (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    absDiff ((recRealBytesQ q er hd L Sch dist a0 T Adv l m₀) true)
        ((hubNQ G ks e zero a0 u O).accept
          (recRedQ q D tk nce hd L Sch dist Option.none (bytesRedQ a0 T Adv l))) ≤
      nd * tvDist (ofPMF ((PMF.uniformFintype S).map f)) (ofPMF (PMF.uniformFintype Sc)) := by
  rw [rec_link_model hH hwE dE hdE rngK hkg hen a0 hR nce L hhd hnE hL q Sch dist T Adv l m₀ hm₀,
    ← model_link_hub dE zero a0 u O hO hRO D tk nce hd L q Sch dist T Adv l]
  exact recModelQ_dist_le G ks e _ _ q D tk nce hd L Sch dist a0 _ hnd

set_option linter.concreteInstances false in
/-- **TLS 1.3 over Bertie, end to end, at coins that map to uniform scalars.** For key
operations `op` of the extracted code under the contract `ThreadedViaP` with reads at the names
of `R`, which are output names other than `CAT` and `SAT`, every adversary `Adv`
of the operations and of opens whose reduction `bytesRedQ` asks at most `n` queries, and every
record schedule `Sch`: the probability that the extracted key operations followed by Bertie's
record layer at the derived keys of `q` connections output `true` differs from the acceptance
of the ideal key-schedule game followed by the ideal record views by at most the bound of
Theorem 4.5 of BDEFKK, the freshness term, and the PRG and AEAD advantages of `recBound` at
each connection. -/
theorem bertie_e2e [Fintype S] [Nonempty S] [Fintype Hs] [Nonempty Hs]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (hν : (PMF.uniformFintype S).map f = PMF.uniformFintype Sc) (zero : Sec) (a0 : Hs)
    (O : KSName → Bool) (hO : O .CAT = true ∧ O .SAT = true)
    (hRO : ∀ n, R n → O (nm n) = true) (hRn : ∀ n, R n → nm n ≠ .CAT ∧ nm n ≠ .SAT)
    {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {er : BertieRecEnc Pt Ct N Hd Kt} (hR : BertieRecordHom D hd tk e er) (nce : N → ℕ → N)
    (L : ℕ) (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L))
    (hhd : er.hd hd = recHdr (er.plen + 17)) (hnE : NonceEnc er nce L)
    (hL : L < 2 ^ 64) (q : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool)
    {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂)
    {n : ℕ} (hq : (bytesRedQ a0 T Adv l).IsQueryBound n) (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    absDiff ((recRealBytesQ q er hd L Sch dist a0 T Adv l m₀) true)
        ((hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O).accept
          (recRedQ q D tk nce hd L Sch dist (some q) (bytesRedQ a0 T Adv l))) ≤
      tlsT45Bound (bertiePar G ks zero a0 (PMF.uniformFintype Sec) O)
          (sodhReps G ks.ext (PMF.uniformFintype Sec))
          ((nameLQ e a0).simRed
            (recRedQ q D tk nce hd L Sch dist Option.none (bytesRedQ a0 T Adv l))) +
        freshTermQ Sec (n + 2 * q) +
        ∑ i ∈ Finset.range q, recBound D tk nce hd L
          (recSchQ q D tk nce hd L Sch
            (outDist (hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O)
              (readRedQ q (bytesRedQ a0 T Adv l))) i)
          (recDistQ q D tk nce hd L Sch dist i) := by
  rw [rec_link_q hH hwE dE hdE rngK hkg hen hν zero a0 (PMF.uniformFintype Sec) O hO hRO hR nce
    L hhd hnE hL q Sch dist T Adv l m₀ hm₀]
  exact bertie_record_multi G ks e zero a0 O hO q D tk nce hd L hn Sch dist _
    (allQ_bytesRedQ a0 hRn T Adv l) n hq

set_option linter.concreteInstances false in
/-- **TLS 1.3 over Bertie, end to end.** As `bertie_e2e` without the hypothesis that uniform
coins map to uniform scalars: when the handle form of the adversary draws at most `nd` scalars,
the bound gains `nd` times the total variation distance of the image of the uniform coins from
the uniform scalars. -/
theorem bertie_e2e_nu [Fintype S] [Nonempty S] [Fintype Hs] [Nonempty Hs]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (zero : Sec) (a0 : Hs)
    (O : KSName → Bool) (hO : O .CAT = true ∧ O .SAT = true)
    (hRO : ∀ n, R n → O (nm n) = true) (hRn : ∀ n, R n → nm n ≠ .CAT ∧ nm n ≠ .SAT)
    {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {er : BertieRecEnc Pt Ct N Hd Kt} (hR : BertieRecordHom D hd tk e er) (nce : N → ℕ → N)
    (L : ℕ) (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L))
    (hhd : er.hd hd = recHdr (er.plen + 17)) (hnE : NonceEnc er nce L)
    (hL : L < 2 ^ 64) (q : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool)
    {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂)
    {n : ℕ} (hq : (bytesRedQ a0 T Adv l).IsQueryBound n)
    {nd : ℕ} (hnd : (handleFormQ T Adv l).IsQueryBoundBy drawsQ nd) (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    absDiff ((recRealBytesQ q er hd L Sch dist a0 T Adv l m₀) true)
        ((hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O).accept
          (recRedQ q D tk nce hd L Sch dist (some q) (bytesRedQ a0 T Adv l))) ≤
      nd * tvDist (ofPMF ((PMF.uniformFintype S).map f)) (ofPMF (PMF.uniformFintype Sc)) +
        (tlsT45Bound (bertiePar G ks zero a0 (PMF.uniformFintype Sec) O)
          (sodhReps G ks.ext (PMF.uniformFintype Sec))
          ((nameLQ e a0).simRed
            (recRedQ q D tk nce hd L Sch dist Option.none (bytesRedQ a0 T Adv l))) +
        freshTermQ Sec (n + 2 * q) +
        ∑ i ∈ Finset.range q, recBound D tk nce hd L
          (recSchQ q D tk nce hd L Sch
            (outDist (hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O)
              (readRedQ q (bytesRedQ a0 T Adv l))) i)
          (recDistQ q D tk nce hd L Sch dist i)) :=
  (absDiff_triangle _ _ _).trans (add_le_add
    (rec_link_q_nu hH hwE dE hdE rngK hkg hen zero a0 (PMF.uniformFintype Sec) O hO hRO hR nce
      L hhd hnE hL q Sch dist T Adv l hnd m₀ hm₀)
    (bertie_record_multi G ks e zero a0 O hO q D tk nce hd L hn Sch dist _
      (allQ_bytesRedQ a0 hRn T Adv l) n hq))

end General

end CatCrypt.Crypto.TLS.Bertie.E2E

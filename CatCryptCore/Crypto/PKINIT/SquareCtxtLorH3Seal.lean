/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.SquareCtxtLor

/-!
# PKINIT: the seal oracle and the step rewrites

The oracle `sealO` of the recorded seals over the multi-key left-or-right game of the reply-key
AEAD, its steps, the oracles of the right worlds `linkSlotLor A q` and `linkSlotSimLor A q`
written as a step of the slot world followed by the seal oracle, and the couplings of the
long-term key lookups and the KDC check on two states that agree on them.

## Main results

* `sealO_enc_none`
* `sealO_enc_some`
* `sealO_dec`
* `linkSlotLor_oracle`
* `linkSlotSimLor_oracle`
* `kdcCheck_coupled`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PKINIT

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.GameLang.Lib (CtxtQ)
open CatCrypt.Crypto.HPKE.BaseCCA (OTAEAD otctxtAdvantage)
open CatCrypt.Crypto.AKE.TLSSquareGDH (Coupled coupled_indep absDiff_le_of_coupled coupled_pure
  coupled_same coupled_bind coupled_map)
open scoped ENNReal

namespace H3

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Fintype S] [Nonempty S] [Fintype N]
  [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct] [Inhabited Sec] [Inhabited N]
  (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- The sessions of the multi-key left-or-right game of the reply-key AEAD. -/
abbrev LorSess := ℕ → KeyedGame.SessSt (otLorGame A.replyAEAD true) (otLorGame A.replyAEAD false)

/-- The recorded seals of `sealProt`. -/
abbrev SealTab (N Sec Ct : Type) := ℕ → Option (Unit × (Sec × N × PartyId) × Ct)

/-! ## Helpers on couplings -/

/-- A draw on the right side only. -/
theorem coupled_bind_right {α β γ : Type} {p : PMF α} {q : PMF γ} {g : γ → PMF β}
    {R : α → β → Prop} (h : ∀ c, Coupled p (g c) R) : Coupled p (q.bind g) R := by
  have h0 : p = (PMF.pure ()).bind fun _ => p := by rw [PMF.pure_bind]
  rw [h0]
  exact coupled_bind (coupled_indep _ _) fun _ c _ => h c

/-- A draw on the left side only. -/
theorem coupled_bind_left {α β γ : Type} {p : PMF γ} {f : γ → PMF α} {q : PMF β}
    {R : α → β → Prop} (h : ∀ c, Coupled (f c) q R) : Coupled (p.bind f) q R := by
  have h0 : q = (PMF.pure ()).bind fun _ => q := by rw [PMF.pure_bind]
  rw [h0]
  exact coupled_bind (coupled_indep _ _) fun c _ _ => h c

/-! ## The oracle of the seals -/

/-- The oracle of the seals over the left-or-right game at the hybrid `q`. -/
noncomputable abbrev sealO (q : ℕ) : SealTab N Sec Ct × LorSess A → RQ N Sec Ct →
    PMF (RA N Sec Ct × (SealTab N Sec Ct × LorSess A)) :=
  ((replyLor A q).over (sealProt Unit (Sec × N × PartyId) Ct)).oracle ()

/-- The seal of the session `j` at the sessions `m`: the answer of the left-or-right session
to the default messages. -/
noncomputable def lorEnc (q j : ℕ) (m : LorSess A) : PMF (Option Ct × LorSess A) :=
  (replyLor A q).oracle () m (j, ((), default, default))

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [DecidableEq Ct] in
/-- A session below the hybrid index seals its right message. -/
theorem replyLor_oracle_right (q j : ℕ) (hj : j < q) (m : LorSess A) (p p' : Sec × N × PartyId) :
    (replyLor A q).oracle () m (j, ((), p, p')) =
      (replyLor A q).oracle () m (j, ((), default, p')) := by
  simp only [replyLor, KeyedGame.hybGame, KeyedGame.multiGame, KeyedGame.multiOracle,
    KeyedGame.hybOrc, hj, ↓reduceIte, KeyedGame.idealSess]
  rcases (m j).2 with _ | ⟨k, u⟩ <;> simp [KeyedGame.lazyOracle, otLorGame, lorOracle]

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] in
/-- A decryption reads the recorded seal. -/
theorem sealO_dec (q : ℕ) (tm : SealTab N Sec Ct × LorSess A) (j : ℕ) (ct : Ct) :
    sealO A q tm (j, .dec () ct) = PMF.pure ((match tm.1 j with
      | some (_, m, c) => if c = ct then some (.inr m) else none
      | none => none), tm) := by
  simp only [sealO, KeyedGame.over, OracleAdv.simOracle, OProt.impl, sealProt, OracleAdv.bind,
    OracleAdv.run_ret, PMF.pure_map]
  rcases tm.1 j with _ | ⟨a, m, c⟩ <;> simp <;> rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] in
/-- An encryption at a session with a recorded seal is refused. -/
theorem sealO_enc_some (q : ℕ) (tm : SealTab N Sec Ct × LorSess A) (j : ℕ)
    (p : Sec × N × PartyId) (h : (tm.1 j).isSome) :
    sealO A q tm (j, .enc () p) = PMF.pure (none, tm) := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h
  simp [sealO, KeyedGame.over, OracleAdv.simOracle, OProt.impl, sealProt, he, PMF.pure_map]
  rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] in
/-- An encryption at a session below the hybrid index without a recorded seal: the seal of the
session, recorded with the plaintext. -/
theorem sealO_enc_none (q : ℕ) (tm : SealTab N Sec Ct × LorSess A) (j : ℕ) (hj : j < q)
    (p : Sec × N × PartyId) (h : tm.1 j = none) :
    sealO A q tm (j, .enc () p) = (lorEnc A q j tm.2).map fun y =>
      (y.1.map Sum.inl, ((match y.1 with
        | some ct => Function.update tm.1 j (some ((), p, ct))
        | none => tm.1), y.2)) := by
  simp only [sealO, KeyedGame.over, OracleAdv.simOracle, OProt.impl, sealProt, h, lorEnc,
    OracleAdv.bind, OracleAdv.run_query, PMF.map_bind]
  rw [replyLor_oracle_right A q j hj tm.2 p default]
  refine (congrArg _ (funext fun a => ?_)).trans (PMF.bind_pure_comp _ _)
  rcases a with ⟨_ | ct, m'⟩ <;> simp [OracleAdv.bind, OracleAdv.run_ret, PMF.pure_map] <;> rfl

omit [DecidableEq Sec] in
/-- The oracle of the right world of the slot world runs the step of `pkinitSlotProt A` against
the seals. -/
theorem linkSlotLor_oracle (q : ℕ)
    (s : PRStT S W N Tm M VK SK Sec (LinkT W M Sec) × (SealTab N Sec Ct × LorSess A))
    (d : POEv W N Tm M Sig Ct) :
    (linkSlotLor A q).oracle () s d =
      (OracleAdv.run (sealO A q) ((pkinitSlotProt A).step s.1 d) s.2).map
        fun x => (x.1.2, (x.1.1, x.2)) := by
  simp only [linkSlotLor, KeyedGame.over, OracleAdv.simOracle, OProt.impl,
    OracleAdv.run_bind, OracleAdv.run_ret, PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  simp only [PMF.pure_map, Function.comp_def]
  rfl

/-- The oracle of the right world of the simulated slot world runs the step of
`pkinitSlotSimProt A` against the seals. -/
theorem linkSlotSimLor_oracle (q : ℕ)
    (s : (LinkSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) × (SealTab N Sec Ct × LorSess A))
    (d : POEv W N Tm M Sig Ct) :
    (linkSlotSimLor A q).oracle () s d =
      (OracleAdv.run (sealO A q) ((pkinitSlotSimProt A).step s.1 d) s.2).map
        fun x => (x.1.2, (x.1.1, x.2)) := by
  simp only [linkSlotSimLor, KeyedGame.over, OracleAdv.simOracle, OProt.impl,
    OracleAdv.run_bind, OracleAdv.run_ret, PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  simp only [PMF.pure_map, Function.comp_def]
  rfl

/-! ## Steps of the functionality -/

omit [DecidableEq Sec] [Inhabited Sec] in
/-- `newKey` in the functionality is the image of a uniform fresh key. -/
theorem fStepP_newKey (F : St Sec) (sid : SessionId) (pid : PartyId) (k : Sec) :
    fStepP F (.inr (.newKey sid pid k)) = (PMF.uniformFintype Sec).map fun kf =>
      (newKeyStep F (sid, pid) k kf, .inr .ack) := by
  unfold fStepP
  refine AKE.X3DHSquareHops.pmf_eq_of_eq_liftPMF _ ?_
  simp only [F_AKEImp, F_AKEImpK, Sys.ofPorts_step_inr, advSysImp, sample_eq_liftPMF,
    map_liftPMF, PMF.map_comp]
  rfl

omit [DecidableEq Sec] [Inhabited Sec] in
/-- `newKeyUnlinked` in the functionality is the image of a uniform fresh key. -/
theorem fStepP_newKeyUnlinked (F : St Sec) (sid : SessionId) (pid : PartyId) (k : Sec) :
    fStepP F (.inr (.newKeyUnlinked sid pid k)) = (PMF.uniformFintype Sec).map fun kf =>
      (newKeyFreshStep F (sid, pid) k kf, .inr .ack) := by
  unfold fStepP
  refine AKE.X3DHSquareHops.pmf_eq_of_eq_liftPMF _ ?_
  simp only [F_AKEImp, F_AKEImpK, Sys.ofPorts_step_inr, advSysImp, sample_eq_liftPMF,
    map_liftPMF, PMF.map_comp]
  rfl

omit [DecidableEq Sec] [Inhabited Sec] in
/-- `corrupt` in the functionality marks the party. -/
theorem fStepP_corrupt (F : St Sec) (pid : PartyId) :
    fStepP F (.inr (.corrupt pid)) = PMF.pure (corruptStep F pid, .inr .ack) := by
  unfold fStepP
  refine AKE.X3DHSquareHops.pmf_eq_of_eq_liftPMF _ ?_
  simp only [F_AKEImp, F_AKEImpK, Sys.ofPorts_step_inr, advSysImp]
  rw [← liftPMF_pure]
  exact SPComp.map_pure _ _

/-! ## Couplings of the steps that do not read keys -/

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct]
  [Inhabited Sec] [Inhabited N] in
/-- `ltKAt` at two states with equal KDC key pairs draws one key pair for both. -/
theorem ltKAt_coupled {T₁ T₂ : Type} (s₁ : PRStT S W N Tm M VK SK Sec T₁)
    (s₂ : PRStT S W N Tm M VK SK Sec T₂) (h : s₁.ltK = s₂.ltK) (p : PartyId) :
    Coupled (ltKAt A s₁ p) (ltKAt A s₂ p) fun z₁ z₂ => z₁.1 = z₂.1 ∧
      z₁.2 = { s₁ with ltK := Function.update s₁.ltK p (some z₁.1) } ∧
      z₂.2 = { s₂ with ltK := Function.update s₂.ltK p (some z₁.1) } := by
  unfold ltKAt
  rw [← h]
  rcases hl : s₁.ltK p with _ | l
  · exact coupled_map _ _ ((coupled_same _).mono fun a b hab => by subst hab; simp )
  · refine coupled_pure ⟨rfl, ?_, ?_⟩
    · cases s₁
      simp_all
    · cases s₂
      simp_all

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct]
  [Inhabited Sec] [Inhabited N] in
/-- `ltCAt` at two states with equal client key pairs draws one key pair for both. -/
theorem ltCAt_coupled {T₁ T₂ : Type} (s₁ : PRStT S W N Tm M VK SK Sec T₁)
    (s₂ : PRStT S W N Tm M VK SK Sec T₂) (h : s₁.ltC = s₂.ltC) (p : PartyId) :
    Coupled (ltCAt A s₁ p) (ltCAt A s₂ p) fun z₁ z₂ => z₁.1 = z₂.1 ∧
      z₁.2 = { s₁ with ltC := Function.update s₁.ltC p (some z₁.1) } ∧
      z₂.2 = { s₂ with ltC := Function.update s₂.ltC p (some z₁.1) } := by
  unfold ltCAt
  rw [← h]
  rcases hl : s₁.ltC p with _ | l
  · exact coupled_map _ _ ((coupled_same _).mono fun a b hab => by subst hab; simp )
  · refine coupled_pure ⟨rfl, ?_, ?_⟩
    · cases s₁
      simp_all
    · cases s₂
      simp_all

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct] [Inhabited Sec]
  [Inhabited N] in
/-- The checks of a KDC session at two states that agree on the client key pairs, the replay
caches, the corrupt marks and the signed AuthPacks agree, with one client key pair drawn. -/
theorem kdcCheck_coupled {T₁ T₂ : Type} (filt : Bool) (s₁ : PRStT S W N Tm M VK SK Sec T₁)
    (s₂ : PRStT S W N Tm M VK SK Sec T₂) (hC : s₁.ltC = s₂.ltC) (hc : s₁.cache = s₂.cache)
    (hk : s₁.st.corrupt = s₂.st.corrupt) (hl : s₁.logC = s₂.logC) (x : Inst) (r₁ r₂ : Rec Sec)
    (hr : r₁.peer = r₂.peer) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) :
    Coupled (kdcCheck A filt s₁ x r₁ t n1 n2 X σ) (kdcCheck A filt s₂ x r₂ t n1 n2 X σ)
      fun c₁ c₂ => c₁.1 = c₂.1 ∧ ∃ l,
        c₁.2 = { s₁ with ltC := Function.update s₁.ltC r₁.peer (some l) } ∧
        c₂.2 = { s₂ with ltC := Function.update s₂.ltC r₁.peer (some l) } := by
  unfold kdcCheck
  rw [hr]
  refine coupled_map _ _ ((ltCAt_coupled A s₁ s₂ hC r₂.peer).mono fun z₁ z₂ hz => ?_)
  obtain ⟨h1, h2, h3⟩ := hz
  refine ⟨?_, z₁.1, by dsimp only; exact h2, by dsimp only; exact h3⟩
  rw [h2, h3, h1]
  simp [hc, hk, hl]

end H3

end CatCrypt.Crypto.PKINIT

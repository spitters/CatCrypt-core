/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.WGProt

/-!
# WireGuard: the index of the pre-shared key of a pair

The facts about the pre-shared keys that the invariant of the completing events of WireGuard
needs: the two sessions of a pair read the pre-shared key at the same handle `.base .Q q`
(`wgKeyH_inj` then identifies the index of partners), and a new registration takes an index that
no pair holds yet, so its handle is not registered.

* `PskOk s` — the index table is symmetric and every index it holds is below the counter.
* `pskOk_init`, `pskOk_regPsk`, `pskOk_corruptPsk` — the invariant at the start, after a
  registration and after a corruption of a pre-shared key.
* `allRet_pskProg_index` — **the continuation of `pskProg i j`** receives a state with the
  invariant, in which both orders of the pair hold the index it receives; that index is the one
  the pair held, or the counter of the state before (a new index).
* `allRet_wgAdv_pskOk`, `pskOk_wgHon` — every adversary and honest step keeps the invariant, so
  it holds on every reachable state.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (IH)

variable {Sc W A Hs Sec Tr VK SK Sig : Type}

/-- **The invariant of the pre-shared-key indices**: the index table is symmetric, and every
index it holds is below the number of registered keys. -/
structure PskOk (s : WGSt W A Sec) : Prop where
  symm : ∀ a b, s.pskIx a b = s.pskIx b a
  lt : ∀ a b q, s.pskIx a b = some q → q < s.nPsk

theorem pskOk_init : PskOk (wgInit : WGSt W A Sec) :=
  ⟨fun _ _ => rfl, fun _ _ q h => by simp [wgInit] at h⟩

/-- A registration at the counter keeps the invariant and gives both orders of the pair the new
index. -/
theorem pskOk_regPsk {s : WGSt W A Sec} (hs : PskOk s) (i j : PartyId) :
    PskOk (wgRegPsk s i j s.nPsk) ∧ (wgRegPsk s i j s.nPsk).pskIx i j = some s.nPsk ∧
      (wgRegPsk s i j s.nPsk).pskIx j i = some s.nPsk := by
  refine ⟨⟨fun a b => ?_, fun a b q h => ?_⟩, by simp [wgRegPsk], by simp [wgRegPsk]⟩
  · simp only [wgRegPsk]
    by_cases h1 : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
    · have h2 : (b = i ∧ a = j) ∨ (b = j ∧ a = i) := by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      simp only [h1, h2, ↓reduceIte]
    · have h2 : ¬ ((b = i ∧ a = j) ∨ (b = j ∧ a = i)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact h1 (Or.inr ⟨rfl, rfl⟩)
        · exact h1 (Or.inl ⟨rfl, rfl⟩)
      simp only [h1, h2, ↓reduceIte]
      exact hs.symm a b
  · simp only [wgRegPsk] at h ⊢
    split_ifs at h with h1
    · simp only [Option.some.injEq] at h
      omega
    · have := hs.lt a b q h
      omega

theorem pskOk_corruptPsk {s : WGSt W A Sec} (hs : PskOk s) (i j : PartyId) (v : Sec) :
    PskOk (wgCorruptPsk s i j v) := by
  unfold wgCorruptPsk
  rcases s.pskIx i j with _ | q
  · exact ⟨hs.symm, hs.lt⟩
  · exact hs

/-- **The continuation of `pskProg i j`** receives a state with the invariant, in which both
orders of the pair hold the index it receives; the index is the one the pair held, or the counter
of the state before, which no pair held. -/
theorem allRet_pskProg_index (pskOf : SK → Sec) {s : WGSt W A Sec} (hs : PskOk s)
    (i j : PartyId) {β : Type} {P : β → Prop}
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {k : ℕ → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β} (hf : GProg.AllRet P fail)
    (hk : ∀ q s₁, PskOk s₁ → s₁.pskIx i j = some q → s₁.pskIx j i = some q →
      (s.pskIx i j = some q ∨ (s.pskIx i j = none ∧ q = s.nPsk)) → GProg.AllRet P (k q s₁)) :
    GProg.AllRet P (pskProg pskOf s i j fail k) := by
  unfold pskProg
  rcases hq : s.pskIx i j with _ | q
  · obtain ⟨h1, h2, h3⟩ := pskOk_regPsk hs i j
    rcases s.pskBad i j with _ | v
    · exact fun l => allRet_askHdlG _ hf fun _ => hk _ _ h1 h2 h3 (Or.inr ⟨hq, rfl⟩)
    · exact allRet_askHdlG _ hf fun _ => hk _ _ h1 h2 h3 (Or.inr ⟨hq, rfl⟩)
  · exact hk q s hs hq (by rw [hs.symm]; exact hq) (Or.inl hq)

/-- **No pair holds the counter**: the handle of a new registration is new among the indices
of the pairs. -/
theorem pskOk_fresh {s : WGSt W A Sec} (hs : PskOk s) (a b : PartyId) :
    s.pskIx a b ≠ some s.nPsk := fun h => absurd (hs.lt a b _ h) (lt_irrefl _)

/-- The invariant depends on the index table and the counter only. -/
theorem pskOk_of_eq {s s₁ : WGSt W A Sec} (hs : PskOk s) (h1 : s₁.pskIx = s.pskIx)
    (h2 : s₁.nPsk = s.nPsk) : PskOk s₁ :=
  ⟨fun a b => by rw [h1]; exact hs.symm a b, fun a b q h => by
    rw [h1] at h
    rw [h2]
    exact hs.lt a b q h⟩

/-! ## Every step keeps the invariant -/

section Steps

variable [DecidableEq W] [DecidableEq Sec]

omit [DecidableEq W] [DecidableEq Sec] in
theorem allRet_wgGenProg_psk (s : WGSt W A Sec) {β : Type} {P : β → Prop}
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {k : ℕ × W → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β} (hf : GProg.AllRet P fail)
    (hk : ∀ l s₁, s₁.pskIx = s.pskIx → s₁.nPsk = s.nPsk → GProg.AllRet P (k l s₁)) :
    GProg.AllRet P (wgGenProg s fail k) := by
  intro r
  rcases r with ⟨_, c⟩
  rcases c with _ | _ | _ | (X | o) | _ | _ | _ | _ | _
  all_goals first | exact hf | exact hk _ _ rfl rfl

omit [DecidableEq W] [DecidableEq Sec] in
theorem allRet_wgLtProg_psk (s : WGSt W A Sec) (pid : PartyId) {β : Type} {P : β → Prop}
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {k : ℕ × W → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β} (hf : GProg.AllRet P fail)
    (hk : ∀ l s₁, s₁.pskIx = s.pskIx → s₁.nPsk = s.nPsk → GProg.AllRet P (k l s₁)) :
    GProg.AllRet P (wgLtProg s pid fail k) := by
  unfold wgLtProg
  rcases s.lt pid with _ | l
  · exact allRet_wgGenProg_psk s hf fun l s₁ h1 h2 => hk l _ h1 h2
  · exact hk l s rfl rfl

omit [DecidableEq W] [DecidableEq Sec] in
theorem pskOk_wgSetKey {s : WGSt W A Sec} (hs : PskOk s) (x : Inst) (kk : Sec × Sec)
    (d : W × W) : PskOk (wgSetKey s x kk d) :=
  pskOk_of_eq hs rfl rfl

variable (Tp : IKTr W Tr) (a0 : A) (pskOf : SK → Sec)

/-- **Every adversary step of WireGuard keeps the invariant of the pre-shared-key indices.** -/
theorem allRet_wgAdv_pskOk (filt : Bool) {s : WGSt W A Sec} (hs : PskOk s) (a : WGEv W Sec) :
    GProg.AllRet (fun p : WGSt W A Sec × IKOut Sc W Sec => PskOk p.1)
      (wgAdv (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf filt s a) := by
  cases a with
  | idle => exact hs
  | poll => exact pskOk_of_eq hs rfl rfl
  | pub pid =>
    dsimp only [wgAdv]
    exact allRet_wgLtProg_psk s pid (by exact hs) fun _ _ h1 h2 => by exact pskOk_of_eq hs h1 h2
  | corrupt pid =>
    dsimp only [wgAdv]
    split_ifs
    · exact hs
    · rcases s.lt pid with _ | l
      · exact pskOk_of_eq hs rfl rfl
      · intro r
        rcases r with ⟨_, c⟩
        rcases c with _ | _ | _ | (X | o) | _ | _ | _ | _ | _ <;> exact pskOk_of_eq hs rfl rfl
  | corruptPsk i j v => exact pskOk_corruptPsk hs i j v
  | send1 sid pid =>
    dsimp only [wgAdv]
    unfold wgSend1
    rcases s.st.recs (sid, pid) with _ | r
    · exact hs
    · dsimp only
      split_ifs
      · refine allRet_wgLtProg_psk _ _ hs fun lr s₁ h1 h2 => ?_
        refine allRet_wgLtProg_psk _ _ hs fun li s₂ h3 h4 => ?_
        refine allRet_wgGenProg_psk _ hs fun le s₃ h5 h6 => ?_
        refine allRet_wgMixP a0 _ _ _ _ _ _ hs fun _ _ => ?_
        refine allRet_wgTagP _ _ _ hs fun _ => ?_
        refine allRet_wgMixP a0 _ _ _ _ _ _ hs fun _ _ => ?_
        refine allRet_wgTagP _ _ _ hs fun _ => ?_
        exact pskOk_of_eq hs (by simp [h5, h3, h1]) (by simp [h6, h4, h2])
      · exact hs
  | recv1 sid pid E S c₁ c₂ =>
    dsimp only [wgAdv]
    unfold wgRecv1
    rcases s.st.recs (sid, pid) with _ | r
    · exact hs
    · dsimp only
      split_ifs
      · refine allRet_wgLtProg_psk _ _ hs fun lr s₁ h1 h2 => ?_
        refine allRet_wgLtProg_psk _ _ hs fun li s₂ h3 h4 => ?_
        split_ifs
        · refine allRet_wgMixP a0 _ _ _ _ _ _ hs fun _ _ => ?_
          refine allRet_wgTagP _ _ _ hs fun _ => ?_
          refine allRet_wgMixP a0 _ _ _ _ _ _ hs fun _ _ => ?_
          refine allRet_wgTagP _ _ _ hs fun _ => ?_
          split_ifs
          · refine allRet_wgGenProg_psk _ hs fun le s₃ h5 h6 => ?_
            refine allRet_wgMixP a0 _ _ _ _ _ _ hs fun _ _ => ?_
            refine allRet_wgMixP a0 _ _ _ _ _ _ hs fun _ _ => ?_
            have h3' : PskOk s₃ := pskOk_of_eq hs (by simp [h5, h3, h1]) (by simp [h6, h4, h2])
            refine allRet_pskProg_index pskOf h3' _ _ hs fun q s₄ h7 _ _ _ => ?_
            refine allRet_wgPskP a0 _ _ hs fun _ _ => ?_
            refine allRet_wgTagP _ _ _ hs fun _ => ?_
            refine allRet_wgSplitP a0 _ hs fun kk => ?_
            exact pskOk_of_eq h7 rfl rfl
          · exact hs
        · exact hs
      · exact hs
  | recv2 sid pid E c =>
    dsimp only [wgAdv]
    unfold wgRecv2
    rcases s.st.recs (sid, pid) with _ | r
    · exact hs
    · simp only
      rcases s.eph (sid, pid) with _ | le
      · exact hs
      rcases s.ini (sid, pid) with _ | hc₂
      · exact hs
      rcases s.lt (sid, pid).2 with _ | li
      · exact hs
      rcases s.lt r.peer with _ | lr
      · exact hs
      simp only
      split_ifs
      · refine allRet_wgMixP a0 _ _ _ _ _ _ hs fun _ _ => ?_
        refine allRet_wgMixP a0 _ _ _ _ _ _ hs fun _ _ => ?_
        refine allRet_pskProg_index pskOf hs _ _ hs fun q s₁ h1 _ _ _ => ?_
        refine allRet_wgPskP a0 _ _ hs fun _ _ => ?_
        refine allRet_wgTagP _ _ _ hs fun _ => ?_
        split_ifs
        · exact allRet_wgSplitP a0 _ hs fun kk => pskOk_wgSetKey h1 _ kk _
        · exact hs
      · exact hs

omit [DecidableEq W] [DecidableEq Sec] in
/-- **Every honest step keeps the invariant.** -/
theorem pskOk_wgHon {s : WGSt W A Sec} (hs : PskOk s) (h : HEv) : PskOk (wgHon s h).2 := by
  cases h with
  | newSession sid pid peer role => exact pskOk_of_eq hs rfl rfl
  | getKey sid pid => exact hs

end Steps

end CatCrypt.Crypto.AKE.KSGen

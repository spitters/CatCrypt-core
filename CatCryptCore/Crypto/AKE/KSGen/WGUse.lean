/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.WGProt
public import CatCryptCore.Crypto.AKE.KSGen.NoiseIKUse

/-!
# WireGuard: every key name is used at most once at a completing event

The premise `hP` of the pairing lemmas `couples_step_of_kfG` and `couples_step_of_copyG` at the
completing events `recv1` and `recv2` of WireGuard (`WGProt.lean`): the step asks the extract or
expand step of each key name of `wgSpec` (the transport keys `T1`, `T2`) at most once. The
registration of a pre-shared key (a `keygen` node and a `set` query at the base name `Q`) asks no
extract or expand step. The session key as table values (`wgPOf`) and its uniform encoding.

## Main results

* `usesOnce_pskProg` — the pre-shared key of a pair asks no step of a key name.
* `usesOnce_wgRecv1`, `usesOnce_wgRecv2`, `usesOnce_wgStep_recv1`, `usesOnce_wgStep_recv2` — the
  programs and the steps of the completing events, in the form of the premise `hP`.
* `wg_pOf_uniform` — the premise `hK`: a uniform session key is the joint draw of the two
  transport keys.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (IH)

section Use

variable {Sc W A Hs Sec Tr VK SK Sig β : Type} [DecidableEq W] [DecidableEq Sec]
  (Al : GAlg Tr VK SK Sig Sec) (m : WGName)

omit [DecidableEq W] [DecidableEq Sec] in
theorem usesOnce_wgGenProg (b : Bool) (s : WGSt W A Sec)
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {k : ℕ × W → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    (hf : UsesOnce (nuL m) b (fail.toAdv Al)) (hk : ∀ l s₁, UsesOnce (nuL m) b ((k l s₁).toAdv Al)) :
    UsesOnce (nuL m) b ((wgGenProg s fail k).toAdv Al) := by
  refine usesOnce_query_off _ _ _ _ rfl fun a => ?_
  rcases a with ⟨_, c⟩
  rcases c with _ | _ | _ | (X | o) | _ | _ | _ | _ | _
  all_goals first | exact hf | exact hk _ _

omit [DecidableEq W] [DecidableEq Sec] in
theorem usesOnce_wgLtProg (b : Bool) (s : WGSt W A Sec) (pid : PartyId)
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {k : ℕ × W → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    (hf : UsesOnce (nuL m) b (fail.toAdv Al)) (hk : ∀ l s₁, UsesOnce (nuL m) b ((k l s₁).toAdv Al)) :
    UsesOnce (nuL m) b ((wgLtProg s pid fail k).toAdv Al) := by
  unfold wgLtProg
  rcases s.lt pid with _ | l
  · exact usesOnce_wgGenProg Al m b s hf fun _ _ => hk _ _
  · exact hk _ _

omit [DecidableEq W] [DecidableEq Sec] in
/-- **The pre-shared key of a pair asks no step of a key name**: its registration is a `keygen`
node and a `set` query. -/
theorem usesOnce_pskProg (pskOf : SK → Sec) (b : Bool) (s : WGSt W A Sec) (i j : PartyId)
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {k : ℕ → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    (hf : UsesOnce (nuL m) b (fail.toAdv Al)) (hk : ∀ q s₁, UsesOnce (nuL m) b ((k q s₁).toAdv Al)) :
    UsesOnce (nuL m) b ((pskProg pskOf s i j fail k).toAdv Al) := by
  unfold pskProg
  rcases s.pskIx i j with _ | q
  · rcases s.pskBad i j with _ | v
    · exact fun l => usesOnce_askHdlG_off Al m b _ fail _ rfl hf fun _ => hk _ _
    · exact usesOnce_askHdlG_off Al m b _ fail _ rfl hf fun _ => hk _ _
  · exact hk _ _

omit [DecidableEq W] [DecidableEq Sec] in
/-- **A stage asks the steps of `m` at most once**, and the flag after it records whether it
expanded `m`. -/
theorem usesOnce_wgStage (b : Bool) (st : Stage WGName HLab) (hs hi : GH WGName (IH W) A)
    (arg : WGName → A) {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {k : GH WGName (IH W) A → List (GH WGName (IH W) A) → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    (hprk : st.prk ≠ m) (hnd : (st.outs.map Prod.fst).Nodup)
    (hb : m ∈ st.outs.map Prod.fst → b = false) (hf : ∀ b, UsesOnce (nuL m) b (fail.toAdv Al))
    (hk : ∀ h hs', UsesOnce (nuL m) (b || decide (m ∈ st.outs.map Prod.fst)) ((k h hs').toAdv Al)) :
    UsesOnce (nuL m) b ((stageProg st hs hi arg fail k).toAdv Al) := by
  by_cases hm : m ∈ st.outs.map Prod.fst
  · obtain rfl := hb hm
    simp only [hm, decide_true, Bool.or_true] at hk
    exact usesOnce_stageProg_on Al m arg fail st hs hi hprk hnd (hf true) k hk
  · simp only [hm, decide_false, Bool.or_false] at hk
    exact usesOnce_stageProg_off Al m arg fail b st hs hi hprk hm (hf b) k hk

omit [DecidableEq W] [DecidableEq Sec] in
theorem usesOnce_wgMixP (b : Bool) (a0 : A) (p ck c kn : WGName) (hs : GH WGName (IH W) A)
    (sh : IH W) {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {kk : GH WGName (IH W) A → GH WGName (IH W) A → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    (hprk : p ≠ m) (hnd : c ≠ kn) (hb : m ∈ [c, kn] → b = false)
    (hf : ∀ b, UsesOnce (nuL m) b (fail.toAdv Al))
    (hk : ∀ h₁ h₂, UsesOnce (nuL m) (b || decide (m ∈ [c, kn])) ((kk h₁ h₂).toAdv Al)) :
    UsesOnce (nuL m) b ((wgMixP a0 p ck c kn hs sh fail kk).toAdv Al) :=
  usesOnce_wgStage Al m b (wgSt p ck c kn) _ _ _ hprk (by simp [wgSt, hnd]) hb hf fun _ outs => by
    rcases outs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals first | exact hf _ | exact hk _ _

omit [DecidableEq W] [DecidableEq Sec] in
theorem usesOnce_wgPskP (b : Bool) (a0 : A) (hs : GH WGName (IH W) A) (q : ℕ)
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {kk : GH WGName (IH W) A → GH WGName (IH W) A → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    (hprk : WGName.P5 ≠ m) (hb : m ∈ [WGName.CK5, .TAU, .K5] → b = false)
    (hf : ∀ b, UsesOnce (nuL m) b (fail.toAdv Al))
    (hk : ∀ h₁ h₂, UsesOnce (nuL m) (b || decide (m ∈ [WGName.CK5, .TAU, .K5]))
      ((kk h₁ h₂).toAdv Al)) :
    UsesOnce (nuL m) b ((wgPskP a0 hs q fail kk).toAdv Al) :=
  usesOnce_wgStage Al m b _ _ _ _ hprk (by decide) hb hf fun _ outs => by
    rcases outs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    all_goals first | exact hf _ | exact hk _ _

omit [DecidableEq W] [DecidableEq Sec] in
theorem usesOnce_wgTagP (b : Bool) (h : GH WGName (IH W) A) (n : WGName) (t : Tr)
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β} {k : Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    (hf : UsesOnce (nuL m) b (fail.toAdv Al)) (hk : ∀ v, UsesOnce (nuL m) b ((k v).toAdv Al)) :
    UsesOnce (nuL m) b ((wgTagP h n t fail k).toAdv Al) :=
  usesOnce_askKeyG_off Al m b _ fail _ rfl hf fun _ _ => hk _

omit [DecidableEq W] [DecidableEq Sec] in
theorem usesOnce_wgSplitP (b : Bool) (a0 : A) (hs : GH WGName (IH W) A)
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {k : Sec × Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    (hp : WGName.P6 ≠ m) (hb : m ∈ [WGName.T1, .T2] → b = false)
    (hf : ∀ b, UsesOnce (nuL m) b (fail.toAdv Al))
    (hk : ∀ v, UsesOnce (nuL m) (b || decide (m ∈ [WGName.T1, .T2])) ((k v).toAdv Al)) :
    UsesOnce (nuL m) b ((wgSplitP a0 hs fail k).toAdv Al) := by
  refine usesOnce_wgStage Al m b _ _ _ _ hp (by simp) hb hf fun _ outs => ?_
  rcases outs with _ | ⟨h₁, _ | ⟨h₂, _ | _⟩⟩
  all_goals first
    | exact hf _
    | exact usesOnce_askKeyG_off Al m _ _ fail _ rfl (hf _) fun _ _ =>
        usesOnce_askKeyG_off Al m _ _ fail _ rfl (hf _) fun _ _ => hk _

omit [DecidableEq W] [DecidableEq Sec] in
/-- A key name of WireGuard is no extracted name. -/
theorem wg_keyName_ne_prk (hm : m ∈ wgSpec.keyNames) :
    m ≠ .P1 ∧ m ≠ .P2 ∧ m ≠ .P3 ∧ m ≠ .P4 ∧ m ≠ .P5 ∧ m ≠ .P6 := by
  revert hm
  cases m <;> decide

variable (Tp : IKTr W Tr) (a0 : A) (pskOf : SK → Sec)

/-- **`recv1` asks the step of every key name at most once.** -/
theorem usesOnce_wgRecv1 (filt : Bool) (hm : m ∈ wgSpec.keyNames) (s : WGSt W A Sec) (x : Inst)
    (E S : W) (c₁ c₂ : Sec) :
    UsesOnce (nuL m) false ((wgRecv1 (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0
      pskOf filt s x E S c₁ c₂).toAdv Al) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := wg_keyName_ne_prk m hm
  unfold wgRecv1
  rcases s.st.recs x with _ | r
  · trivial
  · dsimp only
    split_ifs
    · refine usesOnce_wgLtProg Al m _ _ _ trivial fun lr s₁ => ?_
      refine usesOnce_wgLtProg Al m _ _ _ trivial fun li s₂ => ?_
      split_ifs
      · refine usesOnce_wgMixP Al m _ a0 _ _ _ _ _ _ (Ne.symm h1) (by decide)
          (by cases m <;> decide) (fun _ => trivial) fun hc₁ hk₁ => ?_
        refine usesOnce_wgTagP Al m _ _ _ _ trivial fun v₁ => ?_
        refine usesOnce_wgMixP Al m _ a0 _ _ _ _ _ _ (Ne.symm h2) (by decide)
          (by cases m <;> decide) (fun _ => trivial) fun hc₂ hk₂ => ?_
        refine usesOnce_wgTagP Al m _ _ _ _ trivial fun v₂ => ?_
        split_ifs
        · refine usesOnce_wgGenProg Al m _ _ trivial fun le s₃ => ?_
          refine usesOnce_wgMixP Al m _ a0 _ _ _ _ _ _ (Ne.symm h3) (by decide)
            (by cases m <;> decide) (fun _ => trivial) fun hc₃ _ => ?_
          refine usesOnce_wgMixP Al m _ a0 _ _ _ _ _ _ (Ne.symm h4) (by decide)
            (by cases m <;> decide) (fun _ => trivial) fun hc₄ _ => ?_
          refine usesOnce_pskProg Al m pskOf _ _ _ _ trivial fun q s₄ => ?_
          refine usesOnce_wgPskP Al m _ a0 _ _ (Ne.symm h5) (by cases m <;> decide)
            (fun _ => trivial) fun hc₅ hk₅ => ?_
          refine usesOnce_wgTagP Al m _ _ _ _ trivial fun c₅ => ?_
          exact usesOnce_wgSplitP Al m _ a0 _ (Ne.symm h6) (by cases m <;> decide)
            (fun _ => trivial) fun _ => trivial
        · trivial
      · trivial
    · trivial

/-- **`recv2` asks the step of every key name at most once.** -/
theorem usesOnce_wgRecv2 (filt : Bool) (hm : m ∈ wgSpec.keyNames) (s : WGSt W A Sec) (x : Inst)
    (E : W) (c : Sec) :
    UsesOnce (nuL m) false ((wgRecv2 (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0
      pskOf filt s x E c).toAdv Al) := by
  obtain ⟨-, -, h3, h4, h5, h6⟩ := wg_keyName_ne_prk m hm
  unfold wgRecv2
  rcases s.st.recs x with _ | r <;> rcases s.eph x with _ | le <;> rcases s.ini x with _ | hc₂ <;>
    try trivial
  dsimp only
  rcases s.lt x.2 with _ | li <;> rcases s.lt r.peer with _ | lr <;> try trivial
  dsimp only
  split_ifs
  · refine usesOnce_wgMixP Al m _ a0 _ _ _ _ _ _ (Ne.symm h3) (by decide) (fun _ => rfl)
      (fun _ => trivial) fun hc₃ _ => ?_
    refine usesOnce_wgMixP Al m _ a0 _ _ _ _ _ _ (Ne.symm h4) (by decide) (by cases m <;> decide)
      (fun _ => trivial) fun hc₄ _ => ?_
    refine usesOnce_pskProg Al m pskOf _ _ _ _ trivial fun q s₁ => ?_
    refine usesOnce_wgPskP Al m _ a0 _ _ (Ne.symm h5) (by cases m <;> decide)
      (fun _ => trivial) fun hc₅ hk₅ => ?_
    refine usesOnce_wgTagP Al m _ _ _ _ trivial fun v => ?_
    split_ifs
    · exact usesOnce_wgSplitP Al m _ a0 _ (Ne.symm h6) (by cases m <;> decide) (fun _ => trivial)
        fun _ => trivial
    · trivial
  · trivial

/-- **The premise `hP` at `recv1`**: the step of WireGuard at `recv1` asks the step of every key
name at most once. -/
theorem usesOnce_wgStep_recv1 (st : WGSt W A Sec) (sid : SessionId) (pid : PartyId) (E S : W)
    (c₁ c₂ : Sec) : ∀ m ∈ wgSpec.keyNames, UsesOnce (nuL m) false
      (((wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step true st
        (.inr (.recv1 sid pid E S c₁ c₂))).toAdv Al) := fun m hm => by
  dsimp only [wgProt]
  rw [GProg.toAdv_bind]
  exact usesOnce_bind_ret _ _ (fun p => (p.1, Sum.inr p.2)) _
    (usesOnce_wgRecv1 Al m Tp a0 pskOf true hm st _ E S c₁ c₂)

/-- **The premise `hP` at `recv2`.** -/
theorem usesOnce_wgStep_recv2 (st : WGSt W A Sec) (sid : SessionId) (pid : PartyId) (E : W)
    (c : Sec) : ∀ m ∈ wgSpec.keyNames, UsesOnce (nuL m) false
      (((wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step true st
        (.inr (.recv2 sid pid E c))).toAdv Al) := fun m hm => by
  dsimp only [wgProt]
  rw [GProg.toAdv_bind]
  exact usesOnce_bind_ret _ _ (fun p => (p.1, Sum.inr p.2)) _
    (usesOnce_wgRecv2 Al m Tp a0 pskOf true hm st _ E c)

end Use

/-! ## The session key as table values -/

section Key

variable {Sec : Type} [Fintype Sec] [Nonempty Sec]

/-- **The session key of WireGuard as table values**: the two transport keys at `T1` and `T2`. -/
def wgPOf (k : Sec × Sec) : WGName → Option Sec :=
  Function.update (Function.update (fun _ => none) .T1 (some k.1)) .T2 (some k.2)

/-- **The premise `hK` of the pairing lemmas for WireGuard**: a uniform session key is the joint
draw of the two transport keys from the uniform distribution of the key values. -/
theorem wg_pOf_uniform :
    (PMF.uniformFintype (Sec × Sec)).map wgPOf =
      patchDist (PMF.uniformFintype Sec) (fun _ => none) wgSpec.keyNames := by
  rw [wgSpec_keyNames]
  simp only [patchDist, PMF.uniform_prod_eq_bind, PMF.map_bind, PMF.map_comp]
  congr 1

end Key

end CatCrypt.Crypto.AKE.KSGen

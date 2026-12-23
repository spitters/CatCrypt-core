/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.NoiseIKProt
public import CatCryptCore.Crypto.AKE.KSGen.Stage

/-!
# Noise IK: every key name is used at most once at a completing event

The premise `hP` of the pairing lemmas `couples_step_of_kfG` and `couples_step_of_copyG` at the
completing events `recv1` and `recv2` of Noise IK: the step asks the extract or expand step of each
key name of `ikSpec` at most once.

## Main results

* `usesOnce_ikRecv1`, `usesOnce_ikRecv2` — the programs of the completing events.
* `usesOnce_ikStep_recv1`, `usesOnce_ikStep_recv2` — the steps of the protocol at these events, in
  the form of the premise `hP`.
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
  (Al : GAlg Tr VK SK Sig Sec) (m : IKName)

omit [DecidableEq W] [DecidableEq Sec] in
theorem usesOnce_genProg (b : Bool) (s : IKSt W A Sec) {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β}
    {k : ℕ × W → IKSt W A Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β}
    (hf : UsesOnce (nuL m) b (fail.toAdv Al)) (hk : ∀ l s₁, UsesOnce (nuL m) b ((k l s₁).toAdv Al)) :
    UsesOnce (nuL m) b ((genProg s fail k).toAdv Al) := by
  refine usesOnce_query_off _ _ _ _ rfl fun a => ?_
  rcases a with ⟨_, c⟩
  rcases c with _ | _ | _ | (X | o) | _ | _ | _ | _ | _
  all_goals first | exact hf | exact hk _ _

omit [DecidableEq W] [DecidableEq Sec] in
theorem usesOnce_ltProg (b : Bool) (s : IKSt W A Sec) (pid : PartyId)
    {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β}
    {k : ℕ × W → IKSt W A Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β}
    (hf : UsesOnce (nuL m) b (fail.toAdv Al)) (hk : ∀ l s₁, UsesOnce (nuL m) b ((k l s₁).toAdv Al)) :
    UsesOnce (nuL m) b ((ltProg s pid fail k).toAdv Al) := by
  unfold ltProg
  rcases s.lt pid with _ | l
  · exact usesOnce_genProg Al m b s hf fun _ _ => hk _ _
  · exact hk _ _

omit [DecidableEq W] [DecidableEq Sec] in
/-- **A stage asks the steps of `m` at most once**, and the flag after it records whether it
expanded `m`. -/
theorem usesOnce_stage (b : Bool) (st : Stage IKName HLab) (hs hi : GH IKName (IH W) A)
    (arg : IKName → A) {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β}
    {k : GH IKName (IH W) A → List (GH IKName (IH W) A) → IKProg Sc W A Hs Sec Tr VK SK Sig β}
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
theorem usesOnce_mixP (b : Bool) (a0 : A) (p ck c kn : IKName) (hs : GH IKName (IH W) A)
    (sh : IH W) {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β}
    {kk : GH IKName (IH W) A → GH IKName (IH W) A → IKProg Sc W A Hs Sec Tr VK SK Sig β}
    (hprk : p ≠ m) (hnd : c ≠ kn) (hb : m ∈ [c, kn] → b = false)
    (hf : ∀ b, UsesOnce (nuL m) b (fail.toAdv Al))
    (hk : ∀ h₁ h₂, UsesOnce (nuL m) (b || decide (m ∈ [c, kn])) ((kk h₁ h₂).toAdv Al)) :
    UsesOnce (nuL m) b ((mixP a0 p ck c kn hs sh fail kk).toAdv Al) :=
  usesOnce_stage Al m b (ikSt p ck c kn) _ _ _ hprk (by simp [ikSt, hnd]) hb hf fun _ outs => by
    rcases outs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals first | exact hf _ | exact hk _ _

omit [DecidableEq W] [DecidableEq Sec] in
theorem usesOnce_tagP (b : Bool) (h : GH IKName (IH W) A) (n : IKName) (t : Tr)
    {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β} {k : Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β}
    (hf : UsesOnce (nuL m) b (fail.toAdv Al)) (hk : ∀ v, UsesOnce (nuL m) b ((k v).toAdv Al)) :
    UsesOnce (nuL m) b ((tagP h n t fail k).toAdv Al) :=
  usesOnce_askKeyG_off Al m b _ fail _ rfl hf fun _ _ => hk _

omit [DecidableEq W] [DecidableEq Sec] in
theorem usesOnce_splitP (b : Bool) (a0 : A) (hs : GH IKName (IH W) A)
    {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β} {k : Sec × Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β}
    (hp : IKName.P5 ≠ m) (hb : m ∈ [IKName.T1, .T2] → b = false)
    (hf : ∀ b, UsesOnce (nuL m) b (fail.toAdv Al))
    (hk : ∀ v, UsesOnce (nuL m) (b || decide (m ∈ [IKName.T1, .T2])) ((k v).toAdv Al)) :
    UsesOnce (nuL m) b ((splitP a0 hs fail k).toAdv Al) := by
  refine usesOnce_stage Al m b _ _ _ _ hp (by simp) hb hf fun _ outs => ?_
  rcases outs with _ | ⟨h₁, _ | ⟨h₂, _ | _⟩⟩
  all_goals first
    | exact hf _
    | exact usesOnce_askKeyG_off Al m _ _ fail _ rfl (hf _) fun _ _ =>
        usesOnce_askKeyG_off Al m _ _ fail _ rfl (hf _) fun _ _ => hk _

omit [DecidableEq W] [DecidableEq Sec] in
/-- A key name of Noise IK is no extracted name. -/
theorem ik_keyName_ne_prk (hm : m ∈ ikSpec.keyNames) :
    m ≠ .P1 ∧ m ≠ .P2 ∧ m ≠ .P3 ∧ m ≠ .P4 ∧ m ≠ .P5 := by
  revert hm
  cases m <;> decide

variable (Tp : IKTr W Tr) (a0 : A)

/-- **`recv1` asks the step of every key name at most once.** -/
theorem usesOnce_ikRecv1 (filt : Bool) (hm : m ∈ ikSpec.keyNames) (s : IKSt W A Sec) (x : Inst)
    (E S : W) (c₁ c₂ : Sec) :
    UsesOnce (nuL m) false ((ikRecv1 (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0
      filt s x E S c₁ c₂).toAdv Al) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ik_keyName_ne_prk m hm
  unfold ikRecv1
  rcases s.st.recs x with _ | r
  · trivial
  · dsimp only
    split_ifs
    · refine usesOnce_ltProg Al m _ _ _ trivial fun lr s₁ => ?_
      refine usesOnce_ltProg Al m _ _ _ trivial fun li s₂ => ?_
      split_ifs
      · refine usesOnce_mixP Al m _ a0 _ _ _ _ _ _ (Ne.symm h1) (by decide) (by cases m <;> decide)
          (fun _ => trivial) fun hc₁ hk₁ => ?_
        refine usesOnce_tagP Al m _ _ _ _ trivial fun v₁ => ?_
        refine usesOnce_mixP Al m _ a0 _ _ _ _ _ _ (Ne.symm h2) (by decide) (by cases m <;> decide)
          (fun _ => trivial) fun hc₂ hk₂ => ?_
        refine usesOnce_tagP Al m _ _ _ _ trivial fun v₂ => ?_
        split_ifs
        · refine usesOnce_genProg Al m _ _ trivial fun le s₃ => ?_
          refine usesOnce_mixP Al m _ a0 _ _ _ _ _ _ (Ne.symm h3) (by decide)
            (by cases m <;> decide) (fun _ => trivial) fun hc₃ _ => ?_
          refine usesOnce_mixP Al m _ a0 _ _ _ _ _ _ (Ne.symm h4) (by decide)
            (by cases m <;> decide) (fun _ => trivial) fun hc₄ hk₄ => ?_
          refine usesOnce_tagP Al m _ _ _ _ trivial fun c₄ => ?_
          exact usesOnce_splitP Al m _ a0 _ (Ne.symm h5) (by cases m <;> decide) (fun _ => trivial)
            fun _ => trivial
        · trivial
      · trivial
    · trivial

/-- **`recv2` asks the step of every key name at most once.** -/
theorem usesOnce_ikRecv2 (filt : Bool) (hm : m ∈ ikSpec.keyNames) (s : IKSt W A Sec) (x : Inst)
    (E : W) (c : Sec) :
    UsesOnce (nuL m) false ((ikRecv2 (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0
      filt s x E c).toAdv Al) := by
  obtain ⟨-, -, h3, h4, h5⟩ := ik_keyName_ne_prk m hm
  unfold ikRecv2
  rcases s.st.recs x with _ | r <;> rcases s.eph x with _ | le <;> rcases s.ini x with _ | hc₂ <;>
    try trivial
  dsimp only
  rcases s.lt x.2 with _ | li <;> rcases s.lt r.peer with _ | lr <;> try trivial
  dsimp only
  split_ifs
  · refine usesOnce_mixP Al m _ a0 _ _ _ _ _ _ (Ne.symm h3) (by decide) (fun _ => rfl)
      (fun _ => trivial) fun hc₃ _ => ?_
    refine usesOnce_mixP Al m _ a0 _ _ _ _ _ _ (Ne.symm h4) (by decide) (by cases m <;> decide)
      (fun _ => trivial) fun hc₄ hk₄ => ?_
    refine usesOnce_tagP Al m _ _ _ _ trivial fun v => ?_
    split_ifs
    · exact usesOnce_splitP Al m _ a0 _ (Ne.symm h5) (by cases m <;> decide) (fun _ => trivial)
        fun _ => trivial
    · trivial
  · trivial

/-- **The premise `hP` at `recv1`**: the step of Noise IK at `recv1` asks the step of every key
name at most once. -/
theorem usesOnce_ikStep_recv1 (st : IKSt W A Sec) (sid : SessionId) (pid : PartyId) (E S : W)
    (c₁ c₂ : Sec) : ∀ m ∈ ikSpec.keyNames, UsesOnce (nuL m) false
      (((ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true st
        (.inr (.recv1 sid pid E S c₁ c₂))).toAdv Al) := fun m hm => by
  dsimp only [ikProt]
  rw [GProg.toAdv_bind]
  exact usesOnce_bind_ret _ _ (fun p => (p.1, Sum.inr p.2)) _
    (usesOnce_ikRecv1 Al m Tp a0 true hm st _ E S c₁ c₂)

/-- **The premise `hP` at `recv2`.** -/
theorem usesOnce_ikStep_recv2 (st : IKSt W A Sec) (sid : SessionId) (pid : PartyId) (E : W)
    (c : Sec) : ∀ m ∈ ikSpec.keyNames, UsesOnce (nuL m) false
      (((ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true st
        (.inr (.recv2 sid pid E c))).toAdv Al) := fun m hm => by
  dsimp only [ikProt]
  rw [GProg.toAdv_bind]
  exact usesOnce_bind_ret _ _ (fun p => (p.1, Sum.inr p.2)) _
    (usesOnce_ikRecv2 Al m Tp a0 true hm st _ E c)

end Use

/-! ## The session key as table values -/

section Key

variable {Sec : Type} [Fintype Sec] [Nonempty Sec]

/-- **The session key of Noise IK as table values**: the two transport keys at `T1` and `T2`. -/
def ikPOf (k : Sec × Sec) : IKName → Option Sec :=
  Function.update (Function.update (fun _ => none) .T1 (some k.1)) .T2 (some k.2)

/-- **The premise `hK` of the pairing lemmas for Noise IK**: a uniform session key is the joint
draw of the two transport keys from the uniform distribution of the key values. -/
theorem ik_pOf_uniform :
    (PMF.uniformFintype (Sec × Sec)).map ikPOf =
      patchDist (PMF.uniformFintype Sec) (fun _ => none) ikSpec.keyNames := by
  rw [ikSpec_keyNames]
  simp only [patchDist, PMF.uniform_prod_eq_bind, PMF.map_bind, PMF.map_comp]
  congr 1

end Key

end CatCrypt.Crypto.AKE.KSGen

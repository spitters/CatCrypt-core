/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SignalStackReveal
public import CatCryptCore.Crypto.AKE.Channel.ShareImp

/-!
# The reveal simulator forwards the honest port

`SignalStackReveal` gives the forwarding simulator `simProtRA` of X3DH with a reveal of the
session secret and its forwarding data `revFwd`. The stacks that share keys by link or by memo
(`AKE/Channel/ShareImp`) take, besides `IsFwd`, the condition `FwdHon`: honest events are
forwarded unchanged with no stored output, and an adversary event calls no honest event of
`F_AKE`. A reveal is an adversary event whose start step is an adversary output of the
simulator, so it calls nothing.

## Main results

* `simProtRA_fwdHon`: `simProtRA G` satisfies `FwdHon` for `revFwd`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging.SignalStackReveal

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.Messaging.SignalStackUC CatCrypt.Crypto.Messaging.SignalStackShared
open CatCrypt.Crypto.PAKE.DHExtract
open CatCrypt.Crypto.AKE.X3DHSquare CatCrypt.Crypto.AKE.X3DHSquareReveal

section Hon

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)

/-- **The relabelled simulator forwards the honest port**: it forwards honest events unchanged
with no stored output, and an event of the adversary port, a reveal included, calls no honest
event of `F_AKE`. -/
theorem simProtRA_fwdHon : UCChanSMTLS.FwdHon (simProtRA (K := K) G) revFwd where
  honest p h q hq := by
    have hq' : IsOutcome (SPComp.map (fun q => (q.1, Sum.map id outRA q.2))
        (simStartR G p (evRA (.inl h)))) q := hq
    obtain ⟨a, ha, rfl⟩ := isOutcome_map_iff.mp hq'
    obtain ⟨b, hb, rfl⟩ := isOutcome_map_iff.mp ha
    obtain ⟨h₁, h₂, -⟩ := simStart_hon G hb
    refine ⟨?_, ?_⟩
    · simp [h₁, outRA]
    · simp [revFwd, h₂, phaseOut]
  advDec p a q h hq := by
    have hq' : IsOutcome (SPComp.map (fun q => (q.1, Sum.map id outRA q.2))
        (simStartR G p (evRA (.inr a)))) q := hq
    obtain ⟨c, hc, rfl⟩ := isOutcome_map_iff.mp hq'
    rcases a with a | x
    · obtain ⟨b, hb, rfl⟩ := isOutcome_map_iff.mp hc
      rcases (simStart_adv G hb).2 with ⟨o, ho⟩ | ⟨a', ha', -⟩
      · rcases b with ⟨b₁, d⟩
        simp only at ho
        subst ho
        rcases o with o | o <;> simp [outRA]
      · rcases b with ⟨b₁, d⟩
        simp only at ha'
        subst ha'
        simp
    · obtain ⟨o, ho⟩ := simStartR_reveal G p x hc
      rcases c with ⟨c₁, d⟩
      simp only at ho
      subst ho
      rcases o with o | o <;> simp [outRA]

end Hon

end CatCrypt.Crypto.Messaging.SignalStackReveal

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCRealizesPure
public import CatCryptCore.Crypto.UCChannelLift

/-!
# Heap-independence of the system combinators

`UCRealizes` requires that the steps of the ideal system are heap-independent
(`SPComp.IsPure`). The lemmas of this module derive that property for a system built from
heap-independent parts by the combinators on ports, and for the ideal channel.

## Main results

* `Sys.ofPorts_isPure`: the system on two ports.
* `Sys.mapPorts_isPure`: a system with its ports mapped.
* `Sys.par_isPure`, `Sys.withChan_isPure`: parallel composition, and a system beside a channel.
* `FChan_isPure`: the steps of the ideal channel `FChan cap ℓ` do not use the heap.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography (ChannelCap)

variable {τ υ E O E' O' EG OG EH EA OH OA EC ED OC OD : Type}

/-- The system on two ports of two heap-independent systems is heap-independent. -/
theorem Sys.ofPorts_isPure {SL : Sys τ E O} {SR : Sys τ E' O'}
    (hL : ∀ t e, SPComp.IsPure (SL.step t e)) (hR : ∀ t e, SPComp.IsPure (SR.step t e))
    (t : τ) (e : E ⊕ E') : SPComp.IsPure ((Sys.ofPorts SL SR).step t e) := by
  rcases e with e | e <;> simp only [Sys.ofPorts, Sum.elim_inl, Sum.elim_inr, SPComp.map]
  · exact SPComp.bind_isPure (hL _ _) fun _ => SPComp.pure_isPure _
  · exact SPComp.bind_isPure (hR _ _) fun _ => SPComp.pure_isPure _

/-- A heap-independent system with its ports mapped is heap-independent. -/
theorem Sys.mapPorts_isPure {X : Sys τ EG OG} (hX : ∀ t e, SPComp.IsPure (X.step t e))
    (f : E → EG) (g : OG → O) (t : τ) (e : E) :
    SPComp.IsPure ((X.mapPorts f g).step t e) := by
  simp only [Sys.mapPorts, Sys.relabel, SPComp.map]
  exact SPComp.bind_isPure (hX _ _) fun _ => SPComp.pure_isPure _

/-- The parallel composition of two heap-independent systems is heap-independent. -/
theorem Sys.par_isPure {X : Sys τ E O} {Y : Sys υ E' O'}
    (hX : ∀ t e, SPComp.IsPure (X.step t e)) (hY : ∀ t e, SPComp.IsPure (Y.step t e))
    (t : τ × υ) (e : E ⊕ E') : SPComp.IsPure ((X.par Y).step t e) := by
  rcases e with e | e <;> simp only [Sys.par, Sum.elim_inl, Sum.elim_inr, SPComp.map]
  · exact SPComp.bind_isPure (hX _ _) fun _ => SPComp.pure_isPure _
  · exact SPComp.bind_isPure (hY _ _) fun _ => SPComp.pure_isPure _

/-- A heap-independent system beside a heap-independent channel is heap-independent. -/
theorem Sys.withChan_isPure {X : Sys τ (EH ⊕ EA) (OH ⊕ OA)} {C : Sys υ (EC ⊕ ED) (OC ⊕ OD)}
    (hX : ∀ t e, SPComp.IsPure (X.step t e)) (hC : ∀ t e, SPComp.IsPure (C.step t e))
    (t : τ × υ) (e : (EH ⊕ EC) ⊕ (EA ⊕ ED)) : SPComp.IsPure ((X.withChan C).step t e) :=
  Sys.mapPorts_isPure (Sys.par_isPure hX hC) _ _ t e

/-- The steps of the ideal channel do not use the heap. -/
theorem FChan_isPure {V Leak : Type} (cap : ChannelCap) (ℓ : V → Leak) (t : ChanSt V)
    (e : ChanHEv V ⊕ ChanAEv V) : SPComp.IsPure ((FChan cap ℓ).step t e) :=
  Sys.ofPorts_isPure (fun _ _ => SPComp.pure_isPure _) (fun _ _ => SPComp.pure_isPure _) t e

end CatCrypt.Crypto.UCTransparent

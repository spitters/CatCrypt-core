/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.LockstepOpComm
public import CatCryptCore.Quantum.OpenSystem

/-!
# Lockstep composition of quantum handlers on disjoint registers

A handler into the subinstrument monad `SubInstrument M M` interprets each operation as a
completely positive, trace-nonincreasing subinstrument on the register `M`. Placed on the left
factor of `M × N` (`frameHandler`, each operation amplified to `Φ ⊗ id`), it commutes with every
handler placed on the right factor (`frameLeftHandler`, `id ⊗ Ψ`): local operations on the two
factors of a tensor commute, for every joint state, entangled or not
(`OpenSystem.frame_bind_frameLeft_comm`). The lockstep interchange law of
`GameLang/LockstepOpComm.lean` therefore holds for such a pair of handlers
(`parallel_comp_interchange_frame`).

The steps of a quantum open process form a handler (`stepHandler`): its operations are the
states of the process and its result at a state is the sampled path of the step there. In the
tensor of two quantum open processes the step handlers of the two placed processes commute,
by `OpenSystem.tensor_step_comm` (`commute_stepHandler_tensor`), and the lockstep interchange
law holds for them (`parallel_comp_interchange_tensor`).

## Main definitions

* `OpenSystem.frameHandler`, `OpenSystem.frameLeftHandler` — a quantum handler placed on the
  left or right factor of `M × N`.
* `OpenSystem.stepSig`, `OpenSystem.stepHandler` — the steps of an open process as a signature
  and a handler.

## Main results

* `OpenSystem.commuteAt_frame_frameLeft`, `OpenSystem.commute_frame_frameLeft` — handlers on
  the two factors commute.
* `OpenSystem.commute_stepHandler_tensor` — the step handlers of the two sides of a tensor
  commute.
* `OpenSystem.parallel_comp_interchange_frame`, `OpenSystem.parallel_comp_interchange_tensor` —
  the lockstep interchange law for these handlers.

Search words: lockstep, interchange law, quantum handler, tensor, disjoint registers,
commuting effects, subinstrument monad, local operations commute.
-/

@[expose] public section

set_option autoImplicit false

universe u v uA₁ uA₂ uA₃ uA₄

namespace CatCrypt.Quantum.OpenSystem

open PFunctor PFunctor.Handler _root_.Quantum Interaction Interaction.Open Concurrent

/-! ## Handlers on the two factors of a tensor -/

section Framed

variable {M N : Type} [Fintype M] [Fintype N]
  {P : PFunctor.{uA₁, 0}} {Q : PFunctor.{uA₂, 0}}

/-- The quantum handler `h` on the register `M`, placed on the left factor of `M × N`: each
operation is the amplification `h a ⊗ id_N`. -/
noncomputable def frameHandler (h : Handler (SubInstrument M M) P) (N : Type) [Fintype N] :
    Handler (SubInstrument (M × N) (M × N)) P :=
  ⟨fun a => (h a).frame N⟩

/-- The quantum handler `h` on the register `N`, placed on the right factor of `M × N`: each
operation is the amplification `id_M ⊗ h b`. -/
noncomputable def frameLeftHandler (h : Handler (SubInstrument N N) Q) (M : Type) [Fintype M] :
    Handler (SubInstrument (M × N) (M × N)) Q :=
  ⟨fun b => frameLeft (h b) M⟩

/-- **Handlers on the two factors commute at every pair of operations.** -/
theorem commuteAt_frame_frameLeft (h₁ : Handler (SubInstrument M M) P)
    (h₂ : Handler (SubInstrument N N) Q) (a : P.A) (b : Q.A) :
    CommuteAt (frameHandler h₁ N) (frameLeftHandler h₂ M) a b :=
  frame_bind_frameLeft_comm (h₁ a) (h₂ b)

/-- Handlers on the two factors of `M × N` commute. -/
theorem commute_frame_frameLeft (h₁ : Handler (SubInstrument M M) P)
    (h₂ : Handler (SubInstrument N N) Q) :
    Commute (frameHandler h₁ N) (frameLeftHandler h₂ M) :=
  commuteAt_frame_frameLeft h₁ h₂

/-- **Lockstep interchange for quantum handlers on disjoint registers.** -/
theorem parallel_comp_interchange_frame {P' Q' : PFunctor.{uA₃, 0}}
    {R₁ : PFunctor.{uA₄, 0}} {R₂ : PFunctor.{uA₄, 0}}
    (f₁ : Handler (FreeM R₁) P') (f₂ : Handler (FreeM R₂) Q')
    (g₁ : Handler (FreeM P) R₁) (g₂ : Handler (FreeM Q) R₂)
    (h₁ : Handler (SubInstrument M M) P) (h₂ : Handler (SubInstrument N N) Q) :
    (parallelSeq (frameHandler h₁ N) (frameLeftHandler h₂ M)).comp
        ((Handler.parallel g₁ g₂).comp (Handler.parallel f₁ f₂)) =
      (parallelSeq (frameHandler h₁ N) (frameLeftHandler h₂ M)).comp
        (Handler.parallel (g₁.comp f₁) (g₂.comp f₂)) :=
  parallel_comp_interchange f₁ f₂ g₁ g₂ _ _ (commute_frame_frameLeft h₁ h₂)

end Framed

/-! ## The steps of the two sides of a tensor -/

section Steps

variable {Party : Type u} {M N : Type} [Fintype M] [Fintype N]

/-- The steps of an open process as a signature: an operation is a state, and its result is a
path of the step protocol at that state. -/
def stepSig {m : Type → Type} {Δ : PortBoundary} (p : OpenProcess.{u, v, 0, 0} m Party Δ) :
    PFunctor.{v, 0} :=
  ⟨p.Proc, fun s => TypeTree.Path (p.step s).tree⟩

/-- The steps of an open process as a handler: at a state, the sampled path of the step. -/
noncomputable def stepHandler {m : Type → Type} [Monad m] {Δ : PortBoundary}
    (p : OpenProcess.{u, v, 0, 0} m Party Δ) : Handler m (stepSig p) :=
  ⟨fun s => TypeTree.samplePath _ (p.stepSampler s)⟩

/-- **The step handlers of the two sides of a tensor commute.** A step of `P` placed on the
left factor and a step of `Q` placed on the right factor commute, by `tensor_step_comm`. -/
theorem commute_stepHandler_tensor {Δ₁ Δ₂ : PortBoundary}
    (P : QOpenProcess.{u, v} Party M Δ₁) (Q : QOpenProcess.{u, v} Party N Δ₂) :
    Commute (stepHandler (hoist (frameHom M N) P)) (stepHandler (hoist (frameLeftHom M N) Q)) :=
  fun s₁ s₂ => tensor_step_comm P Q s₁ s₂

/-- **Lockstep interchange for the steps of a tensor.** -/
theorem parallel_comp_interchange_tensor {Δ₁ Δ₂ : PortBoundary}
    (P : QOpenProcess.{u, v} Party M Δ₁) (Q : QOpenProcess.{u, v} Party N Δ₂)
    {P' : PFunctor.{uA₁, 0}} {Q' : PFunctor.{uA₂, 0}}
    {R₁ : PFunctor.{uA₃, 0}} {R₂ : PFunctor.{uA₄, 0}}
    (f₁ : Handler (FreeM R₁) P') (f₂ : Handler (FreeM R₂) Q')
    (g₁ : Handler (FreeM (stepSig (hoist (frameHom M N) P))) R₁)
    (g₂ : Handler (FreeM (stepSig (hoist (frameLeftHom M N) Q))) R₂) :
    (parallelSeq (stepHandler (hoist (frameHom M N) P))
          (stepHandler (hoist (frameLeftHom M N) Q))).comp
        ((Handler.parallel g₁ g₂).comp (Handler.parallel f₁ f₂)) =
      (parallelSeq (stepHandler (hoist (frameHom M N) P))
          (stepHandler (hoist (frameLeftHom M N) Q))).comp
        (Handler.parallel (g₁.comp f₁) (g₂.comp f₂)) :=
  parallel_comp_interchange f₁ f₂ g₁ g₂ _ _ (commute_stepHandler_tensor P Q)

end Steps

end CatCrypt.Quantum.OpenSystem

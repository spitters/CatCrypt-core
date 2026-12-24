/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.ChannelCapITree
public import CatCryptCore.Crypto.Games.INDCPA
public import CatCryptCore.Crypto.UCMonad.ConcurrentDistC
public import CatCryptCore.Tactics.VC

/-!
# Interactive F_SC with a Read (Capture) Edge

A confidentiality realization over the interactive `ITreeN` model in which the
network adversary has a wire-capture edge: an `ITreeN` visible event that reveals
the wire to the adversary. The real encrypted channel puts a ciphertext
`Enc(k, m)` on the wire, so capturing it reveals the ciphertext; the ideal secure
channel puts a length-only random ciphertext on the wire, so capturing it reveals
nothing about `m`. The two differ only through the adversary's ability to
distinguish a real ciphertext from a random one — the real-or-random
distinguishing advantage — so the concurrent distinguishing bound is the IND-CPA
(real-or-random) bound.

## Event signature and handler

* `ReadCaptureEventSig` — one visible event carrying the wire ciphertext; its
  response is the adversary's observation of the wire.
* `readHandler A` — the handler resolving the capture event by running the read
  adversary `A` on the observed ciphertext.

## Channels

* `encChannelITree` — the real encrypted channel: keygen, encrypt the sent
  message, emit the capture event on the ciphertext, and output the adversary's
  observation.
* `confIdealITree` — the ideal secure channel: emit the capture event on a
  length-only random ciphertext (`INDCPA_ideal`), and output the adversary's
  observation.

## Reduction to IND-CPA (real-or-random)

* `flattenAll_encChannelITree` / `flattenAll_confIdealITree` — the flattened
  channels are `INDCPA_real` / `INDCPA_ideal` post-composed with the observation
  continuation.
* `readConfReduction` — the real-or-random reduction built from an environment.
* `encChannelITree_distC` — the concrete distance between the channels: every
  environment is charged the real-or-random advantage `INDCPA_LoR_Advantage` of
  `readConfReduction`, factoring the distinguisher by associativity of bind.

## Main results

* `encChannelITree_realizes_confITree` — `UCEmulatesConcurrentC (readHandler A) 1`
  of the interactive F_SC by the encrypted channel, with the per-environment
  real-or-random bound.
* `read_confidentiality_realization` — the capability order `secure ≤ auth`
  together with that emulation, closing the `read` axis in the interactive
  model (`auth → secure`).

## References

* Canetti, Krawczyk. *Universally Composable Notions of Key Exchange and Secure
  Channels*. Eurocrypt 2002.
* Bellare, Rogaway. *Introduction to Modern Cryptography*.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.ChannelCapReadConfidentiality

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography
open CatCrypt.Crypto.Games.INDCPA
open UCMonad.ITreeNUC UCMonad.StateTITreeN UCMonad.StateTITreeNCompose
open scoped ENNReal

attribute [local implicit_reducible] UCMonad.ITreeGNUC.ITreeGN

variable {Obs : Type}

/-! ## Section 1: The capture event signature and handler -/

/-- The event signature for wire capture: a single visible event carrying the
    wire ciphertext, whose response is the adversary's observation of the wire. -/
@[implicit_reducible]
def ReadCaptureEventSig (CT Obs : Type) : EventSig where
  Event := CT
  Resp := fun _ => Obs

/-- The handler resolving the capture event by running the read adversary `A` on
    the observed wire ciphertext. -/
noncomputable def readHandler {CT : Type} (A : CT → SPComp Obs) :
    ∀ e : (ReadCaptureEventSig CT Obs).Event,
      SPComp ((ReadCaptureEventSig CT Obs).Resp e) :=
  fun c => A c

/-! ## Section 2: The interactive channels -/

/-- The real encrypted channel over the interactive model: sample a key, encrypt
    the sent message, emit the capture event carrying the ciphertext, and output
    the adversary's observation of the wire. Capturing the wire reveals the
    ciphertext `Enc(k, m)`. -/
noncomputable def encChannelITree (E : EncScheme) (Obs : Type) :
    E.PT → ITreeN 1 (ReadCaptureEventSig E.CT Obs) (Unit ⊕ Obs) :=
  fun m =>
    SPComp.bind E.keygen (fun k =>
      SPComp.bind (E.encrypt k m) (fun c =>
        ITreeN.vis 0 c (fun obs => SPComp.pure (Sum.inr obs))))

/-- The interactive F_SC ideal channel: emit the capture event carrying a
    length-only random ciphertext (`INDCPA_ideal`), and output the adversary's
    observation. Capturing the wire reveals a ciphertext independent of the sent
    message. -/
noncomputable def confIdealITree (E : EncScheme) (Obs : Type) :
    E.PT → ITreeN 1 (ReadCaptureEventSig E.CT Obs) (Unit ⊕ Obs) :=
  fun _ =>
    SPComp.bind (INDCPA_ideal E) (fun c =>
      ITreeN.vis 0 c (fun obs => SPComp.pure (Sum.inr obs)))

/-! ## Section 3: Flattening the channels onto the IND-CPA games -/

/-- The observation continuation shared by both channels: run the read adversary
    on the captured ciphertext and output its observation. -/
noncomputable def obsCont (E : EncScheme) (A : E.CT → SPComp Obs) :
    E.CT → SPComp (Unit ⊕ Obs) :=
  fun c => SPComp.bind (A c) (fun obs => SPComp.pure (Sum.inr obs))

/-- Flattening the real channel yields the IND-CPA real game post-composed with
    the observation continuation. -/
theorem flattenAll_encChannelITree (E : EncScheme) (A : E.CT → SPComp Obs)
    (m : E.PT) :
    ITreeN.flattenAll (readHandler A) 1 (encChannelITree E Obs m)
      = SPComp.bind (INDCPA_real E m) (obsCont E A) := by
  simp only [ITreeN.flattenAll_zero, ITreeN.flattenAll_succ, ITreeN.flatten_zero, ITreeN.flatten_succ, encChannelITree, INDCPA_real,
    ITreeN.vis_def, readHandler, SPComp.monad_bind_eq, SPComp.bind_assoc,
    SPComp.pure_bind]
  rfl

/-- Flattening the ideal channel yields the IND-CPA ideal game post-composed with
    the observation continuation. -/
theorem flattenAll_confIdealITree (E : EncScheme) (A : E.CT → SPComp Obs)
    (m : E.PT) :
    ITreeN.flattenAll (readHandler A) 1 (confIdealITree E Obs m)
      = SPComp.bind (INDCPA_ideal E) (obsCont E A) := by
  simp only [ITreeN.flattenAll_zero, ITreeN.flattenAll_succ, ITreeN.flatten_zero, ITreeN.flatten_succ, confIdealITree, ITreeN.vis_def,
    readHandler, SPComp.bind_assoc, SPComp.pure_bind]
  rfl

/-! ## Section 4: The concrete distance bound -/

/-- The IND-CPA real-or-random reduction built from the environment `Z`: on a
    challenge ciphertext `c`, run the read adversary's observation continuation
    and then `Z.dist`, with the heap fixed to `Z.heap`. -/
noncomputable def readConfReduction (E : EncScheme) (A : E.CT → SPComp Obs)
    (Z : UCConcrete.Env E.PT (Unit ⊕ Obs)) : E.CT → SPComp Bool :=
  fun c => SPComp.bind (obsCont E A c) (UCConcrete.fixHeap Z.heap Z.dist)

/-- The per-environment bound: the real-or-random advantage of
    `readConfReduction E A Z` on the environment's message. -/
noncomputable def readConfBound (E : EncScheme) (A : E.CT → SPComp Obs)
    (Z : UCConcrete.Env E.PT (Unit ⊕ Obs)) : ℝ≥0∞ :=
  INDCPA_LoR_Advantage E Z.input (readConfReduction E A Z)

/-- The concrete distance between the real encrypted channel and the
    interactive F_SC ideal: after flattening, the two channels are `INDCPA_real`
    / `INDCPA_ideal` post-composed with the same observation continuation, so
    every environment `Z` is charged the real-or-random advantage of
    `readConfReduction E A Z`. -/
theorem encChannelITree_distC (E : EncScheme) (A : E.CT → SPComp Obs)
    (hkg : SPComp.IsPure E.keygen)
    (henc : ∀ k m, SPComp.IsPure (E.encrypt k m))
    (hA : ∀ c, SPComp.IsPure (A c)) :
    DistCITreeN 1 (ReadCaptureEventSig E.CT Obs) (readHandler A)
      (encChannelITree E Obs) (confIdealITree E Obs) (readConfBound E A) := by
  have hObsPure : ∀ c, SPComp.IsPure (obsCont E A c) := fun c => by
    have := hA c; ssprove_ispure [obsCont]
  have hreal : (fun m => ITreeN.flattenAll (readHandler A) 1 (encChannelITree E Obs m))
      = fun m => SPComp.bind (INDCPA_real E m) (obsCont E A) :=
    funext (flattenAll_encChannelITree E A)
  have hideal : (fun m => ITreeN.flattenAll (readHandler A) 1 (confIdealITree E Obs m))
      = fun _ => SPComp.bind (INDCPA_ideal E) (obsCont E A) :=
    funext (flattenAll_confIdealITree E A)
  rw [distCITreeN_iff_distC, hreal, hideal]
  exact UCConcrete.DistC_of_isPure_advantageA
    (gb := fun m D => INDCPA_LoR_Advantage E m (fun c => SPComp.bind (obsCont E A c) D))
    (fun _ => by ssprove_ispure [INDCPA_real]; apply_assumption)
    (fun _ => by ssprove_ispure [INDCPA_ideal])
    (fun m D => le_of_eq (by
      simp only [AdvantageA, INDCPA_LoR_Advantage, SPComp.bind_assoc]))

/-! ## Section 5: Concurrent UC and the channel realization -/

/-- **Encrypted channel realizes the interactive F_SC** (composition plumbing,
    simulator `S = A`, over `ITreeN`). The real encrypted channel concretely
    and concurrently UC-emulates the confidentiality-providing F_SC ideal: the
    adversary `A'` and environment `Z` are charged the real-or-random advantage
    of `readConfReduction` at the environment that runs the flattened `A'`
    before `Z.dist`. -/
theorem encChannelITree_realizes_confITree (E : EncScheme) (A : E.CT → SPComp Obs)
    (hkg : SPComp.IsPure E.keygen)
    (henc : ∀ k m, SPComp.IsPure (E.encrypt k m))
    (hA : ∀ c, SPComp.IsPure (A c)) :
    UCEmulatesConcurrentC (readHandler A) 1
      (encChannelITree E Obs) (confIdealITree E Obs)
      (fun A' Z => readConfBound E A
        (UCConcrete.Env.postcomp (fun x => ITreeN.flattenAll (readHandler A) 1 (A' x)) Z)) :=
  UCEmulatesConcurrentC_of_DistCITreeN (readHandler A) 1
    (encChannelITree_distC E A hkg henc hA)

/-- **`auth → secure` realization with a real read edge** (composition
    plumbing, simulator `S = A`, over `ITreeN`). The encrypted channel moves
    from the `auth` source channel to the stronger `secure` channel: the
    capability order holds, and the channel concretely and concurrently
    UC-emulates the confidentiality-providing F_SC with the per-environment
    real-or-random bound of `encChannelITree_realizes_confITree`. -/
theorem read_confidentiality_realization (E : EncScheme) (A : E.CT → SPComp Obs)
    (hkg : SPComp.IsPure E.keygen)
    (henc : ∀ k m, SPComp.IsPure (E.encrypt k m))
    (hA : ∀ c, SPComp.IsPure (A c)) :
    ChannelCap.secure ≤ ChannelCap.auth ∧
      UCEmulatesConcurrentC (readHandler A) 1
        (encChannelITree E Obs) (confIdealITree E Obs)
        (fun A' Z => readConfBound E A
          (UCConcrete.Env.postcomp (fun x => ITreeN.flattenAll (readHandler A) 1 (A' x)) Z)) :=
  ⟨secure_le_auth, encChannelITree_realizes_confITree E A hkg henc hA⟩

end CatCrypt.Crypto.Choreography.ChannelCapReadConfidentiality

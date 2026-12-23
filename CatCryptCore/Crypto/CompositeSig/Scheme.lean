/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Signatures.EUFCMA
public import CatCryptCore.Crypto.Assumptions.CR

/-!
# Composite signatures (RFC 10073)

The composite signature scheme of RFC 10073 (Composite ML-DSA) over two arbitrary component
signature schemes `S₁`, `S₂`.

* The message representative (RFC 10073, §2.2 and §3.2) is
  `M' = Prefix ‖ Label ‖ len(ctx) ‖ ctx ‖ PH(M)`, with `Prefix` the ASCII bytes of
  `CompositeAlgorithmSignatures2025`, `len(ctx)` one byte, and a context string of at most 255
  bytes (`msgRep`).
* Signing (§3.2) signs `M'` with both components; verification (§3.3) accepts when both
  component signatures verify on `M'` (`compositeSig`).

The pre-hash `PH` is a keyed hash family (`HashScheme` of `CatCryptCore.Crypto.Assumptions.CR`)
whose key is drawn by key generation and published with the public key, so that collision
resistance of `PH` is the search game `CR_Search_Game`. Each component signs the image of the
representative under an injective encoding `e₁`, `e₂` into its message type; the encoding of the
ML-DSA component can carry the FIPS 204 context `mldsa_ctx = Label` (§3.2, step 4).

## Main definitions

* `compositePrefix`, `CompositeCtx`, `msgRep` — the message representative
* `CompositeParams` — pre-hash, digest encoding, label and component encodings
* `compositeSig` — the composite scheme

## Main results

* `msgRep_inj` — for a fixed label, the representative determines the context and the digest
* `msgRep_prefix` — every representative starts with `Prefix ‖ Label`

## References

* RFC 10073, *Composite ML-DSA for use in X.509 Public Key Infrastructure*, §2.2, §3.2, §3.3
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CompositeSig

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.Assumptions

/-! ## Message representative -/

/-- The bytes of the ASCII string `CompositeAlgorithmSignatures2025` (RFC 10073, §2.2). -/
def compositePrefix : List UInt8 :=
  "CompositeAlgorithmSignatures2025".toUTF8.toList

/-- A context string of at most 255 bytes (RFC 10073, §3.2, step 1). -/
abbrev CompositeCtx : Type := {c : List UInt8 // c.length ≤ 255}

/-- The message representative `Prefix ‖ Label ‖ len(ctx) ‖ ctx ‖ d` of a digest `d`
    (RFC 10073, §3.2, step 3). -/
def msgRep (label : List UInt8) (ctx : CompositeCtx) (d : List UInt8) : List UInt8 :=
  compositePrefix ++ label ++ [UInt8.ofNat ctx.1.length] ++ ctx.1 ++ d

/-- For a fixed label, the representative determines the context and the digest. -/
theorem msgRep_inj (label : List UInt8) {c₁ c₂ : CompositeCtx} {d₁ d₂ : List UInt8}
    (h : msgRep label c₁ d₁ = msgRep label c₂ d₂) : c₁ = c₂ ∧ d₁ = d₂ := by
  unfold msgRep at h
  simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append] at h
  have hl := List.head_eq_of_cons_eq h
  replace h := List.tail_eq_of_cons_eq h
  have hlen : c₁.1.length = c₂.1.length := by
    have h1 := c₁.2
    have h2 := c₂.2
    have := congrArg UInt8.toNat hl
    grind
  obtain ⟨hc, hd⟩ := List.append_inj h hlen
  exact ⟨Subtype.ext hc, hd⟩

/-- Every representative starts with `Prefix ‖ Label`. -/
theorem msgRep_prefix (label : List UInt8) (ctx : CompositeCtx) (d : List UInt8) :
    compositePrefix ++ label <+: msgRep label ctx d := by
  exact ⟨[UInt8.ofNat ctx.1.length] ++ ctx.1 ++ d, by simp only [msgRep, List.append_assoc]⟩

/-! ## Parameters -/

/-- The data of a composite instance besides its components: the keyed pre-hash `H` with an
    injective byte encoding `dg` of its digests, the label, and injective encodings `e₁`, `e₂`
    of byte strings into the message types of the components. -/
structure CompositeParams (M₁ M₂ : Type) where
  /-- The keyed pre-hash family `PH`. -/
  H : HashScheme
  /-- Byte encoding of the digests. -/
  dg : H.Output ↪ List UInt8
  /-- The label of the composite algorithm (RFC 10073, §6). -/
  label : List UInt8
  /-- Encoding of byte strings into the messages of the first component. -/
  e₁ : List UInt8 ↪ M₁
  /-- Encoding of byte strings into the messages of the second component. -/
  e₂ : List UInt8 ↪ M₂

variable {M₁ M₂ : Type} (P : CompositeParams M₁ M₂)

namespace CompositeParams

/-- Messages of the composite scheme: a context string and a pre-hash input. -/
abbrev Msg : Type := CompositeCtx × P.H.Input

/-- The representative of the message `q` under the pre-hash key `k`. -/
def rep (k : P.H.Key) (q : P.Msg) : List UInt8 :=
  msgRep P.label q.1 (P.dg (P.H.hash k q.2))

/-- Two messages with equal representatives have equal contexts and equal digests. -/
theorem rep_eq_iff (k : P.H.Key) (q q' : P.Msg) :
    P.rep k q = P.rep k q' ↔ q.1 = q'.1 ∧ P.H.hash k q.2 = P.H.hash k q'.2 := by
  constructor
  · intro h
    obtain ⟨hc, hd⟩ := msgRep_inj P.label h
    exact ⟨hc, P.dg.injective hd⟩
  · rintro ⟨hc, hd⟩
    simp only [rep, hc, hd]

end CompositeParams

/-! ## The composite scheme -/

variable {PK₁ SK₁ Sig₁ PK₂ SK₂ Sig₂ : Type}

/-- Composite signing (RFC 10073, §3.2): both components sign the representative. -/
noncomputable def compositeSign (S₁ : SigScheme M₁ PK₁ SK₁ Sig₁)
    (S₂ : SigScheme M₂ PK₂ SK₂ Sig₂) (sk : P.H.Key × SK₁ × SK₂) (q : P.Msg) :
    SPComp (Sig₁ × Sig₂) :=
  SPComp.bind (S₁.sign sk.2.1 (P.e₁ (P.rep sk.1 q))) fun σ₁ =>
    SPComp.bind (S₂.sign sk.2.2 (P.e₂ (P.rep sk.1 q))) fun σ₂ =>
      SPComp.pure (σ₁, σ₂)

/-- The composite signature scheme of RFC 10073. Key generation draws the pre-hash key and
    the two component key pairs; signing signs the representative with both components;
    verification accepts when both component signatures verify on the representative. -/
noncomputable def compositeSig (S₁ : SigScheme M₁ PK₁ SK₁ Sig₁)
    (S₂ : SigScheme M₂ PK₂ SK₂ Sig₂) :
    SigScheme P.Msg (P.H.Key × PK₁ × PK₂) (P.H.Key × SK₁ × SK₂) (Sig₁ × Sig₂) where
  keygen :=
    SPComp.bind (SPComp.sample P.H.Key) fun k =>
      SPComp.bind S₁.keygen fun kp₁ =>
        SPComp.bind S₂.keygen fun kp₂ =>
          SPComp.pure ((k, kp₁.1, kp₂.1), (k, kp₁.2, kp₂.2))
  sign := compositeSign P S₁ S₂
  verify pk q σ :=
    S₁.verify pk.2.1 (P.e₁ (P.rep pk.1 q)) σ.1 && S₂.verify pk.2.2 (P.e₂ (P.rep pk.1 q)) σ.2

end CatCrypt.Crypto.CompositeSig

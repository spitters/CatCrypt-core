/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.TripleRatchetPQXDH

/-!
# One-point instances of the triple ratchet

The ratchet KEM, root and chain generators and AEAD on one-point and Boolean types that
instantiate the parameters of the triple ratchet in its witness.

## Main definitions

* `toyRatchetKEM` — the one-point KEM as a `KEMScheme`: every algorithm returns `()`.
* `toyRatchetKEMCoins` — its algorithms with the one-point randomness.
* `toyRoot` — the root generator that keeps the root key and ignores its other input.
* `toyChain` — the chain generator that outputs the message key `false`.
* `toyAEAD` — the AEAD whose ciphertext is the plaintext.

## Main results

* `toyRatchetKEM_kgen_pureNF`, `toyRatchetKEM_encap_pureNF` — key generation and
  encapsulation neither touch the heap nor fail.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging.TripleRatchetToyInst

open CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.Assumptions CatCrypt.Examples.KEMDEM
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure)

/-- **The one-point ratchet KEM**: key generation and encapsulation return `((), ())`, and
decapsulation returns `()`. -/
noncomputable def toyRatchetKEM : KEMScheme Unit Unit Unit Unit where
  kgen := SPComp.pure ((), ())
  encap _ := SPComp.pure ((), ())
  decap _ _ := ()

/-- The algorithms of `toyRatchetKEM` with the one-point randomness. -/
instance toyRatchetKEMCoins : KEMCoins toyRatchetKEM Unit Unit where
  kgenR _ := ((), ())
  encapR _ _ := ((), ())

/-- Key generation of `toyRatchetKEM` neither touches the heap nor fails. -/
theorem toyRatchetKEM_kgen_pureNF : PureNF toyRatchetKEM.kgen :=
  pureNF_pure _

/-- Encapsulation of `toyRatchetKEM` neither touches the heap nor fails. -/
theorem toyRatchetKEM_encap_pureNF (pk : Unit) : PureNF (toyRatchetKEM.encap pk) :=
  pureNF_pure _

/-- The root generator of the witness: it keeps the root key and ignores the other input. -/
def toyRoot (RK Gc : Type) : PRGDef (RK × (Gc × Unit)) (RK × Unit) := ⟨fun x => (x.1, ())⟩

/-- The chain generator of the witness: the message key is `false`. -/
def toyChain : PRGDef Unit (Bool × Unit) := ⟨fun _ => (false, ())⟩

/-- The AEAD of the witness: the ciphertext is the plaintext. -/
def toyAEAD : AEADDef Bool Bool := ⟨fun _ m _ => m, fun _ c _ => some c⟩

end CatCrypt.Crypto.Messaging.TripleRatchetToyInst

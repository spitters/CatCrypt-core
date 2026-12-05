/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Signal.Sesame.FixA

/-!
# Sesame, fix B: user identifiers in the associated data

Fix B of CV2F* (Blanchet, Fromherz, Jacomme, Lipp, Mera, HAL hal-05741445, 2026, section 5), the
fix deployed in libsignal (commits 98794de and 81afdfe): both user identifiers go into the
associated data of the AEAD of the initial message, and the receiver decrypts with the
associated data made of the identifier of the key it looked up in the directory and its own. The
key-level payload is the pair of the associated data and the plaintext; a key-level protocol
whose correspondence binds the associated data with the plaintext (an AEAD with INT-CTXT binds
both) is a key-level protocol over these payloads, and the user-level correspondence of section
5.3 follows as for fix A, by the binding of the wire format.

## Main results

* `FixB.wireB` — the wire format of fix B: the identifiers in the associated data.
* `FixB.wireB_binding` — the wire format of fix B is binding.
* `FixB.userCorr` — **fix B over a key-level protocol**: every run of Sesame over a key-level
  protocol whose correspondence binds the associated data satisfies the user-level
  correspondence.
* `FixB.userFail_le` — the probabilistic form: the user-level failure probability is at most the
  key-level one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Signal.Sesame.FixB

variable {U D K M : Type} [DecidableEq U]

/-- **The wire format of fix B**: the payload is the associated data `(s, r)` with the plaintext
`m`; the receiver `r` decrypts a payload from a key registered for `s` with the associated data
`(s, r)`, and accepts it only when the associated data of the payload is that one. -/
def wireB (U M : Type) [DecidableEq U] : Wire U ((U × U) × M) M where
  enc s r m := ((s, r), m)
  dec r s p := if p.1 = (s, r) then some p.2 else none

/-- The wire format of fix B is binding. -/
theorem wireB_binding : (wireB U M).Binding := by
  intro r s s' r' m m' h
  simp only [wireB] at h
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    exact ⟨rfl, rfl, (Option.some.inj h).symm⟩

/-- **Fix B over a key-level protocol.** Every run of Sesame with the identifiers in the
associated data, over a key-level protocol whose payloads are the associated data with the
plaintext, satisfies the user-level correspondence of CV2F*, section 5.3. -/
theorem userCorr {cfg : Config U D K} (KP : KeyProto K ((U × U) × M))
    {tr : List (SEv U K ((U × U) × M) M)} (h : SesameOver cfg (wireB U M) KP tr) :
    UserCorr cfg tr :=
  userCorr_of_sesameOver wireB_binding KP h

/-- **Fix B, probabilistic form.** Over a distribution of runs of Sesame with the identifiers in
the associated data, the user-level failure probability is at most the key-level failure
probability. -/
theorem userFail_le {cfg : Config U D K} (μ : PMF (List (SEv U K ((U × U) × M) M)))
    (hμ : ∀ tr ∈ μ.support, Run cfg (wireB U M) tr) :
    userFail cfg μ ≤ keyFail μ :=
  userFail_le_keyFail wireB_binding μ hμ

end CatCrypt.Crypto.Signal.Sesame.FixB

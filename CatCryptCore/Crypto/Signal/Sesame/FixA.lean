/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Signal.Sesame.Model

/-!
# Sesame, fix A: user identifiers in the plaintext

Fix A of CV2F* (Blanchet, Fromherz, Jacomme, Lipp, Mera, HAL hal-05741445, 2026, section 5):
Sesame prepends the sender and the receiver user identifiers to the plaintext, and the receiver
checks that they are the user of the key it looked up in the directory and itself. Then the
user-level correspondence of section 5.3 holds for Sesame over every key-level protocol that
satisfies the key-level correspondence `corresp_Recv1`.

The argument holds for every wire format whose acceptance binds the sender, the receiver and the
message to those of the sending device (`Wire.Binding`): a receipt `Recv r s m` comes from a
key-level receipt of a payload `p` at a device of `r` from a key `spk` registered for `s`; by the
key-level correspondence `p` was sent from `spk` or `spk` is corrupted. A send of `p` from `spk`
comes from an earlier `SendL` of the owner of `spk`, and binding gives that owner `s`, the
recipient `r` and the message `m`. A corrupted `spk` is, by `auth_uid_pk s`, the key of a device
of `s`, and since identity keys are distinct, a corrupted key of a device of `s` comes from
`Corrupt s`.

## Main results

* `Wire.Binding` — the acceptance of a wire format names the sender, receiver and message of the
  payload.
* `userCorr_of_binding` — **the user-level correspondence** holds at every run of Sesame with a
  binding wire format whose key-level projection satisfies the key-level correspondence (a
  deterministic trace theorem).
* `userCorr_of_sesameOver` — the same over a key-level protocol (`KeyProto`): every run of Sesame
  over it satisfies the user-level correspondence.
* `userFail_le_keyFail` — the probabilistic form: over a distribution of runs, the user-level
  failure probability is at most the key-level one.
* `FixA.wireA`, `FixA.wireA_binding`, `FixA.userCorr`, `FixA.userFail_le` — fix A, its wire
  format with the identifiers in the plaintext, and the two theorems at it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Signal.Sesame

variable {U D K P M : Type}

/-- **A binding wire format**: a payload sent by `s'` to `r'` with the message `m'` is accepted
by `r` from `s` with the message `m` only if `s = s'`, `r = r'` and `m = m'`. -/
def Wire.Binding (W : Wire U P M) : Prop :=
  ∀ r s s' r' m m', W.dec r s (W.enc s' r' m') = some m → s = s' ∧ r = r' ∧ m = m'

/-- **The user-level correspondence from the key-level one.** At every run of Sesame with a
binding wire format whose key-level projection satisfies the key-level correspondence, every
`Recv r s m` with `auth_uid_pk s` follows `SendL s rs m` with `r ∈ rs`, or `Corrupt s`. -/
theorem userCorr_of_binding {cfg : Config U D K} {W : Wire U P M} (hW : W.Binding)
    {tr : List (SEv U K P M)} (h : Run cfg W tr) (hk : KCorr (keyProj tr)) :
    UserCorr cfg tr := by
  intro r s m hm hauth
  obtain ⟨d, spk, p, rfl, hrecv, hreg, hdec⟩ := h.recvU_inv hm
  rcases hk _ _ _ (mem_keyProj.2 hrecv) with hs | hc
  · obtain ⟨d', r', rs, m', -, rfl, hsend, hr', -⟩ := h.keySend_inv (mem_keyProj.1 hs)
    obtain ⟨rfl, rfl, rfl⟩ := hW _ _ _ _ _ _ hdec
    exact .inl ⟨rs, hsend, hr'⟩
  · obtain ⟨d0, hd0, hk0⟩ := hauth spk hreg
    rcases h.keyCorrupt_inv (mem_keyProj.1 hc) with ⟨d1, hk1, hc1⟩ | hno
    · obtain rfl := cfg.key_injective (hk1.trans hk0.symm)
      exact .inr (hd0 ▸ hc1)
    · exact absurd hk0 (hno d0)

/-- **The user-level correspondence over a key-level protocol.** Every run of Sesame with a
binding wire format over a key-level protocol satisfies the user-level correspondence. -/
theorem userCorr_of_sesameOver {cfg : Config U D K} {W : Wire U P M} (hW : W.Binding)
    (KP : KeyProto K P) {tr : List (SEv U K P M)} (h : SesameOver cfg W KP tr) :
    UserCorr cfg tr :=
  userCorr_of_binding hW h.1 (KP.corresp _ h.2)

/-- **The probabilistic form.** Over a distribution of runs of Sesame with a binding wire format,
the probability that the user-level correspondence fails is at most the probability that the
key-level correspondence fails. -/
theorem userFail_le_keyFail {cfg : Config U D K} {W : Wire U P M} (hW : W.Binding)
    (μ : PMF (List (SEv U K P M))) (hμ : ∀ tr ∈ μ.support, Run cfg W tr) :
    userFail cfg μ ≤ keyFail μ := by
  refine μ.toOuterMeasure_mono fun tr ⟨htr, hs⟩ hk => htr ?_
  exact userCorr_of_binding hW (hμ tr hs) hk

namespace FixA

variable [DecidableEq U]

/-- **The wire format of fix A**: the payload is the plaintext `(s, r, m)`, the sender and
receiver identifiers before the message; the receiver `r` accepts it from a key registered for
`s` when the identifiers are `s` and `r`. -/
def wireA (U M : Type) [DecidableEq U] : Wire U (U × U × M) M where
  enc s r m := (s, r, m)
  dec r s p := if p.1 = s ∧ p.2.1 = r then some p.2.2 else none

/-- The wire format of fix A is binding. -/
theorem wireA_binding : (wireA U M).Binding := by
  intro r s s' r' m m' h
  simp only [wireA] at h
  split_ifs at h with hc
  · obtain ⟨rfl, rfl⟩ := hc
    exact ⟨rfl, rfl, (Option.some.inj h).symm⟩

/-- **Fix A over a key-level protocol.** Every run of Sesame with the identifiers in the
plaintext over a key-level protocol satisfies the user-level correspondence of CV2F*,
section 5.3. -/
theorem userCorr {cfg : Config U D K} (KP : KeyProto K (U × U × M))
    {tr : List (SEv U K (U × U × M) M)} (h : SesameOver cfg (wireA U M) KP tr) :
    UserCorr cfg tr :=
  userCorr_of_sesameOver wireA_binding KP h

/-- **Fix A, probabilistic form.** Over a distribution of runs of Sesame with the identifiers in
the plaintext, the user-level failure probability is at most the key-level failure
probability. -/
theorem userFail_le {cfg : Config U D K} (μ : PMF (List (SEv U K (U × U × M) M)))
    (hμ : ∀ tr ∈ μ.support, Run cfg (wireA U M) tr) :
    userFail cfg μ ≤ keyFail μ :=
  userFail_le_keyFail wireA_binding μ hμ

end FixA

end CatCrypt.Crypto.Signal.Sesame

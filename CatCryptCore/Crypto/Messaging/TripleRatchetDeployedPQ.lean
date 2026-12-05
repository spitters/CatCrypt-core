/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SCKAKeySchedule

/-!
# The deployed Triple Ratchet: key indistinguishability of the hybrid message keys

The deployed Signal Triple Ratchet encrypts each message under
`mk = KDF_HYBRID(ec_mk, pq_mk)`, HKDF with salt `pq_mk` and input key material `ec_mk`: the
message key `ec_mk` of the Double Ratchet mixed with the message key `pq_mk` of the SPQR key
schedule (`SCKAKeySchedule.lean`). The mixing is a function `F : MK → MK → MK` with
`mk = F ec_mk pq_mk`, the argument order of the salted AEAD `saltedAEAD D F` of
`SaltedAEAD.lean`, where the message is encrypted under `F mk s` with the salt `s = pq_mk`.

The Double Ratchet runs beside SPQR as a sidecar: its keys `ec_mk` are any lists of keys per
epoch and direction, fixed before the game, and the adversary may know them (a quantum
adversary breaks the Diffie–Hellman ratchet). The descriptors `ds` of the epochs carry the
exposure flag of the epoch and the Double Ratchet keys of its two directions, whose lengths are
the numbers of messages. The hybrid-key game `hyb_real`/`hyb_ideal` is the key-schedule game of
`SCKAKeySchedule.lean` with the message keys mixed; in the ideal game the hybrid keys of the
non-exposed epochs are uniform.

The mixing step is the PRF property of `F` keyed by its second argument, `pq_mk`, with one query
per key (each `pq_mk` keys one message): the multi-key game `mixPRF_real`/`mixPRF_ideal` at the
Double Ratchet keys of a direction of an epoch.

## Main results

* `ksFold_hybView` — the mixed view of the ideal key-schedule fold is the fold of the mixed
  steps.
* `hybSafe_advantage_le` — at a non-exposed epoch, mixed uniform keys against uniform keys is
  at most the multi-key PRF terms of the two directions.
* `hyb_advantage_le_ks` — the hybrid-key advantage is at most the key-indistinguishability
  advantage of the key schedule at the adversary that mixes the keys itself, and the multi-key
  PRF terms of `F` of the non-exposed epochs.
* `hyb_advantage_le` — the same with the key-schedule advantage bounded by `ks_advantage_le`:
  the passive SCKA advantage, the root PRNG and chain terms, and the mixing terms.

## References

* Y. Dodis, D. Jost, S. Katsumata, T. Prest, R. Schmidt, *Triple Ratchet: A Bandwidth Efficient
  Hybrid-Secure Signal Protocol*, ePrint 2025/078, Theorem 4.2 (the post-quantum statement).
* D. Auerbach, Y. Dodis, D. Jost, S. Katsumata, R. Schmidt, *How to Compare Bandwidth
  Constrained Two-Party Secure Messaging Protocols*, USENIX Security 2025, ePrint 2025/2267.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.HybridArgument
open scoped ENNReal

section Hybrid

variable {Key RK CK MK : Type} [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype RK]
  [Nonempty RK] [Fintype CK] [Nonempty CK] [Fintype MK] [Nonempty MK]

/-- The real multi-key mixing game at the inputs `e`: one uniform key per input `x`, and the
outputs `F x k`. -/
noncomputable def mixPRF_real (F : MK → MK → MK) (e : List MK) : SPComp (List MK) :=
  SPComp.bind (SPComp.sample (Fin e.length → MK)) fun v =>
    SPComp.pure (List.zipWith F e (List.ofFn v))

/-- The ideal multi-key mixing game: one uniform output per input. -/
noncomputable def mixPRF_ideal (e : List MK) : SPComp (List MK) :=
  SPComp.bind (SPComp.sample (Fin e.length → MK)) fun v => SPComp.pure (List.ofFn v)

/-- **Multi-key PRF advantage of the mixing** `F` keyed by its second argument, one query per
key, at the inputs `e`: the PRF term of `KDF_HYBRID` keyed by `pq_mk` at the Double Ratchet
keys `ec_mk`. -/
noncomputable def MixPRF_Advantage (F : MK → MK → MK) (e : List MK)
    (D : List MK → SPComp Bool) : ℝ≥0∞ :=
  AdvantageA (mixPRF_real F e) (mixPRF_ideal e) D

/-- The hybrid view of an epoch: the message keys mixed with the Double Ratchet keys `ec` of
the epoch. -/
def mixOut (F : MK → MK → MK) (ec : List MK × List MK) (o : KSOut RK Key MK) :
    KSOut RK Key MK :=
  (o.1, o.2.1, List.zipWith F ec.1 o.2.2.1, List.zipWith F ec.2 o.2.2.2)

/-- The key-schedule descriptor of a hybrid descriptor `(exposed, ec)`: the numbers of
messages are those of the Double Ratchet keys. -/
def hybDesc (d : Bool × (List MK × List MK)) : Bool × (ℕ × ℕ) :=
  (d.1, (d.2.1.length, d.2.2.length))

/-- The hybrid view of the key-schedule view `x` with the Double Ratchet keys of `ds`. -/
def hybView {V : Type} (F : MK → MK → MK) (ds : List (Bool × (List MK × List MK)))
    (x : V × RK × List (KSOut RK Key MK)) : V × RK × List (KSOut RK Key MK) :=
  (x.1, x.2.1, List.zipWith (fun d o => mixOut F d.2 o) ds x.2.2)

/-- The ideal key-schedule step with its view mixed. -/
noncomputable def hybStMix (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK))
    (F : MK → MK → MK) (d : Bool × (List MK × List MK)) (k : Key) (rk : RK) :
    SPComp (KSOut RK Key MK × RK) :=
  SPComp.bind (ksStIdeal R G (hybDesc d) k rk) fun p => SPComp.pure (mixOut F d.2 p.1, p.2)

/-- The step of the ideal hybrid game: an exposed epoch mixed, a non-exposed one uniform. -/
noncomputable def hybStIdeal (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK))
    (F : MK → MK → MK) (d : Bool × (List MK × List MK)) (k : Key) (rk : RK) :
    SPComp (KSOut RK Key MK × RK) :=
  if d.1 then hybStMix R G F d k rk else ksSafeIdeal (hybDesc d).2

omit [Fintype Key] [Nonempty Key] [Fintype CK] [Nonempty CK] in
/-- The mixed view of the ideal key-schedule fold is the fold of the mixed steps. -/
theorem ksFold_hybView (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK))
    (F : MK → MK → MK) (ds : List (Bool × (List MK × List MK))) (ks : List Key) (rk : RK) :
    SPComp.bind (ksFold (ksStIdeal R G) (ds.map hybDesc) ks rk)
        (fun os => SPComp.pure (List.zipWith (fun d o => mixOut F d.2 o) ds os)) =
      ksFold (hybStMix R G F) ds ks rk := by
  induction ds generalizing ks rk with
  | nil => simp only [List.map_nil, ksFold, SPComp.pure_bind, List.zipWith_nil_left]
  | cons d ds ih =>
    simp only [List.map_cons, ksFold, hybStMix, ← ih, SPComp.bind_assoc, SPComp.pure_bind,
      List.zipWith_cons_cons]

variable {IK St Msg Co : Type} [DecidableEq Key]

/-- The real hybrid-key game: the key-schedule real game with the message keys mixed with the
Double Ratchet keys of `ds`, `mk = F ec_mk pq_mk`. -/
noncomputable def hyb_real (S : SCKADef IK St Msg Key Co)
    (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK)) (F : MK → MK → MK)
    (acts : List (SCKAAct Unit)) (ds : List (Bool × (List MK × List MK))) :
    SPComp (SCKATranscript Msg × RK × List (KSOut RK Key MK)) :=
  SPComp.bind (ks_real S R G acts (ds.map hybDesc)) fun x => SPComp.pure (hybView F ds x)

/-- The ideal hybrid-key game: the hybrid message keys of the non-exposed epochs and the root
keys after them are uniform. -/
noncomputable def hyb_ideal (S : SCKADef IK St Msg Key Co)
    (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK)) (F : MK → MK → MK)
    (acts : List (SCKAAct Unit)) (ds : List (Bool × (List MK × List MK))) :
    SPComp (SCKATranscript Msg × RK × List (KSOut RK Key MK)) :=
  ksFoldGame (scka_ki_real S acts ((ds.map hybDesc).map Prod.fst)) ds (hybStIdeal R G F)

/-- **Hybrid-key advantage** of `A`. -/
noncomputable def Hyb_Advantage (S : SCKADef IK St Msg Key Co)
    (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK)) (F : MK → MK → MK)
    (acts : List (SCKAAct Unit)) (ds : List (Bool × (List MK × List MK)))
    (A : SCKATranscript Msg × RK × List (KSOut RK Key MK) → SPComp Bool) : ℝ≥0∞ :=
  AdvantageA (hyb_real S R G F acts ds) (hyb_ideal S R G F acts ds) A

/-- The mixed ideal step of a non-exposed epoch with the Double Ratchet keys `ec`. -/
noncomputable def hybSafeMix (F : MK → MK → MK) (ec : List MK × List MK) :
    SPComp (KSOut RK Key MK × RK) :=
  SPComp.bind (ksSafeIdeal (ec.1.length, ec.2.length)) fun p =>
    SPComp.pure (mixOut F ec p.1, p.2)

/-- The reduction of the mixing hop of the direction `A → B`: it runs the first stage of `B`,
draws the next root key and uniform keys `B → A` mixed with `ec.2`, and places the challenge
as the keys `A → B`. -/
noncomputable def hybMixRedA {σ : Type} (F : MK → MK → MK) (ec : List MK × List MK)
    (B : FamilyDistinguisher σ RK (KSOut RK Key MK × RK)) (y : List MK) : SPComp Bool :=
  SPComp.bind B.pre fun p => SPComp.bind (SPComp.sample RK) fun rk' =>
    SPComp.bind (SPComp.sample (Fin ec.2.length → MK)) fun vb =>
      B.guess p.1 ((rk', none, y, List.zipWith F ec.2 (List.ofFn vb)), rk')

/-- The reduction of the mixing hop of the direction `B → A`: it runs the first stage of `B`,
draws the next root key and uniform keys `A → B`, and places the challenge as the keys
`B → A`. -/
noncomputable def hybMixRedB {σ : Type} (ec : List MK × List MK)
    (B : FamilyDistinguisher σ RK (KSOut RK Key MK × RK)) (y : List MK) : SPComp Bool :=
  SPComp.bind B.pre fun p => SPComp.bind (SPComp.sample RK) fun rk' =>
    SPComp.bind (SPComp.sample (Fin ec.1.length → MK)) fun va =>
      B.guess p.1 ((rk', none, List.ofFn va, y), rk')

/-- The intermediate step of the mixing hops: uniform keys `A → B`, mixed keys `B → A`. -/
noncomputable def hybSafeMid (F : MK → MK → MK) (ec : List MK × List MK) :
    SPComp (KSOut RK Key MK × RK) :=
  SPComp.bind (SPComp.sample RK) fun rk' =>
  SPComp.bind (SPComp.sample (Fin ec.1.length → MK)) fun va =>
  SPComp.bind (SPComp.sample (Fin ec.2.length → MK)) fun vb =>
    SPComp.pure ((rk', none, List.ofFn va, List.zipWith F ec.2 (List.ofFn vb)), rk')

omit [Inhabited Key] [Fintype Key] [Nonempty Key] [Fintype CK] [Nonempty CK] [DecidableEq Key] in
/-- **The mixing of a non-exposed epoch.** The mixed uniform message keys against uniform keys
is at most the multi-key PRF terms of `F` at the Double Ratchet keys of the two directions. -/
theorem hybSafe_advantage_le {σ : Type} (F : MK → MK → MK) (ec : List MK × List MK)
    (B : FamilyDistinguisher σ RK (KSOut RK Key MK × RK)) :
    familyAdvantage (fun _ => hybSafeMix (Key := Key) F ec)
        (fun _ => ksSafeIdeal (ec.1.length, ec.2.length)) B ≤
      MixPRF_Advantage F ec.1 (hybMixRedA F ec B) + MixPRF_Advantage F ec.2 (hybMixRedB ec B) := by
  have h1 : familyAdvantage (fun _ => hybSafeMix (Key := Key) F ec)
      (fun _ => hybSafeMid (Key := Key) F ec) B = MixPRF_Advantage F ec.1 (hybMixRedA F ec B) := by
    unfold familyAdvantage MixPRF_Advantage AdvantageA
    congr 1
    · simp only [familyGame, hybSafeMix, ksSafeIdeal, mixOut, mixPRF_real, hybMixRedA,
        SPComp.bind_assoc, SPComp.pure_bind]
      bind_swap_nf
    · simp only [familyGame, hybSafeMid, mixPRF_ideal, hybMixRedA, SPComp.bind_assoc,
        SPComp.pure_bind]
      bind_swap_nf
  have h2 : familyAdvantage (fun _ => hybSafeMid (Key := Key) F ec)
      (fun _ => ksSafeIdeal (ec.1.length, ec.2.length)) B =
        MixPRF_Advantage F ec.2 (hybMixRedB ec B) := by
    unfold familyAdvantage MixPRF_Advantage AdvantageA
    congr 1
    · simp only [familyGame, hybSafeMid, mixPRF_real, hybMixRedB, SPComp.bind_assoc,
        SPComp.pure_bind]
      bind_swap_nf
    · simp only [familyGame, ksSafeIdeal, mixPRF_ideal, hybMixRedB, SPComp.bind_assoc,
        SPComp.pure_bind]
      bind_swap_nf
  rw [← h1, ← h2]
  exact familyAdvantage_triangle _ _ _ B

/-- The reduction of the mixing step of epoch `i`: `ksFoldRed` of the hybrid fold with its
input read as the root key. -/
noncomputable def hybStepRed (S : SCKADef IK St Msg Key Co)
    (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK)) (F : MK → MK → MK)
    (acts : List (SCKAAct Unit)) (ds : List (Bool × (List MK × List MK))) (i : ℕ)
    (A : SCKATranscript Msg × RK × List (KSOut RK Key MK) → SPComp Bool) :
    FamilyDistinguisher ((SCKATranscript Msg × List Key × RK) × List (KSOut RK Key MK)) RK
      (KSOut RK Key MK × RK) :=
  (ksFoldRed (hybStMix R G F) (hybStIdeal R G F)
    (scka_ki_real S acts ((ds.map hybDesc).map Prod.fst)) ds i A).mapInput Prod.snd

/-- The mixing bound of epoch `i`: zero for an exposed epoch; for a non-exposed epoch, the
multi-key PRF terms of `F` at the Double Ratchet keys of the two directions, at the reduction
`hybStepRed` of the epoch. -/
noncomputable def hybEpochBound (S : SCKADef IK St Msg Key Co)
    (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK)) (F : MK → MK → MK)
    (acts : List (SCKAAct Unit)) (ds : List (Bool × (List MK × List MK))) (i : ℕ)
    (A : SCKATranscript Msg × RK × List (KSOut RK Key MK) → SPComp Bool) : ℝ≥0∞ :=
  let d := ds.getD i (false, ([], []))
  if d.1 then 0 else
    MixPRF_Advantage F d.2.1 (hybMixRedA F d.2 (hybStepRed S R G F acts ds i A)) +
      MixPRF_Advantage F d.2.2 (hybMixRedB d.2 (hybStepRed S R G F acts ds i A))

omit [Fintype Key] [Nonempty Key] [Fintype CK] [Nonempty CK] in
/-- **Key indistinguishability of the hybrid message keys.** For every adversary `A` and all
Double Ratchet keys `ec_mk` of the epochs (the Double Ratchet runs beside SPQR and its keys may
be known to the adversary), the advantage against the hybrid keys `mk = F ec_mk pq_mk` is at
most the key-indistinguishability advantage of the SPQR key schedule at the adversary that
mixes the keys itself, and for each non-exposed epoch the multi-key PRF terms of `F` keyed by
`pq_mk`. -/
theorem hyb_advantage_le_ks (S : SCKADef IK St Msg Key Co)
    (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK)) (F : MK → MK → MK)
    (acts : List (SCKAAct Unit)) (ds : List (Bool × (List MK × List MK)))
    (A : SCKATranscript Msg × RK × List (KSOut RK Key MK) → SPComp Bool) :
    Hyb_Advantage S R G F acts ds A ≤
      KS_Advantage S R G acts (ds.map hybDesc) (fun x => A (hybView F ds x)) +
        ∑ i ∈ Finset.range ds.length, hybEpochBound S R G F acts ds i A := by
  let ctx := scka_ki_real S acts ((ds.map hybDesc).map Prod.fst)
  have e1 : SPComp.bind (hyb_real S R G F acts ds) A =
      SPComp.bind (ks_real S R G acts (ds.map hybDesc)) (fun x => A (hybView F ds x)) := by
    simp only [hyb_real, SPComp.bind_assoc, SPComp.pure_bind]
  have e2 : SPComp.bind (ks_ideal S R G acts (ds.map hybDesc)) (fun x => A (hybView F ds x)) =
      SPComp.bind (ksFoldGame ctx ds (hybStMix R G F)) A := by
    simp only [ks_ideal, ksFoldGame, hybView, ctx, ← ksFold_hybView R G F,
      SPComp.bind_assoc, SPComp.pure_bind]
  have hF := ksFold_advantage_le (hybStMix R G F) (hybStIdeal R G F) ctx ds A
  have hstep : ∀ i ∈ Finset.range ds.length,
      familyAdvantage (fun x => hybStMix R G F (ds.getD i default) x.1 x.2)
          (fun x => hybStIdeal R G F (ds.getD i default) x.1 x.2)
          (ksFoldRed (hybStMix R G F) (hybStIdeal R G F) ctx ds i A) ≤
        hybEpochBound S R G F acts ds i A := by
    intro i _
    have hd : (default : Bool × (List MK × List MK)) = (false, ([], [])) := rfl
    unfold hybEpochBound
    rw [← hd]
    rcases ds.getD i default with ⟨b, ec⟩
    cases b
    · have h := familyAdvantage_comp_input (fun _ => hybSafeMix (Key := Key) F ec)
        (fun _ => ksSafeIdeal (ec.1.length, ec.2.length)) Prod.snd
        (ksFoldRed (hybStMix R G F) (hybStIdeal R G F) ctx ds i A)
      simp only [hybStIdeal, hybStMix, ksStIdeal, hybDesc, Bool.false_eq_true, ite_false]
      exact (le_of_eq h).trans (hybSafe_advantage_le F ec _)
    · simp only [hybStIdeal, ite_true, familyAdvantage_self, le_refl]
  unfold Hyb_Advantage AdvantageA
  refine (advantage_triangle _ (SPComp.bind (ksFoldGame ctx ds (hybStMix R G F)) A) _).trans
    (add_le_add (le_of_eq ?_) ((hF.trans (Finset.sum_le_sum hstep))))
  unfold KS_Advantage AdvantageA
  rw [e1, ← e2]

/-- **Key indistinguishability of the hybrid message keys, full bound.** The advantage against
the hybrid keys `mk = F ec_mk pq_mk` is at most the passive SCKA key advantage, for each
non-exposed epoch the root PRNG term and the forward-security terms of the two chains of the
key schedule, and the multi-key PRF terms of `F` keyed by `pq_mk`. -/
theorem hyb_advantage_le (S : SCKADef IK St Msg Key Co)
    (R : PRGDef (RK × Key) (RK × (CK × CK))) (G : PRGDef CK (MK × CK)) (F : MK → MK → MK)
    (acts : List (SCKAAct Unit)) (ds : List (Bool × (List MK × List MK)))
    (A : SCKATranscript Msg × RK × List (KSOut RK Key MK) → SPComp Bool) :
    Hyb_Advantage S R G F acts ds A ≤
      SCKA_KI_Advantage S acts ((ds.map hybDesc).map Prod.fst)
          (ksSCKARed R G (ds.map hybDesc) fun x => A (hybView F ds x)) +
        ∑ i ∈ Finset.range ds.length,
          ksEpochBound S R G acts (ds.map hybDesc) i (fun x => A (hybView F ds x)) +
        ∑ i ∈ Finset.range ds.length, hybEpochBound S R G F acts ds i A := by
  have h := ks_advantage_le S R G acts (ds.map hybDesc) (fun x => A (hybView F ds x))
  rw [List.length_map] at h
  exact (hyb_advantage_le_ks S R G F acts ds A).trans (add_le_add h le_rfl)

end Hybrid

end CatCrypt.Crypto.Messaging

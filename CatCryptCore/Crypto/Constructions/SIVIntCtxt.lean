/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Constructions.SIVMRAE
public import CatCryptCore.GameLang.Lib.AEADNonceCtxtGame

/-!
# Ciphertext integrity of SIV

SIV (RFC 5297, §2.6 and §2.7) as a nonce-based AEAD `OTAEAD` whose header is built from the
nonce and the associated data by a map `hdr`: the synthetic IV is `F₁ k₁ (hdr n ad, m)`, and the
ciphertext is the IV with the encryption of `m` under a keyed stream layer started from the IV.
Decryption decrypts the stream layer and accepts when the recomputed IV is the presented one.
The stream layer is CTR over whole blocks (`ctrLayer`, RFC 5297 §2.5 on block-padded
plaintexts), or any layer whose decryption inverts encryption and determines the ciphertext,
such as the CTR encryption truncated at a length carried in the header (RFC 5297 §2.6).

For an injective header map and an adversary with at most `qd` decryption queries, the INT-CTXT
advantage (`IntCtxt_Advantage`) of the scheme `ctxtSEnc (sivOT …)` is at most the PRF advantage
of `F₁` against the explicit reduction `sivCtxtPrfRed`, which samples the stream key and answers
encryptions and decryptions with its `F₁` oracle, plus `qd / |N|`.

S2V over a vector of strings (RFC 5297 §2.4) is `s2vVec`, with its pseudorandom function as a
parameter.

## Main definitions

* `StreamLayer`, `ctrLayer` — a keyed stream layer, and CTR over blocks
* `sivOTL`, `sivOT` — SIV over a stream layer, and SIV over CTR
* `sivDecCost` — the decryption count of a query of the INT-CTXT game
* `sivCtxtImpl`, `sivCtxtPrfRedL`, `sivCtxtPrfRed` — the reduction to the PRF games of `F₁`
* `ctrOctets`, `sivOctet` — the octet keystream of CTR, and SIV truncated at the octet
* `s2vVec`, `s2vIV` — S2V over a vector of block strings, and the synthetic IV from S2V

## Main results

* `sivOTL_correct`, `sivOT_correct` — decryption inverts encryption
* `siv_intctxt_bound_layer`, `siv_intctxt_bound`, `siv_octet_intctxt_bound` — the INT-CTXT
  bounds

## Proof

Against `F₁ k₁` the reduction is the INT-CTXT game. Against a uniform function `f`, a
decryption of an unlogged ciphertext succeeds only when `f` at its point equals the presented
IV. Over the functions consistent with the log of encryptions, the value at a point outside the
log is uniform, and at a point of the log the presented IV differs from the logged one; the
bound is proved by induction on the adversary, one decryption query at a time.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Constructions.SIV

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.Constructions.ECBCPRF
open CatCrypt.Crypto.IntCtxt CatCrypt.Crypto.HPKE.BaseCCA CatCrypt.Crypto.AEAD.NonceCtxt
open scoped ENNReal

/-! ## The construction -/

/-- A keyed stream layer: encryption of a message under a key and an initial value, and a
decryption that inverts it and determines the ciphertext. -/
structure StreamLayer (K₂ N M C : Type) where
  /-- Encryption under the key and the initial value. -/
  enc : K₂ → N → M → C
  /-- Decryption; `none` rejects. -/
  dec : K₂ → N → C → Option M
  /-- Decryption inverts encryption. -/
  dec_enc : ∀ k s m, dec k s (enc k s m) = some m
  /-- A decryption determines the ciphertext. -/
  enc_of_dec : ∀ k s c m, dec k s c = some m → enc k s m = c

variable {H B D N K₁ K₂ Nn AD M C : Type} [CryptoWord B] [DecidableEq N] {ℓ : ℕ}

/-- CTR over blocks as a stream layer on messages of at most `ℓ` blocks: the CTR encryption
under `F₂ k` from the counter blocks of the IV, and the CTR decryption when it has at most `ℓ`
blocks. -/
def ctrLayer (F₂ : K₂ → D → B) (ctr : N → ℕ → D) : StreamLayer K₂ N (Msg B ℓ) (List B) where
  enc k s m := ctrXor (F₂ k) ctr s m.1
  dec k s c := if h : (ctrXor (F₂ k) ctr s c).length ≤ ℓ then some ⟨_, h⟩ else none
  dec_enc k s m := by simp [ctrXor_ctrXor, m.2]
  enc_of_dec k s c m h := by
    split at h
    · cases h; exact ctrXor_ctrXor _ _ _ _
    · cases h

/-- SIV over the stream layer `L` with the header map `hdr`: the IV `F₁ k₁ (hdr n ad, m)` and
the encryption of `m` under `L` from the IV; decryption accepts when the recomputed IV is the
presented one. -/
def sivOTL (F₁ : K₁ → H × M → N) (L : StreamLayer K₂ N M C) (hdr : Nn → AD → H) :
    OTAEAD (K₁ × K₂) (Nn × AD) M (N × C) where
  enc k h m := (F₁ k.1 (hdr h.1 h.2, m), L.enc k.2 (F₁ k.1 (hdr h.1 h.2, m)) m)
  dec k h c := (L.dec k.2 c.1 c.2).bind fun m =>
    if F₁ k.1 (hdr h.1 h.2, m) = c.1 then some m else none

/-- SIV over CTR (RFC 5297 §2.6, §2.7) on messages of at most `ℓ` blocks, with the header
`hdr n ad` built from the nonce and the associated data. -/
def sivOT (F₁ : K₁ → H × Msg B ℓ → N) (F₂ : K₂ → D → B) (ctr : N → ℕ → D)
    (hdr : Nn → AD → H) : OTAEAD (K₁ × K₂) (Nn × AD) (Msg B ℓ) (N × List B) :=
  sivOTL F₁ (ctrLayer F₂ ctr) hdr

/-- SIV decryption over a stream layer inverts SIV encryption. -/
theorem sivOTL_correct (F₁ : K₁ → H × M → N) (L : StreamLayer K₂ N M C) (hdr : Nn → AD → H) :
    ∀ k h m, (sivOTL F₁ L hdr).dec k h ((sivOTL F₁ L hdr).enc k h m) = some m := by
  intro k h m
  simp [sivOTL, L.dec_enc]

/-- SIV decryption inverts SIV encryption, in the form of `ctxt_adv_le`. -/
theorem sivOT_correct (F₁ : K₁ → H × Msg B ℓ → N) (F₂ : K₂ → D → B) (ctr : N → ℕ → D)
    (hdr : Nn → AD → H) :
    ∀ k h m, (sivOT F₁ F₂ ctr hdr).dec k h ((sivOT F₁ F₂ ctr hdr).enc k h m) = some m :=
  sivOTL_correct F₁ _ hdr

/-! ## The reduction -/

/-- The queries of the INT-CTXT game of `ctxtSEnc (sivOTL …)`, with one key. -/
abbrev SivQ (Nn AD M N C : Type) := IcQuery Unit Unit ((Nn × AD) × M) ((Nn × AD) × (N × C))

/-- The answers of the INT-CTXT game of `ctxtSEnc (sivOTL …)`. -/
abbrev SivA (Nn AD M N C : Type) := IcAns ((Nn × AD) × M) ((Nn × AD) × (N × C))

/-- The state of the INT-CTXT game of `ctxtSEnc (sivOTL …)`. -/
abbrev SivRec (Nn AD N C : Type) := IcRec Unit ((Nn × AD) × (N × C))

/-- The decryption count of a query: `1` for a decryption, `0` for an encryption. -/
def sivDecCost : SivQ Nn AD M N C → ℕ
  | .enc .. => 0
  | .dec .. => 1

section Red

variable [DecidableEq Nn] [DecidableEq AD] [DecidableEq C]

/-- One query of the reduction with the stream key `k₂`: an encryption asks the IV of
`(hdr n ad, m)`, logs and returns the ciphertext; a decryption decrypts the stream layer, asks
the IV of the point, accepts when it is the presented IV, and sets the flag at an accepted
unlogged ciphertext. -/
def sivCtxtImpl (L : StreamLayer K₂ N M C) (k₂ : K₂) (hdr : Nn → AD → H)
    (s : SivRec Nn AD N C) : SivQ Nn AD M N C →
      OracleAdv (H × M) N (SivA Nn AD M N C × SivRec Nn AD N C)
  | .enc i _ x => .query (hdr x.1.1 x.1.2, x.2) fun t =>
      .ret (.inl (x.1, (t, L.enc k₂ t x.2)), ((i, (x.1, (t, L.enc k₂ t x.2))) :: s.1, s.2))
  | .dec i c => match L.dec k₂ c.2.1 c.2.2 with
      | none => .ret (.inr none, s)
      | some m => .query (hdr c.1.1 c.1.2, m) fun t =>
          .ret (.inr (if t = c.2.1 then some (c.1, m) else none),
            (s.1, s.2 || (decide ((i, c) ∉ s.1) && decide (t = c.2.1))))

/-- The reduction from the INT-CTXT game of SIV over the stream layer `L` to the PRF games of
`F₁`: sample the stream key `k₂`, run `A` with its queries answered by `sivCtxtImpl`, and
return the flag. -/
noncomputable def sivCtxtPrfRedL [Fintype K₂] [Nonempty K₂] (L : StreamLayer K₂ N M C)
    (hdr : Nn → AD → H) (A : OracleAdv (SivQ Nn AD M N C) (SivA Nn AD M N C) Bool) :
    OracleAdv (H × M) N Bool :=
  .rand (PMF.uniformFintype K₂) fun k₂ =>
    (OracleAdv.simulate (sivCtxtImpl L k₂ hdr) A ([], false)).bind fun x => .ret x.2.2

/-- The reduction from the INT-CTXT game of SIV over CTR to the PRF games of `F₁`. -/
noncomputable def sivCtxtPrfRed [Fintype K₂] [Nonempty K₂] (F₂ : K₂ → D → B)
    (ctr : N → ℕ → D) (hdr : Nn → AD → H)
    (A : OracleAdv (SivQ Nn AD (Msg B ℓ) N (List B)) (SivA Nn AD (Msg B ℓ) N (List B)) Bool) :
    OracleAdv (H × Msg B ℓ) N Bool :=
  sivCtxtPrfRedL (ctrLayer F₂ ctr) hdr A

/-! ## The reduction against a keyed function -/

/-- One query of the reduction against the keyed function `G k` is one step of the INT-CTXT
oracle of SIV at the key `(k, k₂)`. -/
theorem simOracle_sivCtxtImpl {K' : Type} (G : K' → H × M → N) (L : StreamLayer K₂ N M C)
    (hdr : Nn → AD → H) (k : K') (k₂ : K₂) (s : SivRec Nn AD N C) (d : SivQ Nn AD M N C) :
    (icOracle (ctxtSEnc (sivOTL G L hdr)) (fun _ => (k, k₂)) (fun _ => ()) s d).map
        (Prod.map id fun s => (s, ())) =
      OracleAdv.simOracle (sivCtxtImpl L k₂ hdr) (keyedOracle G k) (s, ()) d := by
  cases d with
  | enc i j x =>
    simp [icOracle, icStep, OracleAdv.simOracle, sivCtxtImpl, ctxtSEnc, sivOTL, keyedOracle,
      PMF.pure_map]
  | dec i c =>
    simp only [icOracle, icStep, OracleAdv.simOracle, sivCtxtImpl, ctxtSEnc, sivOTL]
    cases h : L.dec k₂ c.2.1 c.2.2 <;> simp [keyedOracle, PMF.pure_map]
    split_ifs <;> simp_all

/-- The run of the reduction against `G k` returns the flag of the INT-CTXT game of SIV at the
keys `(k, k₂)` with `k₂` uniform. -/
theorem run_keyed_sivCtxtPrfRedL [Fintype K₂] [Nonempty K₂] {K' : Type} (G : K' → H × M → N)
    (L : StreamLayer K₂ N M C) (hdr : Nn → AD → H) (k : K')
    (A : OracleAdv (SivQ Nn AD M N C) (SivA Nn AD M N C) Bool) :
    (OracleAdv.run (keyedOracle G k) (sivCtxtPrfRedL L hdr A) ()).map Prod.fst =
      (PMF.uniformFintype K₂).bind fun k₂ =>
        (OracleAdv.run (icOracle (ctxtSEnc (sivOTL G L hdr)) (fun _ => (k, k₂))
          (fun _ => ())) A ([], false)).map fun x => x.2.2 := by
  unfold sivCtxtPrfRedL
  rw [OracleAdv.run_rand, PMF.map_bind]
  refine congrArg _ (funext fun k₂ => ?_)
  rw [OracleAdv.run_bind, OracleAdv.run_simulate, ← OracleAdv.run_map_state _ _
    (fun s => (s, ())) (simOracle_sivCtxtImpl G L hdr k k₂) A ([], false)]
  simp [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, PMF.pure_map]
  rfl

end Red

/-! ## The flag against a uniform function -/

section Uniform

variable [Fintype N] [Nonempty N]

/-- The function `f` with the values `s` and `v` exchanged at the point `p`. -/
def swapAt {X : Type} [DecidableEq X] (p : X) (s v : N) (f : X → N) : X → N :=
  Function.update f p (Equiv.swap s v (f p))

omit [Fintype N] [Nonempty N] in
/-- `swapAt p s v` is an involution. -/
theorem swapAt_swapAt {X : Type} [DecidableEq X] (p : X) (s v : N) (f : X → N) :
    swapAt p s v (swapAt p s v f) = f := by
  funext x
  by_cases hx : x = p
  · subst hx; simp [swapAt]
  · simp [swapAt, hx]

/-- For a weight on functions that does not depend on the value at `p`, the weight of the
functions whose value at `p` is `s` is `1/|N|` of the total weight. -/
theorem sum_mul_indicator_eq {X : Type} [Fintype X] [DecidableEq X] (g : (X → N) → ℝ≥0∞)
    (p : X) (hg : ∀ f v, g (Function.update f p v) = g f) (s : N) :
    ∑ f, g f * (if f p = s then 1 else 0) = (Fintype.card N : ℝ≥0∞)⁻¹ * ∑ f, g f := by
  have hv : ∀ v, ∑ f, g f * (if f p = v then 1 else 0) =
      ∑ f, g f * (if f p = s then 1 else 0) := by
    intro v
    let e : (X → N) ≃ (X → N) :=
      ⟨swapAt p s v, swapAt p s v, swapAt_swapAt p s v, swapAt_swapAt p s v⟩
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [e, Equiv.coe_fn_mk, swapAt, hg, Function.update_self]
    congr 1
    by_cases h1 : f p = s
    · simp [h1]
    · by_cases h2 : f p = v
      · simp only [h2, Equiv.swap_apply_right]
        grind
      · simp [h1, Equiv.swap_apply_of_ne_of_ne h1 h2, h2]
  have htot : ∑ f, g f = ∑ v : N, ∑ f, g f * (if f p = v then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.mul_sum]
    simp
  rw [htot, Finset.sum_congr rfl fun v _ => hv v, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

omit [Fintype N] [Nonempty N] in
/-- A SIV decryption succeeds exactly when the stream layer decrypts to a message whose IV is
the presented one. -/
theorem sivOTL_dec_isSome_iff (G : K₁ → H × M → N) (L : StreamLayer K₂ N M C)
    (hdr : Nn → AD → H) (k : K₁ × K₂) (h : Nn × AD) (c : N × C) :
    ((sivOTL G L hdr).dec k h c).isSome ↔
      ∃ m, L.dec k.2 c.1 c.2 = some m ∧ G k.1 (hdr h.1 h.2, m) = c.1 := by
  simp only [sivOTL]
  cases hm : L.dec k.2 c.1 c.2 with
  | none => simp
  | some m => by_cases hG : G k.1 (hdr h.1 h.2, m) = c.1 <;> simp [hG]

variable [Fintype H] [DecidableEq H] [Fintype M] [DecidableEq M]

/-- The SIV scheme keyed by a function `f : H × M → N` in place of `F₁ k₁`. -/
abbrev sivFn (L : StreamLayer K₂ N M C) (hdr : Nn → AD → H) :
    OTAEAD ((H × M → N) × K₂) (Nn × AD) M (N × C) :=
  sivOTL (fun (g : H × M → N) d => g d) L hdr

/-- Every logged ciphertext decrypts under `(f, k₂)`. -/
def ConsLog (L : StreamLayer K₂ N M C) (hdr : Nn → AD → H) (k₂ : K₂) (f : H × M → N)
    (lg : List (Unit × ((Nn × AD) × (N × C)))) : Prop :=
  ∀ e ∈ lg, ((sivFn L hdr).dec (f, k₂) e.2.1 e.2.2).isSome

open Classical in
/-- The indicator of `ConsLog`. -/
noncomputable def consLogInd (L : StreamLayer K₂ N M C) (hdr : Nn → AD → H) (k₂ : K₂)
    (f : H × M → N) (lg : List (Unit × ((Nn × AD) × (N × C)))) : ℝ≥0∞ :=
  if ConsLog L hdr k₂ f lg then 1 else 0

/-- The probability that the flag of the INT-CTXT game of SIV keyed by `(f, k₂)` is set at the
end of the run of `A` from the log `lg` and the flag cleared. -/
noncomputable def flagProb (L : StreamLayer K₂ N M C) (hdr : Nn → AD → H) (k₂ : K₂)
    (f : H × M → N) (A : OracleAdv (SivQ Nn AD M N C) (SivA Nn AD M N C) Bool)
    (lg : List (Unit × ((Nn × AD) × (N × C)))) : ℝ≥0∞ :=
  (OracleAdv.run (icOracle (ctxtSEnc (sivFn L hdr)) (fun _ => (f, k₂)) (fun _ => ())) A
    (lg, false)).toOuterMeasure {x | x.2.2 = true}

omit [Fintype N] [Nonempty N] [Fintype H] [Fintype M] [DecidableEq H] [DecidableEq M] in
open Classical in
/-- Logging the encryption of `m` with the IV `v` keeps the log consistent with `f` exactly
when `f` takes the value `v` at the point of `m`. -/
theorem consLogInd_cons_enc (L : StreamLayer K₂ N M C) (hdr : Nn → AD → H) (k₂ : K₂)
    (f : H × M → N) (lg : List (Unit × ((Nn × AD) × (N × C)))) (i : Unit) (h : Nn × AD)
    (v : N) (m : M) :
    consLogInd L hdr k₂ f ((i, (h, (v, L.enc k₂ v m))) :: lg) =
      if f (hdr h.1 h.2, m) = v then consLogInd L hdr k₂ f lg else 0 := by
  have hiff : ConsLog L hdr k₂ f ((i, (h, (v, L.enc k₂ v m))) :: lg) ↔
      f (hdr h.1 h.2, m) = v ∧ ConsLog L hdr k₂ f lg := by
    simp only [ConsLog, List.forall_mem_cons, sivOTL_dec_isSome_iff, L.dec_enc]
    simp
  unfold consLogInd
  rw [if_congr hiff rfl rfl]
  by_cases hv : f (hdr h.1 h.2, m) = v <;> simp [hv]

omit [Fintype N] [Nonempty N] [Fintype H] [Fintype M] in
/-- Updating `f` at a point that no logged ciphertext decrypts to keeps the consistency of the
log. -/
theorem consLogInd_update (L : StreamLayer K₂ N M C) (hdr : Nn → AD → H) (k₂ : K₂)
    (lg : List (Unit × ((Nn × AD) × (N × C)))) (p : H × M)
    (hp : ∀ e ∈ lg, ∀ m', L.dec k₂ e.2.2.1 e.2.2.2 = some m' → (hdr e.2.1.1 e.2.1.2, m') ≠ p)
    (f : H × M → N) (v : N) :
    consLogInd L hdr k₂ (Function.update f p v) lg = consLogInd L hdr k₂ f lg := by
  have hiff : ConsLog L hdr k₂ (Function.update f p v) lg ↔ ConsLog L hdr k₂ f lg := by
    refine forall₂_congr fun e he => ?_
    simp only [sivOTL_dec_isSome_iff]
    refine exists_congr fun m' => ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
    · rwa [Function.update_of_ne (hp e he m' h1)] at h2
    · rwa [Function.update_of_ne (hp e he m' h1)]
  unfold consLogInd
  grind

/-- One decryption: for an injective header map and a ciphertext `c` outside the log, the
weight of the functions consistent with the log under which `c` decrypts is at most `1/|N|` of
the weight of the functions consistent with the log. -/
theorem sum_consLogInd_dec_le (L : StreamLayer K₂ N M C) (hdr : Nn → AD → H) (k₂ : K₂)
    (hhdr : Function.Injective fun x : Nn × AD => hdr x.1 x.2)
    (lg : List (Unit × ((Nn × AD) × (N × C)))) (c : (Nn × AD) × (N × C)) (hc : ((), c) ∉ lg) :
    ∑ f, consLogInd L hdr k₂ f lg *
        (if ((sivFn L hdr).dec (f, k₂) c.1 c.2).isSome then 1 else 0) ≤
      (Fintype.card N : ℝ≥0∞)⁻¹ * ∑ f, consLogInd L hdr k₂ f lg := by
  obtain ⟨ch, cs, cC⟩ := c
  cases hm : L.dec k₂ cs cC with
  | none =>
    have h0 : ∀ f, ((sivFn L hdr).dec (f, k₂) ch (cs, cC)).isSome = false := by
      intro f
      simp [sivOTL, hm]
    simp [h0]
  | some m =>
    have hdec : ∀ f, ((sivFn L hdr).dec (f, k₂) ch (cs, cC)).isSome =
        decide (f (hdr ch.1 ch.2, m) = cs) := by
      intro f
      by_cases h : f (hdr ch.1 ch.2, m) = cs <;> simp [sivOTL, hm, h]
    simp only [hdec, decide_eq_true_eq]
    by_cases hfix : ∃ e ∈ lg, ∃ m', L.dec k₂ e.2.2.1 e.2.2.2 = some m' ∧
        (hdr e.2.1.1 e.2.1.2, m') = (hdr ch.1 ch.2, m)
    · obtain ⟨⟨⟨⟩, eh, et, eC⟩, he, m', hm', hpe⟩ := hfix
      obtain ⟨h1, rfl⟩ := Prod.mk.inj hpe
      obtain rfl : eh = ch := hhdr h1
      have hz : ∀ f,
          consLogInd L hdr k₂ f lg * (if f (hdr eh.1 eh.2, m') = cs then 1 else 0) = 0 := by
        intro f
        by_cases hcons : ConsLog L hdr k₂ f lg
        · by_cases hfp : f (hdr eh.1 eh.2, m') = cs
          · exfalso
            obtain ⟨m'', hm'', hf''⟩ := (sivOTL_dec_isSome_iff _ L hdr _ _ _).1 (hcons _ he)
            simp only at hm'' hf''
            rw [hm'] at hm''
            cases hm''
            obtain rfl : et = cs := hf''.symm.trans hfp
            have hC : eC = cC :=
              (L.enc_of_dec k₂ _ _ _ hm').symm.trans (L.enc_of_dec k₂ _ _ _ hm)
            subst hC
            exact hc he
          · simp [hfp]
        · simp [consLogInd, hcons]
      simp only [hz, Finset.sum_const_zero]
      positivity
    · simp only [not_exists, not_and] at hfix
      exact le_of_eq (sum_mul_indicator_eq _ _
        (fun f v => consLogInd_update L hdr k₂ lg _ (fun e he m' hm' => hfix e he m' hm') f v) _)

/-- The flag against a uniform function: for an injective header map and an adversary with
at most `q` decryption queries, the weight of the functions consistent with the log, times the
probability that the flag is set, is at most `q/|N|` of the weight of the functions consistent
with the log. -/
theorem sum_consLogInd_flagProb_le (L : StreamLayer K₂ N M C) (hdr : Nn → AD → H) (k₂ : K₂)
    (hhdr : Function.Injective fun x : Nn × AD => hdr x.1 x.2)
    (A : OracleAdv (SivQ Nn AD M N C) (SivA Nn AD M N C) Bool) (q : ℕ)
    (hA : A.IsQueryBoundBy sivDecCost q) (lg : List (Unit × ((Nn × AD) × (N × C)))) :
    ∑ f, consLogInd L hdr k₂ f lg * flagProb L hdr k₂ f A lg ≤
      q * (Fintype.card N : ℝ≥0∞)⁻¹ * ∑ f, consLogInd L hdr k₂ f lg := by
  induction A generalizing q lg with
  | ret a => simp [flagProb]
  | rand p k ih =>
    have h1 : ∀ f, flagProb L hdr k₂ f (.rand p k) lg =
        ∑' b, p b * flagProb L hdr k₂ f (k b) lg := by
      intro f
      simp only [flagProb, OracleAdv.run_rand, PMF.toOuterMeasure_bind_apply]
    calc ∑ f, consLogInd L hdr k₂ f lg * flagProb L hdr k₂ f (.rand p k) lg
        = ∑' b, p b * ∑ f, consLogInd L hdr k₂ f lg * flagProb L hdr k₂ f (k b) lg := by
          simp_rw [h1, ← ENNReal.tsum_mul_left, Finset.mul_sum]
          rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
          refine tsum_congr fun b => Finset.sum_congr rfl fun f _ => ?_
          ring
      _ ≤ ∑' b, p b * (q * (Fintype.card N : ℝ≥0∞)⁻¹ * ∑ f, consLogInd L hdr k₂ f lg) :=
          tsum_le_tsum fun b => by gcongr; exact ih b q (hA b) lg
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | query d k ih =>
    cases d with
    | enc i j x =>
      have hk : ∀ r, (k r).IsQueryBoundBy sivDecCost q := fun r => by
        simpa [sivDecCost] using hA.2 r
      have h1 : ∀ f, flagProb L hdr k₂ f (.query (.enc i j x) k) lg =
          flagProb L hdr k₂ f (k (.inl (x.1, (f (hdr x.1.1 x.1.2, x.2),
            L.enc k₂ (f (hdr x.1.1 x.1.2, x.2)) x.2))))
            ((i, (x.1, (f (hdr x.1.1 x.1.2, x.2), L.enc k₂ (f (hdr x.1.1 x.1.2, x.2)) x.2)))
              :: lg) := by
        intro f
        simp only [flagProb, OracleAdv.run_query, icOracle, icStep, PMF.pure_bind]
        rfl
      calc ∑ f, consLogInd L hdr k₂ f lg * flagProb L hdr k₂ f (.query (.enc i j x) k) lg
          = ∑ f, ∑ v, consLogInd L hdr k₂ f ((i, (x.1, (v, L.enc k₂ v x.2))) :: lg) *
              flagProb L hdr k₂ f (k (.inl (x.1, (v, L.enc k₂ v x.2))))
                ((i, (x.1, (v, L.enc k₂ v x.2))) :: lg) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [h1]
            simp_rw [consLogInd_cons_enc, ite_mul, zero_mul]
            simp
        _ = ∑ v, ∑ f, consLogInd L hdr k₂ f ((i, (x.1, (v, L.enc k₂ v x.2))) :: lg) *
              flagProb L hdr k₂ f (k (.inl (x.1, (v, L.enc k₂ v x.2))))
                ((i, (x.1, (v, L.enc k₂ v x.2))) :: lg) := Finset.sum_comm
        _ ≤ ∑ v, q * (Fintype.card N : ℝ≥0∞)⁻¹ *
              ∑ f, consLogInd L hdr k₂ f ((i, (x.1, (v, L.enc k₂ v x.2))) :: lg) :=
            Finset.sum_le_sum fun v _ => ih _ q (hk _) _
        _ = q * (Fintype.card N : ℝ≥0∞)⁻¹ * ∑ f, consLogInd L hdr k₂ f lg := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun f _ => ?_
            simp_rw [consLogInd_cons_enc]
            simp
    | dec i c =>
      classical
      cases i
      obtain ⟨hq1, hk⟩ := hA
      simp only [sivDecCost] at hq1 hk
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hk
      have hle1 : ∀ (P : PMF (Bool × SivRec Nn AD N C)) (s : Set _),
          P.toOuterMeasure s ≤ 1 := fun P s => by
        rw [PMF.toOuterMeasure_apply, ← P.tsum_coe]
        exact tsum_le_tsum fun x => Set.indicator_le_self _ _ x
      have hpt : ∀ f, consLogInd L hdr k₂ f lg * flagProb L hdr k₂ f (.query (.dec () c) k) lg ≤
          consLogInd L hdr k₂ f lg * (if ((), c) ∉ lg ∧
            ((sivFn L hdr).dec (f, k₂) c.1 c.2).isSome then 1 else 0) +
          consLogInd L hdr k₂ f lg * flagProb L hdr k₂ f (k (.inr (if ((), c) ∈ lg then
            (L.dec k₂ c.2.1 c.2.2).map (fun m => (c.1, m)) else none))) lg := by
        intro f
        by_cases hcons : ConsLog L hdr k₂ f lg
        swap
        · simp [consLogInd, hcons]
        have hrun : flagProb L hdr k₂ f (.query (.dec () c) k) lg =
            (OracleAdv.run (icOracle (ctxtSEnc (sivFn L hdr)) (fun _ => (f, k₂)) (fun _ => ()))
              (k (.inr (((sivFn L hdr).dec (f, k₂) c.1 c.2).map fun m => (c.1, m))))
              (lg, decide (((), c) ∉ lg) &&
                ((sivFn L hdr).dec (f, k₂) c.1 c.2).isSome)).toOuterMeasure
                {x | x.2.2 = true} := by
          simp only [flagProb, OracleAdv.run_query, icOracle, icStep, PMF.pure_bind,
            Bool.false_or]
          simp [ctxtSEnc]
        by_cases hnow : ((), c) ∉ lg ∧ ((sivFn L hdr).dec (f, k₂) c.1 c.2).isSome
        · rw [ite_eq_left hnow, mul_one]
          refine le_add_right ?_
          calc consLogInd L hdr k₂ f lg * flagProb L hdr k₂ f (.query (.dec () c) k) lg
              ≤ consLogInd L hdr k₂ f lg * 1 := by gcongr; rw [hrun]; exact hle1 _ _
            _ = _ := mul_one _
        · rw [ite_eq_right hnow, mul_zero, zero_add]
          have hflag : (decide (((), c) ∉ lg) &&
              ((sivFn L hdr).dec (f, k₂) c.1 c.2).isSome) = false := by
            simpa using hnow
          have hans : (((sivFn L hdr).dec (f, k₂) c.1 c.2).map fun m => (c.1, m)) =
              (if ((), c) ∈ lg then (L.dec k₂ c.2.1 c.2.2).map (fun m => (c.1, m))
                else none) := by
            by_cases hin : ((), c) ∈ lg
            · rw [ite_eq_left hin]
              obtain ⟨m, hm, hG⟩ := (sivOTL_dec_isSome_iff _ L hdr _ _ _).1 (hcons _ hin)
              simp only at hm hG
              simp [sivOTL, hm, hG]
            · rw [ite_eq_right hin]
              have hns : ((sivFn L hdr).dec (f, k₂) c.1 c.2).isSome = false := by
                simpa [hin] using hnow
              cases hd : (sivFn L hdr).dec (f, k₂) c.1 c.2 <;> simp_all
          rw [hrun, hflag, hans]
          rfl
      have hnowsum : ∑ f, consLogInd L hdr k₂ f lg * (if ((), c) ∉ lg ∧
            ((sivFn L hdr).dec (f, k₂) c.1 c.2).isSome then 1 else 0) ≤
          (Fintype.card N : ℝ≥0∞)⁻¹ * ∑ f, consLogInd L hdr k₂ f lg := by
        by_cases hin : ((), c) ∈ lg
        · simp [hin]
        · simpa [hin] using sum_consLogInd_dec_le L hdr k₂ hhdr lg c hin
      calc ∑ f, consLogInd L hdr k₂ f lg * flagProb L hdr k₂ f (.query (.dec () c) k) lg
          ≤ ∑ f, (consLogInd L hdr k₂ f lg * (if ((), c) ∉ lg ∧
              ((sivFn L hdr).dec (f, k₂) c.1 c.2).isSome then 1 else 0) +
            consLogInd L hdr k₂ f lg * flagProb L hdr k₂ f (k (.inr (if ((), c) ∈ lg then
              (L.dec k₂ c.2.1 c.2.2).map (fun m => (c.1, m)) else none))) lg) :=
            Finset.sum_le_sum fun f _ => hpt f
        _ ≤ (Fintype.card N : ℝ≥0∞)⁻¹ * ∑ f, consLogInd L hdr k₂ f lg +
              q' * (Fintype.card N : ℝ≥0∞)⁻¹ * ∑ f, consLogInd L hdr k₂ f lg := by
            rw [Finset.sum_add_distrib]
            exact add_le_add hnowsum (ih _ q' (hk _) lg)
        _ = ((q' + 1 : ℕ) : ℝ≥0∞) * (Fintype.card N : ℝ≥0∞)⁻¹ * ∑ f, consLogInd L hdr k₂ f lg := by
            push_cast
            ring

end Uniform

/-! ## The bounds -/

section Bounds

variable [Fintype N] [Nonempty N] [Finite H] [DecidableEq H] [Finite M] [DecidableEq M]
  [DecidableEq Nn] [DecidableEq AD] [DecidableEq C]

omit [Fintype N] [Nonempty N] [Finite H] [DecidableEq H] [Finite M] [DecidableEq M] in
/-- The INT-CTXT advantage of SIV keyed by `F₁` is the probability of `true` of the real PRF
game of `F₁` against the reduction. -/
theorem intCtxt_sivOTL_eq [Fintype K₁] [Nonempty K₁] [Fintype K₂] [Nonempty K₂]
    (F₁ : K₁ → H × M → N) (L : StreamLayer K₂ N M C) (hdr : Nn → AD → H)
    (A : OracleAdv (SivQ Nn AD M N C) (SivA Nn AD M N C) Bool) :
    IntCtxt_Advantage (ctxtSEnc (sivOTL F₁ L hdr)) A =
      prTrue (realGame F₁ (sivCtxtPrfRedL L hdr A)) Heap.empty := by
  have hρ : PMF.uniformFintype (Unit → Unit) = PMF.pure (fun _ => ()) := by
    ext f
    simp [PMF.uniformFintype_apply, PMF.pure_apply, Subsingleton.elim f (fun _ => ())]
  have hκ : PMF.uniformFintype (Unit → K₁ × K₂) =
      (PMF.uniformFintype (K₁ × K₂)).map (fun k _ => k) :=
    (PMF.uniformFintype_map_equiv (Equiv.funUnique Unit (K₁ × K₂)).symm).symm
  unfold IntCtxt_Advantage realGame
  rw [prTrue_liftPMF, hκ, hρ, PMF.uniform_prod_eq_bind]
  simp_rw [run_keyed_sivCtxtPrfRedL]
  simp only [PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-- Against a uniform function, the reduction returns `true` with probability at most
`qd / |N|`. -/
theorem rfGame_sivCtxtPrfRedL_le [Fintype K₂] [Nonempty K₂] (L : StreamLayer K₂ N M C)
    (hdr : Nn → AD → H) (hhdr : Function.Injective fun x : Nn × AD => hdr x.1 x.2)
    (A : OracleAdv (SivQ Nn AD M N C) (SivA Nn AD M N C) Bool) (qd : ℕ)
    (hA : A.IsQueryBoundBy sivDecCost qd) :
    prTrue (rfGame (sivCtxtPrfRedL L hdr A)) Heap.empty ≤
      qd * (Fintype.card N : ℝ≥0∞)⁻¹ := by
  have := Fintype.ofFinite H
  have := Fintype.ofFinite M
  have hcore : ∀ k₂, ∑ f : H × M → N,
      ((OracleAdv.run (icOracle (ctxtSEnc (sivFn L hdr)) (fun _ => (f, k₂)) (fun _ => ())) A
        ([], false)).map fun x => x.2.2) true ≤
        qd * (Fintype.card N : ℝ≥0∞)⁻¹ * Fintype.card (H × M → N) := by
    intro k₂
    have h := sum_consLogInd_flagProb_le L hdr k₂ hhdr A qd hA []
    have hc : ∀ f, consLogInd L hdr k₂ f [] = 1 := fun f => by simp [consLogInd, ConsLog]
    simp only [hc, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    refine (Finset.sum_congr rfl fun f _ => ?_).trans_le h
    rw [flagProb, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  have hf : ∀ k₂, ∑' f : H × M → N, PMF.uniformFintype (H × M → N) f *
      ((OracleAdv.run (icOracle (ctxtSEnc (sivFn L hdr)) (fun _ => (f, k₂)) (fun _ => ())) A
        ([], false)).map fun x => x.2.2) true ≤ qd * (Fintype.card N : ℝ≥0∞)⁻¹ := by
    intro k₂
    simp only [PMF.uniformFintype_apply, tsum_fintype, ← Finset.mul_sum]
    calc (Fintype.card (H × M → N) : ℝ≥0∞)⁻¹ * ∑ f : H × M → N,
          ((OracleAdv.run (icOracle (ctxtSEnc (sivFn L hdr)) (fun _ => (f, k₂))
            (fun _ => ())) A ([], false)).map fun x => x.2.2) true
        ≤ (Fintype.card (H × M → N) : ℝ≥0∞)⁻¹ *
            (qd * (Fintype.card N : ℝ≥0∞)⁻¹ * Fintype.card (H × M → N)) := by
          gcongr
          exact hcore k₂
      _ = qd * (Fintype.card N : ℝ≥0∞)⁻¹ := by
          rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
  rw [← realGame_apply_eq_rfGame, realGame, prTrue_liftPMF]
  simp_rw [run_keyed_sivCtxtPrfRedL]
  rw [PMF.bind_apply]
  simp_rw [PMF.bind_apply]
  calc ∑' f : H × M → N, PMF.uniformFintype (H × M → N) f * ∑' k₂, PMF.uniformFintype K₂ k₂ *
        ((OracleAdv.run (icOracle (ctxtSEnc (sivFn L hdr)) (fun _ => (f, k₂)) (fun _ => ())) A
          ([], false)).map fun x => x.2.2) true
      = ∑' k₂, PMF.uniformFintype K₂ k₂ * ∑' f : H × M → N, PMF.uniformFintype (H × M → N) f *
        ((OracleAdv.run (icOracle (ctxtSEnc (sivFn L hdr)) (fun _ => (f, k₂)) (fun _ => ())) A
          ([], false)).map fun x => x.2.2) true := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        refine tsum_congr fun k₂ => tsum_congr fun f => ?_
        ring
    _ ≤ ∑' k₂, PMF.uniformFintype K₂ k₂ * (qd * (Fintype.card N : ℝ≥0∞)⁻¹) :=
        tsum_le_tsum fun k₂ => by gcongr; exact hf k₂
    _ = qd * (Fintype.card N : ℝ≥0∞)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- INT-CTXT of SIV over a stream layer: for an injective header map and an adversary `A`
with at most `qd` decryption queries, the INT-CTXT advantage of `ctxtSEnc (sivOTL F₁ L hdr)` is
at most the PRF advantage of `F₁` against `sivCtxtPrfRedL L hdr A` plus `qd / |N|`. -/
theorem siv_intctxt_bound_layer [Fintype K₁] [Nonempty K₁] [Fintype K₂] [Nonempty K₂]
    (F₁ : K₁ → H × M → N) (L : StreamLayer K₂ N M C) (hdr : Nn → AD → H)
    (hhdr : Function.Injective fun x : Nn × AD => hdr x.1 x.2)
    (A : OracleAdv (SivQ Nn AD M N C) (SivA Nn AD M N C) Bool) (qd : ℕ)
    (hA : A.IsQueryBoundBy sivDecCost qd) :
    IntCtxt_Advantage (ctxtSEnc (sivOTL F₁ L hdr)) A ≤
      PRF_q_Advantage F₁ (sivCtxtPrfRedL L hdr A) + (qd : ℝ≥0∞) / Fintype.card N := by
  rw [intCtxt_sivOTL_eq, PRF_q_Advantage, div_eq_mul_inv]
  exact le_tsub_add.trans (add_le_add le_sup_left (rfGame_sivCtxtPrfRedL_le L hdr hhdr A qd hA))

end Bounds

/-- INT-CTXT of SIV: for an injective header map and an adversary `A` with at most `qd`
decryption queries, the INT-CTXT advantage of `ctxtSEnc (sivOT F₁ F₂ ctr hdr)` is at most the
PRF advantage of `F₁` against `sivCtxtPrfRed F₂ ctr hdr A` plus `qd / |N|`. -/
theorem siv_intctxt_bound [Fintype N] [Nonempty N] [Finite H] [DecidableEq H]
    [Finite (Msg B ℓ)] [DecidableEq Nn] [DecidableEq AD]
    [Fintype K₁] [Nonempty K₁] [Fintype K₂] [Nonempty K₂]
    (F₁ : K₁ → H × Msg B ℓ → N) (F₂ : K₂ → D → B) (ctr : N → ℕ → D) (hdr : Nn → AD → H)
    (hhdr : Function.Injective fun x : Nn × AD => hdr x.1 x.2)
    (A : OracleAdv (SivQ Nn AD (Msg B ℓ) N (List B)) (SivA Nn AD (Msg B ℓ) N (List B)) Bool)
    (qd : ℕ) (hA : A.IsQueryBoundBy sivDecCost qd) :
    IntCtxt_Advantage (ctxtSEnc (sivOT F₁ F₂ ctr hdr)) A ≤
      PRF_q_Advantage F₁ (sivCtxtPrfRed F₂ ctr hdr A) + (qd : ℝ≥0∞) / Fintype.card N :=
  siv_intctxt_bound_layer F₁ (ctrLayer F₂ ctr) hdr hhdr A qd hA

/-! ## Truncation at the octet

RFC 5297 §2.6 encrypts a plaintext of any octet length with the leftmost octets of the CTR
keystream. Over words `O` of one octet, this is `sivOT` over the octet keystream `ctrOctets`:
CTR over the counter `(s, i)` of octet `i`, whose value is octet `i mod w` of the block
`F₂ k (ctr s (i / w))`. The ciphertext has as many octets as the plaintext. -/

/-- The octet keystream of CTR: octet `p.2` of the concatenation of the blocks
`F₂ k (ctr p.1 j)`, each split into `w` octets by `toOct`. -/
def ctrOctets {O : Type} [Inhabited O] (F₂ : K₂ → D → B) (ctr : N → ℕ → D) (toOct : B → List O)
    (w : ℕ) (k : K₂) (p : N × ℕ) : O :=
  (toOct (F₂ k (ctr p.1 (p.2 / w)))).getD (p.2 % w) default

/-- SIV over CTR truncated at the octet, on plaintexts of at most `ℓ` octets. -/
def sivOctet {O : Type} [CryptoWord O] (F₁ : K₁ → H × Msg O ℓ → N) (F₂ : K₂ → D → B)
    (ctr : N → ℕ → D) (toOct : B → List O) (w : ℕ) (hdr : Nn → AD → H) :
    OTAEAD (K₁ × K₂) (Nn × AD) (Msg O ℓ) (N × List O) :=
  sivOT F₁ (ctrOctets F₂ ctr toOct w) (fun s i => (s, i)) hdr

omit [CryptoWord B] in
/-- INT-CTXT of SIV truncated at the octet: `siv_intctxt_bound` at the octet keystream. -/
theorem siv_octet_intctxt_bound {O : Type} [CryptoWord O] [Fintype N] [Nonempty N] [Finite H]
    [DecidableEq H] [Finite (Msg O ℓ)] [DecidableEq Nn] [DecidableEq AD]
    [Fintype K₁] [Nonempty K₁] [Fintype K₂] [Nonempty K₂]
    (F₁ : K₁ → H × Msg O ℓ → N) (F₂ : K₂ → D → B) (ctr : N → ℕ → D) (toOct : B → List O)
    (w : ℕ) (hdr : Nn → AD → H) (hhdr : Function.Injective fun x : Nn × AD => hdr x.1 x.2)
    (A : OracleAdv (SivQ Nn AD (Msg O ℓ) N (List O)) (SivA Nn AD (Msg O ℓ) N (List O)) Bool)
    (qd : ℕ) (hA : A.IsQueryBoundBy sivDecCost qd) :
    IntCtxt_Advantage (ctxtSEnc (sivOctet F₁ F₂ ctr toOct w hdr)) A ≤
      PRF_q_Advantage F₁ (sivCtxtPrfRed (ctrOctets F₂ ctr toOct w) (fun s i => (s, i)) hdr A) +
        (qd : ℝ≥0∞) / Fintype.card N :=
  siv_intctxt_bound F₁ _ _ hdr hhdr A qd hA

/-! ## S2V over a vector of strings -/

/-- The block string `S` with `d` combined into its last block (`xorend` of RFC 5297 §2.4 on
whole blocks). -/
def xorEnd (S : List B) (d : B) : List B :=
  match S.reverse with
  | [] => []
  | b :: bs => (CryptoWord.wxor b d :: bs).reverse

/-- S2V (RFC 5297 §2.4) over a vector of block strings, with the pseudorandom function `prf`, the
doubling `dbl`, the blocks `zero` and `one`, and the padded empty string `padEmpty`. The empty
vector gives `prf k [one]`. Otherwise `D` starts at `prf k [zero]` and becomes
`dbl D ⊕ prf k Sᵢ` for each string but the last; the result is `prf k T`, with `T` the last
string with `D` combined into its last block, or `dbl D ⊕ padEmpty` when the last string is
empty. -/
def s2vVec {K : Type} (prf : K → List B → B) (dbl : B → B) (zero one padEmpty : B) (k : K) :
    List (List B) → B
  | [] => prf k [one]
  | s :: ss =>
    let d := (s :: ss).dropLast.foldl (fun d t => CryptoWord.wxor (dbl d) (prf k t)) (prf k [zero])
    match (s :: ss).getLast? with
    | some [] => prf k [CryptoWord.wxor (dbl d) padEmpty]
    | some sn => prf k (xorEnd sn d)
    | none => prf k [CryptoWord.wxor (dbl d) padEmpty]

/-- The synthetic IV of SIV from S2V: the header strings followed by the plaintext blocks. -/
def s2vIV {K : Type} (prf : K → List B → B) (dbl : B → B) (zero one padEmpty : B) (k : K)
    (x : List (List B) × Msg B ℓ) : B :=
  s2vVec prf dbl zero one padEmpty k (x.1 ++ [x.2.1])

end CatCrypt.Crypto.Constructions.SIV

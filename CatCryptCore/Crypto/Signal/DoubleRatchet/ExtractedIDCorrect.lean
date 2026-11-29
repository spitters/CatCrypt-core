/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Signal.DoubleRatchet.ExtractedStore
import HaxLean.FoldRange

/-!
# Immediate decryption of the extracted double ratchet across epochs

Two parties, initialised by `ratchet_init_alice` and `ratchet_init_bob`, exchange messages by
`ratchet_encrypt` and `ratchet_decrypt` over any finite number of epochs. `immediate_decryption`
states that every honest run of each party (`PRun`) returns the honest messages at the sends and
their encoded plaintexts at the receipts, which come in any order within `MAX_SKIP` and
`MAX_STORED`. The hypotheses on the parameters are the equations `DrHom` of the primitives, the
round trip `encH (decH h) = h` at the honest headers `h`, the correctness of the AEAD `D` after
the plaintext encoding `encPt`, and 32-byte public ratchet keys that are pairwise distinct at
the indices up to a bound on the epochs of the runs.

The message numbers and the counters are unbounded integers in the theorems and of type `u32` in
the crate.

## Within the first epoch

Alice is initialised by `ratchet_init_alice` from the encoded root key `encR rk`, Bob's public
key `encG (g ^ decE xb)` and her key pair `(encSk xa, encG (g ^ decE xa))`; Bob is initialised
by `ratchet_init_bob` from the same root key and his key pair. Alice sends the plaintexts
`ms 0, …, ms (N - 1)` by `ratchet_encrypt` in her first sending chain, and Bob receives them by
`ratchet_decrypt` in the order of a delivery schedule `sched : List ℕ` of positions. Under the
equations `DrHom`, the round trip at the headers of this chain and the correctness of `D` after
`encPt`, every delivered message decrypts to its encoded plaintext
(`immediate_decryption_epoch`), provided the schedule satisfies `SchedOK`: each position is sent
and delivered at most once, a delivery ahead of the receiving counter skips at most `MAX_SKIP`
positions, and after it at most `MAX_STORED` keys are pending in the store of skipped keys.

The receiver's invariant `EpochInv` describes Bob's state after the deliveries `pre`: the remote
ratchet key is Alice's public key, the receiving chain stands at the position `nextPos pre`,
and the store holds the encoded keys `chainKey F σ j` of the positions `j < nextPos pre` not yet
delivered (`pendingPos pre`). A delivery either finds its key in the store
(`receive_key_stored`) or steps the chain past the skipped positions (`receive_key_ahead`).

## Main definitions

* `sendRun`, `recvRun` — a sequence of `ratchet_encrypt` and of `ratchet_decrypt` calls
* `nextPos`, `pendingPos`, `SchedOK` — the delivery schedule and its two bounds
* `EpochInv` — the receiver's state within one epoch
* `PRun` — an honest run of one party across epochs

## Main results

* `eq32_self`, `eq32_iff` — `eq32` is reflexive and decides equality of 32-byte arrays
* `skip_message_keys_some`, `skip_message_keys_some_key` — skipping succeeds when the store
  has room
* `receive_key_new_epoch`, `receive_key_closed` — the first receipt of a new epoch, which
  keeps the pending keys of the old chain in the store (`EpochInvO`), and the receipt of such a
  stored key
* `receive_key_first`, `receive_key_stored`, `receive_key_ahead` — the three kinds of receipt
* `immediate_decryption_epoch` — every delivered message of the first epoch decrypts to its
  plaintext
* `immediate_decryption` — the honest runs of both parties across epochs return the honest
  messages and their plaintexts

## Across epochs

The epoch keys `y : ℕ → Sk` give the responder's initial key `y 0`, the initiator's `y 1`, and
the key `y (e + 2)` that the receiver of the epoch `e` takes at its first receipt of `e`. The
root chain `rootKey` and the message chains `epochChain` are computed from the Diffie–Hellman
elements of consecutive epoch keys. `RecvInv` is the receiving state with its sending part, and
`PartyInv` relates the state of a party to its bookkeeping `Book` and to these chains. The
agreement of the two parties on the chains is internal to the proof: the conclusion of
`immediate_decryption` is about the outputs of the two runs.

`PRun` is an honest run of one party (sends, and receipts in any order within `MAX_SKIP` and
`MAX_STORED`). It is a predicate of that party alone: a received message is the honest message
`honestMsg` of its epoch and position, and the run of the peer is not required to have sent that
position. A step of a run advances the epochs of the party by at most two, so a run `io` from an
initial state uses the ratchet keys `ratchetPk e` with `e ≤ 2 * io.length + 2` only, and
`immediate_decryption` requires these keys to be distinct for both runs.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedIDCorrect

open CatCrypt.Crypto CatCrypt.Crypto.Messaging CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedCorrespondence
open CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedStore
open CatCryptCore.Examples.CyclicGroupDDH
open Doubleratchet

noncomputable section

/-! ## `eq32` -/

/-- `eq32` is reflexive. -/
theorem eq32_self (a : Array Int) : eq32 a a = true := by
  have hf : Hax.foldRange 0 32 (0 : Int) (fun i acc =>
      Hax.bitor_w 8 acc (Hax.bitxor_w 8 (Hax.index a i) (Hax.index a i))) = 0 := by
    refine Hax.foldRange_induct (P := fun _ acc => acc = 0) (by decide) rfl ?_
    rintro i acc - - rfl
    simp [Hax.bitor_w, Hax.bitxor_w]
  simp only [eq32, hf, Hax.beq, beq_self_eq_true]

/-- A 32-byte array: 32 entries, each in `[0, 256)`. -/
def Bytes32 (a : Array Int) : Prop :=
  a.size = 32 ∧ ∀ (i : ℕ) (h : i < a.size), 0 ≤ a[i] ∧ a[i] < 256

/-- The entry of a 32-byte array at an index `0 ≤ i < 32` is a byte. -/
theorem Bytes32.index_mem {a : Array Int} (ha : Bytes32 a) {i : Int} (h0 : 0 ≤ i)
    (h32 : i < 32) : 0 ≤ Hax.index a i ∧ Hax.index a i < 256 := by
  have hs : i.toNat < a.size := by rw [ha.1]; omega
  rw [Hax.index_eq_getElem hs]
  exact ha.2 _ hs

/-- **`eq32` decides equality of 32-byte arrays.** -/
theorem eq32_iff {a b : Array Int} (ha : Bytes32 a) (hb : Bytes32 b) :
    eq32 a b = true ↔ a = b := by
  have hf : ∀ acc, Hax.foldRange 0 32 (0 : Int) (fun i acc =>
      Hax.bitor_w 8 acc (Hax.bitxor_w 8 (Hax.index a i) (Hax.index b i))) = acc →
      (0 ≤ acc ∧ acc < 256 ∧
        (acc = 0 ↔ ∀ j : ℕ, (j : Int) < 32 → Hax.index a (j : Int) = Hax.index b (j : Int))) := by
    rintro acc rfl
    refine Hax.foldRange_induct (lo := 0) (hi := 32) (P := fun i acc => 0 ≤ acc ∧ acc < 256 ∧
        (acc = 0 ↔ ∀ j : ℕ, (j : Int) < i → Hax.index a (j : Int) = Hax.index b (j : Int)))
      (by decide) ⟨le_rfl, by decide, by simp⟩ ?_
    rintro i acc hi0 hi32 ⟨h0, h256, hiff⟩
    have hai := ha.index_mem hi0 hi32
    have hbi := hb.index_mem hi0 hi32
    have hstep : (∀ j : ℕ, (j : Int) < i + 1 → Hax.index a (j : Int) = Hax.index b (j : Int)) ↔
        (∀ j : ℕ, (j : Int) < i → Hax.index a (j : Int) = Hax.index b (j : Int)) ∧
          Hax.index a i = Hax.index b i := by
      constructor
      · intro h
        refine ⟨fun j hj => h j (by omega), ?_⟩
        have := h i.toNat (by omega)
        rwa [Int.toNat_of_nonneg hi0] at this
      · rintro ⟨h, hi⟩ j hj
        by_cases hji : (j : Int) < i
        · exact h j hji
        · rw [show (j : Int) = i by omega]
          exact hi
    rw [hstep, ← hiff]
    generalize Hax.index a i = A at hai ⊢
    generalize Hax.index b i = B at hbi ⊢
    lift A to ℕ using hai.1
    lift B to ℕ using hbi.1
    lift acc to ℕ using h0
    have hA : A < 256 := by exact_mod_cast hai.2
    have hB : B < 256 := by exact_mod_cast hbi.2
    have hC : acc < 256 := by exact_mod_cast h256
    have hz : A ^^^ B < 2 ^ 8 := Nat.xor_lt_two_pow (by simpa using hA) (by simpa using hB)
    have hor : acc ||| (A ^^^ B) < 2 ^ 8 := Nat.or_lt_two_pow (by simpa using hC) hz
    simp only [Hax.bitor_w, Hax.bitxor_w, Int.toNat_natCast, Nat.mod_eq_of_lt hA,
      Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt hC, Nat.mod_eq_of_lt (show A ^^^ B < 256 from hz),
      Nat.cast_nonneg, true_and, Nat.cast_inj, Nat.cast_eq_zero]
    refine ⟨by exact_mod_cast hor, ?_⟩
    rw [Nat.or_eq_zero_iff]
    refine and_congr_right fun _ => ⟨fun hx => ?_, fun hx => by rw [hx, Nat.xor_self]⟩
    have := congrArg (A ^^^ ·) hx
    simpa [← Nat.xor_assoc] using this.symm
  have hsame : (∀ j : ℕ, (j : Int) < 32 → Hax.index a (j : Int) = Hax.index b (j : Int)) ↔
      a = b := by
    constructor
    · intro h
      refine Array.ext (by rw [ha.1, hb.1]) fun j hja hjb => ?_
      have := h j (by rw [ha.1] at hja; omega)
      rw [Hax.index_eq_getElem (by simpa using hja), Hax.index_eq_getElem (by simpa using hjb)]
        at this
      simpa using this
    · rintro rfl j _
      rfl
  obtain ⟨-, -, hiff⟩ := hf _ rfl
  simp only [eq32, Hax.beq, beq_iff_eq]
  rw [hiff, hsame]

/-! ## The store with room -/

/-- `SlotsInj` depends only on the four store arrays. -/
theorem slotsInj_of_store {s t : RatchetState_T} (h₁ : «.sk_used» s = «.sk_used» t)
    (h₂ : «.sk_dh» s = «.sk_dh» t) (h₃ : «.sk_n» s = «.sk_n» t) (h₄ : «.sk_mk» s = «.sk_mk» t)
    (h : SlotsInj s) : SlotsInj t := by
  unfold SlotsInj slotAt at *
  rw [← h₁, ← h₂, ← h₃, ← h₄]
  exact h

/-- A store whose 32 slots are all occupied by distinct triples holds 32 triples. -/
theorem card_storeOf_of_full (s : RatchetState_T) (hinj : SlotsInj s)
    (hall : ∀ j : ℕ, j < 32 → Hax.index («.sk_used» s) (j : Int) = true) :
    (storeOf s).card = 32 := by
  unfold storeOf
  rw [Finset.filter_true_of_mem (fun j hj => hall j (Finset.mem_range.mp hj)),
    Finset.card_image_of_injOn]
  · simp
  · intro j hj k hk hjk
    have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    have hk' := Finset.mem_range.mp (Finset.mem_coe.mp hk)
    exact hinj j k hj' hk' (hall j hj') (hall k hk') hjk

/-- Inserting a triple that is not in the store keeps the slots distinct. -/
theorem slotsInj_store_insert (sk pk rk : Array Int) (dhr cks ckr : Option (Array Int))
    (ns nr pn : Int) (u : Array Bool) (sd : Array (Array Int)) (sn : Array Int)
    (sm : Array (Array Int)) (hu : u.size = 32) (hd : sd.size = 32) (hn : sn.size = 32)
    (hm : sm.size = 32) (d : Array Int) (n : Int) (mk : Array Int) (t : RatchetState_T)
    (hinj : SlotsInj (sk, pk, dhr, rk, cks, ckr, ns, nr, pn, u, sd, sn, sm))
    (hnew : (d, n, mk) ∉ storeOf (sk, pk, dhr, rk, cks, ckr, ns, nr, pn, u, sd, sn, sm))
    (h : store_insert (sk, pk, dhr, rk, cks, ckr, ns, nr, pn, u, sd, sn, sm) d n mk = some t) :
    SlotsInj t := by
  rcases store_insert_spec sk pk rk dhr cks ckr ns nr pn u sd sn sm d n mk with
    ⟨hnone, _⟩ | ⟨i, hi, hfree, _, hsome⟩
  · rw [hnone] at h
    exact absurd h (by simp)
  · rw [hsome, Option.some.injEq] at h
    subst h
    rw [mem_storeOf] at hnew
    unfold SlotsInj at hinj ⊢
    simp only [slotAt, «.sk_used», «.sk_dh», «.sk_n», «.sk_mk»] at hinj hnew ⊢
    intro j k hj hk hju hku hjk
    by_cases hji : j = i <;> by_cases hki : k = i
    · grind
    · subst hji
      exact absurd ⟨k, hk, by grind, by grind⟩ hnew
    · subst hki
      exact absurd ⟨j, hj, by grind, by grind⟩ hnew
    · exact hinj j k hj hk (by grind) (by grind) (by grind)

/-- `store_insert` refuses only a store whose 32 slots are all occupied. -/
theorem store_insert_none_full (sk pk rk : Array Int) (dhr cks ckr : Option (Array Int))
    (ns nr pn : Int) (u : Array Bool) (sd : Array (Array Int)) (sn : Array Int)
    (sm : Array (Array Int)) (d : Array Int) (n : Int) (mk : Array Int)
    (h : store_insert (sk, pk, dhr, rk, cks, ckr, ns, nr, pn, u, sd, sn, sm) d n mk = none) :
    ∀ j : ℕ, j < 32 →
      Hax.index («.sk_used» (sk, pk, dhr, rk, cks, ckr, ns, nr, pn, u, sd, sn, sm)) (j : Int) =
        true := by
  rcases store_insert_spec sk pk rk dhr cks ckr ns nr pn u sd sn sm d n mk with
    ⟨-, hall⟩ | ⟨i, -, -, -, hsome⟩
  · exact hall
  · rw [hsome] at h
    exact absurd h (by simp)

section Skip

variable {Dp : Type} [Inhabited Dp] [DoubleRatchetDeps Dp]

/-- The invariant of the loop of `skip_message_keys` for the success of the insertions: the
loop has not failed, the state keeps the components other than `ckr`, `nr` and the store,
`nr` has advanced by `min i m`, the slots are distinct, the store has grown by at most
`min i m` triples and holds message numbers below `nr` only. -/
def SkipOkInv (sk pk rk : Array Int) (dhr cks : Option (Array Int)) (ns nr pn : Int)
    (c₀ m : ℕ) (i : Int) (acc : RatchetState_T × Array Int × Bool) : Prop :=
  acc.2.2 = true ∧ ∃ (ckr' : Option (Array Int)) (u' : Array Bool) (sd' : Array (Array Int))
    (sn' : Array Int) (sm' : Array (Array Int)),
    acc.1 = (sk, pk, dhr, rk, cks, ckr', ns, nr + ((min i.toNat m : ℕ) : Int), pn, u', sd',
      sn', sm') ∧
    u'.size = 32 ∧ sd'.size = 32 ∧ sn'.size = 32 ∧ sm'.size = 32 ∧ SlotsInj acc.1 ∧
    (storeOf acc.1).card ≤ c₀ + min i.toNat m ∧
    ∀ e ∈ storeOf acc.1, e.2.1 < nr + ((min i.toNat m : ℕ) : Int)

/-- **Skipping succeeds when the store has room.** At a state with a receiving chain key whose
store has distinct slots and message numbers below `nr` only, `skip_message_keys` to a target
`untl` at most `MAX_SKIP` beyond `nr` succeeds when the store has room for the
`(untl - nr).toNat` skipped keys; the result has distinct slots. -/
theorem skip_message_keys_some (sk pk rk : Array Int) (dhr cks : Option (Array Int))
    (ck₀ : Array Int) (ns nr pn : Int) (u : Array Bool) (sd : Array (Array Int))
    (sn : Array Int) (sm : Array (Array Int)) (hu : u.size = 32) (hd : sd.size = 32)
    (hn : sn.size = 32) (hm : sm.size = 32)
    (hinj : SlotsInj (sk, pk, dhr, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm))
    (hlt : ∀ e ∈ storeOf (sk, pk, dhr, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm),
      e.2.1 < nr)
    (untl : Int) (hb : untl - nr ≤ 16)
    (hcap : (storeOf (sk, pk, dhr, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm)).card +
      (untl - nr).toNat ≤ 32) :
    ∃ s', skip_message_keys (D := Dp) (sk, pk, dhr, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm)
      untl = some s' ∧ SlotsInj s' := by
  have hg : Hax.band (Hax.gt untl
      («.nr» (sk, pk, dhr, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm)))
      (Hax.gt (Hax.sub untl
        («.nr» (sk, pk, dhr, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm))) MAX_SKIP) =
      false := by
    simp only [Hax.band, Hax.gt, Hax.sub, MAX_SKIP, «.nr», Bool.and_eq_false_iff]
    grind
  unfold skip_message_keys
  rw [hg]
  simp only [Bool.false_eq_true, ite_false, «.nr», «.ckr», «.dhr»]
  clear hg
  set c₀ := (storeOf (sk, pk, dhr, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm)).card with hc₀
  set m := (untl - nr).toNat with hm₀
  suffices key : ∀ f : Int → RatchetState_T × Array Int × Bool →
      RatchetState_T × Array Int × Bool,
      (∀ i acc, 0 ≤ i → i < MAX_SKIP → SkipOkInv sk pk rk dhr cks ns nr pn c₀ m i acc →
        SkipOkInv sk pk rk dhr cks ns nr pn c₀ m (i + 1) (f i acc)) →
      ∃ s', (if (Hax.foldRange 0 MAX_SKIP
          ((sk, pk, dhr, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm), ck₀, true) f).2.2 = true
          then some (Hax.foldRange 0 MAX_SKIP
            ((sk, pk, dhr, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm), ck₀, true) f).1
          else none) = some s' ∧ SlotsInj s' by
    refine key _ ?_
    rintro i ⟨st, ck, ok⟩ hi0 hi16 ⟨hok, ckr', u', sd', sn', sm', rfl, h1, h2, h3, h4, hinj',
      hcard, hlt'⟩
    simp only at hok
    subst hok
    simp only [Hax.band, Hax.lt, Bool.true_and, decide_eq_true_eq]
    by_cases hlt2 : nr + ((min i.toNat m : ℕ) : Int) < untl
    · simp only [hlt2, ↓reduceIte]
      have hk1 : min (i + 1).toNat m = min i.toNat m + 1 := by omega
      split
      · rename_i st1 hins
        have hnew : ∀ x : Array Int, (x, nr + ((min i.toNat m : ℕ) : Int),
            (kdf_ck (D := Dp) ck).2) ∉ storeOf (sk, pk, dhr, rk, cks, ckr', ns,
              nr + ((min i.toNat m : ℕ) : Int), pn, u', sd', sn', sm') := by
          intro x hmem
          have := hlt' _ hmem
          simp at this
        have hinj1 := slotsInj_store_insert sk pk rk dhr cks ckr' ns _ pn u' sd' sn' sm' h1 h2
          h3 h4 _ _ _ st1 hinj' (hnew _) hins
        obtain ⟨u'', sd'', sn'', sm'', rfl, g1, g2, g3, g4, hstore'⟩ :=
          store_insert_some sk pk rk dhr cks ckr' ns _ pn u' sd' sn' sm' h1 h2 h3 h4 _ _ _ _ hins
        unfold SkipOkInv
        simp only [RatchetState, «.dhs_sk», «.dhs_pk», «.rk», «.cks», «.ns»,
          «RatchetState.pn», «.sk_used», «.sk_dh», «.sk_n», «.sk_mk», Hax.add]
        have hS := (storeOf_eq_of_store
          (s := (sk, pk, dhr, rk, cks, some (kdf_ck (D := Dp) ck).1, ns,
            nr + ((min i.toNat m : ℕ) : Int) + 1, pn, u'', sd'', sn'', sm''))
          (t := (sk, pk, dhr, rk, cks, ckr', ns, nr + ((min i.toNat m : ℕ) : Int), pn, u'',
            sd'', sn'', sm'')) rfl rfl rfl rfl).trans hstore'
        refine ⟨trivial, some (kdf_ck (D := Dp) ck).1, u'', sd'', sn'', sm'', ?_, g1, g2, g3, g4,
          ?_, ?_, ?_⟩
        · simp only [hk1, Nat.cast_add, Nat.cast_one, add_assoc]
        · exact slotsInj_of_store rfl rfl rfl rfl hinj1
        · rw [hS, hk1]
          grind [Finset.card_insert_le]
        · rw [hS, hk1]
          intro e he
          rw [Finset.mem_insert] at he
          rcases he with rfl | he
          · simp only
            omega
          · have := hlt' e he
            omega
      · rename_i hins
        exfalso
        have h32 := card_storeOf_of_full _ hinj' (store_insert_none_full _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ hins)
        omega
    · simp only [hlt2, ↓reduceIte]
      have hm' : min (i + 1).toNat m = min i.toNat m := by omega
      unfold SkipOkInv
      rw [hm']
      exact ⟨rfl, ckr', u', sd', sn', sm', rfl, h1, h2, h3, h4, hinj', hcard, hlt'⟩
  intro f hstep
  have hinv := Hax.foldRange_induct (lo := 0) (hi := MAX_SKIP)
    (init := ((sk, pk, dhr, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm), ck₀, true))
    (f := f) (P := SkipOkInv sk pk rk dhr cks ns nr pn c₀ m) (by decide) ?_ hstep
  · generalize Hax.foldRange 0 MAX_SKIP
      ((sk, pk, dhr, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm), ck₀, true) f = acc at hinv ⊢
    obtain ⟨hok, -, -, -, -, -, -, -, -, -, -, hinj', -⟩ := hinv
    rw [hok]
    exact ⟨acc.1, rfl, hinj'⟩
  · refine ⟨rfl, some ck₀, u, sd, sn, sm, by simp, hu, hd, hn, hm, hinj, by simp [c₀], ?_⟩
    simpa using hlt

/-- The invariant `SkipOkInv` with the bound on message numbers restricted to the triples of
the ratchet key `d`. -/
def SkipOkInvK (sk pk rk : Array Int) (d : Array Int) (cks : Option (Array Int))
    (ns nr pn : Int) (c₀ m : ℕ) (i : Int) (acc : RatchetState_T × Array Int × Bool) : Prop :=
  acc.2.2 = true ∧ ∃ (ckr' : Option (Array Int)) (u' : Array Bool) (sd' : Array (Array Int))
    (sn' : Array Int) (sm' : Array (Array Int)),
    acc.1 = (sk, pk, some d, rk, cks, ckr', ns, nr + ((min i.toNat m : ℕ) : Int), pn, u', sd',
      sn', sm') ∧
    u'.size = 32 ∧ sd'.size = 32 ∧ sn'.size = 32 ∧ sm'.size = 32 ∧ SlotsInj acc.1 ∧
    (storeOf acc.1).card ≤ c₀ + min i.toNat m ∧
    ∀ e ∈ storeOf acc.1, e.1 = d → e.2.1 < nr + ((min i.toNat m : ℕ) : Int)

/-- **Skipping succeeds when the store has room, with keys of other ratchet keys stored.** As
`skip_message_keys_some`, at a state with the remote ratchet key `d`, where only the triples of
`d` in the store need message numbers below `nr`. -/
theorem skip_message_keys_some_key (sk pk rk d : Array Int) (cks : Option (Array Int))
    (ck₀ : Array Int) (ns nr pn : Int) (u : Array Bool) (sd : Array (Array Int))
    (sn : Array Int) (sm : Array (Array Int)) (hu : u.size = 32) (hd : sd.size = 32)
    (hn : sn.size = 32) (hm : sm.size = 32)
    (hinj : SlotsInj (sk, pk, some d, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm))
    (hlt : ∀ e ∈ storeOf (sk, pk, some d, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm),
      e.1 = d → e.2.1 < nr)
    (untl : Int) (hb : untl - nr ≤ 16)
    (hcap : (storeOf (sk, pk, some d, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm)).card +
      (untl - nr).toNat ≤ 32) :
    ∃ s', skip_message_keys (D := Dp)
      (sk, pk, some d, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm) untl = some s' ∧
      SlotsInj s' := by
  have hg : Hax.band (Hax.gt untl
      («.nr» (sk, pk, some d, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm)))
      (Hax.gt (Hax.sub untl
        («.nr» (sk, pk, some d, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm))) MAX_SKIP) =
      false := by
    simp only [Hax.band, Hax.gt, Hax.sub, MAX_SKIP, «.nr», Bool.and_eq_false_iff]
    grind
  unfold skip_message_keys
  rw [hg]
  simp only [Bool.false_eq_true, ite_false, «.nr», «.ckr», «.dhr»]
  clear hg
  set c₀ := (storeOf (sk, pk, some d, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm)).card
    with hc₀
  set m := (untl - nr).toNat with hm₀
  suffices key : ∀ f : Int → RatchetState_T × Array Int × Bool →
      RatchetState_T × Array Int × Bool,
      (∀ i acc, 0 ≤ i → i < MAX_SKIP → SkipOkInvK sk pk rk d cks ns nr pn c₀ m i acc →
        SkipOkInvK sk pk rk d cks ns nr pn c₀ m (i + 1) (f i acc)) →
      ∃ s', (if (Hax.foldRange 0 MAX_SKIP
          ((sk, pk, some d, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm), ck₀, true) f).2.2 =
            true
          then some (Hax.foldRange 0 MAX_SKIP
            ((sk, pk, some d, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm), ck₀, true) f).1
          else none) = some s' ∧ SlotsInj s' by
    refine key _ ?_
    rintro i ⟨st, ck, ok⟩ hi0 hi16 ⟨hok, ckr', u', sd', sn', sm', rfl, h1, h2, h3, h4, hinj',
      hcard, hlt'⟩
    simp only at hok
    subst hok
    simp only [Hax.band, Hax.lt, Bool.true_and, decide_eq_true_eq]
    by_cases hlt2 : nr + ((min i.toNat m : ℕ) : Int) < untl
    · simp only [hlt2, ↓reduceIte]
      have hk1 : min (i + 1).toNat m = min i.toNat m + 1 := by omega
      split
      · rename_i st1 hins
        have hnew : (d, nr + ((min i.toNat m : ℕ) : Int),
            (kdf_ck (D := Dp) ck).2) ∉ storeOf (sk, pk, some d, rk, cks, ckr', ns,
              nr + ((min i.toNat m : ℕ) : Int), pn, u', sd', sn', sm') := by
          intro hmem
          have := hlt' _ hmem rfl
          simp at this
        have hinj1 := slotsInj_store_insert sk pk rk (some d) cks ckr' ns _ pn u' sd' sn' sm' h1
          h2 h3 h4 _ _ _ st1 hinj' hnew hins
        obtain ⟨u'', sd'', sn'', sm'', rfl, g1, g2, g3, g4, hstore'⟩ :=
          store_insert_some sk pk rk (some d) cks ckr' ns _ pn u' sd' sn' sm' h1 h2 h3 h4 _ _ _ _
            hins
        unfold SkipOkInvK
        simp only [RatchetState, «.dhs_sk», «.dhs_pk», «.rk», «.cks», «.ns»,
          «RatchetState.pn», «.sk_used», «.sk_dh», «.sk_n», «.sk_mk», Hax.add]
        have hS := (storeOf_eq_of_store
          (s := (sk, pk, some d, rk, cks, some (kdf_ck (D := Dp) ck).1, ns,
            nr + ((min i.toNat m : ℕ) : Int) + 1, pn, u'', sd'', sn'', sm''))
          (t := (sk, pk, some d, rk, cks, ckr', ns, nr + ((min i.toNat m : ℕ) : Int), pn, u'',
            sd'', sn'', sm'')) rfl rfl rfl rfl).trans hstore'
        refine ⟨trivial, some (kdf_ck (D := Dp) ck).1, u'', sd'', sn'', sm'', ?_, g1, g2, g3, g4,
          ?_, ?_, ?_⟩
        · simp only [hk1, Nat.cast_add, Nat.cast_one, add_assoc]
        · exact slotsInj_of_store rfl rfl rfl rfl hinj1
        · rw [hS, hk1]
          grind [Finset.card_insert_le]
        · rw [hS, hk1]
          intro e he hed
          rw [Finset.mem_insert] at he
          rcases he with rfl | he
          · simp only
            omega
          · have := hlt' e he hed
            omega
      · rename_i hins
        exfalso
        have h32 := card_storeOf_of_full _ hinj' (store_insert_none_full _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ _ hins)
        omega
    · simp only [hlt2, ↓reduceIte]
      have hm' : min (i + 1).toNat m = min i.toNat m := by omega
      unfold SkipOkInvK
      rw [hm']
      exact ⟨rfl, ckr', u', sd', sn', sm', rfl, h1, h2, h3, h4, hinj', hcard, hlt'⟩
  intro f hstep
  have hinv := Hax.foldRange_induct (lo := 0) (hi := MAX_SKIP)
    (init := ((sk, pk, some d, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm), ck₀, true))
    (f := f) (P := SkipOkInvK sk pk rk d cks ns nr pn c₀ m) (by decide) ?_ hstep
  · generalize Hax.foldRange 0 MAX_SKIP
      ((sk, pk, some d, rk, cks, some ck₀, ns, nr, pn, u, sd, sn, sm), ck₀, true) f = acc
      at hinv ⊢
    obtain ⟨hok, -, -, -, -, -, -, -, -, -, -, hinj', -⟩ := hinv
    rw [hok]
    exact ⟨acc.1, rfl, hinj'⟩
  · refine ⟨rfl, some ck₀, u, sd, sn, sm, by simp, hu, hd, hn, hm, hinj, by simp [c₀], ?_⟩
    simpa using hlt

end Skip

/-! ## `store_take` and the empty store -/

/-- `store_take` at a slot `i < 32` keeps the nine components before the store, keeps 32 slots
and keeps the slots distinct. -/
theorem store_take_props (sk pk rk : Array Int) (dhr cks ckr : Option (Array Int))
    (ns nr pn : Int) (u : Array Bool) (sd : Array (Array Int)) (sn : Array Int)
    (sm : Array (Array Int)) (hu : u.size = 32) (hd : sd.size = 32) (hn : sn.size = 32)
    (hm : sm.size = 32) (hinj : SlotsInj (sk, pk, dhr, rk, cks, ckr, ns, nr, pn, u, sd, sn, sm))
    (i : ℕ) :
    ∃ (u' : Array Bool) (sd' : Array (Array Int)) (sn' : Array Int) (sm' : Array (Array Int)),
      (store_take (sk, pk, dhr, rk, cks, ckr, ns, nr, pn, u, sd, sn, sm) i).1 =
        (sk, pk, dhr, rk, cks, ckr, ns, nr, pn, u', sd', sn', sm') ∧
      u'.size = 32 ∧ sd'.size = 32 ∧ sn'.size = 32 ∧ sm'.size = 32 ∧
      SlotsInj (store_take (sk, pk, dhr, rk, cks, ckr, ns, nr, pn, u, sd, sn, sm) i).1 := by
  rw [store_take_eq]
  refine ⟨_, _, _, _, rfl, by grind, by grind, by grind, by grind, ?_⟩
  unfold SlotsInj at hinj ⊢
  simp only [slotAt, «.sk_used», «.sk_dh», «.sk_n», «.sk_mk»] at hinj ⊢
  intro j k hj hk hju hku hjk
  have hji : j ≠ i := by
    rintro rfl
    grind
  have hki : k ≠ i := by
    rintro rfl
    grind
  exact hinj j k hj hk (by grind) (by grind) (by grind)

/-- The empty store of the initial states: no slot is occupied. -/
theorem index_repeat_false (j : Int) : Hax.index (Hax.repeat_ false 32) j = false := by
  grind [Hax.index, Hax.repeat_]

/-! ## Delivery schedules -/

/-- The receiving counter after the deliveries `pre`: one more than the largest delivered
position, and `0` when nothing is delivered. -/
def nextPos (pre : List ℕ) : ℕ := pre.foldr (fun j n => max (j + 1) n) 0

/-- The pending positions after the deliveries `pre`: the positions below `nextPos pre` that are
not delivered, whose keys the receiver stores. -/
def pendingPos (pre : List ℕ) : Finset ℕ :=
  (Finset.range (nextPos pre)).filter fun j => j ∉ pre

/-- **The bounds of a delivery schedule.** After the deliveries `pre`, the deliveries `rest` of
positions of `N` sent messages are admissible: each position is below `N` and delivered once,
and a delivery at or beyond the receiving counter `nextPos pre` skips at most `MAX_SKIP`
positions and leaves at most `MAX_STORED` keys pending. -/
def SchedOK (N : ℕ) : List ℕ → List ℕ → Prop
  | _, [] => True
  | pre, k :: rest => k < N ∧ k ∉ pre ∧
      (nextPos pre ≤ k → k - nextPos pre ≤ MAX_SKIP.toNat ∧
        (pendingPos pre).card + (k - nextPos pre) ≤ MAX_STORED.toNat) ∧
      SchedOK N (k :: pre) rest

/-- A delivered position is below the receiving counter. -/
theorem lt_nextPos_of_mem {pre : List ℕ} {j : ℕ} (h : j ∈ pre) : j < nextPos pre := by
  induction pre with
  | nil => simp at h
  | cons a l ih =>
    simp only [nextPos, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

/-- The receiving counter after one more delivery (the unfolding equation of `nextPos` at a
cons). -/
theorem nextPos_cons (k : ℕ) (pre : List ℕ) : nextPos (k :: pre) = max (k + 1) (nextPos pre) :=
  rfl

/-- The pending positions after a delivery at or beyond the receiving counter: the earlier
pending positions and the skipped ones. -/
theorem pendingPos_cons_ahead (k : ℕ) (pre : List ℕ) (hk : nextPos pre ≤ k) :
    pendingPos (k :: pre) =
      pendingPos pre ∪ (Finset.range (k - nextPos pre)).image (nextPos pre + ·) := by
  ext j
  have hm := fun h => lt_nextPos_of_mem (pre := pre) (j := j) h
  simp only [pendingPos, nextPos_cons, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
    Finset.mem_image, List.mem_cons]
  constructor
  · rintro ⟨hj, hne⟩
    by_cases hjp : j < nextPos pre
    · exact Or.inl ⟨hjp, fun h => hne (Or.inr h)⟩
    · exact Or.inr ⟨j - nextPos pre, by omega, by omega⟩
  · rintro (⟨hj, hne⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨by omega, ?_⟩
      rintro (rfl | h)
      · omega
      · exact hne h
    · refine ⟨by omega, ?_⟩
      rintro (h | h)
      · omega
      · have := hm h
        omega

/-- The pending positions after the delivery of a pending position `k`. -/
theorem pendingPos_cons_stored (k : ℕ) (pre : List ℕ) (hk : k < nextPos pre) :
    pendingPos (k :: pre) = (pendingPos pre).erase k := by
  ext j
  simp only [pendingPos, nextPos_cons, Finset.mem_filter, Finset.mem_range, Finset.mem_erase,
    List.mem_cons]
  grind

/-! ## The receiver within one epoch -/

section Epoch

variable {Dp : Type} [Inhabited Dp] [DoubleRatchetDeps Dp]
  {RK Sa W Ct Sk A Hd : Type} [SampleableType W] {G : Type} [CG : CyclicGroup G]
  {R : PRGDef (RK × G) (RK × Sa)} {F : PRGDef Sa (W × Sa)} {D : AEADDef W Ct (A × Hd)}
  {ptLen : Int} {encR : RK → Array Int} {encG : G → Array Int} {encSk : Sk → Array Int}
  {decE : Sk → CG.Exp} {encS : Sa → Array Int} {encW : W → Array Int}
  {encPt : W → Array Int} {encC : Ct → Array Int} {encAD : A → Array Int}
  {encH : Hd → MessageHeader_T}

omit [SampleableType W] in
/-- The key at the position `t` of the chain from the state after `p` steps is the key at the
position `t + p`. -/
theorem chainKey_iterate (F : PRGDef Sa (W × Sa)) (σ : Sa) (p t : ℕ) :
    chainKey F ((fun s => (F.stretch s).2)^[p] σ) t = chainKey F σ (t + p) := by
  simp only [chainKey, Function.iterate_add_apply]

/-- The stored triple of the pending position `j` of the chain from `σ` under the ratchet key
`d`. -/
def keyTriple (F : PRGDef Sa (W × Sa)) (encW : W → Array Int) (σ : Sa) (d : Array Int) (j : ℕ) :
    Array Int × Int × Array Int :=
  (d, (j : Int), encW (chainKey F σ j))

omit [SampleableType W] in
/-- `keyTriple` is injective in the position. -/
theorem keyTriple_injective (F : PRGDef Sa (W × Sa)) (encW : W → Array Int) (σ : Sa)
    (d : Array Int) : Function.Injective (keyTriple F encW σ d) := by
  intro a b h
  simp only [keyTriple, Prod.mk.injEq, Nat.cast_inj] at h
  exact h.2.1

variable (F encS encW) in
/-- **The receiver within one epoch.** After the deliveries `pre`, the receiver holds the remote
ratchet key `d`, the receiving chain from `σ` at the position `nextPos pre`, the counter
`nr = nextPos pre`, 32 slots with distinct triples, and in its store the keys of the pending
positions under `d`. -/
def EpochInv (σ : Sa) (d : Array Int) (pre : List ℕ) (s : RatchetState_T) : Prop :=
  ∃ (sk pk rk : Array Int) (cks : Option (Array Int)) (ns pn : Int) (u : Array Bool)
    (sd : Array (Array Int)) (sn : Array Int) (sm : Array (Array Int)),
    s = (sk, pk, some d, rk, cks,
      some (encS ((fun s => (F.stretch s).2)^[nextPos pre] σ)), ns, (nextPos pre : Int), pn,
      u, sd, sn, sm) ∧
    u.size = 32 ∧ sd.size = 32 ∧ sn.size = 32 ∧ sm.size = 32 ∧ SlotsInj s ∧
    storeOf s = (pendingPos pre).image (keyTriple F encW σ d)

/-! ## The receiver across epochs -/

variable (F encS encW) in
/-- **The receiver with its sending part.** As `EpochInv`, where the store holds in addition
the triples `O` of closed epochs, none of them under the current remote ratchet key `d`, and
with the sending part of the state given: the key pair `(sk, pk)`, the root key `rk`, the
sending chain key `cks` and the counters `ns`, `pn`. -/
def RecvInv (O : Finset (Array Int × Int × Array Int)) (σ : Sa) (d : Array Int) (pre : List ℕ)
    (sk pk rk : Array Int) (cks : Option (Array Int)) (ns pn : Int) (s : RatchetState_T) :
    Prop :=
  ∃ (u : Array Bool) (sd : Array (Array Int)) (sn : Array Int) (sm : Array (Array Int)),
    s = (sk, pk, some d, rk, cks,
      some (encS ((fun s => (F.stretch s).2)^[nextPos pre] σ)), ns, (nextPos pre : Int), pn,
      u, sd, sn, sm) ∧
    u.size = 32 ∧ sd.size = 32 ∧ sn.size = 32 ∧ sm.size = 32 ∧ SlotsInj s ∧
    (∀ e ∈ O, e.1 ≠ d) ∧
    storeOf s = O ∪ (pendingPos pre).image (keyTriple F encW σ d)

variable (F encS encW) in
/-- **The receiver within one epoch, with keys of closed epochs stored.** `RecvInv` for some
sending part. -/
def EpochInvO (O : Finset (Array Int × Int × Array Int)) (σ : Sa) (d : Array Int)
    (pre : List ℕ) (s : RatchetState_T) : Prop :=
  ∃ (sk pk rk : Array Int) (cks : Option (Array Int)) (ns pn : Int),
    RecvInv F encS encW O σ d pre sk pk rk cks ns pn s

omit [SampleableType W] in
/-- `EpochInv` is `EpochInvO` without stored keys of closed epochs. -/
theorem epochInv_iff_epochInvO_empty (σ : Sa) (d : Array Int) (pre : List ℕ)
    (s : RatchetState_T) :
    EpochInv F encS encW σ d pre s ↔ EpochInvO F encS encW ∅ σ d pre s := by
  simp only [EpochInv, EpochInvO, RecvInv, Finset.notMem_empty, IsEmpty.forall_iff,
    implies_true, true_and, Finset.empty_union]

/-- The pending positions after the deliveries `[n]`. -/
theorem pendingPos_singleton (n : ℕ) : pendingPos [n] = Finset.range n := by
  ext j
  simp only [pendingPos, nextPos, List.foldr_cons, List.foldr_nil, Finset.mem_filter,
    Finset.mem_range, List.mem_singleton]
  omega

/-- **Decryption under a derived key.** When `ratchet_receive_key` derives the encoded key
`encW key`, `ratchet_decrypt` of the encryption of `m` under `key` at the associated data
`(a, decH hdr)` returns the encoded plaintext `encPt m` and its length `ptLen`, provided that
`decH` inverts the header encoding at `hdr` and that decryption under `D` returns a plaintext
with the encoding of the encrypted one. -/
theorem decrypt_of_receive_key
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (decH : MessageHeader_T → Hd) {hdr : MessageHeader_T} (hH : encH (decH hdr) = hdr)
    (hD : ∀ k m ad, (D.decrypt k (D.encrypt k m ad) ad).map encPt = some (encPt m))
    (s s' : RatchetState_T) (key m : W) (a : A) (nsk npk : Array Int)
    (hk : ratchet_receive_key (D := Dp) s hdr nsk npk = some (s', encW key)) :
    ratchet_decrypt (D := Dp) s hdr (encC (D.encrypt key m (a, decH hdr))) (ct_len ptLen)
      (encAD a) nsk npk = some (s', encPt m, ptLen) := by
  have had : concat_ad (encAD a) hdr = concat_ad (encAD a) (encH (decH hdr)) := by rw [hH]
  rw [ratchet_decrypt_eq, hk, Option.bind_some, had, h.aead_dec_eq]
  grind [Option.map_eq_some_iff]

/-! ## The receiver with its sending part -/

omit [SampleableType W] in
/-- **Receipt of a pending position, with keys of closed epochs stored.** As
`receive_key_stored` at a state of `RecvInv`, whose stored keys of closed epochs are not equal
to `d` under `eq32`; the sending part is kept. -/
theorem receive_key_stored_rv (O : Finset (Array Int × Int × Array Int)) (σ : Sa)
    (d : Array Int) (pre : List ℕ) (sk pk rk : Array Int) (cks : Option (Array Int))
    (ns pn : Int) (s : RatchetState_T)
    (hinv : RecvInv F encS encW O σ d pre sk pk rk cks ns pn s)
    (hOq : ∀ e ∈ O, eq32 e.1 d = false) (k : ℕ) (hk : k < nextPos pre) (hkp : k ∉ pre)
    (hdr : MessageHeader_T) (hdh : «.dh» hdr = d) (hn : «.n» hdr = k) (nsk npk : Array Int) :
    ∃ s', ratchet_receive_key (D := Dp) s hdr nsk npk = some (s', encW (chainKey F σ k)) ∧
      RecvInv F encS encW O σ d (k :: pre) sk pk rk cks ns pn s' := by
  obtain ⟨u, sd, sn, sm, rfl, hu, hd, hn', hm, hinj, hOd, hst⟩ := hinv
  have hpend : k ∈ pendingPos pre := by
    simp only [pendingPos, Finset.mem_filter, Finset.mem_range]
    exact ⟨hk, hkp⟩
  have hmem : keyTriple F encW σ d k ∈ storeOf (sk, pk, some d, rk, cks,
      some (encS ((fun s => (F.stretch s).2)^[nextPos pre] σ)), ns, (nextPos pre : Int), pn,
      u, sd, sn, sm) := by
    rw [hst]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpend)
  rw [mem_storeOf] at hmem
  obtain ⟨j, hj, hju, hslot⟩ := hmem
  have hsome : try_skipped_message_keys
      (sk, pk, some d, rk, cks, some (encS ((fun s => (F.stretch s).2)^[nextPos pre] σ)), ns,
        (nextPos pre : Int), pn, u, sd, sn, sm) hdr ≠ none := by
    rw [Ne, try_skipped_none_iff]
    push Not
    simp only [slotAt, keyTriple, Prod.mk.injEq] at hslot
    refine ⟨j, hj, hju, ?_, ?_⟩
    · rw [hslot.1, hdh, eq32_self]
    · rw [hslot.2.1, hn]
  obtain ⟨⟨t, mk⟩, htry⟩ := Option.ne_none_iff_exists'.mp hsome
  obtain ⟨e, he, heq, hen, hemk, -, hst'⟩ := try_skipped_enc _ _ _ _ _ _ _ _ _ _ _ _ _ hu hd
    hn' hm hinj hdr t mk htry
  obtain ⟨i, hi, -, -, htake⟩ := try_skipped_some _ hdr t mk htry
  obtain ⟨u', sd', sn', sm', ht, g1, g2, g3, g4, ginj⟩ :=
    store_take_props _ _ _ _ _ _ _ _ _ _ _ _ _ hu hd hn' hm hinj i
  rw [htake] at ht ginj
  simp only at ht ginj
  rw [hst, Finset.mem_union] at he
  rcases he with he | he
  · rw [hdh, hOq e he] at heq
    exact absurd heq Bool.false_ne_true
  obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp he
  simp only [keyTriple, hn, Nat.cast_inj] at hen hemk
  subst hen hemk
  refine ⟨t, ?_, ?_⟩
  · unfold ratchet_receive_key
    rw [htry]
  · have hnext : nextPos (j' :: pre) = nextPos pre := by
      rw [nextPos_cons]
      omega
    refine ⟨u', sd', sn', sm', ?_, g1, g2, g3, g4, ginj, hOd, ?_⟩
    · rw [ht, hnext]
    · rw [hst', hst, pendingPos_cons_stored _ _ hk, Finset.erase_union_distrib,
        Finset.image_erase (keyTriple_injective F encW σ d), Finset.erase_eq_of_notMem]
      intro hc
      exact hOd _ hc rfl

/-- **Receipt at or beyond the receiving counter, with keys of closed epochs stored.** As
`receive_key_ahead` at a state of `RecvInv`, whose stored keys of closed epochs are not equal to
`d` under `eq32`, with room in the store for the skipped keys beside them; the sending part is
kept. -/
theorem receive_key_ahead_rv
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (O : Finset (Array Int × Int × Array Int)) (σ : Sa) (d : Array Int) (pre : List ℕ)
    (sk pk rk : Array Int) (cks : Option (Array Int)) (ns pn : Int) (s : RatchetState_T)
    (hinv : RecvInv F encS encW O σ d pre sk pk rk cks ns pn s)
    (hOq : ∀ e ∈ O, eq32 e.1 d = false) (k : ℕ) (hk : nextPos pre ≤ k)
    (hskip : k - nextPos pre ≤ 16)
    (hcap : O.card + (pendingPos pre).card + (k - nextPos pre) ≤ 32)
    (hdr : MessageHeader_T) (hdh : «.dh» hdr = d) (hn : «.n» hdr = k) (nsk npk : Array Int) :
    ∃ s', ratchet_receive_key (D := Dp) s hdr nsk npk = some (s', encW (chainKey F σ k)) ∧
      RecvInv F encS encW O σ d (k :: pre) sk pk rk cks ns pn s' := by
  obtain ⟨u, sd, sn, sm, rfl, hu, hd, hn', hm, hinj, hOd, hst⟩ := hinv
  set p := nextPos pre with hp
  set σp := (fun s => (F.stretch s).2)^[p] σ with hσp
  have hnone : try_skipped_message_keys
      (sk, pk, some d, rk, cks, some (encS σp), ns, (p : Int), pn, u, sd, sn, sm) hdr = none := by
    rw [try_skipped_none_iff]
    rintro j hj ⟨hju, hjd, hjn⟩
    have hmem := (mem_storeOf _ _).2 ⟨j, hj, hju, rfl⟩
    rw [hst, Finset.mem_union] at hmem
    rcases hmem with he | he
    · have := hOq _ he
      simp only [slotAt, «.sk_dh»] at this hjd
      rw [hdh, this] at hjd
      exact Bool.false_ne_true hjd
    · obtain ⟨j', hj', hjeq⟩ := Finset.mem_image.mp he
      simp only [pendingPos, Finset.mem_filter, Finset.mem_range] at hj'
      simp only [slotAt, keyTriple, Prod.mk.injEq] at hjeq
      simp only [«.sk_n», hn] at hjn hjeq
      omega
  have hcard : (storeOf (sk, pk, some d, rk, cks, some (encS σp), ns, (p : Int), pn, u, sd, sn,
      sm)).card ≤ O.card + (pendingPos pre).card := by
    rw [hst]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  obtain ⟨s', hs', hinjs⟩ := skip_message_keys_some_key (Dp := Dp) sk pk rk d cks (encS σp)
    ns p pn u sd sn sm hu hd hn' hm hinj
    (by
      intro e he hed
      rw [hst, Finset.mem_union] at he
      rcases he with he | he
      · exact absurd hed (hOd e he)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
        simp only [pendingPos, Finset.mem_filter, Finset.mem_range] at hj
        simp only [keyTriple]
        omega)
    k (by omega) (by omega)
  obtain ⟨-, u', sd', sn', sm', rfl, g1, g2, g3, g4, hst'⟩ :=
    skip_message_keys_enc h σp sk pk rk (some d) cks ns p pn u sd sn sm hu hd hn' hm k s' hs'
  have hkp : ((k : Int) - (p : Int)).toNat = k - p := by omega
  rw [hkp] at hs' hst' hinjs
  have hiter : (fun s => (F.stretch s).2)^[k - p] σp = (fun s => (F.stretch s).2)^[k] σ := by
    rw [hσp, ← Function.iterate_add_apply]
    congr 1
    omega
  have hpk : (p : Int) + ((k - p : ℕ) : Int) = k := by omega
  rw [hiter, hpk] at hs' hst' hinjs
  refine ⟨(sk, pk, some d, rk, cks,
    some (encS (F.stretch ((fun s => (F.stretch s).2)^[k] σ)).2), ns, (k : Int) + 1, pn, u', sd',
    sn', sm'), ?_, ?_⟩
  · unfold ratchet_receive_key
    rw [hnone]
    simp only [«.dhr», «.nr», hdh, eq32_self, hn, Hax.Not, Hax.HaxNot.not, Bool.not_true,
      Bool.false_eq_true, ite_false, Hax.lt]
    simp only [show ¬ ((k : Int) < (p : Int)) by omega, decide_false, Bool.false_eq_true,
      ite_false, hs', «.ckr», kdf_ck_enc h, RatchetState, «.dhs_sk», «.dhs_pk», «.rk», «.cks»,
      «.ns», «RatchetState.pn», «.sk_used», «.sk_dh», «.sk_n», «.sk_mk», Hax.add, chainKey]
  · have hnext : nextPos (k :: pre) = k + 1 := by
      rw [nextPos_cons]
      omega
    refine ⟨u', sd', sn', sm', ?_, g1, g2, g3, g4,
      slotsInj_of_store rfl rfl rfl rfl hinjs, hOd, ?_⟩
    · rw [hnext, Function.iterate_succ_apply']
      push_cast
      rfl
    · refine (storeOf_eq_of_store (t := (sk, pk, some d, rk, cks,
        some (encS ((fun s => (F.stretch s).2)^[k] σ)), ns, (k : Int), pn, u', sd', sn', sm'))
        rfl rfl rfl rfl).trans ?_
      rw [hst', hst, pendingPos_cons_ahead _ _ hk, Finset.image_union, Finset.union_assoc,
        Finset.image_image]
      congr 2
      refine Finset.image_congr fun t _ => ?_
      simp only [Function.comp_apply, keyTriple, Option.getD_some, hσp, chainKey_iterate,
        Nat.cast_add, Prod.mk.injEq, true_and]
      constructor
      · rfl
      · rw [Nat.add_comm]

omit [SampleableType W] in
/-- **Receipt of a stored key of a closed epoch, with the sending part.** As
`receive_key_closed` at a state of `RecvInv`; the sending part is kept. -/
theorem receive_key_closed_rv (O : Finset (Array Int × Int × Array Int)) (σ : Sa)
    (d : Array Int) (pre : List ℕ) (sk pk rk : Array Int) (cks : Option (Array Int))
    (ns pn : Int) (s : RatchetState_T)
    (hinv : RecvInv F encS encW O σ d pre sk pk rk cks ns pn s)
    (hdB : Bytes32 d) (hOB : ∀ e ∈ O, Bytes32 e.1) (dₒ : Array Int) (j : Int)
    (mk : Array Int) (hmem : (dₒ, j, mk) ∈ O)
    (hfun : ∀ e ∈ O, e.1 = dₒ → e.2.1 = j → e = (dₒ, j, mk))
    (hdr : MessageHeader_T) (hdh : «.dh» hdr = dₒ) (hn : «.n» hdr = j) (nsk npk : Array Int) :
    ∃ s', ratchet_receive_key (D := Dp) s hdr nsk npk = some (s', mk) ∧
      RecvInv F encS encW (O.erase (dₒ, j, mk)) σ d pre sk pk rk cks ns pn s' := by
  obtain ⟨u, sd, sn, sm, rfl, hu, hd, hn', hm, hinj, hOd, hst⟩ := hinv
  have hdo : Bytes32 dₒ := hOB _ hmem
  have hmem' : (dₒ, j, mk) ∈ storeOf (sk, pk, some d, rk, cks,
      some (encS ((fun s => (F.stretch s).2)^[nextPos pre] σ)), ns, (nextPos pre : Int), pn, u,
      sd, sn, sm) := by
    rw [hst]
    exact Finset.mem_union_left _ hmem
  obtain ⟨i₀, hi₀, hiu, hslot⟩ := (mem_storeOf _ _).1 hmem'
  have hsome : try_skipped_message_keys (sk, pk, some d, rk, cks,
      some (encS ((fun s => (F.stretch s).2)^[nextPos pre] σ)), ns, (nextPos pre : Int), pn, u,
      sd, sn, sm) hdr ≠ none := by
    rw [Ne, try_skipped_none_iff]
    push Not
    simp only [slotAt, Prod.mk.injEq] at hslot
    refine ⟨i₀, hi₀, hiu, ?_, ?_⟩
    · rw [hslot.1, hdh, eq32_self]
    · rw [hslot.2.1, hn]
  obtain ⟨⟨t, mk'⟩, htry⟩ := Option.ne_none_iff_exists'.mp hsome
  obtain ⟨e, he, heq, hen, hemk, -, hst'⟩ := try_skipped_enc _ _ _ _ _ _ _ _ _ _ _ _ _ hu hd hn'
    hm hinj hdr t mk' htry
  obtain ⟨i, hi, -, -, htake⟩ := try_skipped_some _ hdr t mk' htry
  obtain ⟨u', sd', sn', sm', ht, g1, g2, g3, g4, ginj⟩ :=
    store_take_props _ _ _ _ _ _ _ _ _ _ _ _ _ hu hd hn' hm hinj i
  rw [htake] at ht ginj
  simp only at ht ginj
  have heB : Bytes32 e.1 := by
    rw [hst, Finset.mem_union] at he
    rcases he with he | he
    · exact hOB e he
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp he
      exact hdB
  rw [hdh, eq32_iff heB hdo] at heq
  rw [hn] at hen
  have heO : e ∈ O := by
    rw [hst, Finset.mem_union] at he
    rcases he with he | he
    · exact he
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp he
      exact absurd heq (fun h' => hOd _ hmem (by simpa [keyTriple] using h'.symm))
  have hee := hfun e heO heq hen
  subst hee
  simp only at hemk
  subst hemk
  refine ⟨t, ?_, u', sd', sn', sm', ht, g1, g2, g3, g4, ginj,
    fun e' he' => hOd e' (Finset.mem_of_mem_erase he'), ?_⟩
  · unfold ratchet_receive_key
    rw [htry]
  · rw [hst', hst, Finset.erase_union_distrib, Finset.erase_eq_of_notMem (s := Finset.image _ _)]
    intro hc
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hc
    exact hOd _ hmem (by grind [keyTriple])

/-- **The first receipt of a new epoch, with the sending part.** As `receive_key_new_epoch` at a
state of `RecvInv` with the secret key `encSk x`, the root key `encR rk₀` and the sending
counter `ns`: the new state has the new key pair `(nsk, npk)`, the root key and sending chain
key of the root step `kdf_rk` from the new root key on `dh nsk (encG T)`, `ns = 0` and
`pn = ns`. -/
theorem receive_key_new_epoch_rv
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (O : Finset (Array Int × Int × Array Int)) (σ : Sa) (d : Array Int) (pre : List ℕ)
    (pk : Array Int) (cks : Option (Array Int)) (ns pnS : Int) (s : RatchetState_T) (rk₀ : RK)
    (x : Sk) (hinv : RecvInv F encS encW O σ d pre (encSk x) pk (encR rk₀) cks ns pnS s)
    (T : G) (hdB : Bytes32 d)
    (hTB : Bytes32 (encG T)) (hOB : ∀ e ∈ O, Bytes32 e.1) (hOT : ∀ e ∈ O, e.1 ≠ encG T)
    (hdT : d ≠ encG T) (pn n : ℕ) (hpp : nextPos pre ≤ pn) (hpn16 : pn - nextPos pre ≤ 16)
    (hn16 : n ≤ 16) (hcap : O.card + (pendingPos pre).card + (pn - nextPos pre) + n ≤ 32)
    (hdr : MessageHeader_T) (hdh : «.dh» hdr = encG T) (hpn : «MessageHeader.pn» hdr = pn)
    (hn : «.n» hdr = n) (nsk npk : Array Int) :
    ∃ s', ratchet_receive_key (D := Dp) s hdr nsk npk =
        some (s', encW (chainKey F (R.stretch (rk₀, CyclicGroup.elemPow T (decE x))).2 n)) ∧
      RecvInv F encS encW
        (O ∪ (pendingPos pre ∪ (Finset.range (pn - nextPos pre)).image (nextPos pre + ·)).image
          (keyTriple F encW σ d))
        (R.stretch (rk₀, CyclicGroup.elemPow T (decE x))).2 (encG T) [n] nsk npk
        (kdf_rk (D := Dp) (encR (R.stretch (rk₀, CyclicGroup.elemPow T (decE x))).1)
          (dh (D := Dp) nsk (encG T))).1
        (some (kdf_rk (D := Dp) (encR (R.stretch (rk₀, CyclicGroup.elemPow T (decE x))).1)
          (dh (D := Dp) nsk (encG T))).2) 0 ns s' := by
  obtain ⟨u, sd, sn, sm, rfl, hu, hd', hn', hm, hinj, hOd, hst⟩ := hinv
  set p := nextPos pre with hp
  set σp := (fun s => (F.stretch s).2)^[p] σ with hσp
  set σ' := (R.stretch (rk₀, CyclicGroup.elemPow T (decE x))).2 with hσ'
  have hkeys : ∀ e ∈ storeOf (encSk x, pk, some d, encR rk₀, cks, some (encS σp), ns, (p : Int),
      pnS, u, sd, sn, sm), Bytes32 e.1 ∧ e.1 ≠ encG T := by
    intro e he
    rw [hst, Finset.mem_union] at he
    rcases he with he | he
    · exact ⟨hOB e he, hOT e he⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he
      exact ⟨hdB, hdT⟩
  have hnone : try_skipped_message_keys (encSk x, pk, some d, encR rk₀, cks, some (encS σp), ns,
      (p : Int), pnS, u, sd, sn, sm) hdr = none := by
    rw [try_skipped_none_iff]
    rintro j hj ⟨hju, hjd, -⟩
    obtain ⟨hB, hne⟩ := hkeys _ ((mem_storeOf _ _).2 ⟨j, hj, hju, rfl⟩)
    rw [hdh] at hjd
    exact hne ((eq32_iff hB hTB).mp hjd)
  have hnew : ∀ r, «.dhr» (encSk x, pk, some d, encR rk₀, cks, some (encS σp), ns, (p : Int),
      pnS, u, sd, sn, sm) = some r → eq32 r («.dh» hdr) = false := by
    intro r hr
    simp only [«.dhr», Option.some.injEq] at hr
    subst hr
    rw [hdh]
    cases hq : eq32 d (encG T)
    · rfl
    · exact absurd ((eq32_iff hdB hTB).mp hq) hdT
  rw [ratchet_receive_key_new _ _ _ _ hnone hnew, hpn]
  have hcard0 : (storeOf (encSk x, pk, some d, encR rk₀, cks, some (encS σp), ns, (p : Int),
      pnS, u, sd, sn, sm)).card ≤ O.card + (pendingPos pre).card := by
    rw [hst]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  obtain ⟨s₁, hs₁, hinj₁⟩ := skip_message_keys_some_key (Dp := Dp) (encSk x) pk (encR rk₀) d cks
    (encS σp) ns p pnS u sd sn sm hu hd' hn' hm hinj
    (by
      intro e he hed
      rw [hst, Finset.mem_union] at he
      rcases he with he | he
      · exact absurd hed (hOd e he)
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
        simp only [pendingPos, Finset.mem_filter, Finset.mem_range] at hj
        simp only [keyTriple]
        omega)
    pn (by omega) (by omega)
  obtain ⟨-, u₁, sd₁, sn₁, sm₁, rfl, g1, g2, g3, g4, hst₁⟩ :=
    skip_message_keys_enc h σp (encSk x) pk (encR rk₀) (some d) cks ns p pnS u sd sn sm hu hd' hn'
      hm pn _ hs₁
  have hpk : ((pn : Int) - (p : Int)).toNat = pn - p := by omega
  have hiter : (fun s => (F.stretch s).2)^[pn - p] σp = (fun s => (F.stretch s).2)^[pn] σ := by
    rw [hσp, ← Function.iterate_add_apply]
    congr 1
    omega
  have hpk' : (p : Int) + ((pn - p : ℕ) : Int) = pn := by omega
  rw [hpk] at hst₁ hinj₁
  rw [hiter, hpk'] at hst₁ hinj₁
  rw [hs₁, Option.bind_some, hdh, dh_ratchet_recv_half_enc h rk₀ x T]
  dsimp only
  rw [← hσ']
  set kr := kdf_rk (D := Dp) (encR (R.stretch (rk₀, CyclicGroup.elemPow T (decE x))).1)
    (dh (D := Dp) nsk (encG T)) with hkr
  have hsend : dh_ratchet_send_half (D := Dp) (encSk x, pk, some (encG T),
      encR (R.stretch (rk₀, CyclicGroup.elemPow T (decE x))).1, cks, some (encS σ'), 0, 0, ns,
      u₁, sd₁, sn₁, sm₁) nsk npk =
      (nsk, npk, some (encG T), kr.1, some kr.2, some (encS σ'), 0, 0, ns, u₁, sd₁, sn₁,
        sm₁) := by
    simp only [dh_ratchet_send_half, «.dhr», «.rk», «.ckr», «.ns», «.nr», «RatchetState.pn»,
      «.sk_used», «.sk_dh», «.sk_n», «.sk_mk», RatchetState, hkr]
  rw [hsend, hn]
  set O' := O ∪ (pendingPos pre ∪ (Finset.range (pn - p)).image (p + ·)).image
    (keyTriple F encW σ d) with hO'
  have hS₂ : storeOf (nsk, npk, some (encG T), kr.1, some kr.2, some (encS σ'), (0 : Int),
      (0 : Int), ns, u₁, sd₁, sn₁, sm₁) = O' := by
    refine (storeOf_eq_of_store (t := (encSk x, pk, some d, encR rk₀, cks,
      some (encS ((fun s => (F.stretch s).2)^[pn] σ)), ns, (pn : Int), pnS, u₁, sd₁, sn₁, sm₁))
      rfl rfl rfl rfl).trans ?_
    rw [hst₁, hst, hO', Finset.image_union, Finset.union_assoc, Finset.image_image]
    congr 2
    refine Finset.image_congr fun t _ => ?_
    simp only [Function.comp_apply, keyTriple, Option.getD_some, hσp, chainKey_iterate,
      Nat.cast_add, Nat.add_comm t p]
  have hO'T : ∀ e ∈ O', e.1 ≠ encG T := by
    intro e he
    rw [hO', Finset.mem_union] at he
    rcases he with he | he
    · exact hOT e he
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp he
      exact hdT
  have hcardO' : O'.card ≤ O.card + (pendingPos pre).card + (pn - p) := by
    rw [hO']
    refine (Finset.card_union_le _ _).trans ?_
    rw [add_assoc]
    refine Nat.add_le_add_left (Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)) _
    exact Nat.add_le_add_left (Finset.card_image_le.trans (by simp)) _
  have hinj₂ : SlotsInj (nsk, npk, some (encG T), kr.1, some kr.2, some (encS σ'), (0 : Int),
      (0 : Int), ns, u₁, sd₁, sn₁, sm₁) := slotsInj_of_store rfl rfl rfl rfl hinj₁
  obtain ⟨s₂, hs₂, hinj₃⟩ := skip_message_keys_some_key (Dp := Dp) nsk npk kr.1 (encG T)
    (some kr.2) (encS σ') 0 0 ns u₁ sd₁ sn₁ sm₁ g1 g2 g3 g4 hinj₂
    (by
      intro e he heT
      rw [hS₂] at he
      exact absurd heT (hO'T e he))
    n (by omega) (by rw [hS₂]; omega)
  obtain ⟨-, u₂, sd₂, sn₂, sm₂, rfl, k1, k2, k3, k4, hst₂⟩ :=
    skip_message_keys_enc h σ' nsk npk kr.1 (some (encG T)) (some kr.2) 0 0 ns u₁ sd₁ sn₁ sm₁
      g1 g2 g3 g4 n _ hs₂
  have hk0 : ((n : Int) - 0).toNat = n := by omega
  rw [hk0] at hinj₃ hst₂ hs₂
  rw [hs₂]
  simp only [Option.bind_some, «.ckr», Option.map_some, kdf_ck_enc h, «.dhs_sk», «.dhs_pk»,
    «.dhr», «.rk», «.cks», «.ns», «.nr», «RatchetState.pn», «.sk_used», «.sk_dh», «.sk_n»,
    «.sk_mk», RatchetState, Hax.add, Option.some.injEq, Prod.mk.injEq]
  have hnext : nextPos [n] = n + 1 := by simp [nextPos]
  refine ⟨_, ⟨rfl, rfl⟩, u₂, sd₂, sn₂, sm₂, ?_, k1, k2, k3,
    k4, slotsInj_of_store rfl rfl rfl rfl hinj₃, hO'T, ?_⟩
  · rw [hnext, Function.iterate_succ_apply']
    push_cast
    simp only [zero_add]
  · refine (storeOf_eq_of_store (t := (nsk, npk, some (encG T), kr.1, some kr.2,
      some (encS ((fun s => (F.stretch s).2)^[n] σ')), 0, 0 + (n : Int), ns, u₂, sd₂, sn₂, sm₂))
      rfl rfl rfl rfl).trans ?_
    rw [hst₂, hS₂, pendingPos_singleton]
    congr 1
    refine Finset.image_congr fun t _ => ?_
    simp only [keyTriple, Option.getD_some, zero_add]

/-- **The first receipt at a state without a receiving chain.** At a state with the encoded
secret key `x`, the encoded root key `rk`, a remote ratchet key `dhr` different from the new one
under `eq32` (or none), any sending part, no receiving chain, `nr = pn = 0` and an empty store, a
header with the encoded ratchet key `T`, `pn = 0` and a position `k ≤ MAX_SKIP` runs the
Diffie–Hellman ratchet, whose receiving chain starts at the state `σ` of the root KDF at `rk` on
`T ^ decE x`, steps it to `k` and returns `chainKey F σ k`. The new state has the new key pair,
the root key and sending chain key of `kdf_rk` on `dh nsk (encG T)`, `ns = 0` and `pn = ns`. -/
theorem receive_key_fresh
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (rk : RK) (x : Sk) (pk : Array Int) (dhr cks : Option (Array Int)) (ns : Int) (T : G)
    (hdhr : ∀ r, dhr = some r → eq32 r (encG T) = false) (k : ℕ) (hk : k ≤ 16)
    (hdr : MessageHeader_T) (hdh : «.dh» hdr = encG T) (hpn : «MessageHeader.pn» hdr = 0)
    (hn : «.n» hdr = k) (nsk npk : Array Int) :
    ∃ s', ratchet_receive_key (D := Dp) (encSk x, pk, dhr, encR rk, cks, none, ns, 0, 0,
        Hax.repeat_ false 32, Hax.repeat_ (Hax.repeat_ 0 32) 32, Hax.repeat_ 0 32,
        Hax.repeat_ (Hax.repeat_ 0 32) 32) hdr nsk npk =
        some (s', encW (chainKey F (R.stretch (rk, CyclicGroup.elemPow T (decE x))).2 k)) ∧
      RecvInv F encS encW ∅ (R.stretch (rk, CyclicGroup.elemPow T (decE x))).2 (encG T) [k]
        nsk npk
        (kdf_rk (D := Dp) (encR (R.stretch (rk, CyclicGroup.elemPow T (decE x))).1)
          (dh (D := Dp) nsk (encG T))).1
        (some (kdf_rk (D := Dp) (encR (R.stretch (rk, CyclicGroup.elemPow T (decE x))).1)
          (dh (D := Dp) nsk (encG T))).2) 0 ns s' := by
  set σ := (R.stretch (rk, CyclicGroup.elemPow T (decE x))).2 with hσ
  have hnone : try_skipped_message_keys (encSk x, pk, dhr, encR rk, cks, none, ns, 0, 0,
      Hax.repeat_ false 32, Hax.repeat_ (Hax.repeat_ 0 32) 32, Hax.repeat_ 0 32,
      Hax.repeat_ (Hax.repeat_ 0 32) 32) hdr = none := by
    rw [try_skipped_none_iff]
    rintro j - ⟨hju, -⟩
    simp only [«.sk_used», index_repeat_false, Bool.false_eq_true] at hju
  have hnew : ∀ r, «.dhr» (encSk x, pk, dhr, encR rk, cks, none, ns, (0 : Int), (0 : Int),
      Hax.repeat_ false 32, Hax.repeat_ (Hax.repeat_ (0 : Int) 32) 32, Hax.repeat_ (0 : Int) 32,
      Hax.repeat_ (Hax.repeat_ (0 : Int) 32) 32) = some r → eq32 r («.dh» hdr) = false := by
    intro r hr
    rw [hdh]
    exact hdhr r hr
  rw [ratchet_receive_key_new _ _ _ _ hnone hnew, hpn,
    skip_message_keys_ckr_none _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]
  simp only [Option.bind_some, dh_ratchet_recv_half_enc h rk x T, hdh, ← hσ]
  set kr := kdf_rk (D := Dp) (encR (R.stretch (rk, CyclicGroup.elemPow T (decE x))).1)
    (dh (D := Dp) nsk (encG T)) with hkr
  have hsend : dh_ratchet_send_half (D := Dp) (encSk x, pk, some (encG T),
      encR (R.stretch (rk, CyclicGroup.elemPow T (decE x))).1, cks, some (encS σ), 0, 0, ns,
      Hax.repeat_ false 32, Hax.repeat_ (Hax.repeat_ 0 32) 32, Hax.repeat_ 0 32,
      Hax.repeat_ (Hax.repeat_ 0 32) 32) nsk npk =
      (nsk, npk, some (encG T), kr.1, some kr.2, some (encS σ), 0, 0, ns, Hax.repeat_ false 32,
        Hax.repeat_ (Hax.repeat_ 0 32) 32, Hax.repeat_ 0 32,
        Hax.repeat_ (Hax.repeat_ 0 32) 32) := by
    simp only [dh_ratchet_send_half, «.dhr», «.rk», «.ckr», «.ns», «.nr», «RatchetState.pn»,
      «.sk_used», «.sk_dh», «.sk_n», «.sk_mk», RatchetState, hkr]
  rw [hsend, hn]
  have hE : storeOf (nsk, npk, some (encG T), kr.1, some kr.2, some (encS σ), (0 : Int),
      (0 : Int), ns, Hax.repeat_ false 32, Hax.repeat_ (Hax.repeat_ (0 : Int) 32) 32,
      Hax.repeat_ (0 : Int) 32, Hax.repeat_ (Hax.repeat_ (0 : Int) 32) 32) = ∅ := by
    ext e
    simp only [mem_storeOf, «.sk_used», index_repeat_false, Bool.false_eq_true, false_and,
      and_false, exists_false, Finset.notMem_empty]
  have hI : SlotsInj (nsk, npk, some (encG T), kr.1, some kr.2, some (encS σ), (0 : Int),
      (0 : Int), ns, Hax.repeat_ false 32, Hax.repeat_ (Hax.repeat_ (0 : Int) 32) 32,
      Hax.repeat_ (0 : Int) 32, Hax.repeat_ (Hax.repeat_ (0 : Int) 32) 32) := by
    intro j l _ _ hj
    simp only [«.sk_used», index_repeat_false, Bool.false_eq_true] at hj
  obtain ⟨s', hs', hinjs⟩ := skip_message_keys_some (Dp := Dp) nsk npk kr.1 (some (encG T))
    (some kr.2) (encS σ) 0 0 ns _ _ _ _ (by grind) (by grind) (by grind) (by grind) hI
    (by simp [hE]) k (by omega) (by simp [hE]; omega)
  obtain ⟨-, u', sd', sn', sm', rfl, g1, g2, g3, g4, hst'⟩ :=
    skip_message_keys_enc h σ nsk npk kr.1 (some (encG T)) (some kr.2) 0 0 ns _ _ _ _
      (by grind) (by grind) (by grind) (by grind) k _ hs'
  rw [hs']
  simp only [Option.bind_some, «.ckr», Option.map_some, kdf_ck_enc h, «.dhs_sk», «.dhs_pk»,
    «.dhr», «.rk», «.cks», «.ns», «.nr», «RatchetState.pn», «.sk_used», «.sk_dh», «.sk_n»,
    «.sk_mk», RatchetState, Hax.add, Option.some.injEq, Prod.mk.injEq]
  have hk0 : ((k : Int) - 0).toNat = k := by omega
  rw [hk0] at hinjs hst' ⊢
  have hnext : nextPos [k] = k + 1 := by simp [nextPos]
  refine ⟨_, ⟨rfl, rfl⟩, u', sd', sn', sm', ?_, g1, g2, g3, g4,
    slotsInj_of_store rfl rfl rfl rfl hinjs, by simp, ?_⟩
  · rw [hnext, Function.iterate_succ_apply']
    push_cast
    simp only [zero_add]
  · refine (storeOf_eq_of_store (t := (nsk, npk, some (encG T), kr.1, some kr.2,
      some (encS ((fun s => (F.stretch s).2)^[k] σ)), 0, 0 + (k : Int), ns, u', sd', sn', sm'))
      rfl rfl rfl rfl).trans ?_
    rw [hst', hE, Finset.empty_union, pendingPos_singleton, Finset.empty_union]
    refine Finset.image_congr fun t _ => ?_
    simp only [keyTriple, Option.getD_some, zero_add]

/-! ## The receiver without its sending part -/

omit [SampleableType W] in
/-- The unfolding equation of `EpochInvO`: `RecvInv` for some sending part. -/
theorem epochInvO_iff_recvInv (O : Finset (Array Int × Int × Array Int)) (σ : Sa)
    (d : Array Int) (pre : List ℕ) (s : RatchetState_T) :
    EpochInvO F encS encW O σ d pre s ↔
      ∃ (sk pk rk : Array Int) (cks : Option (Array Int)) (ns pn : Int),
        RecvInv F encS encW O σ d pre sk pk rk cks ns pn s :=
  Iff.rfl

omit [SampleableType W] in
/-- `EpochInv` is `RecvInv` without stored keys of closed epochs, with the sending part
existentially quantified. -/
theorem epochInv_iff_recvInv (σ : Sa) (d : Array Int) (pre : List ℕ) (s : RatchetState_T) :
    EpochInv F encS encW σ d pre s ↔
      ∃ (sk pk rk : Array Int) (cks : Option (Array Int)) (ns pn : Int),
        RecvInv F encS encW ∅ σ d pre sk pk rk cks ns pn s := by
  rw [epochInv_iff_epochInvO_empty, epochInvO_iff_recvInv]

omit [SampleableType W] in
/-- **Receipt of a pending position.** A header with the receiver's remote ratchet key and a
pending position `k` takes the stored key of `k`, the encoded key `chainKey F σ k`. -/
theorem receive_key_stored (σ : Sa) (d : Array Int) (pre : List ℕ) (s : RatchetState_T)
    (hinv : EpochInv F encS encW σ d pre s) (k : ℕ) (hk : k < nextPos pre) (hkp : k ∉ pre)
    (hdr : MessageHeader_T) (hdh : «.dh» hdr = d) (hn : «.n» hdr = k) (nsk npk : Array Int) :
    ∃ s', ratchet_receive_key (D := Dp) s hdr nsk npk = some (s', encW (chainKey F σ k)) ∧
      EpochInv F encS encW σ d (k :: pre) s' := by
  obtain ⟨sk, pk, rk, cks, ns, pn, hinv⟩ := (epochInv_iff_recvInv σ d pre s).1 hinv
  obtain ⟨s', h1, h2⟩ := receive_key_stored_rv (Dp := Dp) ∅ σ d pre sk pk rk cks ns pn s hinv
    (by simp) k hk hkp hdr hdh hn nsk npk
  exact ⟨s', h1, (epochInv_iff_recvInv σ d _ s').2 ⟨sk, pk, rk, cks, ns, pn, h2⟩⟩

/-- **Receipt at or beyond the receiving counter.** A header with the receiver's remote ratchet
key and a position `k ≥ nextPos pre`, at most `MAX_SKIP` beyond it and with room in the store
for the skipped keys, steps the receiving chain to `k`, stores the keys of the skipped positions
and returns the encoded key `chainKey F σ k`. -/
theorem receive_key_ahead
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (σ : Sa) (d : Array Int) (pre : List ℕ) (s : RatchetState_T)
    (hinv : EpochInv F encS encW σ d pre s) (k : ℕ) (hk : nextPos pre ≤ k)
    (hskip : k - nextPos pre ≤ 16) (hcap : (pendingPos pre).card + (k - nextPos pre) ≤ 32)
    (hdr : MessageHeader_T) (hdh : «.dh» hdr = d) (hn : «.n» hdr = k) (nsk npk : Array Int) :
    ∃ s', ratchet_receive_key (D := Dp) s hdr nsk npk = some (s', encW (chainKey F σ k)) ∧
      EpochInv F encS encW σ d (k :: pre) s' := by
  obtain ⟨sk, pk, rk, cks, ns, pn, hinv⟩ := (epochInv_iff_recvInv σ d pre s).1 hinv
  obtain ⟨s', h1, h2⟩ := receive_key_ahead_rv h ∅ σ d pre sk pk rk cks ns pn s hinv (by simp) k
    hk hskip (by simpa using hcap) hdr hdh hn nsk npk
  exact ⟨s', h1, (epochInv_iff_recvInv σ d _ s').2 ⟨sk, pk, rk, cks, ns, pn, h2⟩⟩

/-- **The first receipt of the responder.** At the state of `ratchet_init_bob` from the encoded
root key `rk` and the secret key `xb`, a header with the encoded ratchet key `T`, `pn = 0` and a
position `k ≤ MAX_SKIP` runs the Diffie–Hellman ratchet, whose receiving chain starts at the
state `σ` of the root KDF at `rk` on `T ^ decE xb`, steps it to `k` and returns the encoded key
`chainKey F σ k`. -/
theorem receive_key_first
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (rk : RK) (xb : Sk) (pkB : Array Int) (T : G) (k : ℕ) (hk : k ≤ 16)
    (hdr : MessageHeader_T) (hdh : «.dh» hdr = encG T) (hpn : «MessageHeader.pn» hdr = 0)
    (hn : «.n» hdr = k) (nsk npk : Array Int) :
    ∃ s', ratchet_receive_key (D := Dp) (ratchet_init_bob (encR rk) (encSk xb) pkB) hdr nsk npk =
        some (s', encW (chainKey F (R.stretch (rk, CyclicGroup.elemPow T (decE xb))).2 k)) ∧
      EpochInv F encS encW (R.stretch (rk, CyclicGroup.elemPow T (decE xb))).2 (encG T) [k]
        s' := by
  obtain ⟨s', h1, h2⟩ := receive_key_fresh h rk xb pkB none none 0 T (by simp) k hk hdr hdh hpn
    hn nsk npk
  exact ⟨s', h1, (epochInv_iff_recvInv _ _ _ s').2 ⟨_, _, _, _, _, _, h2⟩⟩

/-- **The first receipt of a new epoch.** At a receiver state of `EpochInvO O σ d pre` with the
encoded secret key `x` and the encoded root key `rk0`, a header with a new encoded ratchet key
`T` (a 32-byte array different from `d` and from the keys of `O`, all 32-byte arrays),
`pn ≥ nextPos pre` within `MAX_SKIP`, and a position `n ≤ MAX_SKIP`, with room in the store,
skips the old chain to `pn` and stores its keys, runs the Diffie–Hellman ratchet, whose new
receiving chain starts at the state `σ'` of the root KDF at `rk0` on `T ^ decE x`, steps it to
`n` and returns `chainKey F σ' n`. The new state satisfies `EpochInvO` for the new epoch, with
the pending keys of the old chain among the stored keys of closed epochs. -/
theorem receive_key_new_epoch
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (O : Finset (Array Int × Int × Array Int)) (σ : Sa) (d : Array Int) (pre : List ℕ)
    (s : RatchetState_T) (hinv : EpochInvO F encS encW O σ d pre s) (rk₀ : RK) (x : Sk)
    (hsk : «.dhs_sk» s = encSk x) (hrk : «.rk» s = encR rk₀) (T : G) (hdB : Bytes32 d)
    (hTB : Bytes32 (encG T)) (hOB : ∀ e ∈ O, Bytes32 e.1) (hOT : ∀ e ∈ O, e.1 ≠ encG T)
    (hdT : d ≠ encG T) (pn n : ℕ) (hpp : nextPos pre ≤ pn) (hpn16 : pn - nextPos pre ≤ 16)
    (hn16 : n ≤ 16) (hcap : O.card + (pendingPos pre).card + (pn - nextPos pre) + n ≤ 32)
    (hdr : MessageHeader_T) (hdh : «.dh» hdr = encG T) (hpn : «MessageHeader.pn» hdr = pn)
    (hn : «.n» hdr = n) (nsk npk : Array Int) :
    ∃ s', ratchet_receive_key (D := Dp) s hdr nsk npk =
        some (s', encW (chainKey F (R.stretch (rk₀, CyclicGroup.elemPow T (decE x))).2 n)) ∧
      EpochInvO F encS encW
        (O ∪ (pendingPos pre ∪ (Finset.range (pn - nextPos pre)).image (nextPos pre + ·)).image
          (keyTriple F encW σ d))
        (R.stretch (rk₀, CyclicGroup.elemPow T (decE x))).2 (encG T) [n] s' := by
  obtain ⟨sk, pk, rk, cks, ns, pnS, hinv⟩ := (epochInvO_iff_recvInv O σ d pre s).1 hinv
  have hkeys : sk = encSk x ∧ rk = encR rk₀ := by
    obtain ⟨u, sd, sn, sm, rfl, -⟩ := hinv
    exact ⟨hsk, hrk⟩
  obtain ⟨rfl, rfl⟩ := hkeys
  obtain ⟨s', h1, h2⟩ := receive_key_new_epoch_rv h O σ d pre pk cks ns pnS s rk₀ x hinv T hdB
    hTB hOB hOT hdT pn n hpp hpn16 hn16 hcap hdr hdh hpn hn nsk npk
  exact ⟨s', h1, (epochInvO_iff_recvInv _ _ _ _ s').2 ⟨_, _, _, _, _, _, h2⟩⟩

omit [SampleableType W] in
/-- **Receipt of a stored key of a closed epoch.** At a receiver state of `EpochInvO O σ d pre`
whose stored ratchet keys are 32-byte arrays, a header with the ratchet key `dₒ` and the
position `j` of a triple `(dₒ, j, mk)` of `O`, the only triple of `O` with this key and
position, takes `mk` from the store; the new state satisfies `EpochInvO` with that triple
removed from `O`. -/
theorem receive_key_closed (O : Finset (Array Int × Int × Array Int)) (σ : Sa) (d : Array Int)
    (pre : List ℕ) (s : RatchetState_T) (hinv : EpochInvO F encS encW O σ d pre s)
    (hdB : Bytes32 d) (hOB : ∀ e ∈ O, Bytes32 e.1) (dₒ : Array Int) (j : Int)
    (mk : Array Int) (hmem : (dₒ, j, mk) ∈ O)
    (hfun : ∀ e ∈ O, e.1 = dₒ → e.2.1 = j → e = (dₒ, j, mk))
    (hdr : MessageHeader_T) (hdh : «.dh» hdr = dₒ) (hn : «.n» hdr = j) (nsk npk : Array Int) :
    ∃ s', ratchet_receive_key (D := Dp) s hdr nsk npk = some (s', mk) ∧
      EpochInvO F encS encW (O.erase (dₒ, j, mk)) σ d pre s' := by
  obtain ⟨sk, pk, rk, cks, ns, pn, hinv⟩ := (epochInvO_iff_recvInv O σ d pre s).1 hinv
  obtain ⟨s', h1, h2⟩ := receive_key_closed_rv (Dp := Dp) O σ d pre sk pk rk cks ns pn s hinv
    hdB hOB dₒ j mk hmem hfun hdr hdh hn nsk npk
  exact ⟨s', h1, (epochInvO_iff_recvInv _ _ _ _ s').2 ⟨_, _, _, _, _, _, h2⟩⟩

end Epoch

/-! ## Runs of the two parties -/

variable (Dp : Type) [Inhabited Dp] [DoubleRatchetDeps Dp]

/-- The sender's run: `ratchet_encrypt` on each plaintext of the list in turn under the
associated data `ad` and the plaintext length `ptLen`, with the headers, ciphertexts and
ciphertext lengths it returns; nothing when a step refuses. -/
def sendRun (ad : Array Int) (ptLen : Int) :
    RatchetState_T → List (Array Int) →
    Option (RatchetState_T × List (MessageHeader_T × Array Int × Int))
  | s, [] => some (s, [])
  | s, pt :: pts => (ratchet_encrypt (D := Dp) s pt ptLen ad).bind fun r =>
      (sendRun ad ptLen r.1 pts).map fun q => (q.1, (r.2.1, r.2.2.1, r.2.2.2) :: q.2)

/-- The receiver's run: `ratchet_decrypt` on each delivered message (header, ciphertext and
ciphertext length) in turn under the associated data `ad`, with the new key pair given beside
the message, and the plaintexts and lengths it returns; nothing when a step refuses. -/
def recvRun (ad : Array Int) : RatchetState_T →
    List ((MessageHeader_T × Array Int × Int) × Array Int × Array Int) →
    Option (RatchetState_T × List (Array Int × Int))
  | s, [] => some (s, [])
  | s, (m, nsk, npk) :: rest =>
      (ratchet_decrypt (D := Dp) s m.1 m.2.1 m.2.2 ad nsk npk).bind fun r =>
        (recvRun ad r.1 rest).map fun q => (q.1, (r.2.1, r.2.2) :: q.2)

/-- One input of a party: a plaintext to send, or a message (header, ciphertext and ciphertext
length) to receive with the new key pair for a ratchet step. -/
inductive PartyIn where
  /-- Send the plaintext `pt`. -/
  | send (pt : Array Int)
  /-- Receive the message `m`, with the new key pair `(nsk, npk)`. -/
  | recv (m : MessageHeader_T × Array Int × Int) (nsk npk : Array Int)

/-- One output of a party: a sent message, or a received plaintext and its length. -/
inductive PartyOut where
  /-- The sent message `m`. -/
  | sent (m : MessageHeader_T × Array Int × Int)
  /-- The received plaintext `pt` of length `len`. -/
  | got (pt : Array Int) (len : Int)

/-- The run of one party: `ratchet_encrypt` on each plaintext to send and `ratchet_decrypt` on
each message to receive, in turn, under the associated data `ad` and the plaintext length
`ptLen`, with the outputs they return; nothing when a step refuses. -/
def partyRun (ad : Array Int) (ptLen : Int) :
    RatchetState_T → List PartyIn → Option (RatchetState_T × List PartyOut)
  | s, [] => some (s, [])
  | s, .send pt :: rest => (ratchet_encrypt (D := Dp) s pt ptLen ad).bind fun r =>
      (partyRun ad ptLen r.1 rest).map fun q => (q.1, .sent (r.2.1, r.2.2.1, r.2.2.2) :: q.2)
  | s, .recv m nsk npk :: rest =>
      (ratchet_decrypt (D := Dp) s m.1 m.2.1 m.2.2 ad nsk npk).bind fun r =>
        (partyRun ad ptLen r.1 rest).map fun q => (q.1, .got r.2.1 r.2.2 :: q.2)

/-- The previous chain length in the headers of the epoch `e`: `0` in the epochs `0` and `1`,
and the number `N (e - 2)` of messages of the sender's previous sending epoch otherwise. -/
def pnOf (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | e + 2 => N e

/-- The bookkeeping of a party: its current receiving epoch (none before its first receipt),
the positions delivered in it, the pending pairs (epoch, position) of its closed receiving
epochs, its current sending epoch and the number of messages sent in it. -/
structure Book where
  /-- The current receiving epoch. -/
  rcv : Option ℕ
  /-- The positions delivered in the current receiving epoch. -/
  pre : List ℕ
  /-- The pending pairs (epoch, position) of the closed receiving epochs. -/
  O : Finset (ℕ × ℕ)
  /-- The current sending epoch. -/
  snd : ℕ
  /-- The number of messages sent in the current sending epoch. -/
  ns : ℕ

/-- **An honest run of a party.** The party `p` (`1` for the initiator, `0` for the responder)
receives the epochs `p, p + 2, …` and sends the epochs `p + 1, p + 3, …` (the initiator also the
epoch `0`). The epoch `e` has `N e` messages; its message at the position `k` is `msg e k` with
the plaintext `pt e k` of length `len`, and the receiver of `e` holds the key pair `kp (e + 2)`
for its ratchet step. From the bookkeeping `b`, the list `io` of inputs and expected outputs is
admissible: a send takes the next position of the sending epoch (the responder sends after its
first receipt); a receipt is the first of the party (epoch `p`, position at most `MAX_SKIP`), of
the current epoch (a position not yet delivered; one at or beyond the receiving counter skips at
most `MAX_SKIP` positions and leaves at most `MAX_STORED` keys pending), of the next epoch
`c + 2` (the old chain is skipped to `N c` within `MAX_SKIP`, the new one to its position within
`MAX_SKIP`, and at most `MAX_STORED` keys are pending; the sending epoch has its `N` messages),
or a pending position of a closed epoch. The predicate does not refer to the run of the peer: a
received position may be one that no send of the peer's run produced, and in the epoch being
received it may be at or beyond `N e`. -/
inductive PRun (N : ℕ → ℕ) (p : ℕ) (msg : ℕ → ℕ → MessageHeader_T × Array Int × Int)
    (pt : ℕ → ℕ → Array Int) (len : Int) (kp : ℕ → Array Int × Array Int) :
    Book → List (PartyIn × PartyOut) → Prop
  /-- The empty run. -/
  | nil (b : Book) : PRun N p msg pt len kp b []
  /-- A send at the next position of the sending epoch. -/
  | send (b : Book) (rest : List (PartyIn × PartyOut)) (hs : b.rcv.isSome ∨ p = 1)
      (hrest : PRun N p msg pt len kp { b with ns := b.ns + 1 } rest) :
      PRun N p msg pt len kp b ((.send (pt b.snd b.ns), .sent (msg b.snd b.ns)) :: rest)
  /-- The first receipt of the party. -/
  | first (b : Book) (rest : List (PartyIn × PartyOut)) (k : ℕ) (hr : b.rcv = none)
      (hk : k ≤ 16) (hns : b.ns = pnOf N (p + 1))
      (hrest : PRun N p msg pt len kp ⟨some p, [k], ∅, p + 1, 0⟩ rest) :
      PRun N p msg pt len kp b
        ((.recv (msg p k) (kp (p + 2)).1 (kp (p + 2)).2, .got (pt p k) len) :: rest)
  /-- A receipt in the current receiving epoch. -/
  | cur (b : Book) (rest : List (PartyIn × PartyOut)) (c k : ℕ) (hr : b.rcv = some c)
      (hkp : k ∉ b.pre)
      (hb : nextPos b.pre ≤ k → k - nextPos b.pre ≤ 16 ∧
        b.O.card + (pendingPos b.pre).card + (k - nextPos b.pre) ≤ 32)
      (hrest : PRun N p msg pt len kp { b with pre := k :: b.pre } rest) :
      PRun N p msg pt len kp b
        ((.recv (msg c k) (kp (c + 2)).1 (kp (c + 2)).2, .got (pt c k) len) :: rest)
  /-- The first receipt of the next receiving epoch. -/
  | next (b : Book) (rest : List (PartyIn × PartyOut)) (c k : ℕ) (hr : b.rcv = some c)
      (hk : k ≤ 16) (hpp : nextPos b.pre ≤ N c) (hskip : N c - nextPos b.pre ≤ 16)
      (hcap : b.O.card + (pendingPos b.pre).card + (N c - nextPos b.pre) + k ≤ 32)
      (hns : b.ns = N (c + 1))
      (hrest : PRun N p msg pt len kp
        ⟨some (c + 2), [k], b.O ∪ (pendingPos b.pre ∪
          (Finset.range (N c - nextPos b.pre)).image (nextPos b.pre + ·)).image (c, ·),
          c + 3, 0⟩ rest) :
      PRun N p msg pt len kp b
        ((.recv (msg (c + 2) k) (kp (c + 4)).1 (kp (c + 4)).2, .got (pt (c + 2) k) len) :: rest)
  /-- A receipt of a pending position of a closed receiving epoch. -/
  | closed (b : Book) (rest : List (PartyIn × PartyOut)) (e k : ℕ) (hO : (e, k) ∈ b.O)
      (hrest : PRun N p msg pt len kp { b with O := b.O.erase (e, k) } rest) :
      PRun N p msg pt len kp b
        ((.recv (msg e k) (kp (e + 2)).1 (kp (e + 2)).2, .got (pt e k) len) :: rest)

variable {Dp}

section Correct

variable {RK Sa W Ct Sk A Hd : Type} [SampleableType W] {G : Type} [CG : CyclicGroup G]
  {R : PRGDef (RK × G) (RK × Sa)} {F : PRGDef Sa (W × Sa)} {D : AEADDef W Ct (A × Hd)}
  {ptLen : Int} {encR : RK → Array Int} {encG : G → Array Int} {encSk : Sk → Array Int}
  {decE : Sk → CG.Exp} {encS : Sa → Array Int} {encW : W → Array Int}
  {encPt : W → Array Int} {encC : Ct → Array Int} {encAD : A → Array Int}
  {encH : Hd → MessageHeader_T}

variable (F D encC) in
/-- The message at the position `k` of the sending chain from `σ` under the sender's public key
`pk` and the previous chain length `pn`: the header `(pk, pn, k)`, the encryption of `m` under
`chainKey F σ k` at the associated data `(a, decH (pk, pn, k))` and the ciphertext length
`ct_len ptLen`. -/
def chainOut (decH : MessageHeader_T → Hd) (pk : Array Int) (pn : Int) (σ : Sa) (a : A)
    (ptLen : Int) (m : W) (k : ℕ) : MessageHeader_T × Array Int × Int :=
  (MessageHeader pk pn k,
    encC (D.encrypt (chainKey F σ k) m (a, decH (MessageHeader pk pn k))), ct_len ptLen)

variable (F D encC) in
/-- The message at the position `k` of the first sending chain from `σ` under the sender's
public key `pk`: `chainOut` with `pn = 0`. -/
def epochOut (decH : MessageHeader_T → Hd) (pk : Array Int) (σ : Sa) (a : A) (ptLen : Int)
    (m : W) (k : ℕ) : MessageHeader_T × Array Int × Int :=
  chainOut F D encC decH pk 0 σ a ptLen m k

/-- **The sender's run in one chain.** From a state whose sending chain stands at the position
`j` of the chain from `σ`, with `ns = j` and `pn = 0`, sending the plaintexts of the positions
`j, …, j + n - 1` returns the messages `epochOut` of these positions, provided that `decH`
inverts the header encoding at the headers `(pk, 0, i)` of the chain. -/
theorem sendRun_enc
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (decH : MessageHeader_T → Hd) {pk : Array Int}
    (hH : ∀ i : ℕ, encH (decH (MessageHeader pk 0 i)) = MessageHeader pk 0 i)
    (σ : Sa) (a : A) (ms : ℕ → W)
    (n : ℕ) : ∀ (j : ℕ) (sk rk : Array Int) (dhr ckr : Option (Array Int)) (nr : Int)
    (u : Array Bool) (sd : Array (Array Int)) (sn : Array Int) (sm : Array (Array Int)),
    ∃ s', sendRun Dp (encAD a) ptLen
      (sk, pk, dhr, rk, some (encS ((fun s => (F.stretch s).2)^[j] σ)), ckr, (j : Int), nr, 0, u,
        sd, sn, sm) ((List.range' j n).map fun i => encPt (ms i)) =
      some (s', (List.range' j n).map fun i => epochOut F D encC decH pk σ a ptLen (ms i) i) := by
  induction n with
  | zero => intro j sk rk dhr ckr nr u sd sn sm; exact ⟨_, rfl⟩
  | succ n ih =>
    intro j sk rk dhr ckr nr u sd sn sm
    have hh : encH (decH (MessageHeader pk 0 j)) = (pk, 0, (j : Int)) := hH j
    obtain ⟨s', hs'⟩ := ih (j + 1) sk rk dhr ckr nr u sd sn sm
    refine ⟨s', ?_⟩
    simp only [List.range'_succ, List.map_cons, sendRun,
      ratchet_encrypt_enc h _ (ms j) a _ sk pk rk dhr ckr _ nr 0 u sd sn sm hh, Option.bind_some]
    rw [← Function.iterate_succ_apply' (f := fun s => (F.stretch s).2),
      show (j : Int) + 1 = ((j + 1 : ℕ) : Int) by push_cast; rfl, hs', hh]
    rfl

/-- **The receiver's run within one epoch.** From a receiver state of `EpochInv` after the
deliveries `pre`, an admissible schedule `rest` of messages `epochOut` of the chain from `σ`
under the remote ratchet key `pk` decrypts every delivered message to its plaintext, provided
that `decH` inverts the header encoding at the headers `(pk, 0, i)` of the chain and that the
AEAD is correct after the plaintext encoding `encPt`. -/
theorem recvRun_epoch
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (decH : MessageHeader_T → Hd) {pk : Array Int}
    (hH : ∀ i : ℕ, encH (decH (MessageHeader pk 0 i)) = MessageHeader pk 0 i)
    (hD : ∀ k m ad, (D.decrypt k (D.encrypt k m ad) ad).map encPt = some (encPt m))
    (σ : Sa) (a : A) (ms : ℕ → W) (N : ℕ) (keys : ℕ → Array Int × Array Int)
    (rest : List ℕ) : ∀ (pre : List ℕ) (s : RatchetState_T), EpochInv F encS encW σ pk pre s →
    SchedOK N pre rest →
    ∃ s', recvRun Dp (encAD a) s
      (rest.map fun k => (epochOut F D encC decH pk σ a ptLen (ms k) k, keys k)) =
      some (s', rest.map fun k => (encPt (ms k), ptLen)) := by
  induction rest with
  | nil => intro pre s _ _; exact ⟨s, rfl⟩
  | cons k rest ih =>
    intro pre s hinv hsch
    obtain ⟨-, hkp, hb, hrest⟩ := hsch
    have hstep : ∃ s', ratchet_receive_key (D := Dp) s (MessageHeader pk 0 k) (keys k).1
        (keys k).2 = some (s', encW (chainKey F σ k)) ∧
        EpochInv F encS encW σ pk (k :: pre) s' := by
      by_cases hk : k < nextPos pre
      · exact receive_key_stored σ pk pre s hinv k hk hkp _ rfl rfl _ _
      · obtain ⟨hb1, hb2⟩ := hb (by omega)
        exact receive_key_ahead h σ pk pre s hinv k (by omega) hb1 hb2 _ rfl rfl _ _
    obtain ⟨s₁, hrk, hinv₁⟩ := hstep
    have hdec : ratchet_decrypt (D := Dp) s (epochOut F D encC decH pk σ a ptLen (ms k) k).1
        (epochOut F D encC decH pk σ a ptLen (ms k) k).2.1
        (epochOut F D encC decH pk σ a ptLen (ms k) k).2.2 (encAD a) (keys k).1 (keys k).2 =
        some (s₁, encPt (ms k), ptLen) :=
      decrypt_of_receive_key h decH (hH k) hD s s₁ _ (ms k) a _ _ hrk
    obtain ⟨s', hs'⟩ := ih (k :: pre) s₁ hinv₁ hrest
    refine ⟨s', ?_⟩
    simp only [List.map_cons, recvRun, hdec, Option.bind_some, hs', Option.map_some]

/-- **Immediate decryption within the first epoch.** Alice, initialised by `ratchet_init_alice`
from the encoded root key `encR rk`, Bob's public key `encG (g ^ decE xb)` and her key pair
`(encSk xa, encG (g ^ decE xa))`, sends the plaintexts `ms 0, …, ms (N - 1)` by
`ratchet_encrypt`: she returns the messages `epochOut` of the chain from
`σ = (R.stretch (rk, (g ^ decE xa) ^ decE xb)).2`. Bob, initialised by `ratchet_init_bob` from
the same root key and his key pair, receives these messages by `ratchet_decrypt` in the order of
an admissible schedule `sched` (`SchedOK N [] sched`), with the new key pair `keys k` beside the
message of position `k`, and returns the encoded plaintext `encPt (ms k)` of every delivered
message. The hypotheses are

* `h` — the equations `DrHom` of the primitives;
* `hH` — `decH` inverts the header encoding `encH` at the headers `(encG (g ^ decE xa), 0, k)`
  of the chain;
* `hD` — decryption under `D` of an honest ciphertext returns a plaintext with the encoding
  `encPt` of the encrypted one. -/
theorem immediate_decryption_epoch
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (decH : MessageHeader_T → Hd) (rk : RK) (xa xb : Sk)
    (hH : ∀ k : ℕ, encH (decH (MessageHeader (encG (CG.pow (decE xa))) 0 k)) =
      MessageHeader (encG (CG.pow (decE xa))) 0 k)
    (hD : ∀ k m ad, (D.decrypt k (D.encrypt k m ad) ad).map encPt = some (encPt m))
    (a : A) (N : ℕ) (ms : ℕ → W) (sched : List ℕ)
    (keys : ℕ → Array Int × Array Int) (hsch : SchedOK N [] sched) :
    (∃ sA, sendRun Dp (encAD a) ptLen
        (ratchet_init_alice (D := Dp) (encR rk) (encG (CG.pow (decE xb))) (encSk xa)
          (encG (CG.pow (decE xa)))) ((List.range N).map fun i => encPt (ms i)) =
      some (sA, (List.range N).map fun k => epochOut F D encC decH (encG (CG.pow (decE xa)))
        (R.stretch (rk, CyclicGroup.elemPow (CG.pow (decE xa)) (decE xb))).2 a ptLen (ms k) k)) ∧
    ∃ sB, recvRun Dp (encAD a) (ratchet_init_bob (encR rk) (encSk xb) (encG (CG.pow (decE xb))))
        (sched.map fun k => (epochOut F D encC decH (encG (CG.pow (decE xa)))
          (R.stretch (rk, CyclicGroup.elemPow (CG.pow (decE xa)) (decE xb))).2 a ptLen (ms k) k,
          keys k)) =
      some (sB, sched.map fun k => (encPt (ms k), ptLen)) := by
  refine ⟨?_, ?_⟩
  · rw [ratchet_init_alice_enc h, elemPow_pow_comm (decE xb) (decE xa), List.range_eq_range']
    simpa only [Function.iterate_zero, id, Nat.cast_zero, RatchetState] using
      sendRun_enc h decH hH (R.stretch (rk, CyclicGroup.elemPow (CG.pow (decE xa)) (decE xb))).2
        a ms N 0 _ _ _ none 0 _ _ _ _
  · cases sched with
    | nil => exact ⟨_, rfl⟩
    | cons k rest =>
      obtain ⟨-, -, hb, hrest⟩ := hsch
      obtain ⟨hb1, -⟩ := hb (Nat.zero_le k)
      obtain ⟨s₁, hrk, hinv₁⟩ := receive_key_first (Dp := Dp) h rk xb (encG (CG.pow (decE xb)))
        (CG.pow (decE xa)) k hb1 (MessageHeader (encG (CG.pow (decE xa))) 0 k)
        rfl rfl rfl (keys k).1 (keys k).2
      have hdec : ratchet_decrypt (D := Dp)
          (ratchet_init_bob (encR rk) (encSk xb) (encG (CG.pow (decE xb))))
          (epochOut F D encC decH (encG (CG.pow (decE xa)))
            (R.stretch (rk, CyclicGroup.elemPow (CG.pow (decE xa)) (decE xb))).2 a ptLen
            (ms k) k).1
          (epochOut F D encC decH (encG (CG.pow (decE xa)))
            (R.stretch (rk, CyclicGroup.elemPow (CG.pow (decE xa)) (decE xb))).2 a ptLen
            (ms k) k).2.1
          (epochOut F D encC decH (encG (CG.pow (decE xa)))
            (R.stretch (rk, CyclicGroup.elemPow (CG.pow (decE xa)) (decE xb))).2 a ptLen
            (ms k) k).2.2 (encAD a) (keys k).1 (keys k).2 =
          some (s₁, encPt (ms k), ptLen) :=
        decrypt_of_receive_key h decH (hH k) hD _ s₁ _ (ms k) a _ _ hrk
      obtain ⟨s', hs'⟩ := recvRun_epoch h decH hH hD _ a ms N keys rest [k] s₁ hinv₁ hrest
      refine ⟨s', ?_⟩
      simp only [List.map_cons, recvRun, hdec, Option.bind_some, hs', Option.map_some]

/-! ## The epochs of the two parties -/

variable (encG decE) in
/-- The encoded public ratchet key of the epoch key `y e`. The key `y 0` is the responder's
initial key, `y 1` the initiator's, and `y (e + 2)` the key the receiver of the epoch `e` takes
at its first receipt of `e`; the sender of the epoch `e` holds `y (e + 1)`. -/
def ratchetPk (y : ℕ → Sk) (e : ℕ) : Array Int := encG (CG.pow (decE (y e)))

variable (decE) in
/-- The Diffie–Hellman element of the epoch `e`: `(g ^ y (e + 1)) ^ y e`. -/
def sharedEl (y : ℕ → Sk) (e : ℕ) : G :=
  CyclicGroup.elemPow (CG.pow (decE (y (e + 1)))) (decE (y e))

variable (R decE) in
/-- The root chain: the root key `rk` before the epoch `0`, and the root key of `R` on the
Diffie–Hellman element of each epoch. -/
def rootKey (y : ℕ → Sk) (rk : RK) : ℕ → RK
  | 0 => rk
  | e + 1 => (R.stretch (rootKey y rk e, sharedEl decE y e)).1

variable (R decE) in
/-- The state of the message chain of the epoch `e`, which both parties derive. -/
def epochChain (y : ℕ → Sk) (rk : RK) (e : ℕ) : Sa :=
  (R.stretch (rootKey R decE y rk e, sharedEl decE y e)).2

variable (R F D encG decE encC) in
/-- The honest message of the epoch `e` at the position `k`: `chainOut` under the sender's
public key `ratchetPk (e + 1)`, the previous chain length `pnOf N e` and the chain of the epoch,
with the plaintext `ms e k`. -/
def honestMsg (decH : MessageHeader_T → Hd) (y : ℕ → Sk) (rk : RK) (N : ℕ → ℕ) (a : A)
    (ptLen : Int) (ms : ℕ → ℕ → W) (e k : ℕ) : MessageHeader_T × Array Int × Int :=
  chainOut F D encC decH (ratchetPk encG decE y (e + 1)) (pnOf N e : ℕ) (epochChain R decE y rk e)
    a ptLen (ms e k) k

variable (R F encW encG decE) in
/-- The stored triples of the pending pairs `O` of (epoch, position). -/
def closedTriples (y : ℕ → Sk) (rk : RK) (O : Finset (ℕ × ℕ)) :
    Finset (Array Int × Int × Array Int) :=
  O.image fun ek => keyTriple F encW (epochChain R decE y rk ek.1)
    (ratchetPk encG decE y (ek.1 + 1)) ek.2

variable (R F encR encS encW encG encSk decE) in
/-- **The state of a party.** Before its first receipt, the party `p` holds its initial key pair
`y p`, the root key `rootKey p`, a remote ratchet key other than `ratchetPk (p + 1)`, no
receiving chain and an empty store; the initiator (`p = 1`) sends in the epoch `0`. After a
receipt in the epoch `c`, it holds the receiving state `RecvInv` of `c` with the stored keys of
its pending closed pairs (of earlier epochs), the key pair `y (c + 2)`, the root key
`rootKey (c + 2)` and the sending chain of the epoch `c + 1` at its sending counter. -/
def PartyInv (y : ℕ → Sk) (rk : RK) (N : ℕ → ℕ) (p : ℕ) (b : Book) (s : RatchetState_T) :
    Prop :=
  match b.rcv with
  | none => ∃ (dhr cks : Option (Array Int)),
      s = (encSk (y p), ratchetPk encG decE y p, dhr, encR (rootKey R decE y rk p), cks, none,
        (b.ns : Int), 0, 0, Hax.repeat_ false 32, Hax.repeat_ (Hax.repeat_ 0 32) 32,
        Hax.repeat_ 0 32, Hax.repeat_ (Hax.repeat_ 0 32) 32) ∧ b.O = ∅ ∧
      (∀ r, dhr = some r → eq32 r (ratchetPk encG decE y (p + 1)) = false) ∧
      (p = 1 → b.snd = 0 ∧
        cks = some (encS ((fun s => (F.stretch s).2)^[b.ns] (epochChain R decE y rk 0))))
  | some c => b.snd = c + 1 ∧ (∀ ek ∈ b.O, ek.1 < c) ∧
      RecvInv F encS encW (closedTriples R F encG decE encW y rk b.O) (epochChain R decE y rk c)
        (ratchetPk encG decE y (c + 1)) b.pre (encSk (y (c + 2))) (ratchetPk encG decE y (c + 2))
        (encR (rootKey R decE y rk (c + 2)))
        (some (encS ((fun s => (F.stretch s).2)^[b.ns] (epochChain R decE y rk (c + 1)))))
        b.ns (pnOf N (c + 1)) s

/-- **A send of a party.** At a state of `PartyInv` that may send, `ratchet_encrypt` of the
plaintext `encPt (ms snd ns)` returns the honest message of the sending epoch at the sending
counter, and the state of the bookkeeping with the counter incremented, provided that `decH`
inverts the header encoding at the honest headers. -/
theorem party_send
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (decH : MessageHeader_T → Hd) (y : ℕ → Sk) (rk : RK) (N : ℕ → ℕ)
    (hH : ∀ e k : ℕ,
      encH (decH (MessageHeader (ratchetPk encG decE y (e + 1)) (pnOf N e : ℕ) k)) =
        MessageHeader (ratchetPk encG decE y (e + 1)) (pnOf N e : ℕ) k)
    (a : A) (ms : ℕ → ℕ → W) (p : ℕ) (b : Book) (hs : b.rcv.isSome ∨ p = 1)
    (s : RatchetState_T) (hinv : PartyInv R F encR encG encSk decE encS encW y rk N p b s) :
    ∃ s₁, ratchet_encrypt (D := Dp) s (encPt (ms b.snd b.ns)) ptLen (encAD a) =
        some (s₁, honestMsg R F D encG decE encC decH y rk N a ptLen ms b.snd b.ns) ∧
      PartyInv R F encR encG encSk decE encS encW y rk N p { b with ns := b.ns + 1 } s₁ := by
  have hcast : (b.ns : Int) + 1 = ((b.ns + 1 : ℕ) : Int) := by push_cast; rfl
  unfold PartyInv at hinv ⊢
  rcases hrcv : b.rcv with _ | c
  · rw [hrcv] at hinv hs
    have hp1 : p = 1 := by simpa using hs
    subst hp1
    obtain ⟨dhr, cks, rfl, hO, hdhr, hA⟩ := hinv
    obtain ⟨hsnd, rfl⟩ := hA rfl
    rw [hsnd]
    have hh : encH (decH (MessageHeader (ratchetPk encG decE y (0 + 1))
        ((pnOf N 0 : ℕ) : Int) (b.ns : Int))) = (ratchetPk encG decE y 1, 0, (b.ns : Int)) := by
      rw [hH]
      rfl
    rw [ratchet_encrypt_enc h _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ hh, hH]
    refine ⟨_, rfl, ?_⟩
    refine ⟨dhr, some (encS ((fun s => (F.stretch s).2)^[b.ns + 1] (epochChain R decE y rk 0))),
      ?_, hO, hdhr, fun _ => ⟨rfl, rfl⟩⟩
    rw [hcast, Function.iterate_succ_apply']
  · rw [hrcv] at hinv
    obtain ⟨hsnd, hlt, u, sd, sn, sm, rfl, hu, hd, hn, hm, hinj, hOd, hst⟩ := hinv
    rw [hsnd]
    have hh : encH (decH (MessageHeader (ratchetPk encG decE y (c + 1 + 1))
        ((pnOf N (c + 1) : ℕ) : Int) (b.ns : Int))) =
        (ratchetPk encG decE y (c + 2), ((pnOf N (c + 1) : ℕ) : Int), (b.ns : Int)) := by
      rw [hH]
      rfl
    rw [ratchet_encrypt_enc h _ _ a _ _ _ _ _ _ _ _ _ _ _ _ _ hh, hH]
    refine ⟨_, rfl, ?_⟩
    · refine ⟨rfl, hlt, u, sd, sn, sm, ?_, hu, hd, hn, hm,
        slotsInj_of_store rfl rfl rfl rfl hinj, hOd,
        (storeOf_eq_of_store rfl rfl rfl rfl).trans hst⟩
      rw [hcast, Function.iterate_succ_apply']

/-- **Root-chain agreement at the sending half.** The root step of the receiver of the epoch
`e` with its new key `y (e + 2)` on the sender's public key `ratchetPk (e + 1)`, from the root key
`rootKey (e + 1)`, is the root key `rootKey (e + 2)` and the chain of the epoch `e + 1`. -/
theorem kdf_rk_sendHalf
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (y : ℕ → Sk) (rk : RK) (e : ℕ) :
    kdf_rk (D := Dp) (encR (R.stretch (rootKey R decE y rk e,
        CyclicGroup.elemPow (CG.pow (decE (y (e + 1)))) (decE (y e)))).1)
      (dh (D := Dp) (encSk (y (e + 2))) (encG (CG.pow (decE (y (e + 1)))))) =
      (encR (rootKey R decE y rk (e + 2)), encS (epochChain R decE y rk (e + 1))) := by
  rw [dh_enc h, kdf_rk_enc h, elemPow_pow_comm (decE (y (e + 1))) (decE (y (e + 2)))]
  rfl

/-- **Decryption of an honest message.** When `ratchet_receive_key` derives the key of the
honest message of the epoch `e` at the position `k`, `ratchet_decrypt` returns its encoded
plaintext, provided that `decH` inverts the header encoding at the honest headers and that the
AEAD is correct after the plaintext encoding `encPt`. -/
theorem decrypt_honest
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (decH : MessageHeader_T → Hd) (y : ℕ → Sk) (rk : RK) (N : ℕ → ℕ)
    (hH : ∀ e k : ℕ,
      encH (decH (MessageHeader (ratchetPk encG decE y (e + 1)) (pnOf N e : ℕ) k)) =
        MessageHeader (ratchetPk encG decE y (e + 1)) (pnOf N e : ℕ) k)
    (hD : ∀ k m ad, (D.decrypt k (D.encrypt k m ad) ad).map encPt = some (encPt m))
    (a : A) (ms : ℕ → ℕ → W) (e k : ℕ) (s s₁ : RatchetState_T)
    (nsk npk : Array Int)
    (hk : ratchet_receive_key (D := Dp) s (honestMsg R F D encG decE encC decH y rk N a ptLen ms
      e k).1 nsk npk = some (s₁, encW (chainKey F (epochChain R decE y rk e) k))) :
    ratchet_decrypt (D := Dp) s (honestMsg R F D encG decE encC decH y rk N a ptLen ms e k).1
      (honestMsg R F D encG decE encC decH y rk N a ptLen ms e k).2.1
      (honestMsg R F D encG decE encC decH y rk N a ptLen ms e k).2.2 (encAD a) nsk npk =
      some (s₁, encPt (ms e k), ptLen) :=
  decrypt_of_receive_key h decH (hH e k) hD s s₁ _ (ms e k) a _ _ hk

/-- **The first receipt of a party.** At a state of `PartyInv` before any receipt, the honest
message of the epoch `p` at a position `k ≤ MAX_SKIP` gives the key of the chain of `p`, and the
state of the bookkeeping after the first receipt. -/
theorem party_first
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (decH : MessageHeader_T → Hd) (y : ℕ → Sk) (rk : RK) (N : ℕ → ℕ) (a : A)
    (ms : ℕ → ℕ → W) (p : ℕ) (hp : p ≤ 1) (b : Book) (hr : b.rcv = none) (k : ℕ) (hk : k ≤ 16)
    (hns : b.ns = pnOf N (p + 1)) (s : RatchetState_T)
    (hinv : PartyInv R F encR encG encSk decE encS encW y rk N p b s) :
    ∃ s₁, ratchet_receive_key (D := Dp) s
        (honestMsg R F D encG decE encC decH y rk N a ptLen ms p k).1 (encSk (y (p + 2)))
        (ratchetPk encG decE y (p + 2)) =
        some (s₁, encW (chainKey F (epochChain R decE y rk p) k)) ∧
      PartyInv R F encR encG encSk decE encS encW y rk N p ⟨some p, [k], ∅, p + 1, 0⟩ s₁ := by
  unfold PartyInv at hinv
  rw [hr] at hinv
  obtain ⟨dhr, cks, rfl, -, hdhr, -⟩ := hinv
  have hpn : «MessageHeader.pn» (honestMsg R F D encG decE encC decH y rk N a ptLen ms p k).1 =
      0 := by
    interval_cases p <;> rfl
  obtain ⟨s₁, hs₁, hinv₁⟩ := receive_key_fresh (Dp := Dp) h (rootKey R decE y rk p) (y p)
    (ratchetPk encG decE y p) dhr cks (b.ns : Int) (CG.pow (decE (y (p + 1)))) hdhr k hk
    (honestMsg R F D encG decE encC decH y rk N a ptLen ms p k).1 rfl hpn rfl
    (encSk (y (p + 2))) (ratchetPk encG decE y (p + 2))
  rw [kdf_rk_sendHalf h y rk p, hns] at hinv₁
  refine ⟨s₁, hs₁, ?_⟩
  unfold PartyInv
  refine ⟨rfl, by simp, ?_⟩
  have hc : closedTriples R F encG decE encW y rk ∅ = ∅ := Finset.image_empty _
  rw [hc]
  exact hinv₁

omit [SampleableType W] in
/-- The stored triples of closed epochs earlier than `c` are not equal under `eq32` to the
public key of the epoch `c`, for 32-byte ratchet keys that are pairwise distinct at the indices
up to a bound `E ≥ c + 1`. -/
theorem closedTriples_eq32_false (y : ℕ → Sk) (rk : RK) {E : ℕ}
    (hfresh : Set.InjOn (ratchetPk encG decE y) (Set.Iic E))
    (hB : ∀ e, Bytes32 (ratchetPk encG decE y e)) (O : Finset (ℕ × ℕ)) (c : ℕ)
    (hcE : c + 1 ≤ E) (hlt : ∀ ek ∈ O, ek.1 < c) :
    ∀ t ∈ closedTriples R F encG decE encW y rk O, eq32 t.1 (ratchetPk encG decE y (c + 1)) =
      false := by
  intro t ht
  obtain ⟨ek, hek, rfl⟩ := Finset.mem_image.mp ht
  cases hq : eq32 (ratchetPk encG decE y (ek.1 + 1)) (ratchetPk encG decE y (c + 1))
  · exact hq
  · have := hlt ek hek
    have := hfresh (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 hcE)
      ((eq32_iff (hB _) (hB _)).mp hq)
    omega

/-- **A receipt in the current epoch of a party.** At a state of `PartyInv` in the receiving
epoch `c`, the honest message of `c` at a position not yet delivered, within the bounds of
`PRun.cur`, gives the key of the chain of `c`. The ratchet keys are 32-byte arrays, pairwise
distinct at the indices up to a bound `E ≥ c + 1`. -/
theorem party_cur
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (decH : MessageHeader_T → Hd) (y : ℕ → Sk) (rk : RK) (N : ℕ → ℕ) (a : A)
    (ms : ℕ → ℕ → W) {E : ℕ} (hfresh : Set.InjOn (ratchetPk encG decE y) (Set.Iic E))
    (hB : ∀ e, Bytes32 (ratchetPk encG decE y e)) (p : ℕ) (b : Book) (c k : ℕ)
    (hcE : c + 1 ≤ E) (hr : b.rcv = some c) (hkp : k ∉ b.pre)
    (hb : nextPos b.pre ≤ k → k - nextPos b.pre ≤ 16 ∧
      b.O.card + (pendingPos b.pre).card + (k - nextPos b.pre) ≤ 32)
    (s : RatchetState_T) (hinv : PartyInv R F encR encG encSk decE encS encW y rk N p b s)
    (nsk npk : Array Int) :
    ∃ s₁, ratchet_receive_key (D := Dp) s
        (honestMsg R F D encG decE encC decH y rk N a ptLen ms c k).1 nsk npk =
        some (s₁, encW (chainKey F (epochChain R decE y rk c) k)) ∧
      PartyInv R F encR encG encSk decE encS encW y rk N p { b with pre := k :: b.pre } s₁ := by
  unfold PartyInv at hinv ⊢
  dsimp only
  rw [hr] at hinv ⊢
  obtain ⟨hsnd, hlt, hinv⟩ := hinv
  have hOq := closedTriples_eq32_false (R := R) (F := F) (encW := encW) y rk hfresh hB b.O c hcE
    hlt
  by_cases hk : k < nextPos b.pre
  · obtain ⟨s₁, h1, h2⟩ := receive_key_stored_rv (Dp := Dp) _ _ _ _ _ _ _ _ _ _ _ hinv hOq k hk
      hkp (honestMsg R F D encG decE encC decH y rk N a ptLen ms c k).1 rfl rfl nsk npk
    exact ⟨s₁, h1, hsnd, hlt, h2⟩
  · obtain ⟨hb1, hb2⟩ := hb (by omega)
    obtain ⟨s₁, h1, h2⟩ := receive_key_ahead_rv (Dp := Dp) h _ _ _ _ _ _ _ _ _ _ _ hinv hOq k
      (by omega) hb1 ((Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le _) _).trans
        hb2) (honestMsg R F D encG decE encC decH y rk N a ptLen ms c k).1 rfl rfl nsk npk
    exact ⟨s₁, h1, hsnd, hlt, h2⟩

/-- **The first receipt of the next epoch of a party.** At a state of `PartyInv` in the receiving
epoch `c`, the honest message of `c + 2` at a position `k`, within the bounds of `PRun.next`,
gives the key of the chain of `c + 2`, and the state of the bookkeeping in the epoch `c + 2`
with the pending positions of `c` among the pending pairs of closed epochs. The ratchet keys are
32-byte arrays, pairwise distinct at the indices up to a bound `E ≥ c + 3`. -/
theorem party_next
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (decH : MessageHeader_T → Hd) (y : ℕ → Sk) (rk : RK) (N : ℕ → ℕ) (a : A)
    (ms : ℕ → ℕ → W) {E : ℕ} (hfresh : Set.InjOn (ratchetPk encG decE y) (Set.Iic E))
    (hB : ∀ e, Bytes32 (ratchetPk encG decE y e)) (p : ℕ) (b : Book) (c k : ℕ)
    (hcE : c + 3 ≤ E) (hr : b.rcv = some c) (hk : k ≤ 16) (hpp : nextPos b.pre ≤ N c)
    (hskip : N c - nextPos b.pre ≤ 16)
    (hcap : b.O.card + (pendingPos b.pre).card + (N c - nextPos b.pre) + k ≤ 32)
    (hns : b.ns = N (c + 1)) (s : RatchetState_T)
    (hinv : PartyInv R F encR encG encSk decE encS encW y rk N p b s) :
    ∃ s₁, ratchet_receive_key (D := Dp) s
        (honestMsg R F D encG decE encC decH y rk N a ptLen ms (c + 2) k).1 (encSk (y (c + 4)))
        (ratchetPk encG decE y (c + 4)) =
        some (s₁, encW (chainKey F (epochChain R decE y rk (c + 2)) k)) ∧
      PartyInv R F encR encG encSk decE encS encW y rk N p
        ⟨some (c + 2), [k], b.O ∪ (pendingPos b.pre ∪
          (Finset.range (N c - nextPos b.pre)).image (nextPos b.pre + ·)).image (c, ·),
          c + 3, 0⟩ s₁ := by
  unfold PartyInv at hinv
  rw [hr] at hinv
  obtain ⟨hsnd, hlt, hinv⟩ := hinv
  have hOB : ∀ t ∈ closedTriples R F encG decE encW y rk b.O, Bytes32 t.1 := by
    intro t ht
    obtain ⟨ek, -, rfl⟩ := Finset.mem_image.mp ht
    exact hB _
  have hOT : ∀ t ∈ closedTriples R F encG decE encW y rk b.O,
      t.1 ≠ encG (CG.pow (decE (y (c + 3)))) := by
    intro t ht heq
    obtain ⟨ek, hek, rfl⟩ := Finset.mem_image.mp ht
    have := hlt ek hek
    have := hfresh (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 hcE) heq
    omega
  have hdT : ratchetPk encG decE y (c + 1) ≠ encG (CG.pow (decE (y (c + 3)))) := by
    intro heq
    have := hfresh (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 hcE) heq
    omega
  obtain ⟨s₁, hs₁, hinv₁⟩ := receive_key_new_epoch_rv (Dp := Dp) h _ _ _ _ _ _ _ _ _
    (rootKey R decE y rk (c + 2)) (y (c + 2)) hinv (CG.pow (decE (y (c + 3)))) (hB _) (hB _) hOB
    hOT hdT (N c) k hpp hskip hk
    ((Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right Finset.card_image_le _)
      _) _).trans hcap)
    (honestMsg R F D encG decE encC decH y rk N a ptLen ms (c + 2) k).1 rfl rfl rfl
    (encSk (y (c + 2 + 2))) (ratchetPk encG decE y (c + 4))
  rw [kdf_rk_sendHalf h y rk (c + 2), hns] at hinv₁
  refine ⟨s₁, hs₁, ?_⟩
  unfold PartyInv
  refine ⟨rfl, ?_, ?_⟩
  · intro ek hek
    rcases Finset.mem_union.mp hek with hek | hek
    · have := hlt ek hek
      omega
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hek
      exact Nat.lt_add_of_pos_right (by decide)
  · have hc : closedTriples R F encG decE encW y rk (b.O ∪ (pendingPos b.pre ∪
        (Finset.range (N c - nextPos b.pre)).image (nextPos b.pre + ·)).image (c, ·)) =
        closedTriples R F encG decE encW y rk b.O ∪ (pendingPos b.pre ∪
          (Finset.range (N c - nextPos b.pre)).image (nextPos b.pre + ·)).image
          (keyTriple F encW (epochChain R decE y rk c) (ratchetPk encG decE y (c + 1))) := by
      simp only [closedTriples, Finset.image_union, Finset.image_image]
      rfl
    rw [hc]
    exact hinv₁

/-- **A receipt of a pending position of a closed epoch of a party.** At a state of `PartyInv`,
the honest message of a pending pair `(e, k)` gives the key of the chain of `e` at `k`, and the
state of the bookkeeping without the pair. The ratchet keys are 32-byte arrays, pairwise distinct
at the indices up to a bound `E`, which is at least `c + 1` at the current receiving epoch `c`. -/
theorem party_closed
    (decH : MessageHeader_T → Hd) (y : ℕ → Sk) (rk : RK) (N : ℕ → ℕ) (a : A)
    (ms : ℕ → ℕ → W) {E : ℕ} (hfresh : Set.InjOn (ratchetPk encG decE y) (Set.Iic E))
    (hB : ∀ e, Bytes32 (ratchetPk encG decE y e)) (p : ℕ) (b : Book) (e k : ℕ)
    (hcE : ∀ c, b.rcv = some c → c + 1 ≤ E) (hO : (e, k) ∈ b.O) (s : RatchetState_T)
    (hinv : PartyInv R F encR encG encSk decE encS encW y rk N p b s) (nsk npk : Array Int) :
    ∃ s₁, ratchet_receive_key (D := Dp) s
        (honestMsg R F D encG decE encC decH y rk N a ptLen ms e k).1 nsk npk =
        some (s₁, encW (chainKey F (epochChain R decE y rk e) k)) ∧
      PartyInv R F encR encG encSk decE encS encW y rk N p { b with O := b.O.erase (e, k) }
        s₁ := by
  unfold PartyInv at hinv ⊢
  dsimp only
  rcases hr : b.rcv with _ | c
  · rw [hr] at hinv
    obtain ⟨-, -, -, hO', -⟩ := hinv
    rw [hO'] at hO
    exact absurd hO (Finset.notMem_empty _)
  rw [hr] at hinv
  obtain ⟨hsnd, hlt, hinv⟩ := hinv
  have hkey : ∀ ek ∈ b.O,
      ratchetPk encG decE y (ek.1 + 1) = ratchetPk encG decE y (e + 1) → ek.1 = e := by
    intro ek hek heq
    grind [Set.InjOn]
  have hOB : ∀ t ∈ closedTriples R F encG decE encW y rk b.O, Bytes32 t.1 := by
    intro t ht
    obtain ⟨ek, -, rfl⟩ := Finset.mem_image.mp ht
    exact hB _
  obtain ⟨s₁, hs₁, hinv₁⟩ := receive_key_closed_rv (Dp := Dp) _ _ _ _ _ _ _ _ _ _ _ hinv (hB _)
    hOB (ratchetPk encG decE y (e + 1)) (k : Int) (encW (chainKey F (epochChain R decE y rk e) k))
    (Finset.mem_image_of_mem _ hO)
    (by
      intro t ht h1 h2
      obtain ⟨ek, hek, rfl⟩ := Finset.mem_image.mp ht
      have h1' := hkey ek hek h1
      simp only [keyTriple, Nat.cast_inj] at h2
      obtain ⟨e', k'⟩ := ek
      simp only at h1' h2
      subst h1' h2
      rfl)
    (honestMsg R F D encG decE encC decH y rk N a ptLen ms e k).1 rfl rfl nsk npk
  refine ⟨s₁, hs₁, hsnd, fun ek hek => hlt ek (Finset.mem_of_mem_erase hek), ?_⟩
  have hc : closedTriples R F encG decE encW y rk (b.O.erase (e, k)) =
      (closedTriples R F encG decE encW y rk b.O).erase (ratchetPk encG decE y (e + 1), (k : Int),
        encW (chainKey F (epochChain R decE y rk e) k)) := by
    ext t
    simp only [closedTriples, Finset.mem_image, Finset.mem_erase, keyTriple, Prod.exists]
    grind
  rw [hc]
  exact hinv₁

/-- **The run of one party.** From a state of `PartyInv` (with the party `p ≤ 1`), an honest
run `io` of the party (`PRun`) over the honest messages returns the expected outputs: the honest
message at each send and the encoded plaintext at each receipt. The hypotheses are those of
`immediate_decryption`, with the bound on the run stated from the bookkeeping `b`: a step
advances the receiving epoch by at most two, so a run from the receiving epoch `c` (`p` before
the first receipt) uses ratchet keys at indices up to `c + 2 * io.length + 1` only. -/
theorem partyRun_honest
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (decH : MessageHeader_T → Hd) (y : ℕ → Sk) (rk : RK) (N : ℕ → ℕ)
    (hH : ∀ e k : ℕ,
      encH (decH (MessageHeader (ratchetPk encG decE y (e + 1)) (pnOf N e : ℕ) k)) =
        MessageHeader (ratchetPk encG decE y (e + 1)) (pnOf N e : ℕ) k)
    (hD : ∀ k m ad, (D.decrypt k (D.encrypt k m ad) ad).map encPt = some (encPt m))
    (a : A) (ms : ℕ → ℕ → W) {E : ℕ} (hfresh : Set.InjOn (ratchetPk encG decE y) (Set.Iic E))
    (hB : ∀ e, Bytes32 (ratchetPk encG decE y e)) (p : ℕ) (hp : p ≤ 1) (b : Book)
    (io : List (PartyIn × PartyOut))
    (hrun : PRun N p (honestMsg R F D encG decE encC decH y rk N a ptLen ms)
      (fun e k => encPt (ms e k)) ptLen (fun e => (encSk (y e), ratchetPk encG decE y e)) b io)
    (hE : b.rcv.getD p + 2 * io.length + 1 ≤ E)
    (s : RatchetState_T) (hinv : PartyInv R F encR encG encSk decE encS encW y rk N p b s) :
    ∃ s', partyRun Dp (encAD a) ptLen s (io.map Prod.fst) = some (s', io.map Prod.snd) := by
  induction hrun generalizing s with
  | nil b => exact ⟨s, rfl⟩
  | send b rest hs _ ih =>
    obtain ⟨s₁, he, hinv₁⟩ := party_send h decH y rk N hH a ms p b hs s hinv
    obtain ⟨s', hs'⟩ := ih (by grind) s₁ hinv₁
    exact ⟨s', by simp only [List.map_cons, partyRun, he, Option.bind_some, hs', Option.map_some]⟩
  | first b rest k hr hk hns _ ih =>
    obtain ⟨s₁, he, hinv₁⟩ := party_first h decH y rk N a ms p hp b hr k hk hns s hinv
    obtain ⟨s', hs'⟩ := ih (by grind) s₁ hinv₁
    refine ⟨s', ?_⟩
    simp only [List.map_cons, partyRun, decrypt_honest h decH y rk N hH hD a ms _ _ s s₁ _ _ he,
      Option.bind_some, hs', Option.map_some]
  | cur b rest c k hr hkp hb _ ih =>
    obtain ⟨s₁, he, hinv₁⟩ := party_cur h decH y rk N a ms hfresh hB p b c k (by grind) hr hkp hb
      s hinv (encSk (y (c + 2))) (ratchetPk encG decE y (c + 2))
    obtain ⟨s', hs'⟩ := ih (by grind) s₁ hinv₁
    refine ⟨s', ?_⟩
    simp only [List.map_cons, partyRun, decrypt_honest h decH y rk N hH hD a ms _ _ s s₁ _ _ he,
      Option.bind_some, hs', Option.map_some]
  | next b rest c k hr hk hpp hskip hcap hns _ ih =>
    obtain ⟨s₁, he, hinv₁⟩ := party_next h decH y rk N a ms hfresh hB p b c k (by grind) hr hk hpp
      hskip hcap hns s hinv
    obtain ⟨s', hs'⟩ := ih (by grind) s₁ hinv₁
    refine ⟨s', ?_⟩
    simp only [List.map_cons, partyRun, decrypt_honest h decH y rk N hH hD a ms _ _ s s₁ _ _ he,
      Option.bind_some, hs', Option.map_some]
  | closed b rest e k hO _ ih =>
    obtain ⟨s₁, he, hinv₁⟩ := party_closed (Dp := Dp) (D := D) (encC := encC) (ptLen := ptLen)
      decH y rk N a ms hfresh hB p b e k (by grind) hO s
      hinv (encSk (y (e + 2))) (ratchetPk encG decE y (e + 2))
    obtain ⟨s', hs'⟩ := ih (by grind) s₁ hinv₁
    refine ⟨s', ?_⟩
    simp only [List.map_cons, partyRun, decrypt_honest h decH y rk N hH hD a ms _ _ s s₁ _ _ he,
      Option.bind_some, hs', Option.map_some]

/-- **Immediate decryption across epochs.** The initiator, initialised by `ratchet_init_alice`
from the encoded root key `encR rk`, the responder's public key `ratchetPk 0` and its key pair
`y 1`, and the responder, initialised by `ratchet_init_bob` from the same root key and its key
pair `y 0`, exchange messages over any number of epochs: the initiator sends in the even epochs
and receives the odd ones, the responder the other way round, and the receiver of the epoch `e`
takes the new key pair `y (e + 2)` at its first receipt of `e`. Every honest run of each party
(`PRun`: sends, and receipts in any order, each skipping at most `MAX_SKIP` positions in a
chain, with at most `MAX_STORED` pending keys) returns the honest message `honestMsg e k` at the
send of the position `k` of the epoch `e` and the plaintext `encPt (ms e k)` at each receipt of
that message. The agreement of the two parties on the root chain `rootKey` and the message chains
`epochChain` is used in the proof and is not part of the conclusion. The counters and message
numbers are unbounded integers here and of type `u32` in the crate. The hypotheses are

* `h` — the equations `DrHom` of the primitives;
* `hH` — `decH` inverts the header encoding `encH` at the honest headers
  `(ratchetPk (e + 1), pnOf N e, k)`;
* `hD` — decryption under `D` of an honest ciphertext returns a plaintext with the encoding
  `encPt` of the encrypted one;
* `hfresh`, `hEA`, `hEB` — the encoded public keys `ratchetPk e` are pairwise distinct for
  `e ≤ E`, where `E` bounds the epochs of the two runs: a step advances the epochs of a party by
  at most two, and `2 * io.length + 2 ≤ E` for each of the runs `ioA`, `ioB`;
* `hB` — the encoded public keys are 32-byte arrays. -/
theorem immediate_decryption
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (decH : MessageHeader_T → Hd) (y : ℕ → Sk) (rk : RK) (N : ℕ → ℕ)
    (hH : ∀ e k : ℕ,
      encH (decH (MessageHeader (ratchetPk encG decE y (e + 1)) (pnOf N e : ℕ) k)) =
        MessageHeader (ratchetPk encG decE y (e + 1)) (pnOf N e : ℕ) k)
    (hD : ∀ k m ad, (D.decrypt k (D.encrypt k m ad) ad).map encPt = some (encPt m))
    (a : A) (ms : ℕ → ℕ → W) {E : ℕ} (hfresh : Set.InjOn (ratchetPk encG decE y) (Set.Iic E))
    (hB : ∀ e, Bytes32 (ratchetPk encG decE y e)) (ioA ioB : List (PartyIn × PartyOut))
    (hEA : 2 * ioA.length + 2 ≤ E) (hEB : 2 * ioB.length + 2 ≤ E)
    (hA : PRun N 1 (honestMsg R F D encG decE encC decH y rk N a ptLen ms)
      (fun e k => encPt (ms e k)) ptLen (fun e => (encSk (y e), ratchetPk encG decE y e))
      ⟨none, [], ∅, 0, 0⟩ ioA)
    (hB' : PRun N 0 (honestMsg R F D encG decE encC decH y rk N a ptLen ms)
      (fun e k => encPt (ms e k)) ptLen (fun e => (encSk (y e), ratchetPk encG decE y e))
      ⟨none, [], ∅, 0, 0⟩ ioB) :
    (∃ sA, partyRun Dp (encAD a) ptLen
        (ratchet_init_alice (D := Dp) (encR rk) (ratchetPk encG decE y 0) (encSk (y 1))
          (ratchetPk encG decE y 1)) (ioA.map Prod.fst) = some (sA, ioA.map Prod.snd)) ∧
    ∃ sB, partyRun Dp (encAD a) ptLen
        (ratchet_init_bob (encR rk) (encSk (y 0)) (ratchetPk encG decE y 0)) (ioB.map Prod.fst) =
      some (sB, ioB.map Prod.snd) := by
  refine ⟨partyRun_honest h decH y rk N hH hD a ms hfresh hB 1 le_rfl _ ioA hA (by grind) _ ?_,
    partyRun_honest h decH y rk N hH hD a ms hfresh hB 0 (Nat.zero_le 1) _ ioB hB' (by grind) _ ?_⟩
  · unfold PartyInv
    rw [ratchetPk, ratchet_init_alice_enc h,
      elemPow_pow_comm (decE (y 0)) (decE (y 1))]
    refine ⟨_, _, rfl, rfl, ?_, fun _ => ⟨rfl, rfl⟩⟩
    rintro r hr
    simp only [Option.some.injEq] at hr
    subst hr
    cases hq : eq32 (ratchetPk encG decE y 0) (ratchetPk encG decE y (1 + 1))
    · exact hq
    · exact absurd (hfresh (Set.mem_Iic.2 (Nat.zero_le E)) (Set.mem_Iic.2 (by omega))
        ((eq32_iff (hB _) (hB _)).mp hq)) (by decide)
  · unfold PartyInv
    refine ⟨none, none, ?_, rfl, by simp, by simp⟩
    simp only [ratchet_init_bob, RatchetState]
    rfl

end Correct

end

end CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedIDCorrect

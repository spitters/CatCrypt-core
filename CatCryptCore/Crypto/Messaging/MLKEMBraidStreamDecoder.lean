/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.MLKEMBraidCorrectAdaptive

/-!
# Stream decoders for the ML-KEM Braid

An erasure decoder that keeps state and takes chunks one at a time, as the deployed decoder of
the ML-KEM Braid does.

* `StreamDecoder St D Ch` — a decoder state `St`, an initial state `init`, a step
  `add : St → ℕ × Ch → St` taking one indexed chunk and a reading `result : St → Option D`, with
  the stream law `stream_law`: after any sequence of correct chunks, in any order and with
  repetitions, whose indices include `need` distinct ones, `result` is `some d`.
* `StreamDecoder.toErasureCode` — the erasure code whose decoder folds `add` over the chunks
  from `init` and reads `result`, with `default` when it is `none`; its law `decode_encode`
  follows from the stream law.
* `StreamDecoder.ofBatch` — the stream decoder that stores the first in-range chunk of each
  index and runs the batch decoder of an `ErasureCode` once `need` indices are stored.
* `mlkemBraid_stream_correct`, `mlkemBraid_stream_correctUpTo`,
  `mlkemBraid_stream_adaptiveAdv_le` — correctness, `δ`-correctness and the adaptive
  correctness bound of the Braid whose erasure code is a stream decoder's.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Crypto
open scoped ENNReal

/-- A stream erasure decoder for data `D` with chunks `Ch` and decoder state `St`: chunk
`i < width` of `d` is `encode d i`; the decoder starts at `init`, takes indexed chunks one at a
time by `add` and reads its result by `result`. The stream law states that after any sequence of
correct chunks, in any order and with repetitions, among which `need` distinct indices occur,
the result is the data. -/
structure StreamDecoder (St D Ch : Type) where
  /-- The number of distinct chunk indices that suffice for decoding. -/
  need : ℕ
  /-- The number of chunk indices. -/
  width : ℕ
  /-- There is at least one chunk index. -/
  width_pos : 0 < width
  /-- The chunk of index `i`. -/
  encode : D → ℕ → Ch
  /-- The initial decoder state. -/
  init : St
  /-- The decoder step on one indexed chunk. -/
  add : St → ℕ × Ch → St
  /-- The decoded data, once available. -/
  result : St → Option D
  /-- Stream law: correct chunks with `need` distinct indices, in any order and with
  repetitions, decode to the data. -/
  stream_law : ∀ (d : D) (l : List (ℕ × Ch)), (∀ x ∈ l, x.1 < width ∧ x.2 = encode d x.1) →
    need ≤ (l.map Prod.fst).toFinset.card → result (l.foldl add init) = some d

namespace StreamDecoder

variable {St D Ch : Type}

/-- The erasure code of a stream decoder: decoding folds `add` over the chunks from `init` and
reads `result`, with `default` when no result is available. -/
def toErasureCode [Inhabited D] (S : StreamDecoder St D Ch) : ErasureCode D Ch where
  need := S.need
  width := S.width
  width_pos := S.width_pos
  encode := S.encode
  decode l := (S.result (l.foldl S.add S.init)).getD default
  decode_encode d l hnd hlen hok := by
    have hcard : (l.map Prod.fst).toFinset.card = l.length := by
      rw [List.toFinset_card_of_nodup hnd, List.length_map]
    simp only [S.stream_law d l hok (by omega), Option.getD_some]

/-- Unfolding lemma of `toErasureCode`: decoding is the stream decoder's result after folding
`add` over the chunks. -/
theorem toErasureCode_decode [Inhabited D] (S : StreamDecoder St D Ch) (l : List (ℕ × Ch)) :
    S.toErasureCode.decode l = (S.result (l.foldl S.add S.init)).getD default := rfl

section OfBatch

variable (E : ErasureCode D Ch)

/-- The step of the stream decoder of a batch decoder: an in-range chunk of an index not yet
stored is appended to the stored chunks; any other chunk is dropped. -/
def batchAdd (s : List (ℕ × Ch)) (x : ℕ × Ch) : List (ℕ × Ch) :=
  if x.1 < E.width ∧ x.1 ∉ s.map Prod.fst then s ++ [x] else s

/-- Folding `batchAdd` over correct chunks keeps the stored chunks correct with distinct
indices, and the stored indices are those of the start state together with those of the
chunks. -/
theorem foldl_batchAdd (d : D) (l s : List (ℕ × Ch))
    (hs : ∀ x ∈ s, x.1 < E.width ∧ x.2 = E.encode d x.1) (hsn : (s.map Prod.fst).Nodup)
    (hl : ∀ x ∈ l, x.1 < E.width ∧ x.2 = E.encode d x.1) :
    (∀ x ∈ l.foldl (batchAdd E) s, x.1 < E.width ∧ x.2 = E.encode d x.1) ∧
      ((l.foldl (batchAdd E) s).map Prod.fst).Nodup ∧
      ((l.foldl (batchAdd E) s).map Prod.fst).toFinset =
        (s.map Prod.fst).toFinset ∪ (l.map Prod.fst).toFinset := by
  induction l generalizing s with
  | nil => simpa using ⟨fun a b h => hs (a, b) h, hsn⟩
  | cons y l ih =>
    have hy := hl y (by simp)
    have hl' : ∀ x ∈ l, x.1 < E.width ∧ x.2 = E.encode d x.1 := fun x hx => hl x (by simp [hx])
    by_cases hmem : y.1 ∈ s.map Prod.fst
    · have hstep : batchAdd E s y = s := by simp [batchAdd, hmem]
      obtain ⟨h1, h2, h3⟩ := ih s hs hsn hl'
      refine ⟨by simpa [hstep] using h1, by simpa [hstep] using h2, ?_⟩
      simp only [List.foldl_cons, hstep, h3, List.map_cons, List.toFinset_cons]
      rw [Finset.union_insert,
        Finset.insert_eq_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr hmem))]
    · have hstep : batchAdd E s y = s ++ [y] := by simp [batchAdd, hmem, hy.1]
      have hs' : ∀ x ∈ s ++ [y], x.1 < E.width ∧ x.2 = E.encode d x.1 := by
        grind
      have hsn' : ((s ++ [y]).map Prod.fst).Nodup := by
        simp only [List.map_append, List.map_cons, List.map_nil]
        exact List.nodup_append.mpr ⟨hsn, List.nodup_singleton _, by grind⟩
      obtain ⟨h1, h2, h3⟩ := ih (s ++ [y]) hs' hsn' hl'
      refine ⟨by simpa [hstep] using h1, by simpa [hstep] using h2, ?_⟩
      simp only [List.foldl_cons, hstep, h3, List.map_cons, List.toFinset_cons, List.map_append,
        List.toFinset_append, List.map_nil, List.toFinset_nil]
      grind

/-- The stream decoder of a batch decoder: the state is the list of stored chunks, the first
in-range chunk of each index, and the result is the batch decoding of the stored chunks once
`need` of them are stored. -/
def ofBatch : StreamDecoder (List (ℕ × Ch)) D Ch where
  need := E.need
  width := E.width
  width_pos := E.width_pos
  encode := E.encode
  init := []
  add := batchAdd E
  result s := if E.need ≤ s.length then some (E.decode s) else none
  stream_law d l hl hneed := by
    obtain ⟨h1, h2, h3⟩ := foldl_batchAdd E d l [] (by simp) (by simp) hl
    have hlen : (l.map Prod.fst).toFinset.card = (l.foldl (batchAdd E) []).length := by
      rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup h2, h3]
      simp
    have hle : E.need ≤ (l.foldl (batchAdd E) []).length := by omega
    simp only [hle, ite_true, E.decode_encode d _ h2 hle h1]

end OfBatch

end StreamDecoder

variable {KC EC DK ES SS W Ch Key St : Type}

/-- **Correctness of the Braid over a stream decoder**: under the split law and perfect
correctness of the incremental KEM, the Braid whose erasure code is that of a stream decoder
satisfies `SCKADef.Correct`. -/
theorem mlkemBraid_stream_correct [Inhabited W] [Inhabited Key] [DecidableEq Key]
    {K : IncrKEM KC EC DK ES SS W} (S : StreamDecoder St W Ch) (kdf : SS → ℕ → Key)
    (hs : K.SplitLaw) (hc : K.Correct) : (mlkemBraid K S.toErasureCode kdf).Correct :=
  mlkemBraid_correct S.toErasureCode kdf hs hc

/-- **`δ`-correctness of the Braid over a stream decoder**: under the split law and
`δ`-correctness of the incremental KEM, the Braid whose erasure code is that of a stream
decoder is `δ`-correct over `n` epochs. -/
theorem mlkemBraid_stream_correctUpTo [Inhabited W] [Inhabited Key] [DecidableEq Key]
    {K : IncrKEM KC EC DK ES SS W} (S : StreamDecoder St W Ch) (kdf : SS → ℕ → Key)
    (hs : K.SplitLaw) {δ : ℝ≥0∞} (hc : K.CorrectUpTo δ) (n : ℕ) :
    (mlkemBraid K S.toErasureCode kdf).CorrectUpTo δ n :=
  mlkemBraid_correctUpTo S.toErasureCode kdf hs hc n

/-- **Adaptive correctness of the Braid over a stream decoder**: under the split law and
`δ`-correctness of the incremental KEM, every adaptive adversary of `n` epochs breaks the
correctness of the Braid whose erasure code is that of a stream decoder with probability at
most `n * δ`. -/
theorem mlkemBraid_stream_adaptiveAdv_le [Inhabited W] [Inhabited Key] [DecidableEq Key]
    {K : IncrKEM KC EC DK ES SS W} (S : StreamDecoder St W Ch) (kdf : SS → ℕ → Key)
    (hs : K.SplitLaw) {δ : ℝ≥0∞} (hc : K.CorrectUpTo δ) (n : ℕ) {α : Type}
    (A : OracleAdv (SCKAAct Unit) (SCKAOut (BraidMsg Ch) Key) α) :
    (mlkemBraid K S.toErasureCode kdf).adaptiveAdv n A ≤ n * δ :=
  mlkemBraid_adaptiveAdv_le S.toErasureCode kdf hs hc n A

end CatCrypt.Crypto.Messaging

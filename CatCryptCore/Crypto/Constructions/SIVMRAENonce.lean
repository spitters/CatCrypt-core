/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Constructions.SIVMRAE
public import CatCryptCore.Crypto.HashThenRF
public import CatCryptCore.Crypto.EagerLazyRF
public import CatCryptCore.Crypto.MultiKeyPRF
public import CatCryptCore.Crypto.AESModes.CTRTimed
import CatCryptCore.Tactics.DeriveTimed

/-!
# Nonce-based SIV with per-nonce key derivation

The nonce-based SIV construction of AES-GCM-SIV (Gueron–Lindell, CCS 2017; RFC 8452),
stated over abstract primitives. A master key `k` and a nonce `n` give the derived keys
`KDF k n = (ka, ke)`. A query `((n, ad), M)` with a message `M` of at most `ℓ` blocks is
encrypted as the tag `T = E ke (tagIn n (UH ka (ad, M)))` and the CTR encryption of `M`
under `E ke` from the counter blocks `ctr n T 0, ctr n T 1, …`. For AES-GCM-SIV, `UH` is
POLYVAL, `tagIn n h` XORs the nonce into `h` and clears the top bit, and `ctr n T i` sets
the top bit of `T` and adds `i` to its first word.

The MRAE privacy game is the one of `Constructions.SIVMRAE` with header `(n, ad)`: the
real game samples the master key and answers each query with its encryption; the ideal
game `sivIdealGame` answers a new query with a uniform tag and as many uniform blocks as
`M`, and a repeated query with its recorded answer. Nonces may repeat.

## Main definitions

* `nsivEncrypt`, `nsivDecrypt` — the construction
* `nsivRealGame`, `NSIV_MRAE_Advantage` — the MRAE privacy game and advantage
* `kdfRed` — the reduction to the PRF games of the key derivation
* `mkRed` — the reduction to the PRF games of the multi-key function `mkPRF E`
  (`MultiKeyPRF.mkPRF`, one key of `E` per nonce), drawing the hash key of a nonce when the
  nonce is first queried
* `tagRed` — the adversary against the hashed random function, drawing the keystream of a
  counter block when the block is first used
* `nsivCtrRed` — the adversary against CTR$ with the nonce as context
* `kdfRed.timed`, `mkRed.timed`, `tagRed.timed`, `nsivCtrRed.timed` — their costed forms
  (`kdfRed.timed` and `tagRed.timed` derived)

## Main results

* `nsivDecrypt_nsivEncrypt` — decryption inverts encryption
* `uniform_bind_combine` — two independent uniform functions glued along a predicate form a
  uniform function
* `isAlmostUniversal_of_delta` — `f (UH ka x + c)` is `|S| ε`-almost universal for an
  `ε`-almost-Δ-universal `UH` and a map `f` identifying only points with differences in `S`
* `nsiv_mrae_bound` — for every adversary with at most `q` queries, the MRAE advantage is
  at most the PRF advantage of the key derivation against `kdfRed`, the PRF advantage of
  `mkPRF E` against `mkRed`, the hash term `q(q-1)/2 · ε` and the counter-overlap term
  `m ℓ² · q(q-1)/2 / |B|`
* `nsiv_mrae_bound_delta` — the bound for a tag input `f (UH ka x + ι n)` over an
  `ε`-almost-Δ-universal `UH`
* `mkRed_run_eq`, `tagRed_run_eq` — the lazily sampled tables of `mkRed` and `tagRed` give
  the output distributions of their eagerly sampled tables
* `kdfRed.timeBound_timed`, `mkRed.timeBound_timed`, `tagRed.timeBound_timed`,
  `nsivCtrRed.timeBound_timed` — the reduction times

## Proof

Replacing the key derivation by a random function costs its PRF advantage. A random
function on the nonces is a uniform function (`realGame_apply_eq_rfGame`), and a uniform
function into `Ka × Ke` is a pair of independent uniform functions; with the hash keys
sampled by the reduction (lazily, `mkRed_run_eq`), the remaining game is the real game of
`mkPRF E`. Replacing
`mkPRF E` by a random function on `Nc × D` costs its PRF advantage. The tag inputs and the
counter blocks are disjoint (`hsep`), so the random function is two independent random
functions, one on the tag inputs and one on the counter blocks (`uniform_bind_combine`).
The first, queried through the hash with per-nonce keys, is a random function on the
queries up to `q(q-1)/2 · ε` (`hashRF_advantage_le`); then the tag of a new query is
uniform and the run is CTR$ with the nonce as context (`ctr_ctx_ror_bound`), at the
overlap term from uniform ciphertexts.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Constructions.SIVNonce

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.Constructions.ECBCPRF CatCrypt.Crypto.Constructions.CBCINDCPA
open CatCrypt.Crypto.Constructions.CTRINDCPA CatCrypt.Crypto.Constructions.SIV
open CatCrypt.Crypto.HashThenRF
open CatCrypt.Crypto.MultiKeyPRF (mkPRF)
open scoped ENNReal

/-! ## Uniform functions -/

section Uniform

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]

/-- The function equal to `g₁` on `P` and to `g₂` off `P`. -/
def combine (P : α → Prop) [DecidablePred P] (g₁ g₂ : α → β) : α → β :=
  fun a => if P a then g₁ a else g₂ a

omit [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β] in
theorem combine_combine (P : α → Prop) [DecidablePred P] (g₁ g₂ : α → β) :
    combine P (combine P g₁ g₂) (combine P g₂ g₁) = g₁ := by
  funext a; simp only [combine]; split_ifs <;> rfl

/-- Two independent uniform functions glued along `P` form a uniform function. -/
theorem uniform_bind_combine (P : α → Prop) [DecidablePred P] {γ : Type}
    (F : (α → β) → PMF γ) :
    ((PMF.uniformFintype (α → β)).bind fun g₁ => (PMF.uniformFintype (α → β)).bind
      fun g₂ => F (combine P g₁ g₂)) = (PMF.uniformFintype (α → β)).bind F := by
  have hinv : Function.Involutive fun p : (α → β) × (α → β) =>
      (combine P p.1 p.2, combine P p.2 p.1) := fun p => by
    simp only [combine_combine, Prod.mk.eta]
  have h1 : ((PMF.uniformFintype (α → β)).bind fun g₁ => (PMF.uniformFintype (α → β)).bind
      fun g₂ => F (combine P g₁ g₂)) =
      (PMF.uniformFintype ((α → β) × (α → β))).bind fun p => F (combine P p.1 p.2) := by
    rw [PMF.uniform_prod_eq_bind, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
  rw [h1, ← PMF.uniformFintype_map_equiv hinv.toPerm, PMF.bind_map,
    PMF.uniform_prod_eq_bind, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def, Function.Involutive.coe_toPerm, combine_combine,
    PMF.bind_const]

/-- A uniform function into a product is a pair of independent uniform functions. -/
theorem uniform_pi_prod_bind {β' γ : Type} [Fintype β'] [Nonempty β'] (F : (α → β × β') → PMF γ) :
    (PMF.uniformFintype (α → β × β')).bind F =
      (PMF.uniformFintype (α → β')).bind fun g₂ => (PMF.uniformFintype (α → β)).bind
        fun g₁ => F fun a => (g₁ a, g₂ a) := by
  rw [← PMF.uniformFintype_map_equiv
    (Equiv.arrowProdEquivProdArrow α (fun _ => β) (fun _ => β')).symm, PMF.bind_map,
    PMF.uniform_prod_eq_bind, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]
  rfl

/-- The value of a uniform function at a point is uniform. -/
theorem uniform_map_eval (a : α) :
    (PMF.uniformFintype (α → β)).map (fun g => g a) = PMF.uniformFintype β := by
  conv_lhs => rw [← uniform_bind_update a]
  rw [PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, Function.update_self, PMF.bind_const]
  exact PMF.map_id _

end Uniform

/-- The keystream XOR depends only on the keystream at the positions of the message. -/
theorem keystreamXor_congr {B : Type} [CryptoWord B] (f g : ℕ → B) (i : ℕ) (M : List B)
    (h : ∀ j, i ≤ j → j < i + M.length → f j = g j) :
    AEAD.NonceBased.keystreamXor f i M = AEAD.NonceBased.keystreamXor g i M := by
  induction M generalizing i with
  | nil => rfl
  | cons m ms ih =>
    simp only [AEAD.NonceBased.keystreamXor, List.length_cons] at h ⊢
    rw [h i le_rfl (by omega), ih (i + 1) fun j h1 h2 => h j (by omega) (by omega)]

/-! ## Almost-Δ-universal tag inputs -/

/-- Let `UH` be `ε`-almost Δ-universal and let `f` identify two points only when their
difference lies in `S`. Then `x ↦ f (UH ka x + c)` is `|S| ε`-almost universal. For
AES-GCM-SIV, `f` clears the top bit, `S = {0, e}` for the top-bit vector `e`, and `c` is the
nonce block. -/
theorem isAlmostUniversal_of_delta {K M X D : Type} [Fintype K] [Nonempty K] [AddCommGroup X]
    {UH : K → M → X} {ε : ℝ≥0∞} (hUH : IsAlmostDeltaUniversal UH ε) (f : X → D)
    (S : Finset X) (hf : ∀ a b, f a = f b → a - b ∈ S) (c : X) :
    IsAlmostUniversal (fun k x => f (UH k x + c)) (S.card * ε) := by
  intro m₁ m₂ hne
  calc (PMF.uniformFintype K).toOuterMeasure {k | f (UH k m₁ + c) = f (UH k m₂ + c)}
      ≤ (PMF.uniformFintype K).toOuterMeasure (⋃ δ ∈ S, {k | UH k m₁ - UH k m₂ = δ}) := by
        refine MeasureTheory.measure_mono fun k hk => ?_
        have h := hf _ _ hk
        rw [add_sub_add_right_eq_sub] at h
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨_, h, rfl⟩
    _ ≤ ∑ δ ∈ S, (PMF.uniformFintype K).toOuterMeasure {k | UH k m₁ - UH k m₂ = δ} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _δ ∈ S, ε := Finset.sum_le_sum fun δ _ => hUH m₁ m₂ hne δ
    _ = S.card * ε := by rw [Finset.sum_const, nsmul_eq_mul]

variable {Nc Hd B D Km Ka Ke X : Type} [DecidableEq Nc] [DecidableEq Hd] [CryptoWord B]
  [DecidableEq D] {ℓ : ℕ}

/-! ## The construction -/

/-- Encryption of `x = (ad, M)` under the nonce `n` with the derived keys `(ka, ke)`: the tag
`T = E ke (tagIn n (UH ka x))` and the CTR encryption of `M` under `E ke` from the counter
blocks `ctr n T i`. -/
def encKeys (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) (E : Ke → D → B)
    (ctr : Nc → B → ℕ → D) (ka : Ka) (ke : Ke) (n : Nc) (x : Hd × Msg B ℓ) : B × List B :=
  (E ke (tagIn n (UH ka x)), ctrXor (E ke) (ctr n) (E ke (tagIn n (UH ka x))) x.2.1)

/-- Nonce-based SIV encryption of the query `((n, ad), M)` under the master key `k`: the
encryption under the keys `KDF k n` derived for `n`. -/
def nsivEncrypt (KDF : Km → Nc → Ka × Ke) (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D)
    (E : Ke → D → B) (ctr : Nc → B → ℕ → D) (k : Km) (q : (Nc × Hd) × Msg B ℓ) :
    B × List B :=
  encKeys UH tagIn E ctr (KDF k q.1.1).1 (KDF k q.1.1).2 q.1.1 (q.1.2, q.2)

/-- Nonce-based SIV decryption of `c = (T, C)` under the nonce `n` and the associated data
`ad`: the CTR decryption `M` of `C` from the tag `T` under the derived key `ke`, returned when
it has at most `ℓ` blocks and its tag is `T`. -/
def nsivDecrypt (KDF : Km → Nc → Ka × Ke) (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D)
    (E : Ke → D → B) (ctr : Nc → B → ℕ → D) (k : Km) (n : Nc) (ad : Hd) (c : B × List B) :
    Option (Msg B ℓ) :=
  let M := ctrXor (E (KDF k n).2) (ctr n) c.1 c.2
  if hM : M.length ≤ ℓ then
    if E (KDF k n).2 (tagIn n (UH (KDF k n).1 (ad, ⟨M, hM⟩))) = c.1 then some ⟨M, hM⟩
    else none
  else none

omit [DecidableEq Nc] [DecidableEq Hd] [DecidableEq D] in
/-- **Correctness.** Decryption inverts encryption. -/
theorem nsivDecrypt_nsivEncrypt (KDF : Km → Nc → Ka × Ke) (UH : Ka → Hd × Msg B ℓ → X)
    (tagIn : Nc → X → D) (E : Ke → D → B) (ctr : Nc → B → ℕ → D) (k : Km)
    (q : (Nc × Hd) × Msg B ℓ) :
    nsivDecrypt KDF UH tagIn E ctr k q.1.1 q.1.2 (nsivEncrypt KDF UH tagIn E ctr k q) =
      some q.2 := by
  obtain ⟨⟨n, ad⟩, M, hM⟩ := q
  simp [nsivDecrypt, nsivEncrypt, encKeys, ctrXor_ctrXor, hM]

/-! ## The MRAE privacy game -/

/-- The nonce-based SIV encryption oracle under the master key `k`. -/
noncomputable def nsivEncOracle (KDF : Km → Nc → Ka × Ke) (UH : Ka → Hd × Msg B ℓ → X)
    (tagIn : Nc → X → D) (E : Ke → D → B) (ctr : Nc → B → ℕ → D) (k : Km) (_ : Unit)
    (q : (Nc × Hd) × Msg B ℓ) : PMF ((B × List B) × Unit) :=
  PMF.pure (nsivEncrypt KDF UH tagIn E ctr k q, ())

/-- MRAE real game: sample the master key, then run `A` against nonce-based SIV
encryption. -/
noncomputable def nsivRealGame [Fintype Km] [Nonempty Km] (KDF : Km → Nc → Ka × Ke)
    (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) (E : Ke → D → B)
    (ctr : Nc → B → ℕ → D) (A : OracleAdv ((Nc × Hd) × Msg B ℓ) (B × List B) Bool) :
    SPComp Bool :=
  liftPMF ((PMF.uniformFintype Km).bind fun k =>
    (OracleAdv.run (nsivEncOracle KDF UH tagIn E ctr k) A ()).map Prod.fst)

/-- MRAE privacy advantage of `A` against nonce-based SIV: the real game against the ideal
deterministic-AEAD game `sivIdealGame` with header `(n, ad)`. -/
noncomputable def NSIV_MRAE_Advantage [Fintype Km] [Nonempty Km] (KDF : Km → Nc → Ka × Ke)
    (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) (E : Ke → D → B)
    (ctr : Nc → B → ℕ → D) (A : OracleAdv ((Nc × Hd) × Msg B ℓ) (B × List B) Bool) : ℝ≥0∞ :=
  Advantage (nsivRealGame KDF UH tagIn E ctr A) (sivIdealGame A)

/-! ## The reductions -/

/-- One query of `kdfRed`: ask the keys derived for the nonce and encrypt under them. -/
def kdfImpl (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) (E : Ke → D → B)
    (ctr : Nc → B → ℕ → D) (q : (Nc × Hd) × Msg B ℓ) : OracleAdv Nc (Ka × Ke) (B × List B) :=
  .query q.1.1 fun kk => .ret (encKeys UH tagIn E ctr kk.1 kk.2 q.1.1 (q.1.2, q.2))

/-- **Reduction** to the PRF games of the key derivation: run `A`, answering each query
`((n, ad), M)` by asking the keys of `n` and encrypting under them. -/
def kdfRed (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) (E : Ke → D → B)
    (ctr : Nc → B → ℕ → D) (A : OracleAdv ((Nc × Hd) × Msg B ℓ) (B × List B) Bool) :
    OracleAdv Nc (Ka × Ke) Bool :=
  OracleAdv.subst (kdfImpl UH tagIn E ctr) A

/-- One query of `mkRed` under the hash key `ka` of its nonce: ask the tag at the tag input
of the query, then the keystream at its counter blocks. -/
def mkImpl (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) (ctr : Nc → B → ℕ → D)
    (ka : Ka) (q : (Nc × Hd) × Msg B ℓ) : OracleAdv (Nc × D) B (B × List B) :=
  .query (q.1.1, tagIn q.1.1 (UH ka (q.1.2, q.2))) fun T =>
    ctrBlocksAdv (fun i => (q.1.1, ctr q.1.1 T i)) (fun cs => (T, cs)) 0 q.2.1

/-- One query of `mkRed` from the table `t` of the hash keys drawn so far: the recorded key
of the nonce of the query, or a uniform key, recorded; then `mkImpl` under that key. -/
noncomputable def mkLazyImpl [Fintype Ka] [Nonempty Ka] (UH : Ka → Hd × Msg B ℓ → X)
    (tagIn : Nc → X → D) (ctr : Nc → B → ℕ → D) (t : List (Nc × Ka))
    (q : (Nc × Hd) × Msg B ℓ) : OracleAdv (Nc × D) B ((B × List B) × List (Nc × Ka)) :=
  match List.lookup q.1.1 t with
  | some ka => (mkImpl UH tagIn ctr ka q).bind fun r => .ret (r, t)
  | none => .rand (PMF.uniformFintype Ka) fun ka =>
      (mkImpl UH tagIn ctr ka q).bind fun r => .ret (r, (q.1.1, ka) :: t)

/-- **Reduction** to the PRF games of the multi-key function `mkPRF E`: run `A`, answering
each query `((n, ad), M)` by asking the tag at `(n, tagIn n (UH ka (ad, M)))` and the
keystream at `(n, ctr n T i)`, where `ka` is the hash key of `n`, drawn uniformly when `n` is
first queried and recorded. -/
noncomputable def mkRed [Fintype Ka] [Nonempty Ka] (UH : Ka → Hd × Msg B ℓ → X)
    (tagIn : Nc → X → D) (ctr : Nc → B → ℕ → D)
    (A : OracleAdv ((Nc × Hd) × Msg B ℓ) (B × List B) Bool) : OracleAdv (Nc × D) B Bool :=
  (CatCrypt.Crypto.OracleAdv.simulate (mkLazyImpl UH tagIn ctr) A []).bind fun x => .ret x.1

/-! ## Intermediate adversaries -/

/-- The tag input of a query under the hash keys `φa`, with its nonce. -/
def tagHash (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) (φa : Nc → Ka)
    (q : (Nc × Hd) × Msg B ℓ) : Nc × D :=
  (q.1.1, tagIn q.1.1 (UH (φa q.1.1) (q.1.2, q.2)))

/-- One query of `tagRed g`: ask the tag of the query and encrypt under `g` from it. -/
def tagImpl (ctr : Nc → B → ℕ → D) (g : Nc × D → B) (q : (Nc × Hd) × Msg B ℓ) :
    OracleAdv ((Nc × Hd) × Msg B ℓ) B (B × List B) :=
  .query q fun T => .ret (T, ctrXor (fun d => g (q.1.1, d)) (ctr q.1.1) T q.2.1)

/-- One query of `tagRed` from the table `t` of the keystream drawn so far: ask the tag of
the query, then encrypt under the keystream of its counter blocks, a recorded block taking
its recorded value and a new block a uniform value, recorded. -/
noncomputable def tagLazyImpl (ctr : Nc → B → ℕ → D) (t : List ((Nc × D) × B))
    (q : (Nc × Hd) × Msg B ℓ) :
    OracleAdv ((Nc × Hd) × Msg B ℓ) B ((B × List B) × List ((Nc × D) × B)) :=
  .query q fun T => lazyRF (ctrBlocksAdv (fun i => (q.1.1, ctr q.1.1 T i)) (fun cs => (T, cs))
    0 q.2.1) t

/-- The adversary asking the tag of each query of `A` and encrypting under a random function
on the counter blocks, sampled lazily. -/
noncomputable def tagRed (ctr : Nc → B → ℕ → D)
    (A : OracleAdv ((Nc × Hd) × Msg B ℓ) (B × List B) Bool) :
    OracleAdv ((Nc × Hd) × Msg B ℓ) B Bool :=
  (CatCrypt.Crypto.OracleAdv.simulate (tagLazyImpl ctr) A []).bind fun x => .ret x.1

/-- The counter blocks with their nonce. -/
def ctrN (ctr : Nc → B → ℕ → D) (n : Nc) (s : B) (i : ℕ) : Nc × D := (n, ctr n s i)

/-- One query of `nsivCtrRed`: a recorded query returns its recorded answer; a new query
`((n, ad), M)` asks the encryption of `M` under the context `n` and records the answer. -/
def nsivCacheImpl (t : SIVTable (Nc × Hd) B B ℓ) (q : (Nc × Hd) × Msg B ℓ) :
    OracleAdv (Nc × Msg B ℓ) (B × List B) ((B × List B) × SIVTable (Nc × Hd) B B ℓ) :=
  match List.lookup q t with
  | some c => .ret (c, t)
  | none => .query (q.1.1, q.2) fun c => .ret (c, (q, c) :: t)

/-- The adversary against CTR$ with the nonce as context: run `A`, answering a new query
with the encryption of its message under its nonce and a repeated query with its recorded
answer. -/
def nsivCtrRed (A : OracleAdv ((Nc × Hd) × Msg B ℓ) (B × List B) Bool) :
    OracleAdv (Nc × Msg B ℓ) (B × List B) Bool :=
  (CatCrypt.Crypto.OracleAdv.simulate nsivCacheImpl A []).bind fun x => .ret x.1

/-! ## Lazy and eager tables -/

omit [DecidableEq Hd] [DecidableEq D] in
/-- Against any oracle, the output of `mkRed` is the output of `A` with every query answered
by `mkImpl` under hash keys `φa` drawn eagerly as a uniform function on the nonces. -/
theorem mkRed_run_eq [Fintype Nc] [Fintype Ka] [Nonempty Ka] {S : Type}
    (O : S → Nc × D → PMF (B × S)) (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D)
    (ctr : Nc → B → ℕ → D) (A : OracleAdv ((Nc × Hd) × Msg B ℓ) (B × List B) Bool) (s : S) :
    (OracleAdv.run O (mkRed UH tagIn ctr A) s).map Prod.fst =
      (PMF.uniformFintype (Nc → Ka)).bind fun φa =>
        (OracleAdv.run O (OracleAdv.subst
          (fun q => mkImpl UH tagIn ctr (φa q.1.1) q) A) s).map Prod.fst := by
  classical
  let inl : S → (Nc × Hd) × Msg B ℓ → OracleAdv Nc Ka ((B × List B) × S) := fun s q =>
    .query q.1.1 fun ka => .rand (OracleAdv.run O (mkImpl UH tagIn ctr ka q) s) .ret
  rw [mkRed, OracleAdv.run_simulate_fst,
    run_map_fst_eq_of_map_state _ (CatCrypt.Crypto.OracleAdv.simOracle inl rfOracle) Prod.swap
      ?lazy A ([], s),
    Prod.swap_prod_mk, ← uniform_bind_run_simOracle_keyed]
  · refine congrArg _ (funext fun φa => ?_)
    rw [OracleAdv.run_subst]
    refine run_map_fst_eq_of_map_state _ _ Prod.fst (fun x q => ?_) A (s, ())
    simp [inl, CatCrypt.Crypto.OracleAdv.simOracle, keyedOracle, PMF.map_bind, PMF.pure_map]
  · rintro ⟨t, s'⟩ q
    simp only [CatCrypt.Crypto.OracleAdv.simOracle, inl, mkLazyImpl, Prod.swap_prod_mk]
    rcases h : List.lookup q.1.1 t with _ | ka <;>
      simp [h, rfOracle, OracleAdv.run_bind, PMF.map_bind, PMF.bind_map, PMF.pure_map]

omit [DecidableEq Hd] in
/-- Against any oracle, the output of `tagRed` is the output of `A` with every query answered
by `tagImpl` under a keystream `g` drawn eagerly as a uniform function on the counter
blocks. -/
theorem tagRed_run_eq [Fintype Nc] [Fintype D] {S : Type}
    (O : S → (Nc × Hd) × Msg B ℓ → PMF (B × S)) (ctr : Nc → B → ℕ → D)
    (A : OracleAdv ((Nc × Hd) × Msg B ℓ) (B × List B) Bool) (s : S) :
    (OracleAdv.run O (tagRed ctr A) s).map Prod.fst =
      (PMF.uniformFintype (Nc × D → B)).bind fun g =>
        (OracleAdv.run O (OracleAdv.subst (tagImpl ctr g) A) s).map
          Prod.fst := by
  let inl : S → (Nc × Hd) × Msg B ℓ → OracleAdv (Nc × D) B ((B × List B) × S) := fun s q =>
    .rand (O s q) fun x => (ctrBlocksAdv (fun i => (q.1.1, ctr q.1.1 x.1 i)) (fun cs => (x.1, cs))
      0 q.2.1).bind fun c => .ret (c, x.2)
  rw [tagRed, OracleAdv.run_simulate_fst,
    run_map_fst_eq_of_map_state _ (CatCrypt.Crypto.OracleAdv.simOracle inl rfOracle) Prod.swap
      ?lazy A ([], s),
    Prod.swap_prod_mk, ← uniform_bind_run_simOracle_keyed]
  · refine congrArg _ (funext fun g => ?_)
    rw [OracleAdv.run_subst]
    refine run_map_fst_eq_of_map_state _ _ Prod.fst (fun x q => ?_) A (s, ())
    simp [inl, tagImpl, CatCrypt.Crypto.OracleAdv.simOracle, OracleAdv.run_bind,
      run_keyed_ctrBlocksAdv, PMF.map_bind, PMF.pure_map, ctrXor]
  · rintro ⟨t, s'⟩ q
    simp only [CatCrypt.Crypto.OracleAdv.simOracle, inl, tagLazyImpl, Prod.swap_prod_mk,
      OracleAdv.run_query, OracleAdv.run_rand, run_lazyRF, OracleAdv.run_bind, OracleAdv.run_ret,
      PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    simp only [PMF.map_comp, PMF.pure_map]
    rfl

/-! ## Game equalities -/

section Games

variable [Fintype Km] [Nonempty Km] [Fintype Nc] [Fintype Ka] [Nonempty Ka] [DecidableEq Ka]
  [Fintype Ke] [Nonempty Ke] [DecidableEq Ke] [Fintype D]

omit [DecidableEq Nc] [DecidableEq Hd] [DecidableEq D] [Fintype Nc] [Fintype Ka] [Nonempty Ka]
  [DecidableEq Ka] [Fintype Ke] [Nonempty Ke] [DecidableEq Ke] [Fintype D] in
/-- The real game is the real PRF game of the key derivation against `kdfRed`. -/
theorem nsivRealGame_eq (KDF : Km → Nc → Ka × Ke) (UH : Ka → Hd × Msg B ℓ → X)
    (tagIn : Nc → X → D) (E : Ke → D → B) (ctr : Nc → B → ℕ → D)
    (A : OracleAdv ((Nc × Hd) × Msg B ℓ) (B × List B) Bool) :
    nsivRealGame KDF UH tagIn E ctr A = realGame KDF (kdfRed UH tagIn E ctr A) := by
  unfold nsivRealGame realGame kdfRed
  congr 1
  refine congrArg _ (funext fun k => ?_)
  rw [OracleAdv.run_subst]
  congr 2
  funext u q
  cases u
  simp only [kdfImpl, nsivEncOracle, keyedOracle, nsivEncrypt, OracleAdv.run_query,
    OracleAdv.run_ret, PMF.pure_bind]

omit [DecidableEq Hd] [DecidableEq D] [Fintype D] in
/-- Against the random function on the nonces, `kdfRed` is the real PRF game of
`mkPRF E` against `mkRed`. -/
theorem rfGame_kdfRed_eq (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D)
    (E : Ke → D → B) (ctr : Nc → B → ℕ → D)
    (A : OracleAdv ((Nc × Hd) × Msg B ℓ) (B × List B) Bool) :
    rfGame (kdfRed UH tagIn E ctr A) = realGame (mkPRF E) (mkRed UH tagIn ctr A) := by
  rw [← realGame_apply_eq_rfGame]
  unfold realGame kdfRed
  congr 1
  rw [uniform_pi_prod_bind]
  refine congrArg _ (funext fun φe => ?_)
  rw [mkRed_run_eq]
  refine congrArg _ (funext fun φa => ?_)
  rw [OracleAdv.run_subst, OracleAdv.run_subst]
  congr 2
  funext u q
  cases u
  simp only [kdfImpl, mkImpl, keyedOracle, OracleAdv.run_query, OracleAdv.run_ret, PMF.pure_bind,
    run_keyed_ctrBlocksAdv]
  rfl

omit [DecidableEq Hd] [DecidableEq Ka] in
/-- Against the random function on `Nc × D`, `mkRed` is the random function on `Nc × D`
queried through the hash `tagHash` by `tagRed`, when no counter block of a position
below `ℓ` is a tag input (`hsep`). -/
theorem rfGame_mkRed_eq (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D)
    (ctr : Nc → B → ℕ → D) (hsep : ∀ n T i h, i < ℓ → ctr n T i ≠ tagIn n h)
    (A : OracleAdv ((Nc × Hd) × Msg B ℓ) (B × List B) Bool) :
    rfGame (mkRed UH tagIn ctr A) = hashRFGame (tagHash UH tagIn) (tagRed ctr A) := by
  classical
  rw [← realGame_apply_eq_rfGame]
  unfold realGame hashRFGame
  congr 1
  simp only [mkRed_run_eq]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun φa => ?_)
  rw [← uniform_bind_run_keyed_map_fst,
    ← uniform_bind_combine (fun p : Nc × D => ∃ h, p.2 = tagIn p.1 h)]
  refine congrArg _ (funext fun g₁ => ?_)
  rw [OracleAdv.run_mapQuery, tagRed_run_eq]
  refine congrArg _ (funext fun g₂ => ?_)
  rw [OracleAdv.run_subst, OracleAdv.run_subst]
  congr 2
  funext u q
  cases u
  obtain ⟨⟨n, ad⟩, M, hM⟩ := q
  simp only [mkImpl, tagImpl, tagHash, keyedOracle, OracleAdv.run_query, OracleAdv.run_ret,
    PMF.pure_bind, run_keyed_ctrBlocksAdv]
  rw [show combine _ g₁ g₂ (n, tagIn n (UH (φa n) (ad, ⟨M, hM⟩))) =
    g₁ (n, tagIn n (UH (φa n) (ad, ⟨M, hM⟩))) from ite_eq_left ⟨_, rfl⟩]
  refine congrArg (fun C => PMF.pure ((_, C), ())) (keystreamXor_congr _ _ 0 M fun j _ hj => ?_)
  exact ite_eq_right fun ⟨h, e⟩ => hsep n _ j h (by omega) e

/-- Against the random function on the queries, `tagRed` is the real game of CTR$ with the
nonce as context over the uniform function on `Nc × D`. -/
theorem rfGame_tagRed_eq (ctr : Nc → B → ℕ → D)
    (A : OracleAdv ((Nc × Hd) × Msg B ℓ) (B × List B) Bool) :
    rfGame (tagRed ctr A) =
      ctxRealGame (fun (g : Nc × D → B) p => g p) (fun x => ctrN ctr x.1) Prod.snd
        (nsivCtrRed A) := by
  unfold rfGame ctxRealGame nsivCtrRed
  congr 1
  rw [tagRed_run_eq]
  refine congrArg _ (funext fun g => ?_)
  rw [OracleAdv.run_subst, OracleAdv.run_simulate_fst]
  refine run_map_fst_eq_of_map_state _ _
    (fun t => (t.map fun (p : ((Nc × Hd) × Msg B ℓ) × B) =>
      (p.1, (p.2, ctrXor (fun d => g (p.1.1.1, d)) (ctr p.1.1.1) p.2 p.1.2.1)), ()))
    (fun t x => ?_) A []
  have e : (instBEqProd : BEq ((Nc × Hd) × Msg B ℓ)) = instBEqOfDecidableEq :=
    lawful_beq_subsingleton _ _
  simp only [CatCrypt.Crypto.OracleAdv.simOracle, tagImpl, nsivCacheImpl, OracleAdv.run_query,
    OracleAdv.run_ret, rfOracle]
  rw [lookup_map_snd (fun (y : (Nc × Hd) × Msg B ℓ) (s : B) =>
    (s, ctrXor (fun d => g (y.1.1, d)) (ctr y.1.1) s y.2.1)), e]
  cases h : @List.lookup _ _ instBEqOfDecidableEq x t <;>
    simp [ctxEncOracle, ctrEncrypt, ctrXor, ctrN, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def, PMF.pure_bind, PMF.pure_map]

omit [Fintype Km] [Nonempty Km] [Fintype Nc] [Fintype Ka] [Nonempty Ka] [DecidableEq Ka]
  [Fintype Ke] [Nonempty Ke] [DecidableEq Ke] [Fintype D] [DecidableEq D] in
/-- The ideal game is the random game of CTR$ with the nonce as context against
`nsivCtrRed`. -/
theorem sivIdealGame_eq_ctxRandGame
    (A : OracleAdv ((Nc × Hd) × Msg B ℓ) (B × List B) Bool) :
    sivIdealGame A = ctxRandGame Prod.snd (nsivCtrRed A) := by
  unfold sivIdealGame ctxRandGame nsivCtrRed
  congr 1
  rw [OracleAdv.run_simulate_fst]
  refine run_map_fst_eq_of_map_state _ _ (fun t => (t, ())) (fun t x => ?_) A []
  have key : ∀ (i : BEq ((Nc × Hd) × Msg B ℓ)) [@LawfulBEq _ i],
      @List.lookup _ _ i x t = @List.lookup _ _ instBEqOfDecidableEq x t := fun i _ => by
    rw [lawful_beq_subsingleton i instBEqOfDecidableEq]
  simp only [CatCrypt.Crypto.OracleAdv.simOracle, sivIdealOracle, nsivCacheImpl]
  split
  · next _ c₁ h₁ =>
    rw [key] at h₁
    split
    · next _ c₂ h₂ =>
      rw [key, h₁] at h₂
      obtain rfl : c₁ = c₂ := Option.some.inj h₂
      simp [PMF.pure_map]
    · next _ h₂ =>
      rw [key, h₁] at h₂
      exact absurd h₂ (by simp)
  · next _ h₁ =>
    rw [key] at h₁
    split
    · next _ c₂ h₂ =>
      rw [key, h₁] at h₂
      exact absurd h₂ (by simp)
    · next _ h₂ =>
      simp [ctxRandOracle, PMF.map_bind, PMF.bind_map, Function.comp_def]
      rw [PMF.map_comp]
      simp only [PMF.pure_map]
      rfl

end Games

/-! ## Query bounds and the hash -/

omit [DecidableEq Hd] in
theorem isQueryBound_tagRed (ctr : Nc → B → ℕ → D)
    {A : OracleAdv ((Nc × Hd) × Msg B ℓ) (B × List B) Bool} {q : ℕ} (hA : A.IsQueryBound q) :
    (tagRed ctr A).IsQueryBound q := by
  have himpl : ∀ (t : List ((Nc × D) × B)) (x : (Nc × Hd) × Msg B ℓ),
      (tagLazyImpl ctr t x).IsQueryBound 1 := fun t x _ => isQueryBound_lazyRF _ t
  have h := OracleAdv.isQueryBound_bind
    (CatCrypt.Crypto.OracleAdv.isQueryBound_simulate (tagLazyImpl ctr) (fun _ => 1) himpl
      hA.isQueryBoundBy_one [])
    (n := 0) (f := fun x => OracleAdv.ret x.1) (fun _ => trivial)
  rw [Nat.add_zero] at h
  exact h

omit [DecidableEq D] in
theorem isQueryBound_nsivCtrRed {A : OracleAdv ((Nc × Hd) × Msg B ℓ) (B × List B) Bool}
    {q : ℕ} (hA : A.IsQueryBound q) : (nsivCtrRed A).IsQueryBound q := by
  have himpl : ∀ (t : SIVTable (Nc × Hd) B B ℓ) (x : (Nc × Hd) × Msg B ℓ),
      (nsivCacheImpl t x).IsQueryBound 1 := by
    intro t x
    unfold nsivCacheImpl
    split
    · trivial
    · exact fun _ => trivial
  have h := OracleAdv.isQueryBound_bind
    (CatCrypt.Crypto.OracleAdv.isQueryBound_simulate nsivCacheImpl (fun _ => 1) himpl
      hA.isQueryBoundBy_one [])
    (n := 0) (f := fun x => OracleAdv.ret x.1) (fun _ => trivial)
  rw [Nat.add_zero] at h
  exact h

omit [DecidableEq Hd] [DecidableEq D] [CryptoWord B] in
/-- The tag input with its nonce is `ε`-almost universal over a uniform hash key for every
nonce when the tag input of each nonce is. -/
theorem isAlmostUniversal_tagHash [Fintype Nc] [Fintype Ka] [Nonempty Ka]
    (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) {ε : ℝ≥0∞}
    (hH : ∀ n, IsAlmostUniversal (fun ka x => tagIn n (UH ka x)) ε) :
    IsAlmostUniversal (tagHash UH tagIn) ε := by
  rintro ⟨⟨n₁, ad₁⟩, M₁⟩ ⟨⟨n₂, ad₂⟩, M₂⟩ hne
  by_cases hn : n₁ = n₂
  · subst hn
    have hx : (ad₁, M₁) ≠ (ad₂, M₂) := fun h => hne (by simp_all)
    have e : {φ : Nc → Ka | tagHash UH tagIn φ ((n₁, ad₁), M₁) =
        tagHash UH tagIn φ ((n₁, ad₂), M₂)} = (fun φ => φ n₁) ⁻¹'
          {ka | tagIn n₁ (UH ka (ad₁, M₁)) = tagIn n₁ (UH ka (ad₂, M₂))} := by
      ext φ
      simp [tagHash]
    rw [e, ← PMF.toOuterMeasure_map_apply, uniform_map_eval]
    exact hH n₁ _ _ hx
  · have e : {φ : Nc → Ka | tagHash UH tagIn φ ((n₁, ad₁), M₁) =
        tagHash UH tagIn φ ((n₂, ad₂), M₂)} = ∅ := by
      ext φ
      simp [tagHash, hn]
    rw [e]
    simp

/-! ## The bound -/

/-- **Nonce-based SIV is an MRAE scheme.** Let the tag inputs and the counter blocks of
positions below `ℓ` be disjoint (`hsep`), let the tag input of every nonce be
`ε`-almost universal over the hash key (`hH`), let the counter blocks of one nonce and tag
be distinct (`hdist`) and let each counter block be the `j`-th block of a nonce for at most
`m` tags (`hfib`; `m = 2` for AES-GCM-SIV). For an adversary asking at most `q` queries of at
most `ℓ` blocks, nonces repeating or not, the MRAE advantage is at most the PRF advantage of
the key derivation against `kdfRed`, the PRF advantage of the multi-key function
`mkPRF E` against `mkRed`, `q(q-1)/2 · ε` and
`m ℓ² · q(q-1)/2 / |B|`. -/
theorem nsiv_mrae_bound [Fintype Km] [Nonempty Km] [Fintype Nc] [Fintype Ka] [Nonempty Ka]
    [DecidableEq Ka] [Fintype Ke] [Nonempty Ke] [DecidableEq Ke] [Fintype D]
    (KDF : Km → Nc → Ka × Ke) (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D)
    (E : Ke → D → B) (ctr : Nc → B → ℕ → D) (m : ℕ) {ε : ℝ≥0∞}
    (hH : ∀ n, IsAlmostUniversal (fun ka x => tagIn n (UH ka x)) ε)
    (hsep : ∀ n T i h, i < ℓ → ctr n T i ≠ tagIn n h)
    (hfib : ∀ n, ∀ j < ℓ, ∀ d, (Finset.univ.filter fun T => ctr n T j = d).card ≤ m)
    (hdist : ∀ n T i j, i < ℓ → j < ℓ → ctr n T i = ctr n T j → i = j)
    (A : OracleAdv ((Nc × Hd) × Msg B ℓ) (B × List B) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    NSIV_MRAE_Advantage KDF UH tagIn E ctr A ≤
      PRF_q_Advantage KDF (kdfRed UH tagIn E ctr A) +
        PRF_q_Advantage (mkPRF E) (mkRed UH tagIn ctr A) +
        ((q * (q - 1) / 2 : ℕ) : ℝ≥0∞) * ε +
        ((m * (ℓ * ℓ * (q * (q - 1) / 2)) : ℕ) : ℝ≥0∞) / Fintype.card B := by
  have hPRF0 : ∀ A' : OracleAdv (Nc × D) B Bool,
      PRF_q_Advantage (fun (g : Nc × D → B) p => g p) A' = 0 := fun A' => by
    unfold PRF_q_Advantage
    rw [realGame_apply_eq_rfGame, Advantage_self]
  have hfib' : ∀ n, ∀ j < ℓ, ∀ d : Nc × D,
      (Finset.univ.filter fun T => ctrN ctr n T j = d).card ≤ m := by
    intro n j hj d
    refine (Finset.card_le_card fun T hT => ?_).trans (hfib n j hj d.2)
    rw [Finset.mem_filter] at hT ⊢
    exact ⟨hT.1, by rw [← hT.2]; rfl⟩
  have hdist' : ∀ n T i j, i < ℓ → j < ℓ → ctrN ctr n T i = ctrN ctr n T j → i = j :=
    fun n T i j hi hj h => hdist n T i j hi hj (Prod.ext_iff.1 h).2
  have hctr := ctr_ctx_ror_bound (fun (g : Nc × D → B) p => g p) (ctrN ctr) m hfib' hdist'
    (nsivCtrRed A) q (isQueryBound_nsivCtrRed hA)
  rw [hPRF0, zero_add] at hctr
  have hhash := hashRF_advantage_le (isAlmostUniversal_tagHash UH tagIn hH) (tagRed ctr A) q
    (isQueryBound_tagRed ctr hA)
  unfold HashRF_Advantage at hhash
  unfold CTRCtx_ROR_Advantage at hctr
  unfold NSIV_MRAE_Advantage
  rw [nsivRealGame_eq, sivIdealGame_eq_ctxRandGame]
  unfold PRF_q_Advantage
  refine (advantage_triangle _ (rfGame (kdfRed UH tagIn E ctr A)) _).trans ?_
  simp only [add_assoc]
  refine add_le_add le_rfl ?_
  rw [rfGame_kdfRed_eq]
  refine (advantage_triangle _ (rfGame (mkRed UH tagIn ctr A)) _).trans (add_le_add le_rfl ?_)
  rw [rfGame_mkRed_eq UH tagIn ctr hsep]
  refine (advantage_triangle _ (rfGame (tagRed ctr A)) _).trans (add_le_add hhash ?_)
  rw [rfGame_tagRed_eq]
  exact hctr

/-- **Nonce-based SIV over an almost-Δ-universal hash.** `nsiv_mrae_bound` for the tag input
`f (UH ka x + ι n)` with `UH` `ε`-almost Δ-universal and `f` identifying two points only when
their difference lies in `S`: the hash term is `q(q-1)/2 · |S| ε`. For AES-GCM-SIV, `UH` is
POLYVAL, `ι n` is the nonce block, `f` clears the top bit and `S` has two elements. -/
theorem nsiv_mrae_bound_delta [Fintype Km] [Nonempty Km] [Fintype Nc] [Fintype Ka]
    [Nonempty Ka] [DecidableEq Ka] [Fintype Ke] [Nonempty Ke] [DecidableEq Ke] [Fintype D]
    [AddCommGroup X] (KDF : Km → Nc → Ka × Ke) (UH : Ka → Hd × Msg B ℓ → X) (f : X → D)
    (ι : Nc → X) (S : Finset X) (E : Ke → D → B) (ctr : Nc → B → ℕ → D) (m : ℕ) {ε : ℝ≥0∞}
    (hUH : IsAlmostDeltaUniversal UH ε) (hf : ∀ a b, f a = f b → a - b ∈ S)
    (hsep : ∀ n T i h, i < ℓ → ctr n T i ≠ f (h + ι n))
    (hfib : ∀ n, ∀ j < ℓ, ∀ d, (Finset.univ.filter fun T => ctr n T j = d).card ≤ m)
    (hdist : ∀ n T i j, i < ℓ → j < ℓ → ctr n T i = ctr n T j → i = j)
    (A : OracleAdv ((Nc × Hd) × Msg B ℓ) (B × List B) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    NSIV_MRAE_Advantage KDF UH (fun n h => f (h + ι n)) E ctr A ≤
      PRF_q_Advantage KDF (kdfRed UH (fun n h => f (h + ι n)) E ctr A) +
        PRF_q_Advantage (mkPRF E) (mkRed UH (fun n h => f (h + ι n)) ctr A) +
        ((q * (q - 1) / 2 : ℕ) : ℝ≥0∞) * (S.card * ε) +
        ((m * (ℓ * ℓ * (q * (q - 1) / 2)) : ℕ) : ℝ≥0∞) / Fintype.card B :=
  nsiv_mrae_bound KDF UH _ E ctr m (fun n => isAlmostUniversal_of_delta hUH f S hf (ι n))
    hsep hfib hdist A q hA

/-! ## Running times

The costs of `CatCryptCore.Crypto.OracleAdversaryTimed`: one unit per `rand` and per
`query` node. The costed forms of `kdfImpl`, `kdfRed`, `mkImpl`, `tagLazyImpl` and `tagRed`
are derived by `derive_timed`: the local work of a query is priced from its code, with the
cost companions `UHCost`, `tagInCost`, `ECost` and `ctrCost` of the hash `UH`, the tag input
`tagIn`, the block cipher `E` and the counter function `ctr`. The counter-block chains of
`mkRed` and `tagRed` are the derived costed form `CTRINDCPA.ctrBlocksAdv.timed`
(`AESModes.CTRTimed`) at the counter blocks priced at one unit plus `ctrCost`: a chain over at
most `ℓ` blocks with counter costs at most `C` takes time at most `ℓ (C + 8) + 2`. The costed
forms of `nsivCacheImpl` and `nsivCtrRed` are derived too: a query looks its key up in the table
of answers at the registered cost of `List.lookup` (`CatCryptCore.Tactics.StdCosts`, at most five
units per entry), so the `j`-th query of the adversary costs at most `5 * j + 5`. The forms
`mkLazyImpl.timed` and `mkRed.timed` are written by hand, and the lookup of `mkLazyImpl` is not
priced. A value of a lazily sampled table costs one `rand` node when it is first drawn. -/

section Timed

omit [DecidableEq Nc] [DecidableEq Hd] [DecidableEq D] in
/-- The derived costed CTR chain of the query `q` under the tag `T`, the counter blocks
`(q.1.1, ctr q.1.1 T i)` priced at one unit plus `ctrCost q.1.1 T i`: with counter costs at
most `C` on the first `ℓ` indices, time at most `ℓ (C + 8) + 2`. -/
theorem ctrChain_timeBound (ctrCost : Nc → B → ℕ → ℕ) {C : ℕ}
    (hc : ∀ n T j, j < ℓ → ctrCost n T j ≤ C) (ctr : Nc → B → ℕ → D)
    (q : (Nc × Hd) × Msg B ℓ) (T : B) :
    OracleAdv.Timed.StepTimeBound (ctrBlocksAdv.timed (fun i => (q.1.1, ctr q.1.1 T i))
      (fun i => 1 + ctrCost q.1.1 T i) (fun cs => (T, cs)) (fun _ => 0) 0 q.2.1)
      (ℓ * (C + 8) + 2) := by
  have hM := Nat.mul_le_mul_right (C + 8) q.2.2
  exact (ctrBlocksAdv.timeBound_timed (fun i => (q.1.1, ctr q.1.1 T i))
    (fun i => 1 + ctrCost q.1.1 T i) (C := C + 1) q.2.1 0
    (fun j hj => by have := q.2.2; have := hc q.1.1 T j (by omega); omega) (fun cs => (T, cs))
    (fun _ => 0)
    (G := 0) (fun _ => le_rfl)).mono (by rw [show C + 1 + 7 = C + 8 by omega]; omega)

derive_timed kdfImpl

derive_timed kdfRed

omit [DecidableEq Nc] [DecidableEq Hd] [DecidableEq D] in
/-- One query of `kdfRed`: with `UH`, `tagIn`, `E` and `ctr` of costs at most `u`, `g`, `e`
and `c`, the key query and the encryption under the derived keys of at most `ℓ` blocks take
time at most `11 + 2 (e + g + u) + ℓ (e + c + 7)`. -/
theorem kdfImpl.timeBound_timed (UH : Ka → Hd × Msg B ℓ → X) (UHCost : Ka → Hd × Msg B ℓ → ℕ)
    (tagIn : Nc → X → D) (tagInCost : Nc → X → ℕ) (E : Ke → D → B) (ECost : Ke → D → ℕ)
    (ctr : Nc → B → ℕ → D) (ctrCost : Nc → B → ℕ → ℕ) {u g e c : ℕ}
    (hu : ∀ ka x, UHCost ka x ≤ u) (hg : ∀ n x, tagInCost n x ≤ g) (he : ∀ ke d, ECost ke d ≤ e)
    (hc : ∀ n T i, ctrCost n T i ≤ c) (q : (Nc × Hd) × Msg B ℓ) :
    OracleAdv.Timed.StepTimeBound (kdfImpl.timed UH UHCost tagIn tagInCost E ECost ctr ctrCost q)
      (11 + 2 * (e + g + u) + ℓ * (e + c + 7)) := by
  refine OracleAdv.Timed.stepTimeBound_zero.2 ⟨by omega, fun kk => ⟨?_, trivial⟩⟩
  have hk := keystreamXor_timedCost_le
    (fun i => E kk.2 (ctr q.1.1 (E kk.2 (tagIn q.1.1 (UH kk.1 (q.1.2, q.2)))) i))
    (fun i => 1 + (ECost kk.2 (ctr q.1.1 (E kk.2 (tagIn q.1.1 (UH kk.1 (q.1.2, q.2)))) i) +
      (1 + ctrCost q.1.1 (E kk.2 (tagIn q.1.1 (UH kk.1 (q.1.2, q.2)))) i)))
    (K := e + c + 2) (fun i => by
      have := he kk.2 (ctr q.1.1 (E kk.2 (tagIn q.1.1 (UH kk.1 (q.1.2, q.2)))) i)
      have := hc q.1.1 (E kk.2 (tagIn q.1.1 (UH kk.1 (q.1.2, q.2)))) i
      omega) 0 q.2.1
  have hl := Nat.mul_le_mul_right (e + c + 7) q.2.2
  have h1 := he kk.2 (tagIn q.1.1 (UH kk.1 (q.1.2, q.2)))
  have h2 := hg q.1.1 (UH kk.1 (q.1.2, q.2))
  have h3 := hu kk.1 (q.1.2, q.2)
  rw [show 5 + (e + c + 2) = e + c + 7 by omega] at hk
  dsimp only
  omega

omit [DecidableEq Nc] [DecidableEq Hd] [DecidableEq D] in
/-- **Time of the key-derivation reduction.** With `UH`, `tagIn`, `E` and `ctr` of costs at
most `u`, `g`, `e` and `c`, an adversary of time `T` with at most `q` queries gives a reduction
of time at most `1 + (T + q (13 + 2 (e + g + u) + ℓ (e + c + 7)))`. -/
theorem kdfRed.timeBound_timed (UH : Ka → Hd × Msg B ℓ → X) (UHCost : Ka → Hd × Msg B ℓ → ℕ)
    (tagIn : Nc → X → D) (tagInCost : Nc → X → ℕ) (E : Ke → D → B) (ECost : Ke → D → ℕ)
    (ctr : Nc → B → ℕ → D) (ctrCost : Nc → B → ℕ → ℕ) {u g e c : ℕ}
    (hu : ∀ ka x, UHCost ka x ≤ u) (hg : ∀ n x, tagInCost n x ≤ g) (he : ∀ ke d, ECost ke d ≤ e)
    (hc : ∀ n T i, ctrCost n T i ≤ c)
    {A' : OracleAdv.Timed ((Nc × Hd) × Msg B ℓ) (B × List B) Bool} {T q : ℕ}
    (hT : A'.TimeBound T) (hq : A'.erase.IsQueryBound q) :
    OracleAdv.Timed.StepTimeBound (kdfRed.timed UH UHCost tagIn tagInCost E ECost ctr ctrCost A')
      (1 + (T + q * (13 + 2 * (e + g + u) + ℓ * (e + c + 7)))) := by
  rw [kdfRed.timed]
  have hm : q * (12 + 2 * (e + g + u) + ℓ * (e + c + 7) + 1) =
      q * (13 + 2 * (e + g + u) + ℓ * (e + c + 7)) := by ring_nf
  refine (OracleAdv.Timed.stepTimeBound_delay (c := 1)
    (OracleAdv.subst.timeBound_timed (t := 12 + 2 * (e + g + u) + ℓ * (e + c + 7))
      (fun d => ?_) hT hq)).mono (by omega)
  exact (OracleAdv.Timed.stepTimeBound_delay (c := 1) (kdfImpl.timeBound_timed UH UHCost tagIn
    tagInCost E ECost ctr ctrCost hu hg he hc d)).mono (by omega)

derive_timed mkImpl

omit [DecidableEq Nc] [DecidableEq Hd] [DecidableEq D] in
/-- One query of `mkRed` under a hash key: with `UH` and `tagIn` of costs at most `u` and `g`
and counter costs at most `C`, the tag input, the tag query and the CTR chain over at most `ℓ`
blocks take time at most `6 + g + u + ℓ (C + 8)`. -/
theorem mkImpl.timeBound_timed (UH : Ka → Hd × Msg B ℓ → X) (UHCost : Ka → Hd × Msg B ℓ → ℕ)
    (tagIn : Nc → X → D) (tagInCost : Nc → X → ℕ) (ctr : Nc → B → ℕ → D)
    (ctrCost : Nc → B → ℕ → ℕ) {u g C : ℕ} (hu : ∀ ka x, UHCost ka x ≤ u)
    (hg : ∀ n x, tagInCost n x ≤ g) (hc : ∀ n T j, j < ℓ → ctrCost n T j ≤ C) (ka : Ka)
    (q : (Nc × Hd) × Msg B ℓ) :
    OracleAdv.Timed.StepTimeBound (mkImpl.timed UH UHCost tagIn tagInCost ctr ctrCost ka q)
      (6 + g + u + ℓ * (C + 8)) := by
  have h1 := hg q.1.1 (UH ka (q.1.2, q.2))
  have h2 := hu ka (q.1.2, q.2)
  rw [mkImpl.timed]
  refine ⟨by dsimp only; omega, (OracleAdv.Timed.timeBound_query_iff _ _ _ _).2
    ⟨by dsimp only; omega, fun T => ?_⟩⟩
  exact (OracleAdv.Timed.stepTimeBound_delay (c := 1)
    (ctrChain_timeBound ctrCost hc ctr q T)).mono (by dsimp only; omega)

/-- `mkLazyImpl` over the derived `mkImpl.timed`, with one `rand` node for a new nonce, written
by hand; the lookup is not priced. `derive_timed mkLazyImpl` derives a costed form, with the
lookup `List.lookup q.1.1 t` at its registered cost; this form is kept because
`AESGCMSIV.Security` states the costed form and the time of `gcmsivMkRed` through
`mkRed.timed` at this signature. -/
noncomputable def mkLazyImpl.timed [Fintype Ka] [Nonempty Ka] (UH : Ka → Hd × Msg B ℓ → X)
    (UHCost : Ka → Hd × Msg B ℓ → ℕ) (tagIn : Nc → X → D) (tagInCost : Nc → X → ℕ)
    (ctr : Nc → B → ℕ → D) (ctrCost : Nc → B → ℕ → ℕ) (t : List (Nc × Ka))
    (q : (Nc × Hd) × Msg B ℓ) :
    ℕ × OracleAdv.Timed (Nc × D) B ((B × List B) × List (Nc × Ka)) :=
  match List.lookup q.1.1 t with
  | some ka => OracleAdv.Timed.delay (mkImpl.timed UH UHCost tagIn tagInCost ctr ctrCost ka q).1
      ((mkImpl.timed UH UHCost tagIn tagInCost ctr ctrCost ka q).2.bind fun r => (0, .ret (r, t)))
  | none => (0, .rand (PMF.uniformFintype Ka)
      (fun ka => (OracleAdv.Timed.delay (mkImpl.timed UH UHCost tagIn tagInCost ctr ctrCost ka q).1
        ((mkImpl.timed UH UHCost tagIn tagInCost ctr ctrCost ka q).2.bind
          fun r => (0, .ret (r, (q.1.1, ka) :: t)))).1)
      fun ka => (OracleAdv.Timed.delay (mkImpl.timed UH UHCost tagIn tagInCost ctr ctrCost ka q).1
        ((mkImpl.timed UH UHCost tagIn tagInCost ctr ctrCost ka q).2.bind
          fun r => (0, .ret (r, (q.1.1, ka) :: t)))).2)

omit [DecidableEq Hd] [DecidableEq D] in
theorem mkLazyImpl.erase_timed [Fintype Ka] [Nonempty Ka] (UH : Ka → Hd × Msg B ℓ → X)
    (UHCost : Ka → Hd × Msg B ℓ → ℕ) (tagIn : Nc → X → D) (tagInCost : Nc → X → ℕ)
    (ctr : Nc → B → ℕ → D) (ctrCost : Nc → B → ℕ → ℕ) (t : List (Nc × Ka))
    (q : (Nc × Hd) × Msg B ℓ) :
    (mkLazyImpl.timed UH UHCost tagIn tagInCost ctr ctrCost t q).2.erase =
      mkLazyImpl UH tagIn ctr t q := by
  unfold mkLazyImpl.timed mkLazyImpl
  split <;> simp only [OracleAdv.Timed.delay, OracleAdv.Timed.erase,
    OracleAdv.Timed.erase_bind, mkImpl.erase_timed]

omit [DecidableEq Hd] [DecidableEq D] in
/-- One query costs at most one draw of a hash key and the cost of `mkImpl.timed`. -/
theorem mkLazyImpl.timeBound_timed [Fintype Ka] [Nonempty Ka] (UH : Ka → Hd × Msg B ℓ → X)
    (UHCost : Ka → Hd × Msg B ℓ → ℕ) (tagIn : Nc → X → D) (tagInCost : Nc → X → ℕ)
    (ctr : Nc → B → ℕ → D) (ctrCost : Nc → B → ℕ → ℕ) {u g C : ℕ}
    (hu : ∀ ka x, UHCost ka x ≤ u) (hg : ∀ n x, tagInCost n x ≤ g)
    (hc : ∀ n T j, j < ℓ → ctrCost n T j ≤ C) (t : List (Nc × Ka)) (q : (Nc × Hd) × Msg B ℓ) :
    OracleAdv.Timed.StepTimeBound (mkLazyImpl.timed UH UHCost tagIn tagInCost ctr ctrCost t q)
      (6 + g + u + ℓ * (C + 8) + 1) := by
  have hb : ∀ (ka : Ka) (t' : List (Nc × Ka)), OracleAdv.Timed.StepTimeBound
      (OracleAdv.Timed.delay (mkImpl.timed UH UHCost tagIn tagInCost ctr ctrCost ka q).1
        ((mkImpl.timed UH UHCost tagIn tagInCost ctr ctrCost ka q).2.bind
          fun r => (0, OracleAdv.Timed.ret (D := Nc × D) (R := B) (r, t'))))
      (6 + g + u + ℓ * (C + 8)) := fun ka t' => by
    have h := mkImpl.timeBound_timed UH UHCost tagIn tagInCost ctr ctrCost hu hg hc ka q
    exact (OracleAdv.Timed.stepTimeBound_delay
      (OracleAdv.Timed.timeBound_bind (n := 0)
        (f := fun r => (0, OracleAdv.Timed.ret (D := Nc × D) (R := B) (r, t'))) h.2
        fun _ => ⟨le_rfl, trivial⟩)).mono (by have := h.1; omega)
  unfold mkLazyImpl.timed
  split
  · exact (hb _ t).mono (by omega)
  · simp only [OracleAdv.Timed.stepTimeBound_zero, OracleAdv.Timed.timeBound_rand_iff]
    exact ⟨by omega, fun ka => (hb ka _).mono (by omega)⟩

/-- The costed form of the reduction `mkRed`, over the hand-written `mkLazyImpl.timed`;
`derive_timed mkRed` is refused at its callee `mkLazyImpl` with the message of its lookup. -/
noncomputable def mkRed.timed [Fintype Ka] [Nonempty Ka] (UH : Ka → Hd × Msg B ℓ → X)
    (UHCost : Ka → Hd × Msg B ℓ → ℕ) (tagIn : Nc → X → D) (tagInCost : Nc → X → ℕ)
    (ctr : Nc → B → ℕ → D) (ctrCost : Nc → B → ℕ → ℕ)
    (A' : OracleAdv.Timed ((Nc × Hd) × Msg B ℓ) (B × List B) Bool) :
    ℕ × OracleAdv.Timed (Nc × D) B Bool :=
  stepFst (OracleAdv.Timed.simulate (mkLazyImpl.timed UH UHCost tagIn tagInCost ctr ctrCost) A'
    [])

omit [DecidableEq Hd] [DecidableEq D] in
/-- Erasing the step costs of the costed reduction gives the reduction of the erased
adversary. -/
theorem mkRed.erase_timed [Fintype Ka] [Nonempty Ka] (UH : Ka → Hd × Msg B ℓ → X)
    (UHCost : Ka → Hd × Msg B ℓ → ℕ) (tagIn : Nc → X → D) (tagInCost : Nc → X → ℕ)
    (ctr : Nc → B → ℕ → D) (ctrCost : Nc → B → ℕ → ℕ)
    (A' : OracleAdv.Timed ((Nc × Hd) × Msg B ℓ) (B × List B) Bool) :
    (mkRed.timed UH UHCost tagIn tagInCost ctr ctrCost A').2.erase =
      mkRed UH tagIn ctr A'.erase := by
  simp only [mkRed.timed, mkRed, erase_stepFst, OracleAdv.Timed.erase_simulate,
    mkLazyImpl.erase_timed]

omit [DecidableEq Hd] [DecidableEq D] in
/-- **Time of the multi-key reduction.** With `UH` and `tagIn` of costs at most `u` and `g`
and counter costs at most `C`, an adversary of time `T` with at most `q` queries gives a
reduction of time at most `T + q (6 + g + u + ℓ (C + 8))`. -/
theorem mkRed.timeBound_timed [Fintype Ka] [Nonempty Ka] (UH : Ka → Hd × Msg B ℓ → X)
    (UHCost : Ka → Hd × Msg B ℓ → ℕ) (tagIn : Nc → X → D) (tagInCost : Nc → X → ℕ)
    (ctr : Nc → B → ℕ → D) (ctrCost : Nc → B → ℕ → ℕ) {u g C : ℕ}
    (hu : ∀ ka x, UHCost ka x ≤ u) (hg : ∀ n x, tagInCost n x ≤ g)
    (hc : ∀ n T j, j < ℓ → ctrCost n T j ≤ C)
    {A' : OracleAdv.Timed ((Nc × Hd) × Msg B ℓ) (B × List B) Bool} {T q : ℕ}
    (hT : A'.TimeBound T) (hq : A'.erase.IsQueryBound q) :
    OracleAdv.Timed.StepTimeBound (mkRed.timed UH UHCost tagIn tagInCost ctr ctrCost A')
      (T + q * (6 + g + u + ℓ * (C + 8))) :=
  stepTimeBound_stepFst (timeBound_simulate_succ _
    (mkLazyImpl.timeBound_timed UH UHCost tagIn tagInCost ctr ctrCost hu hg hc) hT hq [])

derive_timed tagLazyImpl

derive_timed tagRed

omit [DecidableEq Hd] in
/-- One query costs the tag query and the CTR chain over at most `ℓ` blocks with counter
costs at most `C`, read through the lazily sampled table. -/
theorem tagLazyImpl.timeBound_timed (ctr : Nc → B → ℕ → D) (ctrCost : Nc → B → ℕ → ℕ) {C : ℕ}
    (hc : ∀ n T j, j < ℓ → ctrCost n T j ≤ C) (t : List ((Nc × D) × B))
    (q : (Nc × Hd) × Msg B ℓ) :
    OracleAdv.Timed.StepTimeBound (tagLazyImpl.timed ctr ctrCost t q) (ℓ * (C + 8) + 5) := by
  refine OracleAdv.Timed.stepTimeBound_zero.2 ⟨by omega, fun T => ?_⟩
  have hx := ctrChain_timeBound ctrCost hc ctr q T
  have h := OracleAdv.Timed.stepTimeBound_delay (c := 2 + (ctrBlocksAdv.timed
    (fun i => (q.1.1, ctr q.1.1 T i)) (fun i => 1 + ctrCost q.1.1 T i) (fun cs => (T, cs))
    (fun _ => 0) 0 q.2.1).1) (lazyRF.timeBound_timed (D' := (Nc × Hd) × Msg B ℓ) (R' := B) hx.2 t)
  exact h.mono (by have := hx.1; omega)

omit [DecidableEq Hd] in
/-- **Time of the hash reduction.** An adversary of time `T` with at most `q` queries gives,
for counter costs at most `C`, a reduction of time at most `T + q * (ℓ * (C + 8) + 5)`. -/
theorem tagRed.timeBound_timed (ctr : Nc → B → ℕ → D) (ctrCost : Nc → B → ℕ → ℕ) {C : ℕ}
    (hc : ∀ n T j, j < ℓ → ctrCost n T j ≤ C)
    {A' : OracleAdv.Timed ((Nc × Hd) × Msg B ℓ) (B × List B) Bool} {T q : ℕ}
    (hT : A'.TimeBound T) (hq : A'.erase.IsQueryBound q) :
    OracleAdv.Timed.StepTimeBound (tagRed.timed ctr ctrCost A') (T + q * (ℓ * (C + 8) + 5)) :=
  stepTimeBound_stepFst (timeBound_simulate_succ (t := ℓ * (C + 8) + 5) _ (fun t q' =>
    (OracleAdv.Timed.stepTimeBound_delay (c := 1)
      (tagLazyImpl.timeBound_timed ctr ctrCost hc t q')).mono (by omega)) hT hq [])

derive_timed nsivCacheImpl

derive_timed nsivCtrRed

omit [DecidableEq D] in
/-- One query of `nsivCtrRed` from a table of at most `i` entries takes time at most
`5 * i + 5`: the lookup, at most five units per entry, the call and the encryption query; the
table it returns has at most `i + 1` entries. -/
theorem nsivCacheImpl.timeBound_timed {i : ℕ} (t : SIVTable (Nc × Hd) B B ℓ)
    (ht : t.length ≤ i) (q : (Nc × Hd) × Msg B ℓ) :
    OracleAdv.Timed.StepTimeBound (OracleAdv.Timed.delay 1 (nsivCacheImpl.timed t q))
        (5 * i + 5) ∧
      OracleAdv.Timed.AllRet (fun y => y.2.length ≤ i + 1) (nsivCacheImpl.timed t q).2 := by
  have hl := List.lookup.timedCost_le q t
  unfold nsivCacheImpl.timed
  split
  · refine ⟨⟨by simp only [OracleAdv.Timed.delay]; omega, trivial⟩, ?_⟩
    simp only [OracleAdv.Timed.delay, OracleAdv.Timed.AllRet]
    omega
  · refine ⟨⟨by simp only [OracleAdv.Timed.delay]; omega, ?_⟩, ?_⟩
    · simp only [OracleAdv.Timed.delay]
      exact ⟨by omega, fun _ => ⟨by beta_reduce; omega, trivial⟩⟩
    · intro _
      simp only [OracleAdv.Timed.AllRet, List.length_cons]
      omega

omit [DecidableEq D] in
/-- **Time of the CTR$ reduction.** An adversary of time `T` with at most `q` queries gives a
reduction of time at most `T + ∑_{j < q} (5 j + 5)`: its `j`-th query looks its key up in a
table of at most `j` entries. -/
theorem nsivCtrRed.timeBound_timed
    {A' : OracleAdv.Timed ((Nc × Hd) × Msg B ℓ) (B × List B) Bool} {T q : ℕ}
    (hT : A'.TimeBound T) (hq : A'.erase.IsQueryBound q) :
    OracleAdv.Timed.StepTimeBound (nsivCtrRed.timed A')
      (T + ∑ j ∈ Finset.range q, (5 * j + 5)) := by
  have h := OracleAdv.Timed.timeBound_simulateHat_inv id id
    (fun (t : SIVTable (Nc × Hd) B B ℓ) (x : (Nc × Hd) × Msg B ℓ) =>
      OracleAdv.Timed.delay 1 (nsivCacheImpl.timed t x))
    (fun i t => t.length ≤ i) (fun i => 5 * i + 5)
    (fun _ t x ht => nsivCacheImpl.timeBound_timed t ht x) hT hq 0 [] (Nat.zero_le _)
  simp only [Nat.zero_add] at h
  exact stepTimeBound_stepFst h

end Timed

end CatCrypt.Crypto.Constructions.SIVNonce

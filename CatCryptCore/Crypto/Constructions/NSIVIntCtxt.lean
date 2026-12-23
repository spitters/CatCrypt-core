/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Constructions.SIVMRAENonce
public import CatCryptCore.Crypto.Constructions.SIVIntCtxt
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveTimed

/-!
# Ciphertext integrity of nonce-based SIV with per-nonce key derivation

The nonce-based SIV construction of AES-GCM-SIV (Gueron–Lindell, CCS 2015 and CCS 2017;
RFC 8452, §4; Iwata–Seurin, FSE 2017 for the bounds) as a nonce-based AEAD `nsivOT` over the
primitives of `Constructions.SIVMRAENonce`, and its INT-CTXT bound in the game
`IntCtxt_Advantage` of `Constructions.SIVIntCtxt`. Nonces may repeat.

## Main definitions

* `nsivOT` — nonce-based SIV as an `OTAEAD` with the master key
* `nsivCtxtKdfRed` — the reduction to the PRF games of the key derivation
* `nsivCtxtMkRed` — the reduction to the PRF games of the multi-key function `mkPRF E`,
  drawing the hash key of a nonce when the nonce is first queried and rejecting a ciphertext
  of more than `ℓ` blocks without a query
* `nsivTagFn`, `nsivLayer`, `nsivEmbed` — the tag function, the stream layer and the query
  translation that present the game over two independent random functions as SIV over a
  stream layer (`SIV.sivOTL`), with the nonce carried in the message and the ciphertext

## Main results

* `nsiv_intctxt_bound` — for every adversary with at most `q` queries, `qd` of them
  decryptions, the INT-CTXT advantage is at most the PRF advantage of the key derivation
  against `nsivCtxtKdfRed`, the PRF advantage of `mkPRF E` against `nsivCtxtMkRed`, the hash
  term `q(q-1)/2 · ε` and the guessing term `qd / |B|`

## Proof

The INT-CTXT game is the real PRF game of the key derivation against `nsivCtxtKdfRed`.
Against a random function on the nonces, the derived keys are independent uniform functions,
and the run is the real game of `mkPRF E` against `nsivCtxtMkRed`. Against a random function
on `Nc × D`, the tag inputs and the counter blocks of positions below `ℓ` are disjoint, so the
random function is a pair of independent random functions (`uniform_bind_combine`), and the
run is the INT-CTXT game of SIV over a stream layer keyed by the second, with the hashed first
as its tag function. `SIV.siv_intctxt_bound_layer` bounds it by the PRF advantage of the hashed
random function, which is at most `q(q-1)/2 · ε` (`hashRF_advantage_le`), plus `qd / |B|`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Constructions.SIVNonce

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.Constructions.ECBCPRF CatCrypt.Crypto.Constructions.CBCINDCPA
open CatCrypt.Crypto.Constructions.CTRINDCPA CatCrypt.Crypto.Constructions.SIV
open CatCrypt.Crypto.HashThenRF
open CatCrypt.Crypto.IntCtxt CatCrypt.Crypto.HPKE.BaseCCA CatCrypt.Crypto.AEAD.NonceCtxt
open CatCrypt.Crypto.MultiKeyPRF (mkPRF)
open scoped ENNReal

variable {Nc Hd B D Km Ka Ke X : Type} [DecidableEq Nc] [DecidableEq Hd] [CryptoWord B]
  [DecidableEq D] {ℓ : ℕ}

/-! ## The scheme -/

/-- Nonce-based SIV as a nonce-based AEAD with the master key, the header `(n, ad)` and the
ciphertext `(T, C)`. -/
def nsivOT (KDF : Km → Nc → Ka × Ke) (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D)
    (E : Ke → D → B) (ctr : Nc → B → ℕ → D) :
    OTAEAD Km (Nc × Hd) (Msg B ℓ) (B × List B) where
  enc k h m := nsivEncrypt KDF UH tagIn E ctr k (h, m)
  dec k h c := nsivDecrypt KDF UH tagIn E ctr k h.1 h.2 c

/-- Decryption of `c = (T, C)` under the nonce `n` with the derived keys `(ka, ke)`. -/
def decKeys (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) (E : Ke → D → B)
    (ctr : Nc → B → ℕ → D) (ka : Ka) (ke : Ke) (n : Nc) (ad : Hd) (c : B × List B) :
    Option (Msg B ℓ) :=
  let M := ctrXor (E ke) (ctr n) c.1 c.2
  if hM : M.length ≤ ℓ then
    if E ke (tagIn n (UH ka (ad, ⟨M, hM⟩))) = c.1 then some ⟨M, hM⟩ else none
  else none

/-- The queries of the INT-CTXT game of nonce-based SIV. -/
abbrev NsivQ (Nc Hd B : Type) (ℓ : ℕ) := SivQ Nc Hd (Msg B ℓ) B (List B)

/-- The answers of the INT-CTXT game of nonce-based SIV. -/
abbrev NsivA (Nc Hd B : Type) (ℓ : ℕ) := SivA Nc Hd (Msg B ℓ) B (List B)

/-- The state of the INT-CTXT game of nonce-based SIV. -/
abbrev NsivRec (Nc Hd B : Type) := SivRec Nc Hd B (List B)

/-- The nonce of a query. -/
def nsivQNonce : NsivQ Nc Hd B ℓ → Nc
  | .enc _ _ x => x.1.1
  | .dec _ c => c.1.1

/-! ## The reduction to the key derivation -/

/-- One query of `nsivCtxtKdfRed`: ask the keys derived for the nonce; encrypt and log, or
decrypt and set the flag at an accepted unlogged ciphertext. -/
def nsivCtxtKdfImpl (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) (E : Ke → D → B)
    (ctr : Nc → B → ℕ → D) (s : NsivRec Nc Hd B) :
    NsivQ Nc Hd B ℓ → OracleAdv Nc (Ka × Ke) (NsivA Nc Hd B ℓ × NsivRec Nc Hd B)
  | .enc i _ x => .query x.1.1 fun kk =>
      .ret (.inl (x.1, encKeys UH tagIn E ctr kk.1 kk.2 x.1.1 (x.1.2, x.2)),
        ((i, (x.1, encKeys UH tagIn E ctr kk.1 kk.2 x.1.1 (x.1.2, x.2))) :: s.1, s.2))
  | .dec i c => .query c.1.1 fun kk =>
      .ret (.inr ((decKeys UH tagIn E ctr kk.1 kk.2 c.1.1 c.1.2 c.2).map fun m => (c.1, m)),
        (s.1, s.2 || (decide ((i, c) ∉ s.1) &&
          (decKeys UH tagIn E ctr kk.1 kk.2 c.1.1 c.1.2 c.2).isSome)))

/-- **Reduction** to the PRF games of the key derivation: run the INT-CTXT game of `A` with
the keys of each nonce asked from the oracle, and return the flag. -/
def nsivCtxtKdfRed (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) (E : Ke → D → B)
    (ctr : Nc → B → ℕ → D) (A : OracleAdv (NsivQ Nc Hd B ℓ) (NsivA Nc Hd B ℓ) Bool) :
    OracleAdv Nc (Ka × Ke) Bool :=
  (CatCrypt.Crypto.OracleAdv.simulate (nsivCtxtKdfImpl UH tagIn E ctr) A ([], false)).bind
    fun x => .ret x.2.2

/-! ## The reduction to the multi-key function -/

/-- Decryption of `c = (T, C)` under the hash key `ka` with the oracle of the multi-key
function: a ciphertext of more than `ℓ` blocks is rejected without a query; otherwise ask the
keystream at the counter blocks, then the tag of the decryption, and compare it with `T`. -/
def mkDecImpl (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) (ctr : Nc → B → ℕ → D)
    (ka : Ka) (n : Nc) (ad : Hd) (c : B × List B) : OracleAdv (Nc × D) B (Option (Msg B ℓ)) :=
  if c.2.length ≤ ℓ then
    (ctrBlocksAdv (fun i => (n, ctr n c.1 i)) id 0 c.2).bind fun M =>
      if hM : M.length ≤ ℓ then
        .query (n, tagIn n (UH ka (ad, ⟨M, hM⟩))) fun T =>
          .ret (if T = c.1 then some ⟨M, hM⟩ else none)
      else .ret none
  else .ret none

/-- One query of the INT-CTXT game under the hash key `ka` of its nonce, with the oracle of
the multi-key function. -/
def nsivCtxtMkStep (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) (ctr : Nc → B → ℕ → D)
    (ka : Ka) (s : NsivRec Nc Hd B) :
    NsivQ Nc Hd B ℓ → OracleAdv (Nc × D) B (NsivA Nc Hd B ℓ × NsivRec Nc Hd B)
  | .enc i _ x => (mkImpl UH tagIn ctr ka x).bind fun c =>
      .ret (.inl (x.1, c), ((i, (x.1, c)) :: s.1, s.2))
  | .dec i c => (mkDecImpl UH tagIn ctr ka c.1.1 c.1.2 c.2).bind fun r =>
      .ret (.inr (r.map fun m => (c.1, m)),
        (s.1, s.2 || (decide ((i, c) ∉ s.1) && r.isSome)))

/-- One query of `nsivCtxtMkRed` from the table of the hash keys drawn so far: the recorded
key of the nonce of the query, or a uniform key, recorded; then `nsivCtxtMkStep`. -/
noncomputable def nsivCtxtMkLazy [Fintype Ka] [Nonempty Ka] (UH : Ka → Hd × Msg B ℓ → X)
    (tagIn : Nc → X → D) (ctr : Nc → B → ℕ → D) (st : List (Nc × Ka) × NsivRec Nc Hd B)
    (q : NsivQ Nc Hd B ℓ) :
    OracleAdv (Nc × D) B (NsivA Nc Hd B ℓ × (List (Nc × Ka) × NsivRec Nc Hd B)) :=
  match List.lookup (nsivQNonce q) st.1 with
  | some ka => (nsivCtxtMkStep UH tagIn ctr ka st.2 q).bind fun r => .ret (r.1, (st.1, r.2))
  | none => .rand (PMF.uniformFintype Ka) fun ka =>
      (nsivCtxtMkStep UH tagIn ctr ka st.2 q).bind fun r =>
        .ret (r.1, ((nsivQNonce q, ka) :: st.1, r.2))

/-- **Reduction** to the PRF games of the multi-key function `mkPRF E`: run the INT-CTXT game
of `A` with the tags and the keystream asked from the oracle and the hash key of each nonce
drawn when the nonce is first queried, and return the flag. -/
noncomputable def nsivCtxtMkRed [Fintype Ka] [Nonempty Ka] (UH : Ka → Hd × Msg B ℓ → X)
    (tagIn : Nc → X → D) (ctr : Nc → B → ℕ → D)
    (A : OracleAdv (NsivQ Nc Hd B ℓ) (NsivA Nc Hd B ℓ) Bool) : OracleAdv (Nc × D) B Bool :=
  (CatCrypt.Crypto.OracleAdv.simulate (nsivCtxtMkLazy UH tagIn ctr) A ([], ([], false))).bind
    fun x => .ret x.2.2.2

/-- The INT-CTXT game of `A` under hash keys `φa` given as a function on the nonces. -/
def nsivCtxtMkEager (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) (ctr : Nc → B → ℕ → D)
    (φa : Nc → Ka) (A : OracleAdv (NsivQ Nc Hd B ℓ) (NsivA Nc Hd B ℓ) Bool) :
    OracleAdv (Nc × D) B Bool :=
  (CatCrypt.Crypto.OracleAdv.simulate
    (fun s q => nsivCtxtMkStep UH tagIn ctr (φa (nsivQNonce q)) s q) A ([], false)).bind
    fun x => .ret x.2.2

/-! ## The game over two random functions as SIV over a stream layer -/

/-- The tag input of the point `(ad, (n, M))` under the hash keys `φa`, with its nonce. -/
def nsivTagHash (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) (φa : Nc → Ka)
    (x : Hd × (Nc × Msg B ℓ)) : Nc × D :=
  tagHash UH tagIn φa ((x.2.1, x.1), x.2.2)

/-- The tag function keyed by the hash keys and a function on `Nc × D`. -/
def nsivTagFn (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D)
    (k : (Nc → Ka) × (Nc × D → B)) (x : Hd × (Nc × Msg B ℓ)) : B :=
  k.2 (nsivTagHash UH tagIn k.1 x)

/-- CTR with the nonce carried in the message and in the ciphertext, keyed by a function on
`Nc × D`, as a stream layer. -/
def nsivLayer (ctr : Nc → B → ℕ → D) :
    StreamLayer (Nc × D → B) B (Nc × Msg B ℓ) (Nc × List B) where
  enc g T m := (m.1, ctrXor (fun d => g (m.1, d)) (ctr m.1) T m.2.1)
  dec g T c := if h : (ctrXor (fun d => g (c.1, d)) (ctr c.1) T c.2).length ≤ ℓ then
    some (c.1, ⟨_, h⟩) else none
  dec_enc g T m := by simp [ctrXor_ctrXor, m.2.2]
  enc_of_dec g T c m h := by
    split at h
    · cases h; simp [ctrXor_ctrXor]
    · cases h

/-- The query of the game of SIV over `nsivLayer` for a query of nonce-based SIV. -/
def nsivEmbQ : NsivQ Nc Hd B ℓ → SivQ Unit Hd (Nc × Msg B ℓ) B (Nc × List B)
  | .enc i j x => .enc i j (((), x.1.2), (x.1.1, x.2))
  | .dec i c => .dec i (((), c.1.2), (c.2.1, (c.1.1, c.2.2)))

/-- The answer of nonce-based SIV for an answer of the game of SIV over `nsivLayer`. -/
def nsivEmbA : SivA Unit Hd (Nc × Msg B ℓ) B (Nc × List B) → NsivA Nc Hd B ℓ
  | .inl c => .inl ((c.2.2.1, c.1.2), (c.2.1, c.2.2.2))
  | .inr o => .inr (o.map fun p => ((p.2.1, p.1.2), p.2.2))

/-- The adversary of the game of SIV over `nsivLayer` running `A` on translated queries. -/
def nsivEmbed (A : OracleAdv (NsivQ Nc Hd B ℓ) (NsivA Nc Hd B ℓ) Bool) :
    OracleAdv (SivQ Unit Hd (Nc × Msg B ℓ) B (Nc × List B))
      (SivA Unit Hd (Nc × Msg B ℓ) B (Nc × List B)) Bool :=
  OracleAdv.subst (fun q => .query (nsivEmbQ q) fun a => .ret (nsivEmbA a)) A

/-! ## The hops -/

omit [DecidableEq D] in
/-- The INT-CTXT advantage is the probability of `true` of the real PRF game of the key
derivation against `nsivCtxtKdfRed`. -/
theorem intCtxt_nsivOT_eq [Fintype Km] [Nonempty Km] (KDF : Km → Nc → Ka × Ke)
    (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) (E : Ke → D → B) (ctr : Nc → B → ℕ → D)
    (A : OracleAdv (NsivQ Nc Hd B ℓ) (NsivA Nc Hd B ℓ) Bool) :
    IntCtxt_Advantage (ctxtSEnc (nsivOT KDF UH tagIn E ctr)) A =
      prTrue (realGame KDF (nsivCtxtKdfRed UH tagIn E ctr A)) Heap.empty := by
  have hρ : PMF.uniformFintype (Unit → Unit) = PMF.pure (fun _ => ()) := by
    ext f
    simp [PMF.uniformFintype_apply, PMF.pure_apply, Subsingleton.elim f (fun _ => ())]
  have hκ : PMF.uniformFintype (Unit → Km) = (PMF.uniformFintype Km).map (fun k _ => k) :=
    (PMF.uniformFintype_map_equiv (Equiv.funUnique Unit Km).symm).symm
  have hstep : ∀ (k : Km) (s : NsivRec Nc Hd B) (d : NsivQ Nc Hd B ℓ),
      (icOracle (ctxtSEnc (nsivOT KDF UH tagIn E ctr)) (fun _ => k) (fun _ => ()) s d).map
        (Prod.map id fun s => (s, ())) =
      OracleAdv.simOracle (nsivCtxtKdfImpl UH tagIn E ctr) (keyedOracle KDF k) (s, ()) d := by
    intro k s d
    cases d with
    | enc i j x => simp [icOracle, icStep, OracleAdv.simOracle, nsivCtxtKdfImpl, ctxtSEnc,
        nsivOT, keyedOracle, nsivEncrypt, PMF.pure_map]
    | dec i c => simp [icOracle, icStep, OracleAdv.simOracle, nsivCtxtKdfImpl, ctxtSEnc,
        nsivOT, keyedOracle, nsivDecrypt, decKeys, PMF.pure_map]
  have hrun : ∀ k, (OracleAdv.run (keyedOracle KDF k) (nsivCtxtKdfRed UH tagIn E ctr A) ()).map
      Prod.fst = (OracleAdv.run (icOracle (ctxtSEnc (nsivOT KDF UH tagIn E ctr)) (fun _ => k)
        (fun _ => ())) A ([], false)).map fun x => x.2.2 := by
    intro k
    unfold nsivCtxtKdfRed
    rw [OracleAdv.run_bind, OracleAdv.run_simulate, ← OracleAdv.run_map_state _ _
      (fun s => (s, ())) (hstep k) A ([], false)]
    simp [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, PMF.pure_map]
    rfl
  unfold IntCtxt_Advantage realGame
  rw [prTrue_liftPMF, hκ, hρ]
  simp_rw [hrun]
  simp only [PMF.bind_map, PMF.pure_bind, Function.comp_def]

omit [DecidableEq Nc] [DecidableEq Hd] [CryptoWord B] [DecidableEq D] in
/-- The output of a simulated adversary followed by a function `g` of its output and its
final simulator state is the run of `A` against the composite oracle, mapped by `g`. -/
private theorem run_simulate_bind_map_fst {D₁ R₁ D₂ R₂ S U α β : Type}
    (impl : S → D₁ → OracleAdv D₂ R₂ (R₁ × S)) (O' : U → D₂ → PMF (R₂ × U))
    (A : OracleAdv D₁ R₁ α) (g : α × S → β) (s : S) (u : U) :
    (OracleAdv.run O' ((CatCrypt.Crypto.OracleAdv.simulate impl A s).bind
      fun x => .ret (g x)) u).map Prod.fst =
      (OracleAdv.run (CatCrypt.Crypto.OracleAdv.simOracle impl O') A (s, u)).map
        fun x => g (x.1, x.2.1) := by
  rw [OracleAdv.run_bind, CatCrypt.Crypto.OracleAdv.run_simulate]
  simp [PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map]
  rfl

omit [DecidableEq Nc] [DecidableEq Hd] [CryptoWord B] [DecidableEq D] in
/-- A function of the output and the final state of a run is invariant under a map of
oracle states commuting with every oracle call. -/
private theorem run_map_out_of_map_state {D₁ R₁ S S' α β : Type}
    (O : S → D₁ → PMF (R₁ × S)) (O' : S' → D₁ → PMF (R₁ × S'))
    (f : S → S') (hO : ∀ s d, (O s d).map (Prod.map id f) = O' (f s) d)
    (A : OracleAdv D₁ R₁ α) (g : α × S' → β) (s : S) :
    (OracleAdv.run O A s).map (fun x => g (x.1, f x.2)) = (OracleAdv.run O' A (f s)).map g := by
  rw [← OracleAdv.run_map_state O O' f hO A s, PMF.map_comp]
  rfl

omit [DecidableEq D] in
/-- Against any oracle, the output of `nsivCtxtMkRed` is the output of `nsivCtxtMkEager`
under hash keys drawn as a uniform function on the nonces. -/
theorem nsivCtxtMkRed_run_eq [Fintype Nc] [Fintype Ka] [Nonempty Ka] {S : Type}
    (O : S → Nc × D → PMF (B × S))
    (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) (ctr : Nc → B → ℕ → D)
    (A : OracleAdv (NsivQ Nc Hd B ℓ) (NsivA Nc Hd B ℓ) Bool) (s : S) :
    (OracleAdv.run O (nsivCtxtMkRed UH tagIn ctr A) s).map Prod.fst =
      (PMF.uniformFintype (Nc → Ka)).bind fun φa =>
        (OracleAdv.run O (nsivCtxtMkEager UH tagIn ctr φa A) s).map Prod.fst := by
  classical
  let f : (List (Nc × Ka) × NsivRec Nc Hd B) × S → (NsivRec Nc Hd B × S) × List (Nc × Ka) :=
    fun x => ((x.1.2, x.2), x.1.1)
  let inl : NsivRec Nc Hd B × S → NsivQ Nc Hd B ℓ →
      OracleAdv Nc Ka (NsivA Nc Hd B ℓ × (NsivRec Nc Hd B × S)) := fun st q =>
    .query (nsivQNonce q) fun ka =>
      .rand (OracleAdv.run O (nsivCtxtMkStep UH tagIn ctr ka st.1 q) st.2)
        fun x => .ret (x.1.1, (x.1.2, x.2))
  have hlazy : ∀ st q, (CatCrypt.Crypto.OracleAdv.simOracle (nsivCtxtMkLazy UH tagIn ctr) O
      st q).map (Prod.map id f) = CatCrypt.Crypto.OracleAdv.simOracle inl rfOracle (f st) q := by
    rintro ⟨⟨t, r⟩, s'⟩ q
    simp only [CatCrypt.Crypto.OracleAdv.simOracle, inl, nsivCtxtMkLazy, f]
    rcases h : List.lookup (nsivQNonce q) t with _ | ka <;>
      simp [h, rfOracle, OracleAdv.run_bind, PMF.map_bind, PMF.bind_map, PMF.pure_map]
  have heager : ∀ (φa : Nc → Ka) st q, (CatCrypt.Crypto.OracleAdv.simOracle inl
      (keyedOracle (fun g p => g p) φa) st q).map (Prod.map id Prod.fst) =
      CatCrypt.Crypto.OracleAdv.simOracle
        (fun s q => nsivCtxtMkStep UH tagIn ctr (φa (nsivQNonce q)) s q) O st.1 q := by
    rintro φa ⟨⟨r, s'⟩, u⟩ q
    simp only [inl, CatCrypt.Crypto.OracleAdv.simOracle, keyedOracle, OracleAdv.run_query,
      OracleAdv.run_rand, OracleAdv.run_ret, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    rfl
  have hL : (OracleAdv.run O (nsivCtxtMkRed UH tagIn ctr A) s).map Prod.fst =
      (OracleAdv.run rfOracle ((CatCrypt.Crypto.OracleAdv.simulate inl A (([], false), s)).bind
        fun x => .ret x.2.1.2) []).map Prod.fst := by
    unfold nsivCtxtMkRed
    rw [run_simulate_bind_map_fst, run_simulate_bind_map_fst]
    exact run_map_out_of_map_state _ _ f hlazy A (fun x => x.2.1.1.2) _
  rw [hL, ← uniform_bind_run_keyed_map_fst]
  refine congrArg _ (funext fun φa => ?_)
  unfold nsivCtxtMkEager
  rw [run_simulate_bind_map_fst, run_simulate_bind_map_fst]
  exact run_map_out_of_map_state _ _ Prod.fst (heager φa) A (fun x => x.2.1.2) _

omit [DecidableEq D] in
/-- Against the random function on the nonces, `nsivCtxtKdfRed` is the real PRF game of
`mkPRF E` against `nsivCtxtMkRed`. -/
theorem rfGame_nsivCtxtKdfRed_eq [Fintype Nc] [Fintype Ka] [Nonempty Ka] [Fintype Ke]
    [Nonempty Ke] (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D)
    (E : Ke → D → B) (ctr : Nc → B → ℕ → D)
    (A : OracleAdv (NsivQ Nc Hd B ℓ) (NsivA Nc Hd B ℓ) Bool) :
    rfGame (nsivCtxtKdfRed UH tagIn E ctr A) =
      realGame (mkPRF E) (nsivCtxtMkRed UH tagIn ctr A) := by
  classical
  rw [← realGame_apply_eq_rfGame]
  unfold realGame
  congr 1
  rw [uniform_pi_prod_bind]
  refine congrArg _ (funext fun φe => ?_)
  rw [nsivCtxtMkRed_run_eq]
  refine congrArg _ (funext fun φa => ?_)
  unfold nsivCtxtKdfRed nsivCtxtMkEager
  rw [run_simulate_bind_map_fst, run_simulate_bind_map_fst]
  have hO : CatCrypt.Crypto.OracleAdv.simOracle (nsivCtxtKdfImpl UH tagIn E ctr)
      (keyedOracle (fun (f : Nc → Ka × Ke) d => f d) fun n => (φa n, φe n)) =
      CatCrypt.Crypto.OracleAdv.simOracle
        (fun s q => nsivCtxtMkStep UH tagIn ctr (φa (nsivQNonce q)) s q)
        (keyedOracle (mkPRF E) φe) := by
    funext st d
    obtain ⟨r, u⟩ := st
    cases d with
    | enc i j x =>
      simp [CatCrypt.Crypto.OracleAdv.simOracle, nsivCtxtKdfImpl, nsivCtxtMkStep, mkImpl,
        keyedOracle, OracleAdv.run_bind, run_keyed_ctrBlocksAdv, encKeys, ctrXor, mkPRF,
        nsivQNonce, PMF.pure_map]
    | dec i c =>
      obtain ⟨⟨n, ad⟩, T, C⟩ := c
      by_cases hC : C.length ≤ ℓ
      · simp [CatCrypt.Crypto.OracleAdv.simOracle, nsivCtxtKdfImpl, nsivCtxtMkStep, mkDecImpl,
          decKeys, hC, keyedOracle, OracleAdv.run_bind, run_keyed_ctrBlocksAdv, ctrXor, mkPRF,
          nsivQNonce, PMF.pure_map, AEAD.NonceBased.length_keystreamXor]
        grind
      · simp [CatCrypt.Crypto.OracleAdv.simOracle, nsivCtxtKdfImpl, nsivCtxtMkStep, mkDecImpl,
          decKeys, hC, keyedOracle, ctrXor, PMF.pure_map, AEAD.NonceBased.length_keystreamXor]
  rw [hO]

/-- Against the random function on `Nc × D`, `nsivCtxtMkRed` returns `true` with the
INT-CTXT advantage of `nsivEmbed A` against SIV over `nsivLayer` with the tag function
`nsivTagFn`, when no counter block of a position below `ℓ` is a tag input (`hsep`). -/
theorem rfGame_nsivCtxtMkRed_eq [Fintype Nc] [Fintype Ka] [Nonempty Ka] [Fintype D]
    (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) (ctr : Nc → B → ℕ → D)
    (hsep : ∀ n T i h, i < ℓ → ctr n T i ≠ tagIn n h)
    (A : OracleAdv (NsivQ Nc Hd B ℓ) (NsivA Nc Hd B ℓ) Bool) :
    prTrue (rfGame (nsivCtxtMkRed UH tagIn ctr A)) Heap.empty =
      IntCtxt_Advantage (ctxtSEnc (sivOTL (nsivTagFn UH tagIn) (nsivLayer ctr)
        (fun (_ : Unit) (ad : Hd) => ad))) (nsivEmbed A) := by
  classical
  let P : Nc × D → Prop := fun p => ∃ h, p.2 = tagIn p.1 h
  let lg : List (Unit × ((Nc × Hd) × (B × List B))) →
      List (Unit × ((Unit × Hd) × (B × (Nc × List B)))) :=
    List.map fun p => (p.1, (((), p.2.1.2), (p.2.2.1, (p.2.1.1, p.2.2.2))))
  let f : NsivRec Nc Hd B × Unit → SivRec Unit Hd B (Nc × List B) := fun x => (lg x.1.1, x.1.2)
  have hks : ∀ (g₁ g₂ : Nc × D → B) (n : Nc) (T : B) (M : List B), M.length ≤ ℓ →
      AEAD.NonceBased.keystreamXor (fun j => combine P g₁ g₂ (n, ctr n T j)) 0 M =
        AEAD.NonceBased.keystreamXor (fun j => g₂ (n, ctr n T j)) 0 M := by
    intro g₁ g₂ n T M hM
    exact keystreamXor_congr _ _ 0 M fun j _ hj =>
      ite_eq_right fun ⟨h, e⟩ => hsep n _ j h (by omega) e
  have htag : ∀ (g₁ g₂ : Nc × D → B) (n : Nc) (x : X),
      combine P g₁ g₂ (n, tagIn n x) = g₁ (n, tagIn n x) :=
    fun _ _ _ _ => ite_eq_left ⟨_, rfl⟩
  have hO : ∀ (φa : Nc → Ka) (g₁ g₂ : Nc × D → B) s d,
      (CatCrypt.Crypto.OracleAdv.simOracle
        (fun s q => nsivCtxtMkStep UH tagIn ctr (φa (nsivQNonce q)) s q)
        (keyedOracle (fun g p => g p) (combine P g₁ g₂)) s d).map (Prod.map id f) =
      OracleAdv.run (icOracle (ctxtSEnc (sivOTL (nsivTagFn UH tagIn) (nsivLayer ctr)
        (fun (_ : Unit) (ad : Hd) => ad))) (fun _ => ((φa, g₁), g₂)) (fun _ => ()))
        (.query (nsivEmbQ d) fun a => .ret (nsivEmbA a)) (f s) := by
    rintro φa g₁ g₂ ⟨r, u⟩ d
    cases d with
    | enc i j x =>
      obtain ⟨⟨n, ad⟩, M, hM⟩ := x
      simp [CatCrypt.Crypto.OracleAdv.simOracle, nsivCtxtMkStep, nsivQNonce,
          nsivEmbQ, icOracle, icStep, OracleAdv.run_query, OracleAdv.run_bind, OracleAdv.run_ret,
          keyedOracle, PMF.pure_bind, run_keyed_ctrBlocksAdv, ctxtSEnc, sivOTL, nsivLayer,
          nsivTagFn, nsivTagHash, tagHash, nsivEmbA, f, lg, ctrXor, PMF.pure_map, htag, mkImpl,
          hks _ _ _ _ _ hM]
    | dec i c =>
      obtain ⟨⟨n, ad⟩, T, C⟩ := c
      by_cases hC : C.length ≤ ℓ
      · cases i
        simp [CatCrypt.Crypto.OracleAdv.simOracle, nsivCtxtMkStep, nsivQNonce,
          nsivEmbQ, icOracle, icStep, OracleAdv.run_query, OracleAdv.run_bind, OracleAdv.run_ret,
          keyedOracle, PMF.pure_bind, run_keyed_ctrBlocksAdv, ctxtSEnc, sivOTL, nsivLayer,
          nsivTagFn, nsivTagHash, tagHash, nsivEmbA, f, lg, ctrXor, PMF.pure_map, htag, mkDecImpl,
          hC, hks _ _ _ _ _ hC, AEAD.NonceBased.length_keystreamXor]
        split_ifs <;> simp_all [Unique.forall_iff]
      · simp [CatCrypt.Crypto.OracleAdv.simOracle, nsivCtxtMkStep, nsivEmbQ, icOracle, icStep,
          OracleAdv.run_query, OracleAdv.run_ret, PMF.pure_bind, ctxtSEnc, sivOTL, nsivLayer,
          nsivEmbA, f, lg, ctrXor, PMF.pure_map, mkDecImpl, hC, AEAD.NonceBased.length_keystreamXor]
  have hrun : ∀ (φa : Nc → Ka) (g₁ g₂ : Nc × D → B),
      (OracleAdv.run (keyedOracle (fun g p => g p) (combine P g₁ g₂))
        (nsivCtxtMkEager UH tagIn ctr φa A) ()).map Prod.fst =
      (OracleAdv.run (icOracle (ctxtSEnc (sivOTL (nsivTagFn UH tagIn) (nsivLayer ctr)
        (fun (_ : Unit) (ad : Hd) => ad))) (fun _ => ((φa, g₁), g₂)) (fun _ => ()))
        (nsivEmbed A) ([], false)).map fun x => x.2.2 := by
    intro φa g₁ g₂
    unfold nsivCtxtMkEager nsivEmbed
    rw [run_simulate_bind_map_fst, OracleAdv.run_subst]
    exact run_map_out_of_map_state _ _ f (hO φa g₁ g₂) A (fun x => x.2.2) _
  have hL : (OracleAdv.run rfOracle (nsivCtxtMkRed UH tagIn ctr A) []).map Prod.fst =
      (PMF.uniformFintype (Nc → Ka)).bind fun φa =>
        (PMF.uniformFintype (Nc × D → B)).bind fun g₁ =>
          (PMF.uniformFintype (Nc × D → B)).bind fun g₂ =>
            (OracleAdv.run (icOracle (ctxtSEnc (sivOTL (nsivTagFn UH tagIn) (nsivLayer ctr)
        (fun (_ : Unit) (ad : Hd) => ad))) (fun _ => ((φa, g₁), g₂)) (fun _ => ()))
              (nsivEmbed A) ([], false)).map fun x => x.2.2 := by
    rw [← uniform_bind_run_keyed_map_fst]
    simp only [nsivCtxtMkRed_run_eq]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun φa => ?_)
    rw [← uniform_bind_combine P]
    simp only [hrun]
  have hρ : PMF.uniformFintype (Unit → Unit) = PMF.pure (fun _ => ()) := by
    ext g
    simp [PMF.uniformFintype_apply, PMF.pure_apply, Subsingleton.elim g (fun _ => ())]
  have hκ : PMF.uniformFintype (Unit → ((Nc → Ka) × (Nc × D → B)) × (Nc × D → B)) =
      (PMF.uniformFintype (((Nc → Ka) × (Nc × D → B)) × (Nc × D → B))).map (fun k _ => k) :=
    (PMF.uniformFintype_map_equiv (Equiv.funUnique Unit _).symm).symm
  unfold rfGame IntCtxt_Advantage
  rw [prTrue_liftPMF, hL, hκ, hρ, PMF.uniform_prod_eq_bind, PMF.uniform_prod_eq_bind]
  simp only [PMF.bind_map, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, Function.comp_def]

omit [DecidableEq Hd] in
/-- The real PRF game of the tag function is the hashed random function of its hash. -/
theorem realGame_nsivTagFn [Fintype Nc] [Fintype Ka] [Nonempty Ka] [Fintype D]
    (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D)
    (R : OracleAdv (Hd × (Nc × Msg B ℓ)) B Bool) :
    realGame (nsivTagFn UH tagIn) R = hashRFGame (nsivTagHash UH tagIn) R := by
  classical
  unfold realGame hashRFGame
  congr 1
  rw [PMF.uniform_prod_eq_bind, PMF.bind_bind]
  refine congrArg _ (funext fun φa => ?_)
  rw [PMF.bind_map, ← uniform_bind_run_keyed_map_fst]
  simp only [OracleAdv.run_mapQuery, Function.comp_def]
  rfl

omit [DecidableEq Hd] [CryptoWord B] [DecidableEq D] in
/-- The hash of the tag function is `ε`-almost universal when the tag input of each nonce
is. -/
theorem isAlmostUniversal_nsivTagHash [Fintype Nc] [Fintype Ka] [Nonempty Ka]
    (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D) {ε : ℝ≥0∞}
    (hH : ∀ n, IsAlmostUniversal (fun ka x => tagIn n (UH ka x)) ε) :
    IsAlmostUniversal (nsivTagHash UH tagIn) ε := by
  intro x y hne
  refine isAlmostUniversal_tagHash UH tagIn hH _ _ fun h => hne ?_
  grind

omit [DecidableEq Nc] [DecidableEq Hd] [CryptoWord B] in
/-- The translated adversary makes as many decryption queries as `A`. -/
theorem isQueryBoundBy_nsivEmbed (A : OracleAdv (NsivQ Nc Hd B ℓ) (NsivA Nc Hd B ℓ) Bool)
    (qd : ℕ) (hA : A.IsQueryBoundBy sivDecCost qd) :
    (nsivEmbed A).IsQueryBoundBy sivDecCost qd := by
  refine OracleAdv.isQueryBoundBy_subst sivDecCost sivDecCost (fun d => ?_) hA
  cases d <;> exact ⟨by simp [sivDecCost, nsivEmbQ], fun _ => trivial⟩

/-- The reduction of SIV over `nsivLayer` run on the translated adversary asks at most one
tag per query of `A`. -/
theorem isQueryBound_sivCtxtPrfRedL_nsivEmbed [Fintype Nc] [Fintype D] (ctr : Nc → B → ℕ → D)
    (A : OracleAdv (NsivQ Nc Hd B ℓ) (NsivA Nc Hd B ℓ) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    (sivCtxtPrfRedL (nsivLayer ctr) (fun (_ : Unit) (ad : Hd) => ad)
      (nsivEmbed A)).IsQueryBound q := by
  have hB : (nsivEmbed A).IsQueryBound q :=
    OracleAdv.isQueryBound_subst_of_isQueryBoundBy (fun _ => 1)
      (impl := fun q => .query (nsivEmbQ q) fun a => .ret (nsivEmbA a))
      (fun _ _ => trivial) hA.isQueryBoundBy_one
  intro k₂
  have himpl : ∀ (s : SivRec Unit Hd B (Nc × List B))
      (d : SivQ Unit Hd (Nc × Msg B ℓ) B (Nc × List B)),
      (sivCtxtImpl (nsivLayer ctr) k₂ (fun (_ : Unit) (ad : Hd) => ad) s d).IsQueryBound 1 := by
    intro s d
    cases d with
    | enc i j x => exact fun _ => trivial
    | dec i c =>
      simp only [sivCtxtImpl]
      split
      · trivial
      · exact fun _ => trivial
  have h := OracleAdv.isQueryBound_bind
    (CatCrypt.Crypto.OracleAdv.isQueryBound_simulate _ (fun _ => 1) himpl hB.isQueryBoundBy_one
      ([], false)) (n := 0) (f := fun x => OracleAdv.ret x.2.2) (fun _ => trivial)
  rw [Nat.add_zero] at h
  exact h

/-! ## The bound -/

/-- **Ciphertext integrity of nonce-based SIV.** Let the tag inputs and the counter blocks of
positions below `ℓ` be disjoint (`hsep`) and let the tag input of every nonce be
`ε`-almost universal over the hash key (`hH`). For an adversary asking at most `q` queries,
at most `qd` of them decryptions, nonces repeating or not, the INT-CTXT advantage is at most
the PRF advantage of the key derivation against `nsivCtxtKdfRed`, the PRF advantage of the
multi-key function `mkPRF E` against `nsivCtxtMkRed`, `q(q-1)/2 · ε` and `qd / |B|`. -/
theorem nsiv_intctxt_bound [Fintype Km] [Nonempty Km] [Fintype Nc] [Fintype Ka] [Nonempty Ka]
    [Fintype Ke] [Nonempty Ke] [Finite D] [Finite Hd] [Finite (Msg B ℓ)]
    (KDF : Km → Nc → Ka × Ke) (UH : Ka → Hd × Msg B ℓ → X) (tagIn : Nc → X → D)
    (E : Ke → D → B) (ctr : Nc → B → ℕ → D) {ε : ℝ≥0∞}
    (hH : ∀ n, IsAlmostUniversal (fun ka x => tagIn n (UH ka x)) ε)
    (hsep : ∀ n T i h, i < ℓ → ctr n T i ≠ tagIn n h)
    (A : OracleAdv (NsivQ Nc Hd B ℓ) (NsivA Nc Hd B ℓ) Bool) (q qd : ℕ)
    (hA : A.IsQueryBound q) (hAd : A.IsQueryBoundBy sivDecCost qd) :
    IntCtxt_Advantage (ctxtSEnc (nsivOT KDF UH tagIn E ctr)) A ≤
      PRF_q_Advantage KDF (nsivCtxtKdfRed UH tagIn E ctr A) +
        PRF_q_Advantage (mkPRF E) (nsivCtxtMkRed UH tagIn ctr A) +
        ((q * (q - 1) / 2 : ℕ) : ℝ≥0∞) * ε + (qd : ℝ≥0∞) / Fintype.card B := by
  have := Fintype.ofFinite D
  have h1 : prTrue (realGame KDF (nsivCtxtKdfRed UH tagIn E ctr A)) Heap.empty ≤
      PRF_q_Advantage KDF (nsivCtxtKdfRed UH tagIn E ctr A) +
        prTrue (rfGame (nsivCtxtKdfRed UH tagIn E ctr A)) Heap.empty :=
    le_tsub_add.trans (add_le_add le_sup_left le_rfl)
  have h2 : prTrue (realGame (mkPRF E) (nsivCtxtMkRed UH tagIn ctr A)) Heap.empty ≤
      PRF_q_Advantage (mkPRF E) (nsivCtxtMkRed UH tagIn ctr A) +
        prTrue (rfGame (nsivCtxtMkRed UH tagIn ctr A)) Heap.empty :=
    le_tsub_add.trans (add_le_add le_sup_left le_rfl)
  have h3 := rfGame_nsivCtxtMkRed_eq UH tagIn ctr hsep A
  have h4 := siv_intctxt_bound_layer (nsivTagFn UH tagIn) (nsivLayer ctr)
    (fun (_ : Unit) (ad : Hd) => ad) (fun _ _ h => Prod.ext (Subsingleton.elim _ _) h)
    (nsivEmbed A) qd (isQueryBoundBy_nsivEmbed A qd hAd)
  have h5 := hashRF_advantage_le (isAlmostUniversal_nsivTagHash UH tagIn hH)
    (sivCtxtPrfRedL (nsivLayer ctr) (fun (_ : Unit) (ad : Hd) => ad) (nsivEmbed A)) q
    (isQueryBound_sivCtxtPrfRedL_nsivEmbed ctr A q hA)
  have h6 : PRF_q_Advantage (nsivTagFn UH tagIn)
      (sivCtxtPrfRedL (nsivLayer ctr) (fun (_ : Unit) (ad : Hd) => ad) (nsivEmbed A)) =
      HashRF_Advantage (nsivTagHash UH tagIn)
        (sivCtxtPrfRedL (nsivLayer ctr) (fun (_ : Unit) (ad : Hd) => ad) (nsivEmbed A)) := by
    unfold PRF_q_Advantage HashRF_Advantage
    rw [realGame_nsivTagFn]
  simp only [rfGame_nsivCtxtKdfRed_eq] at h1
  simp only [h3] at h2
  simp only [h6] at h4
  simp only [intCtxt_nsivOT_eq, add_assoc]
  exact h1.trans (add_le_add le_rfl (h2.trans (add_le_add le_rfl (h4.trans
    (add_le_add h5 le_rfl)))))

/-! ## Running times

The costed forms of the reductions, derived by `derive_timed` inside `time_cert_try`: a
derivation that the tactic does not complete is recorded as a time-certificate exception. -/

time_cert_try derive_timed nsivCtxtKdfImpl

time_cert_try derive_timed nsivCtxtKdfRed

time_cert_try derive_timed mkDecImpl

time_cert_try derive_timed nsivCtxtMkStep

time_cert_try derive_timed nsivCtxtMkLazy

time_cert_try derive_timed nsivCtxtMkRed

end CatCrypt.Crypto.Constructions.SIVNonce

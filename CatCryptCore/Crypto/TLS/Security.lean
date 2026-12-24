/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Dependencies
public import CatCryptCore.Crypto.UC
public import CatCryptCore.Crypto.UCDSL
public import CatCryptCore.Relational.Rules
public import CatCryptCore.Crypto.Assumptions.DDHSampledHops
public import CatCryptCore.Crypto.HKDF_UCSampled

/-!
# TLS 1.3 Game-Based Security

Defines the TLS handshake as a game-based protocol and bounds the advantage of every
distinguisher by the HKDF advantages of explicit reductions, via a 2-step hybrid argument:

1. HKDF-Extract: Replace `Extract(ES, DHE)` output with random HS
2. HKDF-Expand: Replace `Expand(HS, label)` outputs with random keys

These games start from a uniform DHE value. The games `tls_dh_real` and `tls_dh_ideal`
generate the client and server key pairs and compute the DHE value from them; a DDH hop with
the ideal value drawn by key generation (`DDH_AdvantageK`) precedes the Extract hop, which then
has its input keying material drawn by key generation.
AEAD and signature bounds are composed separately via the symbolic path.

## Main Results

* `tls_real` — real TLS protocol (post-DDH model)
* `tls_ideal` — ideal key exchange functionality
* `tlsExtractReduction`, `tlsExpandReduction` — the reductions of the two hops
* `tls_advantage_bound` — per-distinguisher bound `tlsBound D`: the Extract advantage of
  `tlsExtractReduction gy D` at the IKM `dhe` plus the Expand advantage of
  `tlsExpandReduction gy D` at the context `gy`, each maximised over the values the game
  samples before the hop
* `tls_uc_secure_derived` — concrete UC emulation with bound `tlsBound`
* `tls_real_isPure` — heap independence
* `tls_dh_real`, `tls_dh_ideal` — the games with the Diffie-Hellman exchange
* `tlsDDHReduction` — the reduction of the DDH hop
* `tls_dh_advantage_bound` — per-distinguisher bound `tlsDHBound D`: the DDH advantage
  `DDH_AdvantageK` of `tlsDDHReduction D`, the Extract advantage of `tlsExtractReduction` with
  the input keying material drawn by key generation (`Extract_Keygen_Advantage`), and the
  Expand advantage of `tlsExpandReduction`
* `tls_dh_uc_secure` — concrete UC emulation with bound `tlsDHBound`

For HKDF over HMAC, `TLS.HKDFHMAC` bounds each term by the one-query HMAC bound of
`HKDF.HMACModel` in terms of the compression function.

## Proof Strategy

```
tls_real ─Extract─→ tls_hyb2 ─Expand─→ tls_ideal
tls_dh_real ─DDH─→ tls_dh_hybK ─Extract─→ tls_dh_hyb2 ─Expand─→ tls_dh_ideal
```

Each step uses:
1. `advantageA_isPure_bind` to peel the common keygen prefix
2. `advantage_factorization` to absorb the common post-processing suffix into the
   reduction
3. `advantageA_sample_bind` + `dead_sample` to reach the HKDF-Extract game at each IKM
4. the HKDF-Expand game at the server share

## References

* Dowling et al. — A Cryptographic Analysis of the TLS 1.3 Handshake Protocol.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.TLS

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.Assumptions CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.HKDF_UC CatCrypt.Crypto.UCDSL
open scoped ENNReal

variable {W : Type} [SampleableType W] [TLSDependencies W]

/-! ## Types -/

/-- TLS handshake output: session key + server identity proof. -/
structure TLSOutput (W : Type) where
  /-- Application traffic secret (shared key). -/
  appKey : W
  /-- Server's ephemeral public key (g^y). -/
  serverPub : W

/-! ## Real Protocol -/

/-- TLS real protocol (abstract model, post-DDH).

    Given client ephemeral x, server ephemeral y:
    1. DH: `DHE ← random` (DDH already applied)
    2. HKDF-Extract: `HS = Extract(ES, DHE)`
    3. HKDF-Expand: `appKey = Expand(HS, gy)`
    4. Output `(appKey, gy)` -/
noncomputable def tls_real : W → SPComp (TLSOutput W) := fun _gx => do
  let (gy, _y) ← (tlsDDH W).keygen
  let dhe ← SPComp.sample W
  let es ← SPComp.sample W
  let hs := (tlsHKDF W).extract es dhe
  let appKey := (tlsHKDF W).expand hs gy
  SPComp.pure { appKey := appKey, serverPub := gy }

/-- TLS ideal protocol: application key is uniformly random. -/
noncomputable def tls_ideal : W → SPComp (TLSOutput W) := fun _gx => do
  let (gy, _) ← (tlsDDH W).keygen
  let appKey ← SPComp.sample W
  SPComp.pure { appKey := appKey, serverPub := gy }

/-! ## Hybrid Games -/

/-- Hybrid 2: HKDF-Extract output is random, HKDF-Expand still applied. -/
noncomputable def tls_hyb2 : W → SPComp (TLSOutput W) := fun _gx => do
  let (gy, _) ← (tlsDDH W).keygen
  let hs ← SPComp.sample W
  let appKey := (tlsHKDF W).expand hs gy
  SPComp.pure { appKey := appKey, serverPub := gy }

-- tls_ideal = Hybrid 3: HKDF-Expand output is also random.

/-! ## IsPure Proofs -/

/-- TLS real protocol is heap-independent. -/
theorem tls_real_isPure (gx : W) : SPComp.IsPure (tls_real (W := W) gx) := by
  unfold tls_real
  apply SPComp.bind_isPure (tlsDDH W).keygen_isPure; intro _
  apply SPComp.bind_isPure (SPComp.sample_isPure _); intro _
  apply SPComp.bind_isPure (SPComp.sample_isPure _); intro _
  exact SPComp.pure_isPure _

/-- The hybrid `tls_hyb2` does not depend on the heap. -/
theorem tls_hyb2_isPure (gx : W) : SPComp.IsPure (tls_hyb2 (W := W) gx) := by
  unfold tls_hyb2
  apply SPComp.bind_isPure (tlsDDH W).keygen_isPure; intro _
  apply SPComp.bind_isPure (SPComp.sample_isPure _); intro _
  exact SPComp.pure_isPure _

/-- The ideal TLS protocol does not depend on the heap. -/
theorem tls_ideal_isPure (gx : W) : SPComp.IsPure (tls_ideal (W := W) gx) := by
  unfold tls_ideal
  apply SPComp.bind_isPure (tlsDDH W).keygen_isPure; intro _
  apply SPComp.bind_isPure (SPComp.sample_isPure _); intro _
  exact SPComp.pure_isPure _

/-! ## Decomposition Lemmas

Factor each game as `keygen >>= fun (gy, _) => prefix >>= suffix` to enable
`advantage_factorization` and `advantageA_isPure_bind`. -/

/-- Common suffix for step 1 (Extract): wraps HS into TLSOutput via Expand. -/
noncomputable def tls_suffix_extract (gy : W) :
    W → SPComp (TLSOutput W) :=
  fun hs => SPComp.pure { appKey := (tlsHKDF W).expand hs gy, serverPub := gy }

/-- Common suffix for step 2 (Expand): wraps appKey into TLSOutput. -/
noncomputable def tls_suffix_expand (gy : W) :
    W → SPComp (TLSOutput W) :=
  fun appKey => SPComp.pure { appKey := appKey, serverPub := gy }

/-- tls_real = keygen >>= (double-random Extract >>= expand suffix). -/
theorem tls_real_eq_extract_bind (gx : W) :
    tls_real (W := W) gx =
    (tlsDDH W).keygen.bind (fun ⟨gy, _⟩ =>
      (SPComp.bind (SPComp.sample W) (fun dhe =>
        SPComp.bind (SPComp.sample W) (fun es =>
          SPComp.pure ((tlsHKDF W).extract es dhe)))).bind
      (tls_suffix_extract gy)) := by
  unfold tls_real tls_suffix_extract
  simp only [SPComp.monad_bind_eq, SPComp.bind_assoc, SPComp.pure_bind]

/-- tls_hyb2 = keygen >>= (random HS >>= expand suffix). -/
theorem tls_hyb2_eq_extract_bind (gx : W) :
    tls_hyb2 (W := W) gx =
    (tlsDDH W).keygen.bind (fun ⟨gy, _⟩ =>
      (SPComp.sample W).bind (tls_suffix_extract gy)) := by
  unfold tls_hyb2 tls_suffix_extract
  simp only [SPComp.monad_bind_eq]

/-- tls_hyb2 = keygen >>= (expand_real >>= appKey suffix). -/
theorem tls_hyb2_eq_expand_bind (gx : W) :
    tls_hyb2 (W := W) gx =
    (tlsDDH W).keygen.bind (fun ⟨gy, _⟩ =>
      (expand_real (tlsHKDF W) gy).bind (tls_suffix_expand gy)) := by
  unfold tls_hyb2 expand_real tls_suffix_expand
  simp only [SPComp.monad_bind_eq]
  congr 1; ext ⟨gy, _⟩; dsimp
  rw [SPComp.bind_assoc]; congr 1; ext hs
  symm; exact SPComp.pure_bind _ _

/-- tls_ideal = keygen >>= (expand_ideal >>= appKey suffix). -/
theorem tls_ideal_eq_expand_bind (gx : W) :
    tls_ideal (W := W) gx =
    (tlsDDH W).keygen.bind (fun ⟨gy, _⟩ =>
      (expand_ideal (W := W)).bind (tls_suffix_expand gy)) := by
  unfold tls_ideal expand_ideal tls_suffix_expand
  simp only [SPComp.monad_bind_eq]

/-! ## Reductions -/

/-- Reduction of the Extract hop: on the Extract challenge `hs`, build the TLS output with
the application key `Expand(hs, gy)` and run `D` once. -/
noncomputable def tlsExtractReduction (gy : W) (D : TLSOutput W → SPComp Bool) :
    W → SPComp Bool :=
  fun hs => (tls_suffix_extract gy hs).bind D

/-- Reduction of the Expand hop: on the Expand challenge `k`, build the TLS output with the
application key `k` and run `D` once. -/
noncomputable def tlsExpandReduction (gy : W) (D : TLSOutput W → SPComp Bool) :
    W → SPComp Bool :=
  fun k => (tls_suffix_expand gy k).bind D

/-- Bound of the Extract hop for `D`: the Extract advantage of `tlsExtractReduction gy D`
at the IKM `dhe`, maximised over the server share `gy` and the DHE value `dhe`. -/
noncomputable def tlsExtractBound (D : TLSOutput W → SPComp Bool) : ℝ≥0∞ :=
  ⨆ gy : W, ⨆ dhe : W, Extract_Advantage (tlsHKDF W) dhe (tlsExtractReduction gy D)

/-- Bound of the Expand hop for `D`: the Expand advantage of `tlsExpandReduction gy D` at
the context `gy`, maximised over the server share `gy`. -/
noncomputable def tlsExpandBound (D : TLSOutput W → SPComp Bool) : ℝ≥0∞ :=
  ⨆ gy : W, Expand_Advantage (tlsHKDF W) gy (tlsExpandReduction gy D)

/-- The TLS bound for `D`: the Extract hop plus the Expand hop. -/
noncomputable def tlsBound (D : TLSOutput W → SPComp Bool) : ℝ≥0∞ :=
  tlsExtractBound D + tlsExpandBound D

/-! ## Per-Step Advantage Bounds -/

/-- Step 1: tls_real → tls_hyb2 (HKDF-Extract).

The advantage is at most `tlsExtractBound D`:
1. Peel keygen prefix (`advantageA_isPure_bind`)
2. Absorb the Expand post-processing into `tlsExtractReduction` (`advantage_factorization`)
3. Rewrite ideal via `dead_sample` to get `sample >>= fun _ => sample`
4. Peel outer `sample dhe` (`advantageA_sample_bind`)
5. Remaining = `Extract_Advantage` at the IKM `dhe` -/
theorem tls_step_extract (D : TLSOutput W → SPComp Bool) (gx : W) :
    AdvantageA (tls_real (W := W) gx) (tls_hyb2 gx) D ≤ tlsExtractBound D := by
  rw [tls_real_eq_extract_bind, tls_hyb2_eq_extract_bind]
  -- Peel keygen
  apply advantageA_isPure_bind (hPure := (tlsDDH W).keygen_isPure); intro ⟨gy, _⟩
  -- Factor out common suffix: fun hs => pure { expand(hs, gy), gy }
  rw [advantage_factorization (tls_suffix_extract gy)]
  -- Goal: AdvantageA (sample >>= fun dhe => extract_real H dhe) sample D' ≤ ε_extract
  -- Introduce intermediate game with dead sample, then apply advantageA_sample_bind
  suffices h : AdvantageA
      ((SPComp.sample W).bind fun dhe =>
        (SPComp.sample W).bind fun es =>
          SPComp.pure ((tlsHKDF W).extract es dhe))
      ((SPComp.sample W).bind (fun (_ : W) => (SPComp.sample W : SPComp W)))
      (fun x => (tls_suffix_extract gy x).bind D) ≤ tlsExtractBound D by
    rwa [dead_sample] at h
  -- Both sides now have sample >>= form
  apply advantageA_sample_bind; intro dhe
  -- Goal: the Extract game at `dhe` against `tlsExtractReduction gy D`
  exact le_iSup₂_of_le (f := fun gy dhe =>
    Extract_Advantage (tlsHKDF W) dhe (tlsExtractReduction gy D)) gy dhe le_rfl

/-- Step 2: tls_hyb2 → tls_ideal (HKDF-Expand).

The advantage is at most `tlsExpandBound D`:
1. Peel keygen prefix (`advantageA_isPure_bind`)
2. Absorb the TLSOutput wrapping into `tlsExpandReduction` (`advantage_factorization`)
3. Remaining = `Expand_Advantage` at the server public key -/
theorem tls_step_expand (D : TLSOutput W → SPComp Bool) (gx : W) :
    AdvantageA (tls_hyb2 (W := W) gx) (tls_ideal gx) D ≤ tlsExpandBound D := by
  rw [tls_hyb2_eq_expand_bind, tls_ideal_eq_expand_bind]
  -- Peel keygen
  apply advantageA_isPure_bind (hPure := (tlsDDH W).keygen_isPure); intro ⟨gy, _⟩
  -- Factor out common suffix: fun appKey => pure { appKey, gy }
  rw [advantage_factorization (tls_suffix_expand gy)]
  -- Goal: the Expand game at `gy` against `tlsExpandReduction gy D`
  change Expand_Advantage (tlsHKDF W) gy (tlsExpandReduction gy D) ≤ tlsExpandBound D
  exact le_iSup (fun gy => Expand_Advantage (tlsHKDF W) gy (tlsExpandReduction gy D)) gy

/-! ## Combined Advantage Bound -/

/-- **TLS advantage bound**: the advantage of every distinguisher `D` between `tls_real`
and `tls_ideal` is at most `tlsBound D`, the HKDF-Extract advantage of
`tlsExtractReduction` plus the HKDF-Expand advantage of `tlsExpandReduction`.

This follows from a 2-step hybrid argument through `tls_hyb2`:
- Step 1 (Extract): replace `Extract(random_es, random_dhe)` with random
- Step 2 (Expand): replace `Expand(random_hs, gy)` with random -/
theorem tls_advantage_bound (D : TLSOutput W → SPComp Bool) (gx : W) :
    AdvantageA (tls_real (W := W) gx) (tls_ideal gx) D ≤ tlsBound D :=
  (advantageA_triangle _ (tls_hyb2 gx) _ D).trans
    (add_le_add (tls_step_extract D gx) (tls_step_expand D gx))

/-! ## Security Theorems -/

/-- The real TLS games are heap-independent. -/
instance tls_real_pureGame : UCConcrete.PureGame (tls_real (W := W)) :=
  ⟨fun gx => tls_real_isPure gx⟩

/-- The ideal TLS games are heap-independent. -/
instance tls_ideal_pureGame : UCConcrete.PureGame (tls_ideal (W := W)) :=
  ⟨fun gx => tls_ideal_isPure gx⟩

/-- Every distinguisher `D` separates the real and ideal TLS games at every server
share by at most `tlsBound D` (`tls_advantage_bound`). -/
instance tlsGameAdvBoundC :
    UCConcrete.GameAdvBoundC (tls_real (W := W)) tls_ideal (fun _ D => tlsBound D) :=
  ⟨fun gx D => tls_advantage_bound D gx⟩

/-- **TLS concrete UC security**, `UCFromGameC.uc` at `tlsGameAdvBoundC`, simulator
`S = A`: the gap of every environment is at most `tlsBound` at the distinguisher
`envReduction A Z`.

For the UC connection to the ideal functionality F_KE (Canetti-Krawczyk, Eurocrypt 2002),
see the TLS bridge module of the key exchange. -/
theorem tls_uc_secure_derived (V : Type) :
    UCConcrete.UCEmulatesCSim (UCSpec.ofGame W (TLSOutput W) V)
      (UCProtocol.ofGame (tls_real (W := W))) (UCProtocol.ofGame tls_ideal) id
      (UCConcrete.gameUCBound fun _ D => tlsBound D) :=
  UCConcrete.UCFromGameC.uc

/-! ## The Diffie-Hellman exchange

`tls_dh_real` generates the client and the server key pairs and computes the DHE value
`ecdh y g^x` from them. The DDH hop replaces it by the public part of a fresh key pair
(`tls_dh_hybK`), whose distance is the DDH advantage `DDH_AdvantageK` of `tlsDDHReduction D`
(`ddhK_hop₀`). The Extract hop replaces the handshake secret by a uniform value
(`tls_dh_hyb2`) at the Extract advantage with the input keying material drawn by key
generation (`Extract_Keygen_Advantage`), and the Expand hop is the one of the key schedule. -/

/-- TLS real protocol with the exchange: client key pair `(x, g^x)`, server key pair
`(y, g^y)`, `DHE = ecdh y g^x`, `HS = Extract(ES, DHE)` with a uniform early secret, and the
application key `Expand(HS, g^y)`. The game input is not used. -/
noncomputable def tls_dh_real : W → SPComp (TLSOutput W) := fun _ =>
  SPComp.bind (tlsDDH W).keygen fun c => SPComp.bind (tlsDDH W).keygen fun s =>
  SPComp.bind (SPComp.sample W) fun es =>
  SPComp.pure (TLSOutput.mk
    ((tlsHKDF W).expand ((tlsHKDF W).extract es ((tlsDDH W).ecdh s.1 c.2)) s.2) s.2)

/-- First hybrid of the exchange: the DHE value is the public part of a fresh key pair. -/
noncomputable def tls_dh_hybK : W → SPComp (TLSOutput W) := fun _ =>
  SPComp.bind (tlsDDH W).keygen fun _ => SPComp.bind (tlsDDH W).keygen fun s =>
  SPComp.bind (tlsDDH W).keygen fun r => SPComp.bind (SPComp.sample W) fun es =>
  SPComp.pure (TLSOutput.mk ((tlsHKDF W).expand ((tlsHKDF W).extract es r.2) s.2) s.2)

/-- Second hybrid of the exchange: the handshake secret is uniform. -/
noncomputable def tls_dh_hyb2 : W → SPComp (TLSOutput W) := fun _ =>
  SPComp.bind (tlsDDH W).keygen fun _ => SPComp.bind (tlsDDH W).keygen fun s =>
  SPComp.bind (SPComp.sample W) fun hs =>
  SPComp.pure (TLSOutput.mk ((tlsHKDF W).expand hs s.2) s.2)

/-- TLS ideal protocol with the exchange: both key pairs are generated and the application
key is uniform. -/
noncomputable def tls_dh_ideal : W → SPComp (TLSOutput W) := fun _ =>
  SPComp.bind (tlsDDH W).keygen fun _ => SPComp.bind (tlsDDH W).keygen fun s =>
  SPComp.bind (SPComp.sample W) fun k => SPComp.pure (TLSOutput.mk k s.2)

/-- The real TLS protocol with the Diffie-Hellman exchange does not depend on the heap. -/
theorem tls_dh_real_isPure (gx : W) : SPComp.IsPure (tls_dh_real (W := W) gx) := by
  unfold tls_dh_real
  apply SPComp.bind_isPure (tlsDDH W).keygen_isPure; intro _
  apply SPComp.bind_isPure (tlsDDH W).keygen_isPure; intro _
  apply SPComp.bind_isPure (SPComp.sample_isPure _); intro _
  exact SPComp.pure_isPure _

/-- The ideal TLS protocol with the Diffie-Hellman exchange does not depend on the heap. -/
theorem tls_dh_ideal_isPure (gx : W) : SPComp.IsPure (tls_dh_ideal (W := W) gx) := by
  unfold tls_dh_ideal
  apply SPComp.bind_isPure (tlsDDH W).keygen_isPure; intro _
  apply SPComp.bind_isPure (tlsDDH W).keygen_isPure; intro _
  apply SPComp.bind_isPure (SPComp.sample_isPure _); intro _
  exact SPComp.pure_isPure _

/-- Reduction of the DDH hop: on the challenge `(g^y, g^x, z)`, sample the early secret, build
the TLS output with `Expand(Extract(ES, z), g^y)` and the server share `g^y`, and run `D`
once. -/
noncomputable def tlsDDHReduction (D : TLSOutput W → SPComp Bool) : DDH_Adversary W :=
  fun gy _ z => SPComp.bind (SPComp.sample W) fun es =>
    (tls_suffix_extract gy ((tlsHKDF W).extract es z)).bind D

/-- Bound of the Extract hop with the DHE value drawn by key generation: the Extract advantage
of `tlsExtractReduction gy D` with the input keying material the public part of a key pair,
maximised over the server share `gy`. -/
noncomputable def tlsExtractBoundK (D : TLSOutput W → SPComp Bool) : ℝ≥0∞ :=
  ⨆ gy : W, Extract_Keygen_Advantage (tlsHKDF W) (tlsDDH W).keygen (tlsExtractReduction gy D)

/-- The TLS bound with the exchange for `D`: the DDH hop, the Extract hop with the DHE value
drawn by key generation, and the Expand hop. -/
noncomputable def tlsDHBound (D : TLSOutput W → SPComp Bool) : ℝ≥0∞ :=
  DDH_AdvantageK (tlsDDH W) (tlsDDHReduction D) + tlsExtractBoundK D + tlsExpandBound D

/-- **DDH hop**: the distance between `tls_dh_real` and `tls_dh_hybK` is the DDH advantage
`DDH_AdvantageK` of `tlsDDHReduction D`. -/
theorem tls_dh_step_ddh (D : TLSOutput W → SPComp Bool) (gx : W) :
    AdvantageA (tls_dh_real (W := W) gx) (tls_dh_hybK gx) D =
      DDH_AdvantageK (tlsDDH W) (tlsDDHReduction D) := by
  have h := ddhK_hop₀ (tlsDDH W) (fun gy _ z => SPComp.bind (SPComp.sample W) fun es =>
    SPComp.pure (TLSOutput.mk ((tlsHKDF W).expand ((tlsHKDF W).extract es z) gy) gy)) D
  have hred : ddhRed₀ (fun gy _ z => SPComp.bind (SPComp.sample W) fun es =>
      SPComp.pure (TLSOutput.mk ((tlsHKDF W).expand ((tlsHKDF W).extract es z) gy) gy)) D =
      tlsDDHReduction D := by
    funext gy gx' z
    simp only [ddhRed₀, tlsDDHReduction, tls_suffix_extract, SPComp.bind_assoc]
  rw [hred] at h
  exact h

/-- **Extract hop with the DHE value drawn by key generation**: the distance between
`tls_dh_hybK` and `tls_dh_hyb2` is at most `tlsExtractBoundK D`. -/
theorem tls_dh_step_extract (D : TLSOutput W → SPComp Bool) (gx : W) :
    AdvantageA (tls_dh_hybK (W := W) gx) (tls_dh_hyb2 gx) D ≤ tlsExtractBoundK D := by
  unfold tls_dh_hybK tls_dh_hyb2
  refine advantageA_isPure_bind _ _ _ D _ (tlsDDH W).keygen_isPure fun _ => ?_
  refine advantageA_isPure_bind _ _ _ D _ (tlsDDH W).keygen_isPure fun s => ?_
  have hR : (SPComp.bind (tlsDDH W).keygen fun r => SPComp.bind (SPComp.sample W) fun es =>
      SPComp.pure (TLSOutput.mk ((tlsHKDF W).expand ((tlsHKDF W).extract es r.2) s.2) s.2)) =
      ((tlsDDH W).keygen.bind fun r => (SPComp.sample W).bind fun es =>
        SPComp.pure ((tlsHKDF W).extract es r.2)).bind (tls_suffix_extract s.2) := by
    simp only [tls_suffix_extract, SPComp.bind_assoc, SPComp.pure_bind]
  rw [hR, show (SPComp.bind (SPComp.sample W) fun hs =>
      SPComp.pure (TLSOutput.mk ((tlsHKDF W).expand hs s.2) s.2)) =
      (extract_ideal (W := W)).bind (tls_suffix_extract s.2) from rfl,
    advantage_factorization]
  exact le_iSup (fun gy => Extract_Keygen_Advantage (tlsHKDF W) (tlsDDH W).keygen
    (tlsExtractReduction gy D)) s.2

/-- **Expand hop of the exchange games**: the distance between `tls_dh_hyb2` and
`tls_dh_ideal` is at most `tlsExpandBound D`. -/
theorem tls_dh_step_expand (D : TLSOutput W → SPComp Bool) (gx : W) :
    AdvantageA (tls_dh_hyb2 (W := W) gx) (tls_dh_ideal gx) D ≤ tlsExpandBound D := by
  unfold tls_dh_hyb2 tls_dh_ideal
  refine advantageA_isPure_bind _ _ _ D _ (tlsDDH W).keygen_isPure fun _ => ?_
  refine advantageA_isPure_bind _ _ _ D _ (tlsDDH W).keygen_isPure fun s => ?_
  rw [show (SPComp.bind (SPComp.sample W) fun hs =>
      SPComp.pure (TLSOutput.mk ((tlsHKDF W).expand hs s.2) s.2)) =
      (expand_real (tlsHKDF W) s.2).bind (tls_suffix_expand s.2) by
    simp only [expand_real, tls_suffix_expand, SPComp.bind_assoc, SPComp.pure_bind],
    show (SPComp.bind (SPComp.sample W) fun k =>
      SPComp.pure (TLSOutput.mk (k) s.2)) =
      (expand_ideal (W := W)).bind (tls_suffix_expand s.2) from rfl,
    advantage_factorization]
  exact le_iSup (fun gy => Expand_Advantage (tlsHKDF W) gy (tlsExpandReduction gy D)) s.2

/-- **TLS advantage bound with the exchange**: the advantage of every distinguisher `D`
between `tls_dh_real` and `tls_dh_ideal` is at most `tlsDHBound D`, the DDH advantage
`DDH_AdvantageK` of `tlsDDHReduction D`, the Extract advantage at key generation of
`tlsExtractReduction` and the Expand advantage of `tlsExpandReduction`. -/
theorem tls_dh_advantage_bound (D : TLSOutput W → SPComp Bool) (gx : W) :
    AdvantageA (tls_dh_real (W := W) gx) (tls_dh_ideal gx) D ≤ tlsDHBound D := by
  have h1 := (tls_dh_step_ddh D gx).le
  have h2 := tls_dh_step_extract D gx
  have h3 := tls_dh_step_expand D gx
  calc AdvantageA (tls_dh_real (W := W) gx) (tls_dh_ideal gx) D
      ≤ AdvantageA (tls_dh_real (W := W) gx) (tls_dh_hybK gx) D +
          AdvantageA (tls_dh_hybK (W := W) gx) (tls_dh_ideal gx) D :=
        advantageA_triangle _ _ _ D
    _ ≤ AdvantageA (tls_dh_real (W := W) gx) (tls_dh_hybK gx) D +
          (AdvantageA (tls_dh_hybK (W := W) gx) (tls_dh_hyb2 gx) D +
            AdvantageA (tls_dh_hyb2 (W := W) gx) (tls_dh_ideal gx) D) :=
        add_le_add le_rfl (advantageA_triangle _ _ _ D)
    _ ≤ tlsDHBound D := by
        unfold tlsDHBound
        rw [add_assoc]
        exact add_le_add h1 (add_le_add h2 h3)

/-- The real TLS games with the exchange are heap-independent. -/
instance tls_dh_real_pureGame : UCConcrete.PureGame (tls_dh_real (W := W)) :=
  ⟨fun gx => tls_dh_real_isPure gx⟩

/-- The ideal TLS games with the exchange are heap-independent. -/
instance tls_dh_ideal_pureGame : UCConcrete.PureGame (tls_dh_ideal (W := W)) :=
  ⟨fun gx => tls_dh_ideal_isPure gx⟩

/-- Every distinguisher `D` separates the TLS games with the exchange by at most
`tlsDHBound D` (`tls_dh_advantage_bound`). -/
instance tlsDHGameAdvBoundC :
    UCConcrete.GameAdvBoundC (tls_dh_real (W := W)) tls_dh_ideal (fun _ D => tlsDHBound D) :=
  ⟨fun gx D => tls_dh_advantage_bound D gx⟩

/-- **TLS concrete UC security with the exchange**, `UCFromGameC.uc` at `tlsDHGameAdvBoundC`,
simulator `S = A`: the gap of every environment is at most `tlsDHBound` at the distinguisher
`envReduction A Z`. -/
theorem tls_dh_uc_secure (V : Type) :
    UCConcrete.UCEmulatesCSim (UCSpec.ofGame W (TLSOutput W) V)
      (UCProtocol.ofGame (tls_dh_real (W := W))) (UCProtocol.ofGame tls_dh_ideal) id
      (UCConcrete.gameUCBound fun _ D => tlsDHBound D) :=
  UCConcrete.UCFromGameC.uc

end CatCrypt.Crypto.TLS

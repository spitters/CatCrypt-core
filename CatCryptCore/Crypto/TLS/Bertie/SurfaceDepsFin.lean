/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleLink
public import CatCryptCore.Crypto.TLS.Bertie.SurfaceDeps
public import CatCryptCore.Crypto.Hax.ByteRange

/-!
# The Bertie specification dependencies at finite types

The key schedule of `Bertie.Spec` at HKDF-SHA256 of libcrux-specs with secrets and transcript
hashes of type `B32` (32-byte arrays with entries in `[0, 256)`), a finite type.

## Main definitions

* `B32`, `B32.toVec`: the finite type of 32-byte arrays and its embedding in `Vector UInt8 32`.
* `ksFin`, `bertieEncFin`, `bertieHomFin`: the key schedule, the encodings and the hom record
  `BertieHom` at `B32`.
* `rngSpec`, `store0`, `zero32`, `a032`: the generator whose first KEM draw is a given coin, the
  store of the three public constants, the zero key and the digest of the empty string.

## Main results

* `B32.toVec_injective`, `sha256_bytes`, `hmac_bytes`, `extract_bytes`, `expandLabel_bytes`:
  finiteness of `B32` and the byte ranges of the outputs of the specification functions.
* `wEnc_exp`: exponentiation respects the kernel of the encoding of shares.
* `drawKem_rngSpec`: the KEM draw of `rngSpec x` is `x`.
* `kRel_store0`: the store of the public constants is related to the empty state of the real
  packages; `not_kRel_empty`: the empty store is not.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.SurfaceDepsFin

open CatCrypt.Crypto CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.ECC CatCrypt.Core CatCrypt.Prob
open CatCrypt.Crypto.TLS.Bertie.SurfaceDeps
open CatCrypt.Hax.ReprBridge (vecToArrayInt arrayIntToVec)
open CatCrypt.Hax.ByteRange
open Spec

/-- A byte array of 32 bytes: size 32 and every entry in `[0, 256)`. -/
def IsBytes32 (a : Array Int) : Prop := a.size = 32 ∧ ∀ x ∈ a, 0 ≤ x ∧ x < 256

/-- Secrets and transcript hashes: 32-byte arrays. -/
abbrev B32 : Type := {a : Array Int // IsBytes32 a}

/-- The byte vector of a 32-byte array. -/
def B32.toVec (a : B32) : Vector UInt8 32 := arrayIntToVec a.1 32 a.2.1

/-- A 32-byte array is determined by its byte vector. -/
theorem B32.toVec_injective : Function.Injective B32.toVec := by
  intro a b h
  apply Subtype.ext
  apply Array.ext (a.2.1.trans b.2.1.symm)
  intro i hi₁ hi₂
  have hi : i < 32 := a.2.1 ▸ hi₁
  have h1 := congrArg (fun v : Vector UInt8 32 => v[i]) h
  have ha := a.2.2 _ (Array.getElem_mem hi₁)
  have hb := b.2.2 _ (Array.getElem_mem hi₂)
  simp only [B32.toVec, arrayIntToVec, Vector.getElem_mk, Array.getElem_map] at h1
  have h2 := congrArg UInt8.toNat h1
  simp only [Nat.toUInt8_eq] at h2
  grind

noncomputable instance : Fintype B32 := Fintype.ofInjective B32.toVec B32.toVec_injective

/-- The 32 zero bytes are a 32-byte array. -/
theorem zeros_bytes : IsBytes32 zeros := by
  simp [IsBytes32, zeros, hashLen]

instance : Nonempty B32 := ⟨⟨zeros, zeros_bytes⟩⟩

instance : DecidableEq B32 := fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

/-! ## Byte ranges of the specification functions -/

theorem allBytes_truncate {a : Array Int} (ha : AllBytes a) (n : Int) :
    AllBytes (Hax.truncate a n) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hx
  rw [Hax.getElem_truncate]
  exact ha _ (Array.getElem_mem _)

/-- A fold that pushes entries of a byte array keeps its accumulator a byte array. -/
theorem foldPush_bytes {t : Array Int} (ht : AllBytes t) (okm : Array Int) (hokm : AllBytes okm)
    (n : Int) (hn : 0 ≤ n) :
    AllBytes (Hax.foldRange 0 n okm fun j okm => Hax.push okm (Hax.index t j)) := by
  refine Hax.foldRange_induct (P := fun _ (a : Array Int) => AllBytes a) hn hokm ?_
  intro i a _ _ ha
  exact allBytes_push ha (index_allBytes ht i)

/-- **SHA-256 of libcrux-specs returns 32 bytes in `[0, 256)`.** -/
theorem sha256_bytes (m : Array Int) : IsBytes32 (Libcrux_specs.sha256 m) := by
  refine ⟨sha256_size m, ?_⟩
  unfold Libcrux_specs.sha256
  refine Hax.foldRange_induct (P := fun _ (a : Array Int) => AllBytes a) (by decide)
    (fun x hx => by simp [Hax.repeat_] at hx; omega) ?_
  intro i o _ _ ho
  exact allBytes_update (allBytes_update (allBytes_update (allBytes_update ho _ _
    (index_to_be_bytes_w_byte _ _ _)) _ _ (index_to_be_bytes_w_byte _ _ _)) _ _
    (index_to_be_bytes_w_byte _ _ _)) _ _ (index_to_be_bytes_w_byte _ _ _)

/-- HMAC-SHA256 of libcrux-specs returns 32 bytes in `[0, 256)`. -/
theorem hmac_bytes (k m : Array Int) : IsBytes32 (Libcrux_specs.hmac_sha256 k m) := by
  unfold Libcrux_specs.hmac_sha256
  exact sha256_bytes _

/-- HKDF-Extract of libcrux-specs returns 32 bytes in `[0, 256)`. -/
theorem extract_bytes (s i : Array Int) : IsBytes32 (Libcrux_specs.hkdf_extract s i) := by
  unfold Libcrux_specs.hkdf_extract
  split <;> exact hmac_bytes _ _

/-- HKDF-Expand-Label at the hash length returns 32 bytes in `[0, 256)`. -/
theorem expandLabel_bytes (s : Array Int) (l : String) (h : Array Int) :
    IsBytes32 (hkdfExpandLabel s l h hashLen) := by
  refine ⟨hkdf_expand_size _ _ _ (by simp [hashLen]) (by simp [hashLen]), ?_⟩
  have hn : Hax.div (Hax.sub (Hax.add ((hashLen : ℕ) : Int) Libcrux_specs.HASH_LEN) 1)
      Libcrux_specs.HASH_LEN = 1 := by
    simp only [Hax.div, Hax.sub, Hax.add, Libcrux_specs.HASH_LEN, hashLen]
    omega
  unfold hkdfExpandLabel Libcrux_specs.hkdf_expand
  simp only [hn, Hax.range_incl_end]
  change AllBytes _
  refine allBytes_truncate (n := ((hashLen : ℕ) : Int)) ?_
  refine Hax.foldRange_induct (P := fun _ (s : Array Int × Array Int) => AllBytes s.1) (by omega)
    (fun x hx => by simp [Hax.with_capacity] at hx) ?_
  intro i s _ _ hs
  exact foldPush_bytes (hmac_bytes _ _).2 _ hs _ (by norm_num [Libcrux_specs.HASH_LEN])

section Inst

variable {Tr : Type} (encTr : Tr → Array Int) (hello : Tr → Tr)

/-- **The key schedule at HKDF-SHA256 of libcrux-specs on 32-byte secrets and hashes.** -/
noncomputable def ksFin : TlsKS (G25519 B9) Tr B32 B32 where
  th t := ⟨Libcrux_specs.sha256 (encTr t), sha256_bytes _⟩
  hello := hello
  es := ⟨Libcrux_specs.hkdf_extract zeros zeros, extract_bytes _ _⟩
  der s := ⟨hkdfExpandLabel s.1 "derived" (Libcrux_specs.sha256 #[]) hashLen,
    expandLabel_bytes _ _ _⟩
  ext s Z := ⟨Libcrux_specs.hkdf_extract s.1 (wEnc Z), extract_bytes _ _⟩
  ext0 s := ⟨Libcrux_specs.hkdf_extract s.1 zeros, extract_bytes _ _⟩
  ds s l h := ⟨hkdfExpandLabel s.1 l h.1 hashLen, expandLabel_bytes _ _ _⟩
  fk s := ⟨hkdfExpandLabel s.1 "finished" #[] hashLen, expandLabel_bytes _ _ _⟩
  hmac k h := ⟨Libcrux_specs.hmac_sha256 k.1 h.1, hmac_bytes _ _⟩

/-- **The encodings of the specification values at 32-byte secrets and hashes.** -/
noncomputable def bertieEncFin :
    BertieEnc (Vector UInt8 32 × Bool) (G25519 B9) Tr B32 (Array Int) (Array Int)
      (Array Int) B32 SignedStream Coins32 where
  w := wEnc
  ksk x := vecToArrayInt (clampKey x.1)
  tr := encTr
  hs h := h.1
  sec s := s.1
  vk v := .EcDsa v
  sk s := s
  sig s := s
  kgCoins := drawKem
  kgNext := nextKem
  encCoins := drawKem
  encNext := nextKem
  sgRng c := (coinStream c, fun _ => true)

/-- **The hom record at the specification functions on 32-byte secrets and hashes.** -/
theorem bertieHomFin : BertieHom (g25519DHGroup B9) signedE (ecdsaP256PSig encTr)
    (ksFin encTr hello) (bertieEncFin encTr) where
  keygen := bertieSpec_keygen encTr
  encap := bertieSpec_encap encTr
  decap := bertieSpec_decap encTr
  hash _ := rfl
  hash_len := bertieSpec_hash_len
  algs_hash := bertieSpec_algs_hash
  ctx_size h := by
    change h.1.size < 256
    have := h.2.1
    omega
  es := bertieSpec_es encTr hello
  ext _ _ := rfl
  ext0 _ := rfl
  der := ⟨Libcrux_specs.sha256 #[], rfl,
    by change (Libcrux_specs.sha256 #[]).size < 256; grind [sha256_size], fun _ => rfl⟩
  expand _ _ _ := rfl
  fk _ := rfl
  hmac _ _ := rfl
  hmac_verify k h v := bertieSpec_hmac_verify encTr hello k.1 ⟨h.1, h.2.1⟩ v
  sign := bertieSpec_sign encTr hello
  verify := bertieSpec_verify encTr hello
  cloned := bertieSpec_cloned
  get_insert_self := bertieSpec_get_insert_self
  get_insert_ne := bertieSpec_get_insert_ne

/-- The byte array of a byte vector determines the vector. -/
theorem vecToArrayInt_injective {n : ℕ} :
    Function.Injective (vecToArrayInt : Vector UInt8 n → Array Int) := by
  intro a b h
  have := congrArg (fun x => decVec n x) h
  simpa [decVec_vecToArrayInt] using this

/-- **Exponentiation respects the kernel of the encoding of shares.** -/
theorem wEnc_exp (X X' : G25519 B9) (a : ZMod curve25519SubgroupOrder)
    (h : wEnc X = wEnc X') :
    wEnc ((g25519DHGroup B9).exp X a) = wEnc ((g25519DHGroup B9).exp X' a) := by
  have h' : encU X = encU X' := vecToArrayInt_injective h
  rcases (encU_eq_iff X X').1 h' with rfl | rfl
  · rfl
  · exact congrArg vecToArrayInt (encU_exp_neg X' a)

/-- The RNG state of the coins `x`: the signed stream whose first KEM draw is `x`. -/
def rngSpec (x : Vector UInt8 32 × Bool) : SignedStream :=
  (prepend32 x.1 fun _ => 0, fun _ => x.2)

/-- The KEM draw of `rngSpec x` is `x`. -/
theorem drawKem_rngSpec (x : Vector UInt8 32 × Bool) : drawKem (rngSpec x) = x := by
  simp [drawKem, rngSpec]

/-- The empty store is not related to the empty state of the real packages: `KRel` asks for the
public constants at their handles (`StoreInv.pubAt` at `PSK`). -/
theorem not_kRel_empty : ¬ KRel (bertieEncFin encTr) (#[] : TLSkeyscheduler_T)
    (⟨fun _ => Option.none, Option.none⟩ : KSt (G25519 B9) B32) := by
  intro h
  have := (h.1.pubAt .PSK zeros (by simp [pubK, bPub])).2
  simp [BertieDeps.get, specGet] at this

/-- The store of the three public constants. -/
def store0 : TLSkeyscheduler_T :=
  #[(hdl .PSK, zeros), (hdl .ZeroSalt, #[0]), (hdl .ZeroIKM, zeros)]

/-- **The store of the public constants is related to the empty state of the real packages.** -/
theorem kRel_store0 : KRel (bertieEncFin encTr) store0
    (⟨fun _ => Option.none, Option.none⟩ : KSt (G25519 B9) B32) := by
  refine ⟨⟨fun n s h => by simp at h, fun n b hb => ⟨rfl, ?_⟩, fun n _ hn => ?_⟩, rfl⟩
  · cases n <;> simp_all [pubK, bPub, store0, BertieDeps.get, specGet, hdl]
  · cases n <;> simp_all [pubK, bPub, store0, BertieDeps.get, specGet, hdl]

/-- The zero key. -/
def zero32 : B32 := ⟨zeros, zeros_bytes⟩

/-- The digest of the empty string as a hash. -/
def a032 : B32 := ⟨Libcrux_specs.sha256 #[], sha256_bytes _⟩

end Inst

end CatCrypt.Crypto.TLS.Bertie.SurfaceDepsFin

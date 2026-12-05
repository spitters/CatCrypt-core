/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.AEADNonceCtxt
public import CatCryptCore.GameLang.TypedPrims

/-!
# Tests of the ciphertext-integrity equivalence of the library

The equivalence `aeadNonceCtxtLib` is an equivalence of side packages, so it enters the `crypto`
step: it realizes its replications at its bound in the theory of keyed games
(`CvEquiv.realizes`). The tests state that realization, read the left side as the replication of
the one-shot real game, state the grade `0` of `corrupt`, where the replication has no instance of
`corrupt`, read the bound of the typed equivalence at a typed adversary, and build an instance of
`AeadCtxtSyms` at a signature of typed primitives (`PrimSig.toCvSig`) over finite toy types, which
shows that the laws are satisfiable at typed signatures.

## Main results

* `t_aeadNonceCtxtLib_realizes` — the equivalence realizes its replications at the INT-CTXT
  advantage of the reduction of the cut adversary.
* `t_aeadNonceCtxtLib_lhs` — the left side at a grade is the replication of the one-shot real
  game.
* `t_aeadNonceCtxtLib_noCorrupt` — at the grade `0` of `corrupt`, no instance of `corrupt`.
* `t_aeadNonceCtxtLibTyped_bound` — the bound of the typed equivalence at a typed adversary.
* `toyAeadSyms` — `AeadCtxtSyms` at the signature of typed primitives `toyAeadPrim.toCvSig`,
  `t_toyAead_typed_bound` the bound of the typed equivalence at it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.IntCtxt CatCrypt.Crypto.HPKE.BaseCCA CatCrypt.Crypto.AEAD.NonceCtxt
open scoped ENNReal

section Generic

variable {S : CvSig} {K Nn AD M CT : Type} [Fintype K] [Nonempty K] [DecidableEq Nn]
  [DecidableEq AD] [DecidableEq CT] {E : OTAEAD K (Nn × AD) M CT} {Ok : Val S → S.Ty → Prop}

/-- **The equivalence realizes its replications** at the INT-CTXT advantage of the reduction of
the cut adversary, at every grade equal to the replication parameters. -/
theorem t_aeadNonceCtxtLib_realizes (Y : AeadCtxtSyms S E)
    (hc : ∀ k h m, E.dec k h (E.enc k h m) = some m)
    (nq : AeadCtxtOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S))
    (q : AeadCtxtOp → ℕ) (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) :
    (gameTheory _ _).Realizes (((aeadNonceCtxtLib Y hc nq hnq dflt).lhs q).repl ρ dflt)
      (((aeadNonceCtxtLib Y hc nq hnq dflt).rhs q).repl ρ dflt)
      fun B => IntCtxt_Advantage (ctxtSEnc E) (aeadCtxtLibRed Y (B.cap q Prod.fst dflt)) :=
  (aeadNonceCtxtLib Y hc nq hnq dflt).realizes q ρ hρ

/-- The left side of the equivalence at a grade is the replication of the one-shot real game
(a test of the unfolding of `aeadNonceCtxtLib`). -/
theorem t_aeadNonceCtxtLib_lhs (Y : AeadCtxtSyms S E)
    (hc : ∀ k h m, E.dec k h (E.enc k h m) = some m)
    (nq : AeadCtxtOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S))
    (q : AeadCtxtOp → ℕ) :
    (aeadNonceCtxtLib Y hc nq hnq dflt).lhs q = (aeadCtxtOneShot Y false).reuse q 0 nq :=
  rfl

/-- At the grade `0` of `corrupt`, the replication has no instance of `corrupt`. -/
theorem t_aeadNonceCtxtLib_noCorrupt (Y : AeadCtxtSyms S E)
    (hc : ∀ k h m, E.dec k h (E.enc k h m) = some m)
    (nq : AeadCtxtOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S))
    (q : AeadCtxtOp → ℕ) (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) (hq : q .corrupt = 0)
    (av : AvailMap) (j : ℕ) :
    ((aeadNonceCtxtLib Y hc nq hnq dflt).lhs q).inst? ρ av .corrupt [j] = none :=
  aeadCtxt_inst?_corrupt Y false q nq ρ ((hρ _).trans hq) av j

/-- **The bound of the typed equivalence** at a typed adversary is the INT-CTXT advantage of its
reduction. -/
theorem t_aeadNonceCtxtLibTyped_bound (Y : AeadCtxtSyms S E fun v t => v.1 = t)
    (hc : ∀ k h m, E.dec k h (E.enc k h m) = some m)
    (nq : AeadCtxtOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S))
    (q : AeadCtxtOp → ℕ) (B : OracleAdv (AeadCtxtOp × List (Val S)) (List (Val S)) Bool)
    (hB : OracleAdv.Typed (aeadCtxtArgTy Y) (aeadCtxtResTy Y) B) :
    (aeadNonceCtxtLibTyped Y hc nq hnq dflt).bound q B =
      IntCtxt_Advantage (ctxtSEnc E) (aeadCtxtLibRed Y B) :=
  typedBound_of_typed (b := fun _ B => IntCtxt_Advantage (ctxtSEnc E) (aeadCtxtLibRed Y B)) q hB

end Generic

/-! ## An instance at a signature of typed primitives -/

/-- The type codes of the toy signature. -/
inductive ToyAeadTy
  /-- Keys. -/
  | k
  /-- Nonces. -/
  | n
  /-- Associated data. -/
  | ad
  /-- Messages. -/
  | m
  /-- Ciphertexts. -/
  | c
  /-- The answer of an encryption. -/
  | ct
  /-- The answer of a decryption. -/
  | msg
  /-- Logs. -/
  | log
  /-- Corruption flags. -/
  | flag
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  deriving DecidableEq

/-- The carriers of the toy signature: keys, nonces, messages and ciphertexts are bits. -/
@[reducible] def toyAeadCar : ToyAeadTy → Type
  | .k => Bool
  | .n => Bool
  | .ad => Unit
  | .m => Bool
  | .c => Bool
  | .ct => Option Bool
  | .msg => Option Bool
  | .log => List (((Bool × Unit) × Bool) × Bool)
  | .flag => Bool
  | .bool => Bool
  | .idx => ℕ

instance toyAeadCar.instDecidableEq (t : ToyAeadTy) : DecidableEq (toyAeadCar t) := by
  cases t <;> unfold toyAeadCar <;> infer_instance

instance toyAeadCar.instInhabited (t : ToyAeadTy) : Inhabited (toyAeadCar t) := by
  cases t <;> unfold toyAeadCar <;> infer_instance

/-- The toy AEAD: encryption adds the key to the message, and ignores the header. -/
def toyAead : OTAEAD Bool (Bool × Unit) Bool Bool where
  enc k _ m := xor k m
  dec k _ c := some (xor k c)

/-- The toy AEAD is correct. -/
theorem toyAead_correct : ∀ k h m, toyAead.dec k h (toyAead.enc k h m) = some m := by
  intro k h m
  cases k <;> cases m <;> rfl

/-- The function symbols of the toy signature. -/
inductive ToyAeadFn
  /-- `fresh(l, n)`. -/
  | fresh
  /-- `seal(k, n, a, m)`. -/
  | seal
  /-- `refused()`. -/
  | refused
  /-- `dec(k, n, a, c)`. -/
  | dec
  /-- `cdec(f, l, k, n, a, c)`. -/
  | cdec
  /-- `add(l, k, n, a, m)`. -/
  | add
  /-- `empty()`. -/
  | empty
  /-- `unset()`. -/
  | unset
  /-- `set()`. -/
  | set
  /-- `corr(k)`. -/
  | corr
  deriving DecidableEq

/-- **The toy signature of typed primitives** for the ciphertext-integrity games of `toyAead`. -/
noncomputable def toyAeadPrim : PrimSig where
  Ty := ToyAeadTy
  Car := toyAeadCar
  dist
    | .k => PMF.uniformFintype Bool
    | _ => PMF.pure default
  Fn := ToyAeadFn
  dom
    | .fresh => [.log, .n]
    | .seal => [.k, .n, .ad, .m]
    | .refused => []
    | .dec => [.k, .n, .ad, .c]
    | .cdec => [.flag, .log, .k, .n, .ad, .c]
    | .add => [.log, .k, .n, .ad, .m]
    | .empty => []
    | .unset => []
    | .set => []
    | .corr => [.k]
  cod
    | .fresh => .bool
    | .seal => .ct
    | .refused => .ct
    | .dec => .msg
    | .cdec => .msg
    | .add => .log
    | .empty => .log
    | .unset => .flag
    | .set => .flag
    | .corr => .k
  fn
    | .fresh => fun (l : List (((Bool × Unit) × Bool) × Bool)) (n : Bool) => !nonceUsed l n
    | .seal => fun (k n : Bool) (a : Unit) (m : Bool) => some (toyAead.enc k (n, a) m)
    | .refused => (none : Option Bool)
    | .dec => fun (k n : Bool) (a : Unit) (c : Bool) => toyAead.dec k (n, a) c
    | .cdec => fun (f : Bool) (l : List (((Bool × Unit) × Bool) × Bool)) (k n : Bool) (a : Unit)
        (c : Bool) => ctxtDecAns toyAead true k (l, f) n a c
    | .add => fun (l : List (((Bool × Unit) × Bool) × Bool)) (k n : Bool) (a : Unit)
        (m : Bool) => (((n, a), toyAead.enc k (n, a) m), m) :: l
    | .empty => ([] : List (((Bool × Unit) × Bool) × Bool))
    | .unset => false
    | .set => true
    | .corr => fun (k : Bool) => k
  boolTy := .bool
  ofBool b := b
  idxTy := .idx
  ofIdx n := n
  toIdx n := n
  toIdx_ofIdx _ := rfl
  EvName := Empty
  TblName := Empty
  tblTy e := e.elim

/-- The signature of the game language of the toy signature. -/
noncomputable abbrev toyAeadSig : CvSig := toyAeadPrim.toCvSig

/-- The element of the carrier of `t` held by a value, the default element for a value of
another type. -/
def toyAeadGet (t : ToyAeadTy) (v : (t : ToyAeadTy) × toyAeadCar t) : toyAeadCar t :=
  if h : v.1 = t then h ▸ v.2 else default

/-- **`AeadCtxtSyms` at the signature of typed primitives**, at the admission of the values of the
types: the laws hold at values of the argument types of the symbols. -/
noncomputable def toyAeadSyms : AeadCtxtSyms toyAeadSig toyAead fun v t => v.1 = t where
  kTy := .k
  nTy := .n
  adTy := .ad
  mTy := .m
  cTy := .c
  ctResTy := .ct
  msgResTy := .msg
  logTy := .log
  flagTy := .flag
  kOf v := toyAeadGet .k v
  nOf v := toyAeadGet .n v
  adOf v := toyAeadGet .ad v
  mOf v := toyAeadGet .m v
  cOf v := toyAeadGet .c v
  logOf v := toyAeadGet .log v
  flagOf v := toyAeadGet .flag v
  ctVal c := ⟨.ct, c⟩
  msgVal m := ⟨.msg, m⟩
  keyVal k := ⟨.k, k⟩
  freshFn := .fresh
  sealFn := .seal
  refusedFn := .refused
  decFn := .dec
  cdecFn := .cdec
  addFn := .add
  emptyFn := .empty
  unsetFn := .unset
  setFn := .set
  corrFn := .corr
  dist_k := PMF.map_id _
  bool_ne := by
    intro h
    have := eq_of_heq (Sigma.mk.inj h).2
    exact Bool.false_ne_true this
  interp_fresh l n hl hn := by
    obtain ⟨a, l⟩ := l
    obtain ⟨b, n⟩ := n
    subst hl hn
    rfl
  interp_seal k n a m hk hn ha hm := by
    obtain ⟨t₁, k⟩ := k
    obtain ⟨t₂, n⟩ := n
    obtain ⟨t₃, a⟩ := a
    obtain ⟨t₄, m⟩ := m
    subst hk hn ha hm
    rfl
  interp_refused := rfl
  interp_dec k n a c hk hn ha hc := by
    obtain ⟨t₁, k⟩ := k
    obtain ⟨t₂, n⟩ := n
    obtain ⟨t₃, a⟩ := a
    obtain ⟨t₄, c⟩ := c
    subst hk hn ha hc
    rfl
  interp_cdec f l k n a c hf hl hk hn ha hc := by
    obtain ⟨t₀, f⟩ := f
    obtain ⟨t₁, l⟩ := l
    obtain ⟨t₂, k⟩ := k
    obtain ⟨t₃, n⟩ := n
    obtain ⟨t₄, a⟩ := a
    obtain ⟨t₅, c⟩ := c
    subst hf hl hk hn ha hc
    rfl
  logOf_add l k n a m hl hk hn ha hm := by
    obtain ⟨t₀, l⟩ := l
    obtain ⟨t₁, k⟩ := k
    obtain ⟨t₂, n⟩ := n
    obtain ⟨t₃, a⟩ := a
    obtain ⟨t₄, m⟩ := m
    subst hl hk hn ha hm
    rfl
  logOf_empty := rfl
  flagOf_unset := rfl
  flagOf_set := rfl
  interp_corr k hk := by
    obtain ⟨t, k⟩ := k
    subst hk
    rfl
  ok_val _ _ := rfl
  ok_ctVal _ := rfl
  ok_msgVal _ := rfl
  ok_keyVal _ := rfl
  ok_add _ _ _ _ _ _ _ _ _ _ := rfl
  ok_empty := rfl
  ok_unset := rfl
  ok_set := rfl

/-- The replication parameters of the toy test. -/
def toyAeadNq : AeadCtxtOp → ParamId
  | .enc => 0
  | .dec => 1
  | .corrupt => 2

/-- The replication parameters of the toy test are distinct. -/
theorem toyAeadNq_injective : Function.Injective toyAeadNq := by
  intro a b h
  cases a <;> cases b <;> simp_all [toyAeadNq]

/-- **The typed equivalence at the toy signature**: its bound at a typed adversary is the INT-CTXT
advantage of the reduction. -/
theorem t_toyAead_typed_bound (q : AeadCtxtOp → ℕ)
    (B : OracleAdv (AeadCtxtOp × List (Val toyAeadSig)) (List (Val toyAeadSig)) Bool)
    (hB : OracleAdv.Typed (aeadCtxtArgTy toyAeadSyms) (aeadCtxtResTy toyAeadSyms) B) :
    (aeadNonceCtxtLibTyped toyAeadSyms toyAead_correct toyAeadNq toyAeadNq_injective []).bound
        q B =
      IntCtxt_Advantage (ctxtSEnc toyAead) (aeadCtxtLibRed toyAeadSyms B) :=
  t_aeadNonceCtxtLibTyped_bound toyAeadSyms toyAead_correct toyAeadNq toyAeadNq_injective [] q B hB

end CatCrypt.GameLang.Lib

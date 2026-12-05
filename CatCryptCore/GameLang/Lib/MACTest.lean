/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.MAC
public import CatCryptCore.GameLang.TypedPrims

/-!
# Tests of the MAC equivalences of the library

Instances of the statements of `Lib/MAC.lean`: the realization of the equivalence `macLib`, the
left side as the replication of the one-shot real game, the grade `0` of `corrupt`, its bound at
`suf_cma` (`strong = true`), and the bound of `macLibTyped` at a typed adversary. Two instances of
`MacSyms` at a signature of typed primitives (`PrimSig.toCvSig`) over finite toy types, a
deterministic MAC and a randomized one, show that the laws are satisfiable at typed signatures.

## Main results

* `t_macLib_realizes` — the replications of the sides of `macLib` realize each other with the
  unforgeability advantage of the reduction.
* `t_macLib_lhs` — the left side at a grade is the replication of the one-shot real game.
* `t_macLib_noCorrupt` — at the grade `0` of `corrupt`, no instance of `corrupt`.
* `t_sufCma_bound` — the bound of `macLib` at `strong = true` is the suf-cmva advantage of the
  reduction.
* `t_macLibTyped_bound` — the bound of `macLibTyped` at a typed adversary.
* `toyMacDSyms`, `toyMacRSyms` — `MacSyms` at the signature of typed primitives
  `toyMacPrim.toCvSig` for a deterministic MAC and a randomized one, `t_toyMacD_typed_bound` and
  `t_toyMacR_typed_bound` the bounds of the typed equivalences at them.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.KVAC
open CatCrypt.Crypto.MacCma
open scoped ENNReal

variable {S : CvSig} {M : AlgMac} {strong : Bool}
  [Inhabited M.Msg] [Inhabited M.Tag]

/-- The replications of the two sides of `macLib` realize each other with the unforgeability
advantage of the reduction at the capped adversary. -/
theorem t_macLib_realizes (Y : MacSyms S M strong) (hc : strong = true → M.Correct)
    (nq : MacOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S))
    (q : MacOp → ℕ) (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) :
    (gameTheory _ _).Realizes (((macLib Y hc nq hnq dflt).lhs q).repl ρ dflt)
      (((macLib Y hc nq hnq dflt).rhs q).repl ρ dflt)
      fun B => macCmvaAdvantage M strong (macLibRed Y (B.cap q Prod.fst dflt)) :=
  (macLib Y hc nq hnq dflt).realizes q ρ hρ

/-- The left side of the equivalence at a grade is the replication of the one-shot real game
(a test of the unfolding of `macLib`). -/
theorem t_macLib_lhs (Y : MacSyms S M strong) (hc : strong = true → M.Correct)
    (nq : MacOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S))
    (q : MacOp → ℕ) :
    (macLib Y hc nq hnq dflt).lhs q = (macOneShot Y false).reuse q 0 nq :=
  rfl

/-- At the grade `0` of `corrupt`, the replication has no instance of `corrupt`: the games are
`suf_cma` and its existential variant. -/
theorem t_macLib_noCorrupt (Y : MacSyms S M strong) (hc : strong = true → M.Correct)
    (nq : MacOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S))
    (q : MacOp → ℕ) (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) (hq : q .corrupt = 0)
    (av : AvailMap) (j : ℕ) :
    ((macLib Y hc nq hnq dflt).lhs q).inst? ρ av .corrupt [j] = none :=
  mac_inst?_corrupt Y false q nq ρ ((hρ _).trans hq) av j

/-- At `strong = true` the bound of `macLib` is the suf-cmva advantage of the reduction. -/
theorem t_sufCma_bound (Y : MacSyms S M true) (hc : true = true → M.Correct)
    (nq : MacOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S))
    (q : MacOp → ℕ) (B : OracleAdv (MacOp × List (Val S)) (List (Val S)) Bool) :
    (macLib Y hc nq hnq dflt).bound q B = M.SUFCMVA_Advantage (macLibRed Y B) :=
  rfl

/-- At a typed adversary the bound of `macLibTyped` is the unforgeability advantage of the
reduction. -/
theorem t_macLibTyped_bound (Y : MacSyms S M strong fun v t => v.1 = t)
    (hc : strong = true → M.Correct)
    (nq : MacOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S))
    (q : MacOp → ℕ) (B : OracleAdv (MacOp × List (Val S)) (List (Val S)) Bool)
    (hB : OracleAdv.Typed (macArgTy Y) (macResTy Y) B) :
    (macLibTyped Y hc nq hnq dflt).bound q B = macCmvaAdvantage M strong (macLibRed Y B) :=
  typedBound_of_typed (b := fun _ B => macCmvaAdvantage M strong (macLibRed Y B)) q hB

/-! ## Instances at a signature of typed primitives -/

/-- The type codes of the toy signature. -/
inductive ToyMacTy
  /-- Keys. -/
  | k
  /-- Messages. -/
  | m
  /-- Tags. -/
  | t
  /-- Logs. -/
  | log
  /-- Corruption flags. -/
  | flag
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  /-- Tag coins. -/
  | coins
  deriving DecidableEq

/-- The carriers of the toy signature: keys, messages and coins are bits, tags are pairs of bits. -/
@[reducible] def toyMacCar : ToyMacTy → Type
  | .k => Bool
  | .m => Bool
  | .t => Bool × Bool
  | .log => List (Bool × (Bool × Bool))
  | .flag => Bool
  | .bool => Bool
  | .idx => ℕ
  | .coins => Bool

instance toyMacCar.instDecidableEq (ty : ToyMacTy) : DecidableEq (toyMacCar ty) := by
  cases ty <;> unfold toyMacCar <;> infer_instance

instance toyMacCar.instInhabited (ty : ToyMacTy) : Inhabited (toyMacCar ty) := by
  cases ty <;> unfold toyMacCar <;> infer_instance

/-- The deterministic toy MAC: the tag of `m` under `k` is `(false, k xor m)`. -/
@[reducible] def toyMacD : AlgMac where
  Par := Unit
  KeyCoins := Bool
  Key := Bool
  PK := Unit
  Msg := Bool
  MacCoins := Unit
  Tag := Bool × Bool
  HelpQ := Empty
  keyGen _ c := c
  pk _ _ := ()
  mac _ k m _ := (false, xor k m)
  verify _ k m t := decide (t = (false, xor k m))
  help _ _ q := q.elim

/-- The randomized toy MAC: the tag of `m` under `k` with coins `r` is `(r, k xor m xor r)`. -/
@[reducible] def toyMacR : AlgMac where
  Par := Unit
  KeyCoins := Bool
  Key := Bool
  PK := Unit
  Msg := Bool
  MacCoins := Bool
  Tag := Bool × Bool
  HelpQ := Empty
  keyGen _ c := c
  pk _ _ := ()
  mac _ k m r := (r, xor k (xor m r))
  verify _ k m t := decide (t.2 = xor k (xor m t.1))
  help _ _ q := q.elim

/-- The deterministic toy MAC is correct. -/
theorem toyMacD_correct : toyMacD.Correct := by
  intro _ kc m r
  simp

/-- The randomized toy MAC is correct. -/
theorem toyMacR_correct : toyMacR.Correct := by
  intro _ kc m r
  cases kc <;> cases m <;> cases r <;> rfl

/-- The function symbols of the toy signature. -/
inductive ToyMacFn
  /-- `tag(k, m)`. -/
  | tagD
  /-- `tag(k, m, r)`. -/
  | tagR
  /-- `verify(k, m, t)` of the deterministic MAC. -/
  | verifyD
  /-- `verify(k, m, t)` of the randomized MAC. -/
  | verifyR
  /-- `ccheck(f, l, k, m, t)` of the deterministic MAC. -/
  | ccheckD
  /-- `ccheck(f, l, k, m, t)` of the randomized MAC. -/
  | ccheckR
  /-- `add(l, m, t)`. -/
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

/-- **The toy signature of typed primitives** for the MAC games of `toyMacD` and `toyMacR`. -/
noncomputable def toyMacPrim : PrimSig where
  Ty := ToyMacTy
  Car := toyMacCar
  dist
    | .k => PMF.uniformFintype Bool
    | .coins => PMF.uniformFintype Bool
    | _ => PMF.pure default
  Fn := ToyMacFn
  dom
    | .tagD => [.k, .m]
    | .tagR => [.k, .m, .coins]
    | .verifyD => [.k, .m, .t]
    | .verifyR => [.k, .m, .t]
    | .ccheckD => [.flag, .log, .k, .m, .t]
    | .ccheckR => [.flag, .log, .k, .m, .t]
    | .add => [.log, .m, .t]
    | .empty => []
    | .unset => []
    | .set => []
    | .corr => [.k]
  cod
    | .tagD => .t
    | .tagR => .t
    | .verifyD => .bool
    | .verifyR => .bool
    | .ccheckD => .bool
    | .ccheckR => .bool
    | .add => .log
    | .empty => .log
    | .unset => .flag
    | .set => .flag
    | .corr => .k
  fn
    | .tagD => fun (k m : Bool) => ((false, xor k m) : Bool × Bool)
    | .tagR => fun (k m r : Bool) => ((r, xor k (xor m r)) : Bool × Bool)
    | .verifyD => fun (k m : Bool) (t : Bool × Bool) => decide (t = (false, xor k m))
    | .verifyR => fun (k m : Bool) (t : Bool × Bool) => decide (t.2 = xor k (xor m t.1))
    | .ccheckD => fun (f : Bool) (l : List (Bool × (Bool × Bool))) (k m : Bool)
        (t : Bool × Bool) => macCheckAns toyMacD true true () k (l, f) m t
    | .ccheckR => fun (f : Bool) (l : List (Bool × (Bool × Bool))) (k m : Bool)
        (t : Bool × Bool) => macCheckAns toyMacR false true () k (l, f) m t
    | .add => fun (l : List (Bool × (Bool × Bool))) (m : Bool) (t : Bool × Bool) => (m, t) :: l
    | .empty => ([] : List (Bool × (Bool × Bool)))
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
noncomputable abbrev toyMacSig : CvSig := toyMacPrim.toCvSig

/-- The element of the carrier of `t` held by a value, the default element for a value of
another type. -/
def toyMacGet (ty : ToyMacTy) (v : (u : ToyMacTy) × toyMacCar u) : toyMacCar ty :=
  if h : v.1 = ty then h ▸ v.2 else default

/-- The uniform distribution of the unit type is the point mass. -/
theorem toyMac_uniformUnit : PMF.uniformFintype Unit = PMF.pure () := by
  ext a
  simp [PMF.uniformFintype_apply, PMF.pure_apply]

/-- The keys of the toy MACs are drawn from their setup. -/
theorem toyMac_dist_k :
    (toyMacPrim.dist .k).map (fun v : Bool => (((), v) : Unit × Bool)) = toyMacD.setup := by
  rw [AlgMac.setup]
  change _ = (PMF.uniformFintype Unit).bind _
  rw [toyMac_uniformUnit, PMF.pure_bind]
  rfl

/-- **`MacSyms` for the deterministic toy MAC at the signature of typed primitives**, at the
admission of the values by their types, with `strong = true`. -/
noncomputable def toyMacDSyms : MacSyms toyMacSig toyMacD true fun v ty => v.1 = ty where
  kTy := .k
  mTy := .m
  tTy := .t
  krTy := .k
  logTy := .log
  flagTy := .flag
  coinsTy := none
  kOf v := ((), toyMacGet .k v)
  mOf v := toyMacGet .m v
  tOf v := toyMacGet .t v
  logOf v := toyMacGet .log v
  flagOf v := toyMacGet .flag v
  tagVal t := ⟨.t, t⟩
  keyVal k := ⟨.k, k⟩
  tagFn := .tagD
  verifyFn := .verifyD
  ccheckFn := .ccheckD
  addFn := .add
  emptyFn := .empty
  unsetFn := .unset
  setFn := .set
  corrFn := .corr
  dist_k := toyMac_dist_k
  dist_tag k m hk hm := by
    obtain ⟨t₁, k⟩ := k
    obtain ⟨t₂, m⟩ := m
    subst hk hm
    change PMF.pure _ = _
    rw [toyMac_uniformUnit, PMF.pure_map]
    rfl
  interp_verify k m t hk hm ht := by
    obtain ⟨t₁, k⟩ := k
    obtain ⟨t₂, m⟩ := m
    obtain ⟨t₃, t⟩ := t
    subst hk hm ht
    rfl
  interp_ccheck f l k m t hf hl hk hm ht := by
    obtain ⟨t₀, f⟩ := f
    obtain ⟨t₁, l⟩ := l
    obtain ⟨t₂, k⟩ := k
    obtain ⟨t₃, m⟩ := m
    obtain ⟨t₄, t⟩ := t
    subst hf hl hk hm ht
    rfl
  logOf_add l m t hl hm ht := by
    obtain ⟨t₁, l⟩ := l
    obtain ⟨t₂, m⟩ := m
    obtain ⟨t₃, t⟩ := t
    subst hl hm ht
    rfl
  logOf_empty := rfl
  flagOf_unset := rfl
  flagOf_set := rfl
  interp_corr k hk := by
    obtain ⟨t₁, k⟩ := k
    subst hk
    rfl
  tOf_tagVal _ := rfl
  ok_val _ _ := rfl
  ok_bool _ := rfl
  ok_tagVal _ := rfl
  ok_keyVal _ := rfl
  ok_add _ _ _ _ _ _ := rfl
  ok_empty := rfl
  ok_unset := rfl
  ok_set := rfl

/-- **`MacSyms` for the randomized toy MAC at the signature of typed primitives**, at the
admission of the values by their types, with `strong = false` and tag coins of the type `coins`. -/
noncomputable def toyMacRSyms : MacSyms toyMacSig toyMacR false fun v ty => v.1 = ty where
  kTy := .k
  mTy := .m
  tTy := .t
  krTy := .k
  logTy := .log
  flagTy := .flag
  coinsTy := some .coins
  kOf v := ((), toyMacGet .k v)
  mOf v := toyMacGet .m v
  tOf v := toyMacGet .t v
  logOf v := toyMacGet .log v
  flagOf v := toyMacGet .flag v
  tagVal t := ⟨.t, t⟩
  keyVal k := ⟨.k, k⟩
  tagFn := .tagR
  verifyFn := .verifyR
  ccheckFn := .ccheckR
  addFn := .add
  emptyFn := .empty
  unsetFn := .unset
  setFn := .set
  corrFn := .corr
  dist_k := toyMac_dist_k
  dist_tag k m hk hm := by
    obtain ⟨t₁, k⟩ := k
    obtain ⟨t₂, m⟩ := m
    subst hk hm
    rfl
  interp_verify k m t hk hm ht := by
    obtain ⟨t₁, k⟩ := k
    obtain ⟨t₂, m⟩ := m
    obtain ⟨t₃, t⟩ := t
    subst hk hm ht
    rfl
  interp_ccheck f l k m t hf hl hk hm ht := by
    obtain ⟨t₀, f⟩ := f
    obtain ⟨t₁, l⟩ := l
    obtain ⟨t₂, k⟩ := k
    obtain ⟨t₃, m⟩ := m
    obtain ⟨t₄, t⟩ := t
    subst hf hl hk hm ht
    rfl
  logOf_add l m t hl hm ht := by
    obtain ⟨t₁, l⟩ := l
    obtain ⟨t₂, m⟩ := m
    obtain ⟨t₃, t⟩ := t
    subst hl hm ht
    rfl
  logOf_empty := rfl
  flagOf_unset := rfl
  flagOf_set := rfl
  interp_corr k hk := by
    obtain ⟨t₁, k⟩ := k
    subst hk
    rfl
  tOf_tagVal _ := rfl
  ok_val _ _ := rfl
  ok_bool _ := rfl
  ok_tagVal _ := rfl
  ok_keyVal _ := rfl
  ok_add _ _ _ _ _ _ := rfl
  ok_empty := rfl
  ok_unset := rfl
  ok_set := rfl

/-- The replication parameters of the toy tests. -/
def toyMacNq : MacOp → ParamId
  | .tag => 0
  | .check => 1
  | .corrupt => 2

/-- The replication parameters of the toy tests are distinct. -/
theorem toyMacNq_injective : Function.Injective toyMacNq := by
  intro a b h
  cases a <;> cases b <;> simp_all [toyMacNq]

/-- **The typed equivalence at the deterministic toy MAC**: its bound at a typed adversary is the
unforgeability advantage of the reduction. -/
theorem t_toyMacD_typed_bound (q : MacOp → ℕ)
    (B : OracleAdv (MacOp × List (Val toyMacSig)) (List (Val toyMacSig)) Bool)
    (hB : OracleAdv.Typed (macArgTy toyMacDSyms) (macResTy toyMacDSyms) B) :
    (macLibTyped toyMacDSyms (fun _ => toyMacD_correct) toyMacNq toyMacNq_injective []).bound
        q B =
      macCmvaAdvantage toyMacD true (macLibRed toyMacDSyms B) :=
  t_macLibTyped_bound toyMacDSyms (fun _ => toyMacD_correct) toyMacNq toyMacNq_injective [] q B hB

/-- **The typed equivalence at the randomized toy MAC**: its bound at a typed adversary is the
unforgeability advantage of the reduction. -/
theorem t_toyMacR_typed_bound (q : MacOp → ℕ)
    (B : OracleAdv (MacOp × List (Val toyMacSig)) (List (Val toyMacSig)) Bool)
    (hB : OracleAdv.Typed (macArgTy toyMacRSyms) (macResTy toyMacRSyms) B) :
    (macLibTyped toyMacRSyms (fun _ => toyMacR_correct) toyMacNq toyMacNq_injective []).bound
        q B =
      macCmvaAdvantage toyMacR false (macLibRed toyMacRSyms B) :=
  t_macLibTyped_bound toyMacRSyms (fun _ => toyMacR_correct) toyMacNq toyMacNq_injective [] q B hB

end CatCrypt.GameLang.Lib

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Examples.OVN
public import CatCryptCore.Crypto.FiatShamirROM.LinearRelation
public import CatCryptCore.Crypto.HybridArgument
public import CatCryptCore.Crypto.GeneralForkingLemma
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Tactics.StdCosts
public import CatCryptCore.Tactics.TimeCertTry

/-!
# Open Vote Network with `n` voters: ballot privacy under DDH

The Open Vote Network (Hao, Ryan, Zieliński 2010) with voters `Fin n`, of which the
voters `hon k` for `k : Fin (m + 1)` are honest. Voter `i` holds a secret key `Xᵢ`,
publishes `gᵢ = g^Xᵢ`, and casts the ballot `Mᵢ = Yᵢ^Xᵢ · g^vᵢ` under the
reconstruction key `Yᵢ = ∏_{j<i} gⱼ · (∏_{j>i} gⱼ)⁻¹ = g^(reconExp X i)`.

The adversary sees the honest public keys, then fixes the secret keys of the corrupt
voters, which the game receives in the clear (they stand for the keys an extractor
obtains from the round-one proofs of knowledge, which the game does not model; the
corrupt voters' ballots are computed by the adversary from its own state), and then
sees the honest ballots.

## Main definitions

* `realGame v A` — the honest ballots for the honest votes `v`
* `idealGame t A` — the honest ballots are uniform subject to their product, which is
  `g^t` times the pads of the corrupt reconstruction keys; the votes enter only through
  their sum `t`
* `hybGame j v A` — the first `j` honest ballots are uniform, the last honest ballot
  carries the remaining sum
* `ovnHybRed i v A` — the DDH distinguisher of hybrid step `i`: it embeds `g^a` as the
  public key of honest voter `i` and `g^b` as the public key of the last honest voter

## Main results

* `ovnHyb_step` — hybrid `i` to `i + 1` is bounded by the DDH advantage of
  `ovnHybRed i v A`
* `ovn_nvoter_privacy` — real against ideal at the honest sum, bounded by the sum of
  `m = |H| - 1` DDH advantages
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.OVN.NVoter

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Examples CatCrypt.Examples.OVN
open scoped ENNReal

attribute [local instance] GroupParam.scalarCommRing

/-! ## Reconstruction exponents -/

section Algebra

variable (op : OVNParams) {n : ℕ}

/-- The sign of voter `j` in the reconstruction key of voter `i`: `1` below `i`,
`-1` above `i`, `0` at `i`. -/
def sgn (j i : Fin n) : op.Scalar := if j < i then 1 else if i < j then -1 else 0

/-- The exponent of the reconstruction key `Yᵢ = ∏_{j<i} gⱼ · (∏_{j>i} gⱼ)⁻¹` for the
secret keys `X`. -/
def reconExp (X : Fin n → op.Scalar) (i : Fin n) : op.Scalar :=
  ∑ j ∈ Finset.univ.filter (· < i), X j - ∑ j ∈ Finset.univ.filter (i < ·), X j

theorem sgn_self (i : Fin n) : sgn op i i = 0 := by simp [sgn]

theorem sgn_mul_self_of_ne {i j : Fin n} (h : j ≠ i) : sgn op j i * sgn op j i = 1 := by
  unfold sgn
  rcases lt_trichotomy j i with h' | h' | h'
  · simp [h']
  · exact absurd h' h
  · simp [h', h'.not_gt]

/-- The reconstruction exponent as a signed sum. -/
theorem reconExp_eq_sum (X : Fin n → op.Scalar) (i : Fin n) :
    reconExp op X i = ∑ j, sgn op j i * X j := by
  simp only [reconExp, sgn, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with h | rfl | h
  · simp [h, h.not_gt]
  · simp
  · simp [h, h.not_gt]

/-- A weighted sum of an updated vector. -/
theorem sum_mul_update {ι : Type} [Fintype ι] [DecidableEq ι] (w f : ι → op.Scalar) (i : ι)
    (t : op.Scalar) :
    ∑ k, w k * Function.update f i t k = ∑ k, w k * f k + w i * (t - f i) := by
  have h : ∀ k, w k * Function.update f i t k =
      w k * f k + if k = i then w i * (t - f i) else 0 := by
    intro k
    by_cases hk : k = i
    · subst hk; simp; ring
    · simp [hk]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The reconstruction exponent of an updated key vector. -/
theorem reconExp_update (X : Fin n → op.Scalar) (j : Fin n) (t : op.Scalar) (i : Fin n) :
    reconExp op (Function.update X j t) i = reconExp op X i + sgn op j i * (t - X j) := by
  simp only [reconExp_eq_sum, sum_mul_update]

variable {m : ℕ} (hon : Fin (m + 1) ↪ Fin n)

/-- The key vector of all voters: the honest keys `x` at the honest voters, the corrupt
keys `c` elsewhere. -/
noncomputable def keys (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar) :
    Fin n → op.Scalar :=
  Function.extend hon x c

theorem keys_apply_hon (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (k : Fin (m + 1)) : keys op hon x c (hon k) = x k :=
  hon.injective.extend_apply x c k

theorem keys_update (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar) (k : Fin (m + 1))
    (t : op.Scalar) :
    keys op hon (Function.update x k t) c = Function.update (keys op hon x c) (hon k) t := by
  funext j
  by_cases hj : ∃ a, hon a = j
  · obtain ⟨a, rfl⟩ := hj
    rw [keys_apply_hon]
    by_cases hak : a = k
    · subst hak; simp
    · rw [Function.update_of_ne hak, Function.update_of_ne (hon.injective.ne hak),
        keys_apply_hon]
  · rw [Function.update_of_ne (fun h => hj ⟨k, h.symm⟩)]
    simp only [keys, Function.extend_apply' _ _ _ hj]

theorem keys_split (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar) (j : Fin n) :
    keys op hon x c j = keys op hon x 0 j + keys op hon 0 c j := by
  by_cases hj : ∃ a, hon a = j
  · obtain ⟨a, rfl⟩ := hj
    simp [keys_apply_hon]
  · simp [keys, Function.extend_apply' _ _ _ hj]

theorem sum_mul_keys_zero (w : Fin n → op.Scalar) (x : Fin (m + 1) → op.Scalar) :
    ∑ j, w j * keys op hon x 0 j = ∑ k, w (hon k) * x k := by
  have h1 : ∑ k, w (hon k) * x k = ∑ j ∈ Finset.univ.map hon, w j * keys op hon x 0 j := by
    rw [Finset.sum_map]
    simp [keys_apply_hon]
  rw [h1]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have : ¬ ∃ a, hon a = j := by
    rintro ⟨a, rfl⟩
    exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ a))
  simp [keys, Function.extend_apply' _ _ _ this]

/-- The honest-honest terms of the pads cancel. -/
theorem sum_sgn_antisymm (x : Fin (m + 1) → op.Scalar) :
    ∑ k, (∑ l, sgn op (hon l) (hon k) * x l) * x k = 0 := by
  have hs : ∀ l k, sgn op (hon l) (hon k) =
      (if hon l < hon k then 1 else 0) - (if hon k < hon l then 1 else 0) := by
    intro l k
    unfold sgn
    rcases lt_trichotomy (hon l) (hon k) with h | h | h
    · simp [h, h.not_gt]
    · simp [h]
    · simp [h, h.not_gt]
  simp only [hs, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The pad exponent of the corrupt part of the reconstruction key of honest voter `k`. -/
noncomputable def corrExp (c : Fin n → op.Scalar) (k : Fin (m + 1)) : op.Scalar :=
  reconExp op (keys op hon 0 c) (hon k)

/-- The exponent of the product of the honest pads: the honest-honest terms cancel. -/
noncomputable def corrSum (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar) : op.Scalar :=
  ∑ k, corrExp op hon c k * x k

/-- The honest pads multiply to the pads of the corrupt parts of the reconstruction keys. -/
theorem sum_reconExp_mul (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar) :
    ∑ k, reconExp op (keys op hon x c) (hon k) * x k = corrSum op hon x c := by
  have h : ∀ k, reconExp op (keys op hon x c) (hon k) =
      (∑ l, sgn op (hon l) (hon k) * x l) + corrExp op hon c k := by
    intro k
    simp only [corrExp, reconExp_eq_sum, keys_split op hon x c, mul_add,
      Finset.sum_add_distrib, sum_mul_keys_zero]
  simp only [h, add_mul, Finset.sum_add_distrib, sum_sgn_antisymm, zero_add, corrSum]

end Algebra

/-! ## Games -/

/-- An adversary against `n`-voter OVN with honest voters `Fin (m + 1)`: `choose` sees the
honest public keys and returns a state and the corrupt voters' secret keys (entries at
honest voters are ignored); `guess` sees the honest ballots. -/
structure Adversary (op : OVNParams) (n m : ℕ) where
  /-- The adversary's state between the two rounds. -/
  St : Type
  /-- Round one: the corrupt keys, chosen after the honest public keys. -/
  choose : (Fin (m + 1) → op.G) → SPComp (St × (Fin n → op.Scalar))
  /-- Round two: the guess from the honest ballots. -/
  guess : St → (Fin (m + 1) → op.G) → SPComp Bool

section Games

variable (op : OVNParams) {n m : ℕ} (hon : Fin (m + 1) ↪ Fin n)

/-- The honest ballots `Mₖ = Yₖ^xₖ · g^vₖ` for the honest keys `x`, the corrupt keys `c`
and the honest votes `v`. -/
noncomputable def ballots (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) : Fin (m + 1) → op.G := fun k =>
  encryptVote op (op.exp (reconExp op (keys op hon x c) (hon k))) (x k) (v k)

/-- The honest public keys `g^xₖ`. -/
noncomputable def pks (x : Fin (m + 1) → op.Scalar) : Fin (m + 1) → op.G := fun k =>
  op.exp (x k)

/-- The real game of `n`-voter OVN at the honest votes `v`. -/
noncomputable def realGame (v : Fin (m + 1) → op.Scalar) (A : Adversary op n m) :
    SPComp Bool :=
  SPComp.bind (SPComp.sample (Fin (m + 1) → op.Scalar)) fun x =>
    SPComp.bind (A.choose (pks op x)) fun p =>
      A.guess p.1 (ballots op hon x p.2 v)

/-- The ideal ballots: the first `m` honest ballots are `g^rₗ`, and the last honest ballot
completes the product to `g^(corrSum + t)`, so that the ballots are uniform subject to
their product. -/
noncomputable def idealBallots (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (r : Fin m → op.Scalar) (t : op.Scalar) : Fin (m + 1) → op.G :=
  Fin.snoc (α := fun _ => op.G) (fun l => op.exp (r l))
    (op.exp (corrSum op hon x c + t - ∑ l, r l))

/-- The ideal game at the honest sum `t`: the honest ballots are uniform subject to their
product, so the view depends on the honest votes only through their sum. -/
noncomputable def idealGame (t : op.Scalar) (A : Adversary op n m) : SPComp Bool :=
  SPComp.bind (SPComp.sample (Fin (m + 1) → op.Scalar)) fun x =>
    SPComp.bind (A.choose (pks op x)) fun p =>
      SPComp.bind (SPComp.sample (Fin m → op.Scalar)) fun r =>
        A.guess p.1 (idealBallots op hon x p.2 r t)

/-- The exponent `Yₖ^xₖ · g^vₖ` of the real ballot of honest voter `k`. -/
noncomputable def realExp (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) (k : Fin (m + 1)) : op.Scalar :=
  reconExp op (keys op hon x c) (hon k) * x k + v k

/-- The exponents of the first `m` ballots of hybrid `j`: uniform below `j`, real above. -/
noncomputable def hybPre (j : ℕ) (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) (r : Fin m → op.Scalar) (l : Fin m) : op.Scalar :=
  if l.val < j then r l else realExp op hon x c v l.castSucc

/-- The ballots of hybrid `j`: the last honest ballot completes the product. -/
noncomputable def hybBallots (j : ℕ) (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) (r : Fin m → op.Scalar) : Fin (m + 1) → op.G :=
  Fin.snoc (α := fun _ => op.G) (fun l => op.exp (hybPre op hon j x c v r l))
    (op.exp (corrSum op hon x c + ∑ k, v k - ∑ l, hybPre op hon j x c v r l))

/-- Hybrid `j`: the first `j` honest ballots are uniform. -/
noncomputable def hybGame (j : ℕ) (v : Fin (m + 1) → op.Scalar) (A : Adversary op n m) :
    SPComp Bool :=
  SPComp.bind (SPComp.sample (Fin (m + 1) → op.Scalar)) fun x =>
    SPComp.bind (A.choose (pks op x)) fun p =>
      SPComp.bind (SPComp.sample (Fin m → op.Scalar)) fun r =>
        A.guess p.1 (hybBallots op hon j x p.2 v r)

/-! ## The reduction of hybrid step `i` -/

/-- A coefficient vector `(e₀, eₐ, e_b, e_z)` of a ballot exponent `e₀ + a·eₐ + b·e_b + z·e_z`
over the DDH challenge `(g^a, g^b, g^z)`. -/
abbrev Coef := op.Scalar × op.Scalar × op.Scalar × op.Scalar

/-- The group element `g^e₀ · (g^a)^eₐ · (g^b)^e_b · (g^z)^e_z`, computed from the
challenge. -/
def lin4 (ga gb gz : op.G) (e : Coef op) : op.G :=
  op.groupMul (op.exp e.1)
    (op.groupMul (op.groupExp ga e.2.1) (op.groupMul (op.groupExp gb e.2.2.1)
      (op.groupExp gz e.2.2.2)))

/-- The exponent `e₀ + a·eₐ + b·e_b + z·e_z`. -/
def ev (e : Coef op) (a b z : op.Scalar) : op.Scalar :=
  e.1 + a * e.2.1 + b * e.2.2.1 + z * e.2.2.2

theorem lin4_exp (a b z : op.Scalar) (e : Coef op) :
    lin4 op (op.exp a) (op.exp b) (op.exp z) e = op.exp (ev op e a b z) := by
  simp only [lin4, ev, op.groupExp_exp, ← op.exp_add]
  grind only [GroupParam.scalarMul_eq_mul, GroupParam.scalarAdd_eq_add, GroupParam.exp_inj_iff]

/-- The honest keys with the entries of honest voter `i` and of the last honest voter
set to zero. -/
def zeroAt (i : Fin m) (x : Fin (m + 1) → op.Scalar) : Fin (m + 1) → op.Scalar :=
  Function.update (Function.update x i.castSucc 0) (Fin.last m) 0

/-- The coefficients of the real ballot exponent of honest voter `k` when the key of
honest voter `i` is `a`, the key of the last honest voter is `b`, and the other honest keys
are `x0`; the product `a·b` is the coefficient of `z`. -/
noncomputable def realCoef (i : Fin m) (x0 : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) (k : Fin (m + 1)) : Coef op :=
  let R := reconExp op (keys op hon x0 c) (hon k)
  let s1 := sgn op (hon i.castSucc) (hon k)
  let s2 := sgn op (hon (Fin.last m)) (hon k)
  let d0 : op.Scalar := if k = i.castSucc then 1 else 0
  let dl : op.Scalar := if k = Fin.last m then 1 else 0
  (R * x0 k + v k, x0 k * s1 + d0 * R, x0 k * s2 + dl * R, d0 * s2 + dl * s1)

/-- The coefficients of the first `m` ballots built by the reduction of step `i`. -/
noncomputable def redCoef (i : Fin m) (x0 : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) (r : Fin m → op.Scalar) (l : Fin m) : Coef op :=
  if l.val < i.val then (r l, 0, 0, 0) else realCoef op hon i x0 c v l.castSucc

/-- The coefficients of the last honest ballot built by the reduction of step `i`. -/
noncomputable def lastCoef (i : Fin m) (x0 : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) (r : Fin m → op.Scalar) : Coef op :=
  (corrSum op hon x0 c + ∑ k, v k - ∑ l, (redCoef op hon i x0 c v r l).1,
    corrExp op hon c i.castSucc - ∑ l, (redCoef op hon i x0 c v r l).2.1,
    corrExp op hon c (Fin.last m) - ∑ l, (redCoef op hon i x0 c v r l).2.2.1,
    -∑ l, (redCoef op hon i x0 c v r l).2.2.2)

/-- The honest public keys built by the reduction of step `i`: `g^a` at honest voter `i`,
`g^b` at the last honest voter. -/
noncomputable def redPks (i : Fin m) (ga gb : op.G) (x0 : Fin (m + 1) → op.Scalar) :
    Fin (m + 1) → op.G := fun k =>
  if k = i.castSucc then ga else if k = Fin.last m then gb else op.exp (x0 k)

/-- The honest ballots built by the reduction of step `i` from the challenge. -/
noncomputable def redBallots (i : Fin m) (t : op.G × op.G × op.G)
    (x0 : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar) (v : Fin (m + 1) → op.Scalar)
    (r : Fin m → op.Scalar) : Fin (m + 1) → op.G :=
  Fin.snoc (α := fun _ => op.G) (fun l => lin4 op t.1 t.2.1 t.2.2 (redCoef op hon i x0 c v r l))
    (lin4 op t.1 t.2.1 t.2.2 (lastCoef op hon i x0 c v r))

/-- The DDH distinguisher of hybrid step `i`: on `(g^a, g^b, Z)` it samples the other
honest keys, runs the adversary on the public keys with `g^a` at honest voter `i` and
`g^b` at the last honest voter, and builds the honest ballots of hybrid `i` with `Z` in
place of `g^(a·b)`. -/
noncomputable def ovnHybRed (i : Fin m) (v : Fin (m + 1) → op.Scalar) (A : Adversary op n m)
    (t : op.G × op.G × op.G) : SPComp Bool :=
  SPComp.bind (SPComp.sample (Fin (m + 1) → op.Scalar)) fun x' =>
    SPComp.bind (A.choose (redPks op i t.1 t.2.1 (zeroAt op i x'))) fun p =>
      SPComp.bind (SPComp.sample (Fin m → op.Scalar)) fun r =>
        A.guess p.1 (redBallots op hon i t (zeroAt op i x') p.2 v r)

/-! ## Exponents of the reduction's ballots -/

theorem castSucc_ne_last (i : Fin m) : i.castSucc ≠ Fin.last m := Fin.castSucc_ne_last i

/-- The reconstruction exponent of the honest voter `k` with keys `a` at `i` and `b` at the
last honest voter. -/
theorem reconExp_upd (i : Fin m) (x0 : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (h0 : x0 i.castSucc = 0) (hl : x0 (Fin.last m) = 0) (a b : op.Scalar) (k : Fin (m + 1)) :
    reconExp op (keys op hon (Function.update (Function.update x0 i.castSucc a) (Fin.last m) b)
      c) (hon k) =
      reconExp op (keys op hon x0 c) (hon k) + sgn op (hon i.castSucc) (hon k) * a +
        sgn op (hon (Fin.last m)) (hon k) * b := by
  have hne : hon (Fin.last m) ≠ hon i.castSucc :=
    hon.injective.ne (castSucc_ne_last i).symm
  rw [keys_update, keys_update, reconExp_update, reconExp_update,
    Function.update_of_ne hne, keys_apply_hon, keys_apply_hon, h0, hl]
  ring

/-- The coefficients of the real ballot evaluate to the real ballot exponent at `z = a·b`. -/
theorem realCoef_ev (i : Fin m) (x0 : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) (h0 : x0 i.castSucc = 0) (hl : x0 (Fin.last m) = 0)
    (a b : op.Scalar) (k : Fin (m + 1)) :
    ev op (realCoef op hon i x0 c v k) a b (a * b) =
      realExp op hon (Function.update (Function.update x0 i.castSucc a) (Fin.last m) b) c v k := by
  simp only [realExp, reconExp_upd op hon i x0 c h0 hl, ev, realCoef]
  have hne := castSucc_ne_last i
  by_cases hk0 : k = i.castSucc
  · subst hk0
    simp [hne, sgn_self, h0]
    ring
  · by_cases hkl : k = Fin.last m
    · subst hkl
      simp [hne.symm, sgn_self, hl]
      ring
    · simp [hk0, hkl]
      ring

/-- The coefficient of `z` vanishes away from honest voter `i` and the last honest voter. -/
theorem realCoef_ez (i : Fin m) (x0 : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) (k : Fin (m + 1)) (hk0 : k ≠ i.castSucc)
    (hkl : k ≠ Fin.last m) : (realCoef op hon i x0 c v k).2.2.2 = 0 := by
  simp [realCoef, hk0, hkl]

/-- The coefficient of `z` at honest voter `i`. -/
theorem realCoef_ez_self (i : Fin m) (x0 : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) :
    (realCoef op hon i x0 c v i.castSucc).2.2.2 = sgn op (hon (Fin.last m)) (hon i.castSucc) := by
  simp [realCoef, castSucc_ne_last i]

theorem ev_z (e : Coef op) (a b z w : op.Scalar) :
    ev op e a b z = ev op e a b w + (z - w) * e.2.2.2 := by
  simp only [ev]; ring

theorem ev_lastCoef (i : Fin m) (x0 : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) (r : Fin m → op.Scalar) (a b z : op.Scalar) :
    ev op (lastCoef op hon i x0 c v r) a b z =
      corrSum op hon x0 c + a * corrExp op hon c i.castSucc +
        b * corrExp op hon c (Fin.last m) + ∑ k, v k -
        ∑ l, ev op (redCoef op hon i x0 c v r l) a b z := by
  simp only [ev, lastCoef, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem corrSum_upd (i : Fin m) (x0 : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (h0 : x0 i.castSucc = 0) (hl : x0 (Fin.last m) = 0) (a b : op.Scalar) :
    corrSum op hon (Function.update (Function.update x0 i.castSucc a) (Fin.last m) b) c =
      corrSum op hon x0 c + a * corrExp op hon c i.castSucc +
        b * corrExp op hon c (Fin.last m) := by
  simp only [corrSum, sum_mul_update, Function.update_of_ne (castSucc_ne_last i).symm, h0, hl]
  ring

theorem zeroAt_self (i : Fin m) (x : Fin (m + 1) → op.Scalar) :
    zeroAt op i x i.castSucc = 0 := by
  simp [zeroAt, castSucc_ne_last i]

theorem zeroAt_last (i : Fin m) (x : Fin (m + 1) → op.Scalar) :
    zeroAt op i x (Fin.last m) = 0 := by
  simp [zeroAt]

theorem update_zeroAt (i : Fin m) (x : Fin (m + 1) → op.Scalar) (a b : op.Scalar) :
    Function.update (Function.update (zeroAt op i x) i.castSucc a) (Fin.last m) b =
      Function.update (Function.update x i.castSucc a) (Fin.last m) b := by
  funext k
  simp only [zeroAt, Function.update_apply]
  split_ifs <;> simp_all

theorem redPks_exp (i : Fin m) (x : Fin (m + 1) → op.Scalar) (a b : op.Scalar) :
    redPks op i (op.exp a) (op.exp b) (zeroAt op i x) =
      pks op (Function.update (Function.update x i.castSucc a) (Fin.last m) b) := by
  funext k
  simp only [redPks, pks, zeroAt, Function.update_apply]
  split_ifs <;> simp_all [castSucc_ne_last i, (castSucc_ne_last i).symm]

theorem redCoef_ev_real (i : Fin m) (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) (r : Fin m → op.Scalar) (a b : op.Scalar) (l : Fin m) :
    ev op (redCoef op hon i (zeroAt op i x) c v r l) a b (a * b) =
      hybPre op hon i (Function.update (Function.update x i.castSucc a) (Fin.last m) b)
        c v r l := by
  unfold redCoef hybPre
  split_ifs with h
  · simp [ev]
  · rw [realCoef_ev op hon i _ c v (zeroAt_self op i x) (zeroAt_last op i x), update_zeroAt]

/-- The pad of honest voter `i` in the reduction on an ideal challenge `g^z`. -/
noncomputable def idealPad (i : Fin m) (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) (a b z : op.Scalar) : op.Scalar :=
  realExp op hon (Function.update (Function.update x i.castSucc a) (Fin.last m) b) c v
      i.castSucc + (z - a * b) * sgn op (hon (Fin.last m)) (hon i.castSucc)

theorem redCoef_ev_ideal (i : Fin m) (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) (r : Fin m → op.Scalar) (a b z : op.Scalar) (l : Fin m) :
    ev op (redCoef op hon i (zeroAt op i x) c v r l) a b z =
      hybPre op hon (i + 1) (Function.update (Function.update x i.castSucc a) (Fin.last m) b)
        c v (Function.update r i (idealPad op hon i x c v a b z)) l := by
  rw [ev_z op _ a b z (a * b), redCoef_ev_real]
  unfold redCoef hybPre
  by_cases hli : l.val < i.val
  · have hne : l ≠ i := fun h => by subst h; exact lt_irrefl _ hli
    simp [hli, Nat.lt_succ_of_lt hli, hne]
  · by_cases hl : l = i
    · subst hl
      simp [idealPad, realCoef_ez_self]
    · have hgt : ¬ l.val < i.val + 1 := by
        intro h; apply hl; ext; omega
      have hk0 : l.castSucc ≠ i.castSucc := fun h => hl (Fin.castSucc_injective _ h)
      simp [hli, hgt, realCoef_ez op hon i _ c v _ hk0 (castSucc_ne_last l)]

theorem redBallots_real (i : Fin m) (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) (r : Fin m → op.Scalar) (a b : op.Scalar) :
    redBallots op hon i (op.exp a, op.exp b, op.exp (a * b)) (zeroAt op i x) c v r =
      hybBallots op hon i (Function.update (Function.update x i.castSucc a) (Fin.last m) b)
        c v r := by
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simp only [redBallots, hybBallots, Fin.snoc_last, lin4_exp, ev_lastCoef,
      redCoef_ev_real, ← update_zeroAt op i x a b,
      corrSum_upd op hon i _ c (zeroAt_self op i x) (zeroAt_last op i x)]
  · simp only [redBallots, hybBallots, Fin.snoc_castSucc, lin4_exp, redCoef_ev_real]

theorem redBallots_ideal (i : Fin m) (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) (r : Fin m → op.Scalar) (a b z : op.Scalar) :
    redBallots op hon i (op.exp a, op.exp b, op.exp z) (zeroAt op i x) c v r =
      hybBallots op hon (i + 1) (Function.update (Function.update x i.castSucc a) (Fin.last m) b)
        c v (Function.update r i (idealPad op hon i x c v a b z)) := by
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simp only [redBallots, hybBallots, Fin.snoc_last, lin4_exp, ev_lastCoef,
      redCoef_ev_ideal, ← update_zeroAt op i x a b,
      corrSum_upd op hon i _ c (zeroAt_self op i x) (zeroAt_last op i x)]
  · simp only [redBallots, hybBallots, Fin.snoc_castSucc, lin4_exp, redCoef_ev_ideal]

/-! ## Distribution steps -/

/-- A uniform key vector is a uniform vector with independent uniform entries at honest
voter `i` and at the last honest voter. -/
theorem sample_split (i : Fin m) {β : Type} (K : (Fin (m + 1) → op.Scalar) → SPComp β) :
    SPComp.bind (SPComp.sample (Fin (m + 1) → op.Scalar)) K =
      SPComp.bind (SPComp.sample op.Scalar) fun a =>
        SPComp.bind (SPComp.sample op.Scalar) fun b =>
          SPComp.bind (SPComp.sample (Fin (m + 1) → op.Scalar)) fun x =>
            K (Function.update (Function.update x i.castSucc a) (Fin.last m) b) := by
  rw [← GeneralForkingLemma.sample_update_eq_sample (Fin.last m) K,
    ← GeneralForkingLemma.sample_update_eq_sample i.castSucc]
  bind_swap_nf

/-- An affine map with a unit slope preserves the uniform distribution. -/
theorem sample_affine {β : Type} (C w s : op.Scalar) (hs : s * s = 1)
    (G : op.Scalar → SPComp β) :
    SPComp.bind (SPComp.sample op.Scalar) (fun z => G (C + (z - w) * s)) =
      SPComp.bind (SPComp.sample op.Scalar) G :=
  SPComp.sample_bind_equiv
    { toFun := fun z => C + (z - w) * s
      invFun := fun e => (e - C) * s + w
      left_inv := fun z => by linear_combination (z - w) * hs
      right_inv := fun e => by linear_combination (e - C) * hs } G

/-- The reduction of step `i` on a real DDH challenge plays hybrid `i`. -/
theorem ddh_real_ovnHybRed (i : Fin m) (v : Fin (m + 1) → op.Scalar) (A : Adversary op n m) :
    SPComp.bind (DDH_real op) (ovnHybRed op hon i v A) = hybGame op hon i v A := by
  rw [hybGame, sample_split op i]
  simp only [DDH_real, SPComp.monad_bind_eq, SPComp.bind_assoc,
    SPComp.pure_bind, ovnHybRed, redPks_exp, GroupParam.scalarMul_eq_mul, redBallots_real]

/-- The reduction of step `i` on an ideal DDH challenge plays hybrid `i + 1`. -/
theorem ddh_ideal_ovnHybRed (i : Fin m) (v : Fin (m + 1) → op.Scalar) (A : Adversary op n m) :
    SPComp.bind (DDH_ideal op) (ovnHybRed op hon i v A) = hybGame op hon (i + 1) v A := by
  rw [hybGame, sample_split op i]
  simp only [DDH_ideal, SPComp.monad_bind_eq, SPComp.bind_assoc,
    SPComp.pure_bind, ovnHybRed, redPks_exp, redBallots_ideal]
  congr 1; funext a; congr 1; funext b
  rw [SPComp.isPure_bind_comm _ _ _ (SPComp.sample_isPure _) (SPComp.sample_isPure _)]
  congr 1; funext x
  rw [SPComp.isPure_bind_comm_left _ _ _ (SPComp.sample_isPure _)]
  congr 1; funext p
  rw [SPComp.isPure_bind_comm _ _ _ (SPComp.sample_isPure _) (SPComp.sample_isPure _)]
  conv_rhs => rw [← GeneralForkingLemma.sample_update_eq_sample i]
  congr 1; funext r
  simp only [idealPad]
  have hs : sgn op (hon (Fin.last m)) (hon i.castSucc) *
      sgn op (hon (Fin.last m)) (hon i.castSucc) = 1 :=
    sgn_mul_self_of_ne op (hon.injective.ne (castSucc_ne_last i).symm)
  exact sample_affine op _ _ _ hs
    (fun e => A.guess p.1 (hybBallots op hon (i + 1)
      (Function.update (Function.update x i.castSucc a) (Fin.last m) b) p.2 v
      (Function.update r i e)))

/-! ## The hybrid argument -/

theorem ballots_eq (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) (k : Fin (m + 1)) :
    ballots op hon x c v k = op.exp (realExp op hon x c v k) := by
  simp only [ballots, encryptVote, realExp, op.groupExp_exp, ← op.exp_add]
  rfl

/-- The last real ballot completes the product of the honest ballots. -/
theorem realExp_last (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) :
    corrSum op hon x c + ∑ k, v k - ∑ l : Fin m, realExp op hon x c v l.castSucc =
      realExp op hon x c v (Fin.last m) := by
  have h : ∑ k, realExp op hon x c v k = corrSum op hon x c + ∑ k, v k := by
    simp only [realExp, Finset.sum_add_distrib, sum_reconExp_mul]
  rw [← h, Fin.sum_univ_castSucc]
  ring

theorem hybBallots_zero (x : Fin (m + 1) → op.Scalar) (c : Fin n → op.Scalar)
    (v : Fin (m + 1) → op.Scalar) (r : Fin m → op.Scalar) :
    hybBallots op hon 0 x c v r = ballots op hon x c v := by
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simp [hybBallots, hybPre, ballots_eq, realExp_last]
  · simp [hybBallots, hybPre, ballots_eq]

/-- The real game is hybrid `0`. -/
theorem realGame_eq_hybGame (v : Fin (m + 1) → op.Scalar) (A : Adversary op n m) :
    realGame op hon v A = hybGame op hon 0 v A := by
  simp only [realGame, hybGame, hybBallots_zero, CatCrypt.Relational.dead_sample]

/-- The ideal game at the honest sum is hybrid `m`. -/
theorem idealGame_eq_hybGame (v : Fin (m + 1) → op.Scalar) (A : Adversary op n m) :
    idealGame op hon (∑ k, v k) A = hybGame op hon m v A := by
  have h : ∀ x c r, hybBallots op hon m x c v r = idealBallots op hon x c r (∑ k, v k) := by
    intro x c r
    have hp : hybPre op hon m x c v r = r := by
      funext l
      simp [hybPre, l.isLt]
    rw [hybBallots, hp, idealBallots]
  simp only [idealGame, hybGame, h]

/-- **One hybrid step**: hybrid `i` against hybrid `i + 1` is the DDH advantage of
`ovnHybRed i v A`. -/
theorem ovnHyb_step (i : Fin m) (v : Fin (m + 1) → op.Scalar) (A : Adversary op n m) :
    Advantage (hybGame op hon i v A) (hybGame op hon (i + 1) v A) ≤
      DDH_Adv op (ovnHybRed op hon i v A) := by
  rw [DDH_Adv, ddh_real_ovnHybRed, ddh_ideal_ovnHybRed]

/-- **Ballot privacy of `n`-voter OVN under DDH.** For every adversary `A` and honest votes
`v`, the real game against the ideal game at the honest sum `∑ₖ vₖ` is bounded by the
DDH advantages of the `m = |H| - 1` explicit reductions `ovnHybRed i v A`. -/
theorem ovn_nvoter_privacy (v : Fin (m + 1) → op.Scalar) (A : Adversary op n m) :
    Advantage (realGame op hon v A) (idealGame op hon (∑ k, v k) A) ≤
      ∑ i : Fin m, DDH_Adv op (ovnHybRed op hon i v A) := by
  rw [realGame_eq_hybGame, idealGame_eq_hybGame]
  calc Advantage (hybGame op hon 0 v A) (hybGame op hon m v A)
      ≤ ∑ i ∈ Finset.range m, Advantage (hybGame op hon i v A) (hybGame op hon (i + 1) v A) :=
        HybridArgument.advantage_hybrid_dep_bool (fun j => hybGame op hon j v A) m
    _ = ∑ i : Fin m, Advantage (hybGame op hon i v A) (hybGame op hon (i + 1) v A) :=
        (Fin.sum_univ_eq_sum_range
          (fun j => Advantage (hybGame op hon j v A) (hybGame op hon (j + 1) v A)) m).symm
    _ ≤ ∑ i : Fin m, DDH_Adv op (ovnHybRed op hon i v A) :=
        Finset.sum_le_sum fun i _ => ovnHyb_step op hon i v A

end Games

/-! ## The honest set as a finset -/

/-- The voters of a nonempty set `H`, in increasing order. -/
noncomputable def honOf {n : ℕ} (H : Finset (Fin n)) (hH : H.Nonempty) :
    Fin (H.card - 1 + 1) ↪ Fin n :=
  (H.orderEmbOfFin (by have := hH.card_pos; omega)).toEmbedding

/-- **Ballot privacy of `n`-voter OVN for an honest set `H`**: the bound of
`ovn_nvoter_privacy` is a sum of `|H| - 1` DDH advantages. -/
theorem ovn_nvoter_privacy_finset (op : OVNParams) {n : ℕ} (H : Finset (Fin n))
    (hH : H.Nonempty) (v : Fin (H.card - 1 + 1) → op.Scalar)
    (A : Adversary op n (H.card - 1)) :
    Advantage (realGame op (honOf H hH) v A) (idealGame op (honOf H hH) (∑ k, v k) A) ≤
      ∑ i : Fin (H.card - 1), DDH_Adv op (ovnHybRed op (honOf H hH) i v A) :=
  ovn_nvoter_privacy op (honOf H hH) v A

time_cert_try derive_reduction ovnHybRed

end CatCrypt.Crypto.OVN.NVoter

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.HashLock
public import CatCryptCore.Squirrel.PRFPairs

/-!
# Unlinkability of Hash Lock in Squirrel's logic

The real side of hash-lock.sp, in which the tag session `T(i, j)` hashes under `key(i)`, and the
ideal side, in which it hashes under `key'(i, j)`, are equivalent. The proof is a composition by
`Realizes.trans` and `UCCoupling.realizes_symm`:

1. `hl_equiv_rw` on each side replaces the reader's test by the name-only test
   `exists (i, l), fst(x) = nT[i, l] ∧ snd(x) = h(⟨nR[j], nT[i, l]⟩, key)`.
2. `prf_pairs` takes every hash of the rewritten real side, `h(⟨u, nT[i, l]⟩, key(i))`, under the
   key `key'(i, l)` (`spot`, `hlRw_split`). The hashes at the point `(i, l)` have different first
   components (the input of the tag and the reader nonces `nR[j]`), and the rule keeps their
   equalities.

## Main results

* `spot` — the hash points `(κ (i, l), (i, l))` of Hash Lock with the key map `κ`, with the new
  key index `key'(i, l)`.
* `hlRw_pairPos`, `hlRw_split` — the keys of the rewritten protocol occur only at its hash
  points, and its split is the rewritten ideal side.
* `hlRw_real_equiv_ideal` — the rewritten sides are equivalent with bound the PRF advantages of
  `prfRed` on both sides plus `k · m · (m - 1) / |V|`.
* `hashLock_unlinkable` — the real and the ideal side are equivalent with bound the PRF
  advantages of four explicit reductions plus `2 · t · k · m / |R| + k · m · (m - 1) / |V|`.
* `hashLock_unlinkable_adaptive`, `hashLock_unlinkable_unit`, `hashLock_unlinkable_constHash` —
  the statement against an environment that chooses the identity of a tag after seeing an
  output, with a one-point range of the hash, where the PRF advantages are `0`, and at the keyed
  hash `H v x = v`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.HashLock

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.PRPPRF CatCrypt.NonUniform
open scoped ENNReal

variable {k m : ℕ} {V R : Type} [Fintype V] [Nonempty V]

variable (H : V → Msg (hNames k m V) R → R)

/-- The hash points of Hash Lock with the key map `κ`: `(κ (i, l), (i, l))`, each taken under
the key `key'(i, l)` after the split. -/
noncomputable abbrev spot (κ : Fin k × Fin m → KIdx k m) :
    PairSpot (hNames k m V) (hFun k m V R H) where
  k := HSym.key
  n := HSym.tnonce
  h₀ := ()
  ρ := fun p => .inr p.2
  S := Finset.univ.image fun il => (κ il, il)

/-- The new key index is injective on the hash points. -/
theorem spot_injOn (κ : Fin k × Fin m → KIdx k m) :
    Set.InjOn (spot H κ).ρ (spot H κ).S := by
  intro p hp q hq h
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp hq
  obtain ⟨il, rfl⟩ := hp
  obtain ⟨il', rfl⟩ := hq
  simp only [Sum.inr.injEq] at h
  rw [h]

/-- The keys of the rewritten protocol occur only at its hash points. -/
theorem hlRw_pairPos (κ : Fin k × Fin m → KIdx k m) : (hlRw H κ).PairPos (spot H κ) := by
  have hm : ∀ j il, (matchT H κ j il).PairPos (spot H κ) = true := fun j il => by
    simp [matchT, STm.PairPos, STm.keyIdx, STm.nonceIdx]
  intro a i
  cases a
  · simp [hlRw, STm.PairPos, STm.keyIdx, STm.nonceIdx]
  · simp [hlRw, STm.PairPos]
  · refine ⟨?_, rfl⟩
    simp only [hlRw, proto_cond_accept]
    exact STm.pairPos_anyOf _ _ _ fun il _ => hm i il
  · exact ⟨by simp [hlRw, STm.PairPos, STm.pairPos_anyOf _ _ _ fun il _ => hm i il], rfl⟩

/-- The split of the rewritten protocol is the rewritten ideal side, whatever the key map. -/
theorem hlRw_split (κ : Fin k × Fin m → KIdx k m) :
    (hlRw H κ).split (spot H κ) = hlRw H idealKey := by
  rw [show hlRw H idealKey =
    ⟨(hlRw H idealKey).cond, (hlRw H idealKey).out, (hlRw H idealKey).dep⟩ from rfl]
  simp only [SqProto.split, SqProto.mk.injEq]
  refine ⟨?_, ?_, rfl⟩ <;> funext a i <;> cases a <;>
    simp [hlRw, STm.split, STm.split_anyOf, matchT, STm.keyIdx, STm.nonceIdx, idealKey] <;> rfl

/-- The real side has `k · m · (m - 1)` ordered pairs of hash points with the same key and
different nonces. -/
theorem collCard_real : (spot H realKey).collCard = k * (m * m - m) := by
  let φ : Fin k × (Fin m × Fin m) →
      (KIdx k m × (Fin k × Fin m)) × (KIdx k m × (Fin k × Fin m)) :=
    fun x => ((.inl x.1, (x.1, x.2.1)), (.inl x.1, (x.1, x.2.2)))
  have hφ : Function.Injective φ := by
    intro x y h
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at h
    grind
  have hP : (spot H realKey).collPairs =
      (Finset.univ ×ˢ (Finset.univ : Finset (Fin m)).offDiag).image φ := by
    ext ⟨⟨x, i, j⟩, ⟨x', i', j'⟩⟩
    simp [PairSpot.collPairs, realKey, φ]
    grind
  rw [PairSpot.collCard, hP]
  exact (Finset.card_image_of_injective _ hφ).trans (by simp [Finset.offDiag_card])

variable [Fintype R] [Nonempty R]

open Classical in
/-- **The rewritten sides of Hash Lock.** The rewritten real and ideal sides are equivalent with
bound the PRF advantages of `prfRed` on both sides plus `k · m · (m - 1) / |V|`, the nonce
collisions of one identity. -/
theorem hlRw_real_equiv_ideal :
    Indist (hlRw H realKey).sys (hlRw H idealKey).sys fun _ Z =>
      PRF_q_Advantage (G H) (prfRed (hlRw H realKey) HSym.key Msg.dat Z) +
        ((k * (m * m - m) : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ +
        PRF_q_Advantage (G H) (prfRed (hlRw H idealKey) HSym.key Msg.dat Z) := by
  have h := prf_pairs (hlRw H realKey) (spot H realKey) (hlRw_pairPos H realKey)
    (spot_injOn H realKey) Msg.dat (G H) (fun _ _ _ => by simp [nameValOf, G])
  rw [hlRw_split, collCard_real] at h
  exact h

open Classical in
/-- **Unlinkability of Hash Lock.** The real side of hash-lock.sp, with one key per identity,
and the ideal side, with one key per session, are equivalent with bound, at the environment `Z`
of `t` activations, the PRF advantages of `H` against four explicit reductions (the check
adversary of `euf` and `prfRed` on each side) plus `2 · t · k · m / |R|`, the guessing term of
the reader's tests, plus `k · m · (m - 1) / |V|`, the nonce collisions of one identity. -/
theorem hashLock_unlinkable :
    Indist (hlReal H).sys (hlIdeal H).sys fun _ Z =>
      PRF_q_Advantage (G H)
          (EUFCheck.prfAdv Msg.dat ((hlReal H).eufAdv HSym.key Msg.dat Z)) +
        PRF_q_Advantage (G H) (prfRed (hlRw H realKey) HSym.key Msg.dat Z) +
        PRF_q_Advantage (G H)
          (EUFCheck.prfAdv Msg.dat ((hlIdeal H).eufAdv HSym.key Msg.dat Z)) +
        PRF_q_Advantage (G H) (prfRed (hlRw H idealKey) HSym.key Msg.dat Z) +
        2 * (((Z.input.rounds * (k * m) : ℕ) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹) +
        ((k * (m * m - m) : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  have h := ((hl_equiv_rw H realKey).trans (hlRw_real_equiv_ideal H)).trans
    (UCCoupling.realizes_symm (hl_equiv_rw H idealKey))
  intro ζ Z
  refine (h ζ Z).trans (le_of_eq ?_)
  ring

/-! ## Tests -/

open Classical in
/-- An environment with two identities that chooses the identity of its second tag session after
seeing the output of the first: identity `0` first, then identity `1` when the first output is
not empty. -/
noncomputable def adaptiveEnv (H : V → Msg (hNames 2 2 V) R → R) :
    Env (Strat (SqMsg (hFun 2 2 V R H)) (SqEv (hFun 2 2 V R H) (hlActs 2 2))
      (SqOut (hFun 2 2 V R H))) (SqMsg (hFun 2 2 V R H)) where
  input :=
    { rounds := 2
      init := .empty
      next z := SPComp.pure (z, ⟨HLAct.tag, (if z = .empty then 0 else 1, 0), .empty⟩)
      obs _ o := SPComp.pure o.2
      next_noFail _ := SPComp.pure_noFail _
      obs_noFail _ _ := SPComp.pure_noFail _ }
  heap := Heap.empty
  dist z := SPComp.pure (decide (z = .empty))

open Classical in
/-- **Adaptive identities (risk 1).** Against the environment that chooses the identity of a tag
after seeing an earlier output, the bound is the sum of the four PRF advantages, each with
coefficient `1`, plus the guessing and collision terms: no factor for guessing an identity. -/
theorem hashLock_unlinkable_adaptive (H : V → Msg (hNames 2 2 V) R → R) :
    Env.gap (view (hlReal H).sys) (view (hlIdeal H).sys) (adaptiveEnv H) ≤
      PRF_q_Advantage (G H)
          (EUFCheck.prfAdv Msg.dat ((hlReal H).eufAdv HSym.key Msg.dat (adaptiveEnv H))) +
        PRF_q_Advantage (G H) (prfRed (hlRw H realKey) HSym.key Msg.dat (adaptiveEnv H)) +
        PRF_q_Advantage (G H)
          (EUFCheck.prfAdv Msg.dat ((hlIdeal H).eufAdv HSym.key Msg.dat (adaptiveEnv H))) +
        PRF_q_Advantage (G H) (prfRed (hlRw H idealKey) HSym.key Msg.dat (adaptiveEnv H)) +
        2 * (((2 * (2 * 2) : ℕ) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹) +
        ((2 * (2 * 2 - 2) : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ :=
  hashLock_unlinkable H _ (adaptiveEnv H)

open Classical in
/-- **Falsification gate, perfect family (risk 8).** With a one-point range of the hash, every
keyed function is a random function, the four PRF advantages are `0`, and the bound is the
guessing term `2 · t · k · m` over `|R| = 1` plus the collision term. -/
theorem hashLock_unlinkable_unit (H : V → Msg (hNames k m V) Unit → Unit) :
    Indist (hlReal H).sys (hlIdeal H).sys fun _ Z =>
      2 * ((Z.input.rounds * (k * m) : ℕ) : ℝ≥0∞) +
        ((k * (m * m - m) : ℕ) : ℝ≥0∞) * (Fintype.card V : ℝ≥0∞)⁻¹ := by
  intro ζ Z
  refine (hashLock_unlinkable H ζ Z).trans (le_of_eq ?_)
  simp [prfAdvantage_unit]

open Classical in
/-- **Falsification gate, a concrete keyed hash (risk 8).** Hash Lock with one identity, two
sessions, Boolean names and the hash `H v x = v`, which ignores the message, so that the two
sessions of the real side output the same hash: the statement holds with the PRF advantages of
`G s (x, msg) = s x`, which a distinguisher tells from a random function with two queries at one
key, and with the collision term `2 / 2`. -/
theorem hashLock_unlinkable_constHash :
    Indist (hlReal (k := 1) (m := 2) (V := Bool) (R := Bool) fun v _ => v).sys
      (hlIdeal fun v _ => v).sys fun _ Z =>
      PRF_q_Advantage (G fun v _ => v)
          (EUFCheck.prfAdv Msg.dat
            ((hlReal (k := 1) (m := 2) (V := Bool) (R := Bool) fun v _ => v).eufAdv
              HSym.key Msg.dat Z)) +
        PRF_q_Advantage (G fun v _ => v)
          (prfRed (hlRw (fun v _ => v) realKey) HSym.key Msg.dat Z) +
        PRF_q_Advantage (G fun v _ => v)
          (EUFCheck.prfAdv Msg.dat ((hlIdeal fun v _ => v).eufAdv HSym.key Msg.dat Z)) +
        PRF_q_Advantage (G fun v _ => v)
          (prfRed (hlRw (fun v _ => v) idealKey) HSym.key Msg.dat Z) +
        2 * (((Z.input.rounds * (1 * 2) : ℕ) : ℝ≥0∞) * (Fintype.card Bool : ℝ≥0∞)⁻¹) +
        ((1 * (2 * 2 - 2) : ℕ) : ℝ≥0∞) * (Fintype.card Bool : ℝ≥0∞)⁻¹ :=
  hashLock_unlinkable _

end CatCrypt.Crypto.SquirrelLogic.Examples.HashLock

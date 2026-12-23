/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.ExpandTable
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_1_9

/-!
# Tests of `expandTable` on the HPKE Base trace

The pass `expandTable` of CryptoVerif's `expand get, insert` on the games of the HPKE Base trace
at the closed instance, evaluated by the kernel.

## Main results

* `hpkeCvExpand_run`: the expansion of the table `E` in game 1 is game 2.
* `hpkeCvExpand_refuse`: the expansion is refused when the arrays of the insert site are one
  fewer than the entries of the table.
* `hpkeCvTblLaws`: the laws of the symbols of the expansion at the closed instance, with which
  `expandTable_sound` applies to the expansion from game 1 to game 2.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase

open CatCrypt.GameLang

/-- The equality tests, conjunction and truth constant of the HPKE Base signature. -/
def hpkeCvTblSyms : TblSyms (hpkeCvSig hpkeCvPrims₀) where
  eqs := [(.pkey_t, .eq_pkey_t), (.kemciph_t, .eq_kemciph_t), (.bitstring, .eq_bitstring)]
  andF := .band
  trueC := .app .ctrue []

/-- **`expand get, insert` of the table `E` from game 1 to game 2 of the HPKE Base trace**, with
the arrays `45` to `49` at the insert site and the index variables `43` and `44` at the `get`,
evaluated by the kernel at the closed instance. -/
theorem hpkeCvExpand_run :
    expandTable HpkeCvTbl.E hpkeCvTblSyms [[45, 46, 47, 48, 49]] [[43, 44]]
      (hpkeCvG₁ hpkeCvPrims₀ 0 0 0) = some (hpkeCvG₂ hpkeCvPrims₀ 0 0 0) := by
  decide +kernel

/-- **The expansion is refused with four arrays at the insert site**: the entries of `E` have five
components. -/
theorem hpkeCvExpand_refuse :
    expandTable HpkeCvTbl.E hpkeCvTblSyms [[45, 46, 47, 48]] [[43, 44]]
      (hpkeCvG₁ hpkeCvPrims₀ 0 0 0) = none := by
  decide +kernel

/-- The element read off a value at a type is an element `x` other than the default exactly when
the value is `x` at that type. -/
theorem PrimSig.getD_get?_eq_iff (P : PrimSig) {t : P.Ty} {d x : P.Car t} (hx : x ≠ d)
    (v : (t : P.Ty) × P.Car t) : (P.get? t v).getD d = x ↔ v = ⟨t, x⟩ := by
  obtain ⟨t', a⟩ := v
  by_cases h : t' = t
  · subst h
    simp
  · simp only [PrimSig.get?, h, dite_false, Option.getD_none, Sigma.mk.injEq, false_and,
      iff_false]
    exact Ne.symm hx

/-- **The laws of the symbols of the HPKE Base signature** at the closed instance: the carriers of
`pkey_t`, `kemciph_t` and `bitstring` are `Unit`, and the conjunction and the constant `true` are
those of `Bool`. -/
theorem hpkeCvTblLaws : hpkeCvTblSyms.Laws where
  eq_iff t f h a b ha hb := by
    obtain ⟨ta, va⟩ := a
    obtain ⟨tb, vb⟩ := b
    simp only [hpkeCvTblSyms, List.mem_cons, List.not_mem_nil, or_false] at h
    dsimp only at ha hb
    subst ha hb
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases va <;> cases vb <;>
      exact iff_of_true rfl rfl
  and_iff a b := by
    have hI := PrimSig.toCvSigTot_interp₂ (hpkeCvPrim hpkeCvPrims₀) HpkeCvFn.band
      HpkeCvTy.bool HpkeCvTy.bool (fun x y : Bool => x && y) rfl HEq.rfl a b
    rw [show (hpkeCvSig hpkeCvPrims₀).interp hpkeCvTblSyms.andF [a, b] = _ from hI]
    have hne : (true : (hpkeCvPrim hpkeCvPrims₀).Car HpkeCvTy.bool) ≠ default := by decide
    have ha := PrimSig.getD_get?_eq_iff (hpkeCvPrim hpkeCvPrims₀) (t := HpkeCvTy.bool) hne a
    have hb := PrimSig.getD_get?_eq_iff (hpkeCvPrim hpkeCvPrims₀) (t := HpkeCvTy.bool) hne b
    change (⟨HpkeCvTy.bool, _⟩ : Val (hpkeCvSig hpkeCvPrims₀)) = ⟨HpkeCvTy.bool, true⟩ ↔
      a = ⟨HpkeCvTy.bool, true⟩ ∧ b = ⟨HpkeCvTy.bool, true⟩
    refine (Iff.intro (fun h => eq_of_heq (Sigma.mk.inj h).2) (fun h => by rw [h])).trans ?_
    exact (Bool.and_eq_true _ _).to_iff.trans (and_congr ha hb)
  true_eval _ := rfl

/-- `expandTable_sound` at the expansion of the table `E` from game 1 to game 2. -/
example (ρ : ParamVal) (enc : ExportEnc (hpkeCvSig hpkeCvPrims₀) _)
    (henc : enc.ArgsSized (hpkeCvG₁ hpkeCvPrims₀ 0 0 0))
    (hencT : enc.ArgsTyped (hpkeCvG₁ hpkeCvPrims₀ 0 0 0)) (hpf : enc.IdxPrefixFree) :
    CatCrypt.Crypto.UCTransparent.Realizes ((hpkeCvG₁ hpkeCvPrims₀ 0 0 0).game ρ enc).sys
      ((hpkeCvG₂ hpkeCvPrims₀ 0 0 0).game ρ enc).sys fun _ _ => 0 :=
  expandTable_sound ρ enc (hpkeCvPrim hpkeCvPrims₀).toCvSigTot_typed hpkeCvTblLaws henc hencT
    hpf hpkeCvExpand_run

end CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase

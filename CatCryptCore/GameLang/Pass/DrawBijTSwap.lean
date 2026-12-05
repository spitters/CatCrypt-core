/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.DrawBij
public import CatCryptCore.Quantum.QROM.TTransformQROM

/-!
# The change of variables of the T transform in a draw

The instance of the pass `drawBij` at the change of variables `(r, G) ↦ (G m*, G[m* ↦ r])` of the
T transform (`CatCrypt.Quantum.QROM.swapAt`, used by `tOwAdvantage'_eq`). It is a uniform draw of
a coin and a table at a type whose carrier is equivalent to `R × (Fin m → Fin n)`, with the point
`m*` reprogrammed.

## Main definitions

* `tSwapPerm` — the change of variables of the T transform on a joint carrier.

## Main results

* `tSwapPerm_map_uniform`, `drawBij_tSwap_sound` — the instance at the T transform.

Search words: GameLang, change of variables, bijection, uniform draw, T transform, reprogramming,
swapAt.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.GameLang

open CatCrypt.Prob CatCrypt.Crypto CatCrypt.Quantum
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCMonad.CPCompUC
open scoped ENNReal ComplexOrder

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## The change of variables of the T transform -/

section TTransform

open CatCrypt.Quantum.QROM (swapAt)

variable {m n : ℕ} {R : Type} (eR : R ≃ Fin n) (xs : Fin m)
  {t : S.Ty} (c : S.Car t ≃ R × (Fin m → Fin n))

/-- **The change of variables of the T transform** on a carrier equivalent to coins and tables:
`(r, G) ↦ (G m*, G[m* ↦ r])` at the point `m* = xs`, through the equivalence `c`. -/
def tSwapPerm : Equiv.Perm (S.Car t) :=
  c.trans ((swapAt eR xs).trans c.symm)

/-- The change of variables of the T transform keeps the uniform distribution. -/
theorem tSwapPerm_map_uniform [Fintype (S.Car t)] [Nonempty (S.Car t)] :
    (PMF.uniformFintype (S.Car t)).map (tSwapPerm eR xs c) = PMF.uniformFintype (S.Car t) :=
  PMF.uniformFintype_map_equiv _

variable (ρ : ParamVal) (enc : ExportEnc S I) {x : Var} {f : S.Fn}

/-- **The change of variables of the T transform in GameLang.** For a draw `x` of a coin and a
table at a type `t` drawn uniformly, the game with `f(x[ĩ])` substituted for the reads of `x`,
where `f` reprograms the table at `m*` to the coin and returns the old value at `m*` as the coin,
realizes the game at distance `0`. -/
theorem drawBij_tSwap_sound [Fintype (S.Car t)] [Nonempty (S.Car t)]
    (hdist : S.dist t = PMF.uniformFintype (S.Car t))
    (hf : ∀ v, S.interp f [v] = permVal t (tSwapPerm eR xs c) v)
    (hd : permVal t (tSwapPerm eR xs c) S.dfltVal = S.dfltVal)
    {G G' : Game S I} (h : drawBij x t f G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 :=
  drawBij_sound ρ enc (by rw [hdist]; exact tSwapPerm_map_uniform eR xs c) hf hd h

end TTransform

end CatCrypt.GameLang

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Early

/-!
# The keyed game of a game

The keyed game of a game has as key the values of the draws of its first activation, typed: a
typed key of the draws `xs` (`TKey S xs`) is the dependent product of the carriers of their
types, one component per draw, and it is drawn from the product of the default distributions
(`tkeyDist`). The map `TKey.toList` to the value lists of the early-sampling fragment sends
`tkeyDist` to `initDist`, and has the left inverse `TKey.ofList`.

The keyed game `Pkg.keyedGame` answers with the key `k` as the oracle `Pkg.keyedOracle` with the
initial draws fixed to `k.toList`. The game realizes the system of its keyed game over the
forwarding protocol at distance 0, both ways (`Pkg.game_keyed`).

Each draw of a typed key is the view of a lawful lens (`TKey.lens`): reading a written value
gives it back, writing the value read changes nothing, the second write wins, and a write at one
draw leaves the others.

## Main results

* `TKey`, `TKey.toList`, `TKey.ofList`, `tkeyDist` — typed keys, their value lists, and their
  distribution.
* `tkeyDist_map_toList` — the value lists of a typed key drawn from `tkeyDist` are drawn from
  `initDist`.
* `KeyLens`, `TKey.lens`, `TKey.get_set_ne` — lawful lenses, and the lens of a typed key onto a
  draw.
* `Pkg.keyedGame` — the keyed game of a game.
* `Pkg.game_keyed` — **the game realizes the system of its keyed game over the forwarding
  protocol at distance 0, both ways**: the weld to the `KeyedGame` form consumed by
  `Realizes.ofOracleGame`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete CatCrypt.Core CatCrypt.Prob
open scoped ENNReal

variable {S : CvSig} {I : CvIface}

/-! ## Typed keys -/

/-- **Typed keys.** A typed key of the draws `xs` is the dependent product of the carriers of
their types: one component per draw, in order. -/
def TKey (S : CvSig) : List (Var × S.Ty) → Type
  | [] => Unit
  | xt :: xs => S.Car xt.2 × TKey S xs

/-- Decidable equality of typed keys, componentwise. -/
def TKey.decEq : (xs : List (Var × S.Ty)) → DecidableEq (TKey S xs)
  | [] => inferInstanceAs (DecidableEq Unit)
  | xt :: xs =>
    haveI := TKey.decEq xs
    inferInstanceAs (DecidableEq (S.Car xt.2 × TKey S xs))

instance (xs : List (Var × S.Ty)) : DecidableEq (TKey S xs) := TKey.decEq xs

/-- The default typed key: the default value at every draw. -/
def TKey.default : (xs : List (Var × S.Ty)) → TKey S xs
  | [] => ()
  | xt :: xs => ((Inhabited.default : S.Car xt.2), TKey.default xs)

instance (xs : List (Var × S.Ty)) : Inhabited (TKey S xs) := ⟨TKey.default xs⟩

/-- The list of the dynamically typed values of a typed key. -/
def TKey.toList : {xs : List (Var × S.Ty)} → TKey S xs → List (Val S)
  | [], _ => []
  | xt :: _, k => ⟨xt.2, k.1⟩ :: TKey.toList k.2

/-- The typed key of a list of values: the value at a draw when it has the draw's type, and the
default value otherwise. -/
def TKey.ofList : (xs : List (Var × S.Ty)) → List (Val S) → TKey S xs
  | [], _ => ()
  | xt :: xs, [] => ((Inhabited.default : S.Car xt.2), TKey.ofList xs [])
  | xt :: xs, v :: k =>
    ((if h : v.1 = xt.2 then h ▸ v.2 else (Inhabited.default : S.Car xt.2)), TKey.ofList xs k)

/-- Reading back the value list of a typed key gives the key. -/
@[simp] theorem TKey.ofList_toList : {xs : List (Var × S.Ty)} → (k : TKey S xs) →
    TKey.ofList xs k.toList = k
  | [], _ => rfl
  | _ :: _, k => by
    simp only [TKey.toList, TKey.ofList, dite_true, TKey.ofList_toList k.2]
    rfl

/-- The value list determines the typed key. -/
theorem TKey.toList_injective (xs : List (Var × S.Ty)) :
    Function.Injective (TKey.toList (S := S) (xs := xs)) := fun k k' h => by
  rw [← TKey.ofList_toList k, h, TKey.ofList_toList]

/-- **The distribution of typed keys**: the product of the default distributions of the types of
the draws. -/
noncomputable def tkeyDist : (xs : List (Var × S.Ty)) → PMF (TKey S xs)
  | [] => PMF.pure ()
  | xt :: xs => (S.dist xt.2).bind fun v =>
    (tkeyDist xs).map fun k => (show TKey S (xt :: xs) from (v, k))

/-- **Typed keys and value lists.** The value list of a typed key drawn from `tkeyDist` is drawn
from `initDist`. -/
theorem tkeyDist_map_toList (xs : List (Var × S.Ty)) :
    (tkeyDist xs).map TKey.toList = initDist xs := by
  induction xs with
  | nil => exact PMF.pure_map _ _
  | cons xt xs ih =>
    simp only [tkeyDist, initDist, PMF.map_bind, PMF.map_comp, ← ih]
    congr 1
    funext v
    exact (PMF.map_comp _ _ _).trans rfl

/-! ## Lenses onto the draws -/

/-- **A lawful lens** from `K` onto `V`: reading a written value gives it back, writing the value
read changes nothing, and the second write wins. -/
structure KeyLens (K V : Type) where
  /-- The view of a key. -/
  get : K → V
  /-- The key with its view replaced. -/
  set : K → V → K
  /-- Reading a written value. -/
  get_set : ∀ k v, get (set k v) = v
  /-- Writing the value read. -/
  set_get : ∀ k, set k (get k) = k
  /-- The second write wins. -/
  set_set : ∀ k v v', set (set k v) v' = set k v'

/-- The component of a typed key at the draw `j`. -/
def TKey.get : {xs : List (Var × S.Ty)} → TKey S xs → (j : Fin xs.length) → S.Car (xs.get j).2
  | _ :: _, k, ⟨0, _⟩ => k.1
  | _ :: _, k, ⟨j + 1, h⟩ => TKey.get k.2 ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- The typed key `k` with its component at the draw `j` replaced by `v`. -/
def TKey.set : {xs : List (Var × S.Ty)} → TKey S xs → (j : Fin xs.length) →
    S.Car (xs.get j).2 → TKey S xs
  | _ :: _, k, ⟨0, _⟩, v => (show TKey S (_ :: _) from (v, k.2))
  | _ :: _, k, ⟨j + 1, h⟩, v =>
    (show TKey S (_ :: _) from (k.1, TKey.set k.2 ⟨j, Nat.lt_of_succ_lt_succ h⟩ v))

/-- Reading a written component. -/
@[simp] theorem TKey.get_set : {xs : List (Var × S.Ty)} → (k : TKey S xs) →
    (j : Fin xs.length) → (v : S.Car (xs.get j).2) → (k.set j v).get j = v
  | _ :: _, _, ⟨0, _⟩, _ => rfl
  | _ :: _, k, ⟨j + 1, _⟩, v => TKey.get_set k.2 ⟨j, _⟩ v

/-- Writing the component read. -/
@[simp] theorem TKey.set_get : {xs : List (Var × S.Ty)} → (k : TKey S xs) →
    (j : Fin xs.length) → k.set j (k.get j) = k
  | _ :: _, _, ⟨0, _⟩ => rfl
  | _ :: _, k, ⟨j + 1, _⟩ => by
    change (show TKey S (_ :: _) from (k.1, TKey.set k.2 ⟨j, _⟩ (TKey.get k.2 ⟨j, _⟩))) = k
    rw [TKey.set_get k.2 ⟨j, _⟩]
    rfl

/-- The second write of a component wins. -/
@[simp] theorem TKey.set_set : {xs : List (Var × S.Ty)} → (k : TKey S xs) →
    (j : Fin xs.length) → (v v' : S.Car (xs.get j).2) → (k.set j v).set j v' = k.set j v'
  | _ :: _, _, ⟨0, _⟩, _, _ => rfl
  | _ :: _, k, ⟨j + 1, _⟩, v, v' => by
    change (show TKey S (_ :: _) from
      (k.1, TKey.set (TKey.set k.2 ⟨j, _⟩ v) ⟨j, _⟩ v')) = _
    rw [TKey.set_set k.2 ⟨j, _⟩ v v']
    rfl

/-- A write at one draw leaves the component at another. -/
theorem TKey.get_set_ne : {xs : List (Var × S.Ty)} → (k : TKey S xs) →
    (j j' : Fin xs.length) → j ≠ j' → (v : S.Car (xs.get j).2) → (k.set j v).get j' = k.get j'
  | _ :: _, _, ⟨0, _⟩, ⟨0, _⟩, h, _ => absurd rfl h
  | _ :: _, _, ⟨0, _⟩, ⟨_ + 1, _⟩, _, _ => rfl
  | _ :: _, _, ⟨_ + 1, _⟩, ⟨0, _⟩, _, _ => rfl
  | _ :: _, k, ⟨j + 1, _⟩, ⟨j' + 1, _⟩, h, v =>
    TKey.get_set_ne k.2 ⟨j, _⟩ ⟨j', _⟩ (fun e => h (by grind)) v

/-- **The lens of a typed key onto the draw `j`.** -/
def TKey.lens (xs : List (Var × S.Ty)) (j : Fin xs.length) :
    KeyLens (TKey S xs) (S.Car (xs.get j).2) where
  get k := k.get j
  set k v := k.set j v
  get_set k v := TKey.get_set k j v
  set_get k := TKey.set_get k j
  set_set k v v' := TKey.set_set k j v v'

/-! ## The keyed game -/

section Keyed

variable (ρ : ParamVal) (enc : ExportEnc S I) (G : Game S I)

/-- **The keyed game of a game.** The key is a typed key of the draws of the first activation,
drawn from `tkeyDist`; the oracle state is a configuration of the system of the game, and the
oracle answers a call with the key `k` as the game does with the initial draws fixed to
`k.toList`. -/
noncomputable def Pkg.keyedGame : KeyedGame (CvCall I) (CvOut I) where
  Key := TKey S G.init
  State := CvConf (G.game ρ enc)
  keyDist := tkeyDist G.init
  oracle k := G.keyedOracle ρ enc k.toList
  init := (G.game ρ enc).sys.init

/-- The lazily keyed system of a game and the system of its keyed game over the forwarding
protocol have the same views. -/
theorem Pkg.view_lazy_eq_oracle {ζ : Type} (Z : Strat ζ (CvCall I) (CvOut I)) :
    view ((G.keyedOf ρ enc).lazy (initDist G.init)) Z =
      view (OProt.oracle.sys (G.keyedGame ρ enc)) Z := by
  rw [KeyedSys.view_lazy _ _ (G.keyedOf_step_of_not_uses ρ enc), OProt.sys,
    KeyedSys.view_lazy _ _ (fun _ _ _ h => by simp [OProt.keyed] at h),
    ← tkeyDist_map_toList, NonUniform.sampleFrom_ofPMF_map, SPComp.bind_assoc]
  simp only [SPComp.pure_bind]
  rfl

/-- **The keyed game of a game (weld `Pkg.game_keyed`).** The game of `G` realizes the system of
its keyed game over the forwarding protocol at distance 0, and conversely. -/
theorem Pkg.game_keyed :
    Realizes (G.game ρ enc).sys (OProt.oracle.sys (G.keyedGame ρ enc)) (fun _ _ => 0) ∧
      Realizes (OProt.oracle.sys (G.keyedGame ρ enc)) (G.game ρ enc).sys (fun _ _ => 0) := by
  have h₁ := G.realizes_lazy_game ρ enc
  have hv : ∀ ζ : Type, (view ((G.keyedOf ρ enc).lazy (initDist G.init)) :
      Strat ζ (CvCall I) (CvOut I) → _) = view (OProt.oracle.sys (G.keyedGame ρ enc)) :=
    fun _ => funext (G.view_lazy_eq_oracle ρ enc)
  refine ⟨fun ζ => ?_, fun ζ => ?_⟩
  · have h := (h₁ ζ).symm
    rw [hv ζ] at h
    exact h
  · have h := h₁ ζ
    rw [hv ζ] at h
    exact h

end Keyed

end CatCrypt.GameLang

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.PrimSigTot
public import CatCryptCore.GameLang.SeqTyped
public import CatCryptCore.GameLang.Pass.SimplifySoundTyped
public import CatCryptCore.GameLang.Lib.Split

/-!
# The projection rule of a tuple symbol at typed primitives

For a signature of typed primitives `P`, a tuple symbol `f` with argument types `[t₀, …, tₙ₋₁]`
and a projection symbol `p` from the result type of `f` to `tᵢ`, the rule
`p(f(x₀, …, xₙ₋₁)) → xᵢ` holds only where the arguments have the types of the tuple: at an
argument of another type, the coercing interpretation reads the default element. The rule is
therefore sound at well-typed instances (`Rule.SoundTyped`) at the coercing signature
`P.toCvSigTot`, given the projection law of the primitives on typed tuples.

The law is stated at dynamically typed values: on a typed tuple `as`, `p` at the value of `f` at
`as` is the `i`-th value of `as`.

## Main results

* `Exp.HasTyList.getElem?`, `Exp.DefdList.getElem?` — the typing and the definedness of a term of
  a list.
* `PrimSig.vals_of_decode` — the values of a decoded tuple.
* `PrimSig.proj_soundTyped` — the projection rule is sound at well-typed instances.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig}

/-- The term at a position of a typed list of terms has the type at that position. -/
theorem Exp.HasTyList.getElem? {T : TyEnv S} :
    ∀ {ms : List (Exp S)} {ts : List S.Ty}, Exp.HasTyList T ms ts →
      ∀ {i : ℕ} {m : Exp S} {t : S.Ty}, ms[i]? = some m → ts[i]? = some t → Exp.HasTy T m t
  | [], _, _, _, _, _, hm, _ => by simp at hm
  | _ :: _, _, .cons h _, 0, _, _, hm, ht => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hm ht
    subst hm ht
    exact h
  | _ :: _, _, .cons _ hs, _ + 1, _, _, hm, ht => by
    simp only [List.getElem?_cons_succ] at hm ht
    exact hs.getElem? hm ht

/-- The term at a position of a list of terms with defined reads has defined reads. -/
theorem Exp.DefdList.getElem? {e : ExpEnv S} :
    ∀ {ms : List (Exp S)}, Exp.DefdList e ms → ∀ {i : ℕ} {m : Exp S}, ms[i]? = some m → m.Defd e
  | [], _, _, _, hm => by simp at hm
  | _ :: _, hd, 0, _, hm => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
    subst hm
    exact hd.1
  | _ :: _, hd, _ + 1, _, hm => by
    simp only [List.getElem?_cons_succ] at hm
    exact Exp.DefdList.getElem? hd.2 hm

namespace PrimSig

variable (P : PrimSig)

/-- The values of the decoding of a list of values are the list. -/
theorem vals_of_decode : ∀ (l : List P.Ty) (vs : List ((t : P.Ty) × P.Car t))
    (as : List.TProd P.Car l), P.decode l vs = some as → P.vals l as = vs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [decode] at h
  | _ :: _, [], _, h => by simp [decode] at h
  | t :: l, v :: vs, as, h => by
    simp only [decode] at h
    rcases ha : P.get? t v with _ | a
    · simp [ha] at h
    · rcases hbs : P.decode l vs with _ | bs
      · simp [ha, hbs] at h
      · have h' : (a, bs) = as := by grind
        subst h'
        have hv : v = ⟨t, a⟩ := by
          unfold get? at ha
          split at ha
          · rename_i hv
            obtain ⟨t', x⟩ := v
            simp only [Option.some.injEq] at ha hv
            subst hv ha
            rfl
          · simp at ha
        simp [vals, hv, vals_of_decode l vs bs hbs]

/-- **The projection rule of a tuple symbol is sound at well-typed instances.** For a tuple
symbol `f`, a projection symbol `p` whose argument type is the result type of `f` and whose result
type is the `i`-th argument type of `f`, and the law that `p` at the value of `f` at a typed tuple
is the `i`-th value of the tuple, the rule `p(f(x₀, …, xₙ₋₁)) → xᵢ` is sound at well-typed
instances at the coercing signature. -/
theorem proj_soundTyped (f p : P.Fn) (i : ℕ)
    (hdom : P.dom p = [P.cod f]) (hcod : (P.dom f)[i]? = some (P.cod p))
    (law : ∀ as : List.TProd P.Car (P.dom f),
      some (P.toCvSigTot.interp p [⟨P.cod f, TFun.apply (P.fn f) as⟩]) =
        (P.vals (P.dom f) as)[i]?) :
    Rule.SoundTyped (S := P.toCvSigTot)
      (.app p [.app f (Lib.splitVars (P.dom f).length)]) (.var i []) [] := by
  intro T e θ t he ht hd _
  set ms := Exp.substList (instσ θ) Exp.idx
    (Lib.splitVars (S := P.toCvSigTot) (P.dom f).length) with hms
  change Exp.HasTy T (.app p [.app f ms]) t at ht
  change Exp.Defd e (.app p [.app f ms]) at hd
  change Exp.HasTy T (instσ θ i []) t ∧ (instσ θ i []).Defd e ∧
    P.toCvSigTot.interp p [P.toCvSigTot.interp f (Exp.evalList e ms)] = (instσ θ i []).eval e
  have hi : i < (P.dom f).length := by
    grind
  have hmi : ms[i]? = some (instσ θ i []) := by
    simp [hms, Exp.substList_eq_map, Lib.splitVars, hi, Exp.subst]
  cases ht with
  | app hargs =>
    have hargs' : Exp.HasTyList T [.app f ms] [P.cod f] := hdom ▸ hargs
    cases hargs' with
    | cons hf _ =>
      cases hf with
      | app hms' =>
        have hty : Exp.HasTy T (instσ θ i []) (P.cod p) := hms'.getElem? hmi hcod
        have hdi : (instσ θ i []).Defd e := hd.1.getElem? hmi
        refine ⟨hty, hdi, ?_⟩
        have hvs := Exp.evalList_hasTyList (PrimSig.toCvSigTot_typed P) he ms _ hms' hd.1
        obtain ⟨as, has⟩ := Option.isSome_iff_exists.1 (P.decode_isSome_of_types _ _ hvs)
        have hval := P.vals_of_decode _ _ as has
        have hf : P.toCvSigTot.interp f (Exp.evalList e ms) =
            ⟨P.cod f, TFun.apply (P.fn f) as⟩ := hval ▸ P.toCvSigTot_interp f as
        rw [hf]
        have hl : some (P.toCvSigTot.interp p [⟨P.cod f, TFun.apply (P.fn f) as⟩]) =
            (Exp.evalList e ms)[i]? := (law as).trans (congrArg (·[i]?) hval)
        rw [Exp.evalList_eq_map, List.getElem?_map, hmi] at hl
        exact Option.some.inj hl

end PrimSig

end CatCrypt.GameLang

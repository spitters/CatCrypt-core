/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHRemoveAssign
public import CatCryptCore.GameLang.SeqTyped
public import CatCryptCore.GameLang.TypedPrims
public import CatCryptCore.GameLang.TypeSound

/-!
# FDH game 10 to game 11: `simplify` with the injectivity of `f`

CryptoVerif's instruction `simplify` from game 10 to game 11 of the trace of `fdh.ocv` rewrites the
test `eq_D(X_Oeq, f(pkgen(r), r_4[u_3]))` of `OT` to `eq_D(s, r_4[u_3])`: it reads the definition
`X_Oeq <- f(pk, s)` of the variable `18` and `pk = pkgen(r)` of the variable `8`, and applies the
injectivity of `f` (the law `law_3` of the primitives). The rewriting of `simplify` (core
`Pass/Simplify.lean`) uses the facts of tests, not definitions, so the checker refuses the step.

The step is accepted through passes of the checker on the eager forms of the games (`eagerize`
moves the draw of `r` into the first activation, core `Eagerize.lean`), where `removeAssign 8`
reads `pk` as `pkgen(r)`:

* from game 10, `inlineLocal 18` reads `X_Oeq` as `f(pkgen(r), s)`, and `simplify` at the
  injectivity rule `eq_D(f(k, a), f(k, b)) -> eq_D(a, b)` rewrites the test; the rule holds at
  well-typed instances only (at an ill-typed argument `f` returns the default element), so the step
  is sound by `simplify_sound_typed` (`Pass/SimplifySoundTyped.lean`), at the typed
  interpretation of the primitives;
* from game 11, `dropDead [18]` removes the assignment of `X_Oeq`, which game 11 does not read.

Both reach game 13 with the draw of `r` in the first activation.

## Main results

* `fdhCvInjLhs`, `fdhCvInjRhs`, `fdhCvInj_soundTyped`, `fdhCvInjRule`, `fdhCvInjRules` — the
  injectivity rule of `f`, sound at well-typed instances.
* `fdhCvG₁₀Eager`, `fdhCvG₁₁Eager`, `fdhCvInjGame` — the eager games.
* `fdhCvInjSteps₁₀`, `fdhCvInjSteps₁₁`, `fdhCvInjSteps_run` — the step lists from the eager
  games 10 and 11 at typed rules, which the checker accepts and which meet at the closed
  instance.
* `fdhCvG₁₀Eager_removeAssign`, `fdhCvInj_inlineLocal`, `fdhCvInj_simplify`,
  `fdhCvG₁₁Eager_removeAssign`, `fdhCvInj_dropDead` — the passes at every instance.
* `fdhCvG₁₀_indist_G₁₁` — games 10 and 11 realize each other with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

/-- Game 10 with the draw of `r` (variable `1`) at the head of `Ogen` moved into the draws of the
first activation. -/
def fdhCvG₁₀Eager (qH qS : ℕ) : Game (fdhCvSig P) (fdhCvIface P qH qS) where
  init := [(1, FdhCvTy.seed)]
  cells := []
  oracles :=
    .decl FdhCvOrc.Ogen [] (.assign 8 (.app FdhCvFn.pkgen [.var 1 []]) (.ret [.var 8 []] 1))
  sites := (fdhCvG₁₀ P qH qS).sites

/-- `eagerize` moves the draw of `r` of game 10 into the first activation. -/
theorem fdhCvG₁₀_eagerize (qH qS : ℕ) :
    CatCrypt.GameLang.eagerize (EagerSpec.mk 1) (fdhCvG₁₀ P qH qS) =
      some (fdhCvG₁₀Eager P qH qS) := rfl

/-- The left side of the injectivity rule of `f`: `eq_D(f(k, a), f(k, b))`, with `k = 0`, `a = 1`
and `b = 2`. -/
def fdhCvInjLhs : Exp (fdhCvSig P) :=
  .app FdhCvFn.eq_D [.app FdhCvFn.f [.var 0 [], .var 1 []], .app FdhCvFn.f [.var 0 [], .var 2 []]]

/-- The right side of the injectivity rule of `f`: `eq_D(a, b)`. -/
def fdhCvInjRhs : Exp (fdhCvSig P) := .app FdhCvFn.eq_D [.var 1 [], .var 2 []]

/-- **The injectivity of `f` is sound at well-typed instances**: at a well-typed environment,
`eq_D(f(k, a), f(k, b))` and `eq_D(a, b)` have equal values when `k` reads a public key and `a`, `b`
values of `D` (the law `law_3` of the primitives). At an ill-typed `a` the symbol `f` returns the
default element, so the rule is not sound at every environment. -/
theorem fdhCvInj_soundTyped : Rule.SoundTyped (fdhCvInjLhs P) (fdhCvInjRhs P) [] := by
  intro T e θ t he ht hd _
  change Exp.HasTy T (.app FdhCvFn.eq_D [.app FdhCvFn.f [instσ θ 0 [], instσ θ 1 []],
    .app FdhCvFn.f [instσ θ 0 [], instσ θ 2 []]]) t at ht
  change (Exp.app FdhCvFn.eq_D [.app FdhCvFn.f [instσ θ 0 [], instσ θ 1 []],
    .app FdhCvFn.f [instσ θ 0 [], instσ θ 2 []]] : Exp (fdhCvSig P)).Defd e at hd
  change Exp.HasTy T (.app FdhCvFn.eq_D [instσ θ 1 [], instσ θ 2 []]) t ∧
    (Exp.app FdhCvFn.eq_D [instσ θ 1 [], instσ θ 2 []] : Exp (fdhCvSig P)).Defd e ∧
    (Exp.app FdhCvFn.eq_D [.app FdhCvFn.f [instσ θ 0 [], instσ θ 1 []],
      .app FdhCvFn.f [instσ θ 0 [], instσ θ 2 []]] : Exp (fdhCvSig P)).eval e =
      (Exp.app FdhCvFn.eq_D [instσ θ 1 [], instσ θ 2 []] : Exp (fdhCvSig P)).eval e
  generalize instσ θ 0 [] = k at ht hd ⊢
  generalize instσ θ 1 [] = a at ht hd ⊢
  generalize instσ θ 2 [] = b at ht hd ⊢
  cases ht with
  | app hargs =>
    cases hargs with
    | cons hfa hrest =>
      cases hrest with
      | cons hfb _ =>
        cases hfa with
        | app hka =>
          cases hfb with
          | app hkb =>
            cases hka with
            | cons hk hrest =>
              cases hrest with
              | cons ha _ =>
                cases hkb with
                | cons _ hrest =>
                  cases hrest with
                  | cons hb _ =>
                    obtain ⟨⟨hdk, hda, -⟩, ⟨-, hdb, -⟩, -⟩ := hd
                    refine ⟨.app (.cons ha (.cons hb .nil)), ⟨hda, hdb, trivial⟩, ?_⟩
                    have TS := PrimSig.toCvSigTot_typed (fdhCvPrim P)
                    have h₀ := Exp.eval_hasTy TS he k _ hk hdk
                    have h₁ := Exp.eval_hasTy TS he a _ ha hda
                    have h₂ := Exp.eval_hasTy TS he b _ hb hdb
                    change (fdhCvSig P).interp FdhCvFn.eq_D
                        [(fdhCvSig P).interp FdhCvFn.f [k.eval e, a.eval e],
                         (fdhCvSig P).interp FdhCvFn.f [k.eval e, b.eval e]] =
                      (fdhCvSig P).interp FdhCvFn.eq_D [a.eval e, b.eval e]
                    generalize k.eval e = vk at h₀ ⊢
                    generalize a.eval e = va at h₁ ⊢
                    generalize b.eval e = vb at h₂ ⊢
                    obtain ⟨tk, vk⟩ := vk
                    obtain ⟨ta, va⟩ := va
                    obtain ⟨tb, vb⟩ := vb
                    simp only at h₀ h₁ h₂
                    subst h₀ h₁ h₂
                    exact congrArg (fun b => (⟨FdhCvTy.bool, b⟩ : Val (fdhCvSig P)))
                      (P.law_3 vk va vb)

/-- The injectivity rule of `f` as a rule sound at well-typed instances. -/
noncomputable def fdhCvInjRule : Rule (fdhCvSig P) Rule.SoundTyped :=
  ⟨fdhCvInjLhs P, fdhCvInjRhs P, [], fdhCvInj_soundTyped P⟩

/-- The rule set of the injectivity rule of `f`. -/
noncomputable def fdhCvInjRules : RuleSet (fdhCvSig P) Rule.SoundTyped :=
  ⟨[fdhCvInjRule P], [], fun _ h => by cases h⟩

/-- Game 11 with the draw of `r` (variable `1`) at the head of `Ogen` moved into the draws of the
first activation. -/
def fdhCvG₁₁Eager (qH qS : ℕ) : Game (fdhCvSig P) (fdhCvIface P qH qS) where
  init := [(1, FdhCvTy.seed)]
  cells := []
  oracles :=
    .decl FdhCvOrc.Ogen [] (.assign 8 (.app FdhCvFn.pkgen [.var 1 []]) (.ret [.var 8 []] 1))
  sites := (fdhCvG₁₁ P qH qS).sites

/-- The steps from the eager game 10. -/
noncomputable def fdhCvInjSteps₁₀ (qH qS : ℕ) :
    List (Step (fdhCvSig P) (fdhCvIface P qH qS) Rule.SoundTyped) :=
  [.removeAssign 8, .inlineLocal 18, .simplify (fdhCvInjRules P) {}]

/-- The steps from the eager game 11. -/
noncomputable def fdhCvInjSteps₁₁ (qH qS : ℕ) :
    List (Step (fdhCvSig P) (fdhCvIface P qH qS) Rule.SoundTyped) :=
  [.removeAssign 8, .dropDead [18]]

/-- The oracles `OH` and `OS` of games 10 to 13. -/
def fdhCvOHOS₁₀ (qH qS : ℕ) :
    OSet (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) (fdhCvIface P qH qS) :=
  (.par
     (.repl 0 0
        (.decl FdhCvOrc.OH
           [(2, FdhCvTy.bitstring)]
           (.find
              (.cons
                 [(13, 0)]
                 [(22, [.var 13 [.idx 0]]), (2, [.var 13 [.idx 0]])]
                 (.app FdhCvFn.eq_bitstring [.var 2 [.idx 0], .var 2 [.var 13 [.idx 0]]])
                 (.ret
                    [.app FdhCvFn.f
                       [.app FdhCvFn.pkgen [.var 1 []], .var 22 [.var 13 [.idx 0]]]]
                    2)
                 (.cons
                    [(10, 1)]
                    [(21, [.var 10 [.idx 0]]), (3, [.var 10 [.idx 0]])]
                    (.app FdhCvFn.eq_bitstring [.var 2 [.idx 0], .var 3 [.var 10 [.idx 0]]])
                    (.ret
                       [.app FdhCvFn.f
                          [.app FdhCvFn.pkgen [.var 1 []], .var 21 [.var 10 [.idx 0]]]]
                       2)
                    .nil))
              (.sample 22 FdhCvTy.D
                 (.ret
                    [.app FdhCvFn.f [.app FdhCvFn.pkgen [.var 1 []], .var 22 [.idx 0]]]
                    2)))))
     (.repl 1 1
        (.decl FdhCvOrc.OS
           [(3, FdhCvTy.bitstring)]
           (.find
              (.cons
                 [(16, 0)]
                 [(22, [.var 16 [.idx 1]]), (2, [.var 16 [.idx 1]])]
                 (.app FdhCvFn.eq_bitstring [.var 3 [.idx 1], .var 2 [.var 16 [.idx 1]]])
                 (.ret [.var 22 [.var 16 [.idx 1]]] 3)
                 (.cons
                    [(15, 1)]
                    [(21, [.var 15 [.idx 1]]), (3, [.var 15 [.idx 1]])]
                    (.app FdhCvFn.eq_bitstring [.var 3 [.idx 1], .var 3 [.var 15 [.idx 1]]])
                    (.ret [.var 21 [.var 15 [.idx 1]]] 3)
                    .nil))
              (.sample 21 FdhCvTy.D (.ret [.var 21 [.idx 1]] 3))))))

/-- The body of `OT` in game 10 after `removeAssign 8`: `pk` read as `pkgen(r)`. -/
def fdhCvOT₁₀R : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .find
    (.cons [(20, 0)] [(22, [.var 20 []]), (2, [.var 20 []])]
      (.app FdhCvFn.eq_bitstring [.var 5 [], .var 2 [.var 20 []]])
      (.assign 18 (.app FdhCvFn.f [(.app FdhCvFn.pkgen [.var 1 []]), .var 6 []])
        (.ite
          (.app FdhCvFn.eq_D
            [.var 18 [], .app FdhCvFn.f [.app FdhCvFn.pkgen [.var 1 []], .var 22 [.var 20 []]]])
        (.find
          (.cons [(7, 1)] [(3, [.var 7 []])]
            (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]]) .yield .nil)
          (.event FdhCvEv.forge [.app FdhCvFn.tuple_unit []] .yield))
        .yield))
      .nil)
    .yield

/-- The body of `OT` in game 10 after `removeAssign 8` and `inlineLocal 18`: the test compares
`f(pkgen(r), s)` with `f(pkgen(r), 22[20])`. -/
def fdhCvOT₁₀I : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .find
    (.cons [(20, 0)] [(22, [.var 20 []]), (2, [.var 20 []])]
      (.app FdhCvFn.eq_bitstring [.var 5 [], .var 2 [.var 20 []]])
      (.ite
        (.app FdhCvFn.eq_D
          [.app FdhCvFn.f [.app FdhCvFn.pkgen [.var 1 []], .var 6 []],
           .app FdhCvFn.f [.app FdhCvFn.pkgen [.var 1 []], .var 22 [.var 20 []]]])
        (.find
          (.cons [(7, 1)] [(3, [.var 7 []])]
            (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]]) .yield .nil)
          (.event FdhCvEv.forge [.app FdhCvFn.tuple_unit []] .yield))
        .yield)
      .nil)
    .yield

/-- The body of `OT` in game 11 after `removeAssign 8`. -/
def fdhCvOT₁₁R : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .find
    (.cons [(20, 0)] [(22, [.var 20 []]), (2, [.var 20 []])]
      (.app FdhCvFn.eq_bitstring [.var 5 [], .var 2 [.var 20 []]])
      (.assign 18 (.app FdhCvFn.f [(.app FdhCvFn.pkgen [.var 1 []]), .var 6 []])
        (.ite (.app FdhCvFn.eq_D [.var 6 [], .var 22 [.var 20 []]])
        (.find
          (.cons [(7, 1)] [(3, [.var 7 []])]
            (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]]) .yield .nil)
          (.event FdhCvEv.forge [.app FdhCvFn.tuple_unit []] .yield))
        .yield))
      .nil)
    .yield

/-- The body of `OT` in game 13: the test compares `s` with `22[20]`. -/
def fdhCvOT₁₃ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .find
    (.cons [(20, 0)] [(22, [.var 20 []]), (2, [.var 20 []])]
      (.app FdhCvFn.eq_bitstring [.var 5 [], .var 2 [.var 20 []]])
      (.ite (.app FdhCvFn.eq_D [.var 6 [], .var 22 [.var 20 []]])
        (.find
          (.cons [(7, 1)] [(3, [.var 7 []])]
            (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]]) .yield .nil)
          (.event FdhCvEv.forge [.app FdhCvFn.tuple_unit []] .yield))
        .yield)
      .nil)
    .yield

/-- The eager games of the comparison of games 10 and 11: the draw of `r` in the first activation,
`Ogen` returning `pkgen(r)`, and the body `b` of `OT`. -/
def fdhCvInjGame (qH qS : ℕ) (b : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))) :
    Game (fdhCvSig P) (fdhCvIface P qH qS) where
  init := [(1, FdhCvTy.seed)]
  cells := []
  oracles := .decl FdhCvOrc.Ogen [] (.ret [.app FdhCvFn.pkgen [.var 1 []]] 1)
  sites :=
    [(1, .par (fdhCvOHOS₁₀ P qH qS)
      (.decl FdhCvOrc.OT [(5, FdhCvTy.bitstring), (6, FdhCvTy.D)] b))]

/-- **The two step lists meet at the closed instance**: from the eager games 10 and 11 the
checker at typed rules reaches the same game, evaluated by the kernel. -/
theorem fdhCvInjSteps_run :
    Seq.run (fdhCvInjSteps₁₀ fdhCvPrims₀ 0 0) (fdhCvG₁₀Eager fdhCvPrims₀ 0 0) =
      some (fdhCvInjGame fdhCvPrims₀ 0 0 (fdhCvOT₁₃ fdhCvPrims₀)) ∧
    Seq.run (fdhCvInjSteps₁₁ fdhCvPrims₀ 0 0) (fdhCvG₁₁Eager fdhCvPrims₀ 0 0) =
      some (fdhCvInjGame fdhCvPrims₀ 0 0 (fdhCvOT₁₃ fdhCvPrims₀)) := by
  constructor <;> decide +kernel

/-- `eagerize` moves the draw of `r` of game 11 into the first activation. -/
theorem fdhCvG₁₁_eagerize (qH qS : ℕ) :
    CatCrypt.GameLang.eagerize (EagerSpec.mk 1) (fdhCvG₁₁ P qH qS) =
      some (fdhCvG₁₁Eager P qH qS) := rfl

/-- `removeAssign 8` replaces the reads of `pk` in the eager game 10 by `pkgen(r)`. -/
theorem fdhCvG₁₀Eager_removeAssign (qH qS : ℕ) : removeAssign 8 (fdhCvG₁₀Eager P qH qS) =
    some (fdhCvInjGame P qH qS (fdhCvOT₁₀R P)) :=
  rfl

/-- `removeAssign 8` replaces the reads of `pk` in the eager game 11 by `pkgen(r)`. -/
theorem fdhCvG₁₁Eager_removeAssign (qH qS : ℕ) : removeAssign 8 (fdhCvG₁₁Eager P qH qS) =
    some (fdhCvInjGame P qH qS (fdhCvOT₁₁R P)) :=
  rfl

/-- `eagerize` moves the draw of `r` of game 13 into the first activation: the result is the game
of the comparison at the body of `OT` of game 13. -/
theorem fdhCvG₁₃_eagerize (qH qS : ℕ) :
    CatCrypt.GameLang.eagerize (EagerSpec.mk 1) (fdhCvG₁₃ P qH qS) =
      some (fdhCvInjGame P qH qS (fdhCvOT₁₃ P)) := rfl

/-- `inlineLocal 18` replaces the read of `18` in the test of `OT` by `f(pkgen(r), s)`. -/
theorem fdhCvInj_inlineLocal (qH qS : ℕ) :
    inlineLocal 18 (fdhCvInjGame P qH qS (fdhCvOT₁₀R P)) =
    some (fdhCvInjGame P qH qS (fdhCvOT₁₀I P)) := by
  have hA : (fdhCvInjGame P qH qS (fdhCvOT₁₀R P)).assignOf 18 =
      some (.app FdhCvFn.f [.app FdhCvFn.pkgen [.var 1 []], .var 6 []]) := by rfl
  have hW : (fdhCvInjGame P qH qS (fdhCvOT₁₀R P)).wfB = true := by
    wfB_closed (fdhCvInjGame fdhCvPrims₀ 0 0 (fdhCvOT₁₀R fdhCvPrims₀)) via fdhCvSigMap P,
      (fun o : FdhCvOrc => o)
  have hL : (fdhCvInjGame P qH qS (fdhCvOT₁₀R P)).locB [18] = true := by rfl
  have hD : (fdhCvInjGame P qH qS (fdhCvOT₁₀R P)).allDecl
      (ilDeclOk 18 (.app FdhCvFn.f [.app FdhCvFn.pkgen [.var 1 []], .var 6 []])) = true := by rfl
  unfold inlineLocal
  rw [hA]
  simp only [hW, hL, hD]
  rfl

/-- **`simplify` at the injectivity rule of `f`** turns the test of `OT` into `s = 22[20]`: the
result is game 13 with the draw of `r` in the first activation. -/
theorem fdhCvInj_simplify (qH qS : ℕ) :
    simplify (fdhCvInjRules P) {} (fdhCvInjGame P qH qS (fdhCvOT₁₀I P)) =
    some (fdhCvInjGame P qH qS (fdhCvOT₁₃ P)) := by
  have h : (fdhCvInjGame P qH qS (fdhCvOT₁₀I P)).simplified (fdhCvInjRules P) {} =
      fdhCvInjGame P qH qS (fdhCvOT₁₃ P) := rfl
  unfold simplify
  rw [h]
  split_ifs with hc
  · simp only [fdhCvInjGame, fdhCvOT₁₃, fdhCvOT₁₀I, Pkg.mk.injEq, List.cons.injEq,
      Prod.mk.injEq] at hc
    cases hc.2.2.2.1.2
  · rfl

/-- **`dropDead [18]` removes the dead assignment `18 <- f(pkgen(r), s)`** of game 11 after
`removeAssign 8`: the result is game 13 with the draw of `r` in the first activation. -/
theorem fdhCvInj_dropDead (qH qS : ℕ) : dropDead [18] (fdhCvInjGame P qH qS (fdhCvOT₁₁R P)) =
    some (fdhCvInjGame P qH qS (fdhCvOT₁₃ P)) := by
  have h : (fdhCvInjGame P qH qS (fdhCvOT₁₁R P)).mapBody (Body.dropD [18]) =
      fdhCvInjGame P qH qS (fdhCvOT₁₃ P) := rfl
  unfold dropDead
  rw [h]
  split_ifs with hc
  · rfl
  · refine absurd ?_ hc
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨fun h' => ?_, ?_⟩, ?_⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    · simp only [fdhCvInjGame, fdhCvOT₁₃, fdhCvOT₁₁R, Pkg.mk.injEq, List.cons.injEq,
        Prod.mk.injEq] at h'
      cases h'.2.2.2.1.2
    · wfB_closed (fdhCvInjGame fdhCvPrims₀ 0 0 (fdhCvOT₁₁R fdhCvPrims₀)) via fdhCvSigMap P,
        (fun o : FdhCvOrc => o)
    · wfB_closed (fdhCvInjGame fdhCvPrims₀ 0 0 (fdhCvOT₁₃ fdhCvPrims₀)) via fdhCvSigMap P,
        (fun o : FdhCvOrc => o)

/-- The encodings of the interface give each declaration of the games of the comparison their
arguments. -/
theorem fdhCvInjGame_argsSized (qH qS : ℕ) (b : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))) :
    (fdhCvEnc P qH qS).ArgsSized (fdhCvInjGame P qH qS b) := by
  intro o xs b' h a
  simp only [Pkg.decls, OSet.decls, fdhCvInjGame, fdhCvOHOS₁₀, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- The encodings of the interface give the arguments of the declarations of the games of the
comparison values of their types. -/
theorem fdhCvInjGame_argsTyped (qH qS : ℕ) (b : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))) :
    (fdhCvEnc P qH qS).ArgsTyped (fdhCvInjGame P qH qS b) := by
  intro o xs b' h a
  simp only [Pkg.decls, OSet.decls, fdhCvInjGame, fdhCvOHOS₁₀, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc] <;> first | rfl | exact ⟨rfl, rfl⟩

/-- The encodings of the interface give each declaration of the eager game 10 its arguments. -/
theorem fdhCvG₁₀Eager_argsSized (qH qS : ℕ) :
    (fdhCvEnc P qH qS).ArgsSized (fdhCvG₁₀Eager P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₁₀Eager, fdhCvG₁₀, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- The encodings of the interface give each declaration of the eager game 11 its arguments. -/
theorem fdhCvG₁₁Eager_argsSized (qH qS : ℕ) :
    (fdhCvEnc P qH qS).ArgsSized (fdhCvG₁₁Eager P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₁₁Eager, fdhCvG₁₁, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- **Games 10 and 11 of the FDH trace realize each other with bound `0`**: CryptoVerif's
`simplify` from game 10 to game 11, which rewrites `eq_D(X_Oeq, f(pkgen(r), r_4[u_3]))` to
`eq_D(s, r_4[u_3])` from the definition `X_Oeq <- f(pk, s)` and `pk = pkgen(r)`, by the
injectivity of `f`. In the eager forms of the games, `removeAssign 8` reads `pk` as `pkgen(r)`;
from game 10 `inlineLocal 18` reads `X_Oeq` as `f(pkgen(r), s)` and `simplify` at the injectivity
rule (sound at well-typed instances, `simplify_sound_typed`) rewrites the test, and from game 11
`dropDead [18]` removes the assignment `X_Oeq`, which game 11 does not read: both give game 13
with the draw of `r` in the first activation (`fdhCvG₁₃_eagerize`). -/
theorem fdhCvG₁₀_indist_G₁₁ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₁₀ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁₁ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have henc := fdhCvEnc_idx_nil P qH qS
  have hS₁₀ := fdhCvG₁₀Eager_argsSized P qH qS
  have hS₁₁ := fdhCvG₁₁Eager_argsSized P qH qS
  have hW₁₀ : (fdhCvG₁₀Eager P qH qS).wfB = true := by
    wfB_closed (fdhCvG₁₀Eager fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)
  have hW₁₁ : (fdhCvG₁₁Eager P qH qS).wfB = true := by
    wfB_closed (fdhCvG₁₁Eager fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)
  have hW₁₀I : (fdhCvInjGame P qH qS (fdhCvOT₁₀I P)).wfB = true := by
    wfB_closed (fdhCvInjGame fdhCvPrims₀ 0 0 (fdhCvOT₁₀I fdhCvPrims₀)) via fdhCvSigMap P,
      (fun o : FdhCvOrc => o)
  have a₁ := eagerize_sound ρ (fdhCvEnc P qH qS) henc (fdhCvG₁₀_eagerize P qH qS)
  have a₂ := removeAssign_sound ρ (fdhCvEnc P qH qS) 8 (Pkg.wfB_sound _ hW₁₀) hS₁₀
    (Pkg.denArrKept (Pkg.wfB_sound _ hW₁₀) hS₁₀ (fdhCvEnc_idxPrefixFree P qH qS))
    (fdhCvG₁₀Eager_removeAssign P qH qS)
  have a₃ := inlineLocal_sound ρ (fdhCvEnc P qH qS) 18 (fdhCvInjGame_argsSized P qH qS _)
    (fdhCvInj_inlineLocal P qH qS)
  have a₄ := simplify_sound_typed ρ (PrimSig.toCvSigTot_typed (fdhCvPrim P)) (fdhCvEnc P qH qS) {}
    (Pkg.wfB_sound _ hW₁₀I) (fun _ h => by cases h) (fdhCvInjGame_argsSized P qH qS _)
    (fdhCvInjGame_argsTyped P qH qS _) rfl
    (Pkg.denArrKept (Pkg.wfB_sound _ hW₁₀I) (fdhCvInjGame_argsSized P qH qS _)
      (fdhCvEnc_idxPrefixFree P qH qS))
    (fdhCvInj_simplify P qH qS)
  have b₁ := eagerize_sound ρ (fdhCvEnc P qH qS) henc (fdhCvG₁₁_eagerize P qH qS)
  have b₂ := removeAssign_sound ρ (fdhCvEnc P qH qS) 8 (Pkg.wfB_sound _ hW₁₁) hS₁₁
    (Pkg.denArrKept (Pkg.wfB_sound _ hW₁₁) hS₁₁ (fdhCvEnc_idxPrefixFree P qH qS))
    (fdhCvG₁₁Eager_removeAssign P qH qS)
  have b₃ := dropDead_sound ρ (fdhCvEnc P qH qS) [18] (fdhCvInjGame_argsSized P qH qS _)
    (fdhCvInj_dropDead P qH qS)
  have h := (((a₁.trans a₂).trans a₃).trans a₄).trans fun ζ =>
    ((((b₁.trans b₂).trans b₃) ζ).symm)
  simpa using h

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

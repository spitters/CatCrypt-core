/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CryptoVerifLogic.Import.FDH.RomEquiv
public import CatCryptCore.GameLang.FDHRemoveAssign
public import CatCryptCore.GameLang.Match
public import CatCryptCore.GameLang.Pass.Local

/-!
# FDH game 1: the random oracle `rom(hash)` as a `crypto` step

CryptoVerif's `equivalence rom(hash)` from game 1 to game 2 of the trace of `fdh.ocv` replaces the
calls of `hash` by the lazily sampled random oracle. In the game language it is the `crypto` step
at the equivalence `fdhCvRomEquiv` (`Import/FDH/RomEquiv.lean`), once each call of `hash` is in
the form of a call of an operation of its left side: `eagerize` moves the draw of the key `hk`
into the first activation, and at each of the three call sites `insertAssign` names the call
(`21 <- hash(hk, 2[u])` in `OH`, `22 <- hash(hk, 3[u])` in `OS`, and
`23 <- eq_D(f(pk, s), hash(hk, m))` in `OT`, the form of the operation `Oeq`) and `useVar` reads
the name instead of the term. On the result (`fdhCvG₁Call`), `matchCtx` proposes a context
(`fdhCvRomMatch`, at the closed instance), `fdhCvRomCtx`, which `crypto` accepts at every instance
(`fdhCvG₁Call_crypto`). Game 1 then realizes the context plugged with the right side of `rom`
(`fdhCvG₁R`: a cell holds the table of the random oracle) with the bound of the `crypto` step
(`fdhCvG₁_indist_G₁R`).

The relation of the plugged right side to game 2, whose oracles look the hash queries up by `find`
over the arrays of the call sites of `O` where the right side reads the table in its cell, is not
proved here.

## Main results

* `dropDead_eq_some_of`, `inlineLocal_eq_some_of`, `insertAssign_eq_some_of`, `useVar_eq_some_of`
  — the passes from their side conditions.
* `fdhCvG₁With`, `fdhCvG₁E`, `fdhCvG₁Call` — game 1 with the key drawn at the first activation and
  given bodies; the eager game and the game with the calls named.
* `fdhCvG₁_eagerize`, `fdhCvG₁_insertAssignH`, `fdhCvG₁_useVarH`, `fdhCvG₁_insertAssignS`,
  `fdhCvG₁_useVarS`, `fdhCvG₁_insertAssignT`, `fdhCvG₁_useVarT` — the passes at every instance.
* `fdhCvRomCtx`, `fdhCvRomMatch`, `fdhCvG₁Call_crypto`, `fdhCvG₁R` — the context, its proposal by
  `matchCtx`, its acceptance by `crypto`, and the game with the right side plugged.
* `fdhCvG₁_indist_G₁R` — game 1 realizes the game with the right side plugged, with the bound
  of the `crypto` step.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-- `dropDead` from its side conditions. -/
theorem dropDead_eq_some_of {xs : List Var} {P Q : Pkg S Imp I} (hM : P.mapBody (Body.dropD xs) = Q)
    (hne : Q ≠ P) (hw : P.wfB = true) (hw' : Q.wfB = true) (hl : P.locB xs = true)
    (hl' : Q.locB xs = true) (hg : P.allDecl (guardOffX xs) = true)
    (hi : P.init.all (fun y => !xs.contains y.1) = true) : dropDead xs P = some Q := by
  unfold dropDead
  rw [hM]
  split_ifs with h
  · rfl
  · refine absurd ?_ h
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨hne, hw⟩, hw'⟩, hl⟩, hl'⟩, hg⟩, hi⟩

/-- `inlineLocal` from its side conditions. -/
theorem inlineLocal_eq_some_of {x : Var} {M : Exp S} {P Q : Pkg S Imp I}
    (hA : P.assignOf x = some M) (hx : M.occurs x = false)
    (hi : P.init.all (fun y => y.1 != x) = true) (hw : P.wfB = true) (hl : P.locB [x] = true)
    (hd : P.allDecl (ilDeclOk x M) = true) (hM : P.mapBody (Body.rmA x M) = Q) :
    inlineLocal x P = some Q := by
  unfold inlineLocal
  rw [hA]
  simp [hx, hi, hw, hl, hd, hM]

/-- `insertAssign` from the `dropDead` of the name it inserts. -/
theorem insertAssign_eq_some_of {s : Option Site} {p : Path} {x : Var} {M : Exp S}
    {P Q : Pkg S Imp I} {b : Body S Imp} (hat : P.at? s p = some b)
    (hrep : P.replace s p (.assign x M b) = Q) (hdd : dropDead [x] Q = some P) :
    insertAssign s p x M P = some Q := by
  unfold insertAssign
  rw [hat]
  dsimp only
  rw [hrep, hdd]
  simp

/-- `useVar` from the `inlineLocal` of the name it reads, before and after. -/
theorem useVar_eq_some_of {x : Var} {M : Exp S} {P Q R : Pkg S Imp I} (hU : P.useV x M = Q)
    (h₁ : inlineLocal x P = some R) (h₂ : inlineLocal x Q = some R) : useVar x M P = some Q := by
  unfold useVar
  rw [hU, h₁, h₂]
  simp

end CatCrypt.GameLang

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.CryptoVerifLogic.Deep CatCrypt.GameLang.Lib

variable (P : FdhCvPrims)

/-- The body of `Ogen` in game 1 after the draw of the key `hk`. -/
def fdhCvRomOgen : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .sample 1 FdhCvTy.seed
    (.assign 8 (.app FdhCvFn.pkgen [.var 1 []])
      (.assign 4 (.app FdhCvFn.skgen [.var 1 []]) (.ret [.var 8 []] 1)))

/-- Game 1 with the key `hk` (variable `0`) drawn at the first activation, and the bodies `bH`,
`bS` and `bT` of `OH`, `OS` and `OT`. -/
def fdhCvG₁With (qH qS : ℕ) (bH bS bT : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))) :
    Game (fdhCvSig P) (fdhCvIface P qH qS) where
  init := [(0, FdhCvTy.hashkey)]
  cells := []
  oracles := .decl FdhCvOrc.Ogen [] (fdhCvRomOgen P)
  sites :=
    [(1, .par
      (.par (.repl 0 0 (.decl FdhCvOrc.OH [(2, FdhCvTy.bitstring)] bH))
        (.repl 1 1 (.decl FdhCvOrc.OS [(3, FdhCvTy.bitstring)] bS)))
      (.decl FdhCvOrc.OT [(5, FdhCvTy.bitstring), (6, FdhCvTy.D)] bT))]

/-- The call of `hash` in `OH`. -/
def fdhCvHashH : Exp (fdhCvSig P) := .app FdhCvFn.hash [.var 0 [], .var 2 [.idx 0]]

/-- The call of `hash` in `OS`. -/
def fdhCvHashS : Exp (fdhCvSig P) := .app FdhCvFn.hash [.var 0 [], .var 3 [.idx 1]]

/-- The forgery test of `OT`: `f(pk, s)` compared with the hash of the message. -/
def fdhCvHashT : Exp (fdhCvSig P) :=
  .app FdhCvFn.eq_D [.app FdhCvFn.f [.var 8 [], .var 6 []], .app FdhCvFn.hash [.var 0 [], .var 5 []]]

/-- The body of `OT` in game 1 with the test `c`. -/
def fdhCvOT₁With (c : Exp (fdhCvSig P)) : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .ite c
    (.find
      (.cons [(7, 1)] [(3, [.var 7 []])]
        (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]]) .yield .nil)
      (.event FdhCvEv.forge [.app FdhCvFn.tuple_unit []] .yield))
    .yield

/-- The bodies of `OH`: the call of `hash` returned, named, and read by its name. -/
def fdhCvOH₁ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) := .ret [fdhCvHashH P] 2

/-- `OH` with the call of `hash` named `21`. -/
def fdhCvOH₁A : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .assign 21 (fdhCvHashH P) (fdhCvOH₁ P)

/-- `OH` returning the name `21` of the call of `hash`. -/
def fdhCvOH₁U : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .assign 21 (fdhCvHashH P) (.ret [.var 21 [.idx 0]] 2)

/-- The body of `OS` in game 1. -/
def fdhCvOS₁ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .ret [.app FdhCvFn.invf [.var 4 [], fdhCvHashS P]] 3

/-- `OS` with the call of `hash` named `22`. -/
def fdhCvOS₁A : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .assign 22 (fdhCvHashS P) (fdhCvOS₁ P)

/-- `OS` reading the name `22` of the call of `hash`. -/
def fdhCvOS₁U : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .assign 22 (fdhCvHashS P) (.ret [.app FdhCvFn.invf [.var 4 [], .var 22 [.idx 1]]] 3)

/-- The body of `OT` in game 1. -/
def fdhCvOT₁ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) := fdhCvOT₁With P (fdhCvHashT P)

/-- `OT` with its test named `23`. -/
def fdhCvOT₁A : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .assign 23 (fdhCvHashT P) (fdhCvOT₁ P)

/-- `OT` reading the name `23` of its test. -/
def fdhCvOT₁U : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .assign 23 (fdhCvHashT P) (fdhCvOT₁With P (.var 23 []))

/-- The eager game 1: the key `hk` drawn at the first activation. -/
abbrev fdhCvG₁E (qH qS : ℕ) : Game (fdhCvSig P) (fdhCvIface P qH qS) :=
  fdhCvG₁With P qH qS (fdhCvOH₁ P) (fdhCvOS₁ P) (fdhCvOT₁ P)

/-- Game 1 with the calls of `hash` named, in the form of the calls of the operations of `rom`. -/
abbrev fdhCvG₁Call (qH qS : ℕ) : Game (fdhCvSig P) (fdhCvIface P qH qS) :=
  fdhCvG₁With P qH qS (fdhCvOH₁U P) (fdhCvOS₁U P) (fdhCvOT₁U P)

/-- `eagerize` moves the draw of the key `hk` of game 1 into the first activation. -/
theorem fdhCvG₁_eagerize (qH qS : ℕ) :
    CatCrypt.GameLang.eagerize (EagerSpec.mk 1) (fdhCvG₁ P qH qS) = some (fdhCvG₁E P qH qS) := rfl

/-- `insertAssign` names the call of `hash` in `OH` `21`, at every instance. -/
theorem fdhCvG₁_insertAssignH (qH qS : ℕ) :
    insertAssign (some 1) [0, 0, 0] 21 (fdhCvHashH P) (fdhCvG₁With P qH qS (fdhCvOH₁ P) (fdhCvOS₁ P) (fdhCvOT₁ P)) =
      some (fdhCvG₁With P qH qS (fdhCvOH₁A P) (fdhCvOS₁ P) (fdhCvOT₁ P)) :=
  insertAssign_eq_some_of (b := fdhCvOH₁ P) rfl rfl
    (dropDead_eq_some_of rfl (fun h => by
        have h' := congrArg Pkg.sites h
        simp [fdhCvG₁With, fdhCvOH₁, fdhCvOH₁A] at h'
        all_goals cases h')
      (by wfB_closed (fdhCvG₁With fdhCvPrims₀ 0 0 (fdhCvOH₁A fdhCvPrims₀) (fdhCvOS₁ fdhCvPrims₀) (fdhCvOT₁ fdhCvPrims₀)) via fdhCvSigMap P, (fun o : FdhCvOrc => o))
      (by wfB_closed (fdhCvG₁With fdhCvPrims₀ 0 0 (fdhCvOH₁ fdhCvPrims₀) (fdhCvOS₁ fdhCvPrims₀) (fdhCvOT₁ fdhCvPrims₀)) via fdhCvSigMap P, (fun o : FdhCvOrc => o)) rfl rfl rfl rfl)

/-- `useVar` reads the name `21` of the call of `hash` in `OH`, at every instance. -/
theorem fdhCvG₁_useVarH (qH qS : ℕ) :
    useVar 21 (fdhCvHashH P) (fdhCvG₁With P qH qS (fdhCvOH₁A P) (fdhCvOS₁ P) (fdhCvOT₁ P)) =
      some (fdhCvG₁With P qH qS (fdhCvOH₁U P) (fdhCvOS₁ P) (fdhCvOT₁ P)) :=
  useVar_eq_some_of (R := fdhCvG₁With P qH qS (fdhCvOH₁ P) (fdhCvOS₁ P) (fdhCvOT₁ P)) rfl
    (inlineLocal_eq_some_of rfl rfl rfl
      (by wfB_closed (fdhCvG₁With fdhCvPrims₀ 0 0 (fdhCvOH₁A fdhCvPrims₀) (fdhCvOS₁ fdhCvPrims₀) (fdhCvOT₁ fdhCvPrims₀)) via fdhCvSigMap P, (fun o : FdhCvOrc => o))
      rfl rfl rfl)
    (inlineLocal_eq_some_of rfl rfl rfl
      (by wfB_closed (fdhCvG₁With fdhCvPrims₀ 0 0 (fdhCvOH₁U fdhCvPrims₀) (fdhCvOS₁ fdhCvPrims₀) (fdhCvOT₁ fdhCvPrims₀)) via fdhCvSigMap P, (fun o : FdhCvOrc => o))
      rfl rfl rfl)

/-- `insertAssign` names the call of `hash` in `OS` `22`, at every instance. -/
theorem fdhCvG₁_insertAssignS (qH qS : ℕ) :
    insertAssign (some 1) [0, 1, 0] 22 (fdhCvHashS P) (fdhCvG₁With P qH qS (fdhCvOH₁U P) (fdhCvOS₁ P) (fdhCvOT₁ P)) =
      some (fdhCvG₁With P qH qS (fdhCvOH₁U P) (fdhCvOS₁A P) (fdhCvOT₁ P)) :=
  insertAssign_eq_some_of (b := fdhCvOS₁ P) rfl rfl
    (dropDead_eq_some_of rfl (fun h => by
        have h' := congrArg Pkg.sites h
        simp [fdhCvG₁With, fdhCvOS₁, fdhCvOS₁A] at h'
        all_goals cases h')
      (by wfB_closed (fdhCvG₁With fdhCvPrims₀ 0 0 (fdhCvOH₁U fdhCvPrims₀) (fdhCvOS₁A fdhCvPrims₀) (fdhCvOT₁ fdhCvPrims₀)) via fdhCvSigMap P, (fun o : FdhCvOrc => o))
      (by wfB_closed (fdhCvG₁With fdhCvPrims₀ 0 0 (fdhCvOH₁U fdhCvPrims₀) (fdhCvOS₁ fdhCvPrims₀) (fdhCvOT₁ fdhCvPrims₀)) via fdhCvSigMap P, (fun o : FdhCvOrc => o)) rfl rfl rfl rfl)

/-- `useVar` reads the name `22` of the call of `hash` in `OS`, at every instance. -/
theorem fdhCvG₁_useVarS (qH qS : ℕ) :
    useVar 22 (fdhCvHashS P) (fdhCvG₁With P qH qS (fdhCvOH₁U P) (fdhCvOS₁A P) (fdhCvOT₁ P)) =
      some (fdhCvG₁With P qH qS (fdhCvOH₁U P) (fdhCvOS₁U P) (fdhCvOT₁ P)) :=
  useVar_eq_some_of (R := fdhCvG₁With P qH qS (fdhCvOH₁U P) (fdhCvOS₁ P) (fdhCvOT₁ P)) rfl
    (inlineLocal_eq_some_of rfl rfl rfl
      (by wfB_closed (fdhCvG₁With fdhCvPrims₀ 0 0 (fdhCvOH₁U fdhCvPrims₀) (fdhCvOS₁A fdhCvPrims₀) (fdhCvOT₁ fdhCvPrims₀)) via fdhCvSigMap P, (fun o : FdhCvOrc => o))
      rfl rfl rfl)
    (inlineLocal_eq_some_of rfl rfl rfl
      (by wfB_closed (fdhCvG₁With fdhCvPrims₀ 0 0 (fdhCvOH₁U fdhCvPrims₀) (fdhCvOS₁U fdhCvPrims₀) (fdhCvOT₁ fdhCvPrims₀)) via fdhCvSigMap P, (fun o : FdhCvOrc => o))
      rfl rfl rfl)

/-- `insertAssign` names the call of `hash` in `OT` `23`, at every instance. -/
theorem fdhCvG₁_insertAssignT (qH qS : ℕ) :
    insertAssign (some 1) [1] 23 (fdhCvHashT P) (fdhCvG₁With P qH qS (fdhCvOH₁U P) (fdhCvOS₁U P) (fdhCvOT₁ P)) =
      some (fdhCvG₁With P qH qS (fdhCvOH₁U P) (fdhCvOS₁U P) (fdhCvOT₁A P)) :=
  insertAssign_eq_some_of (b := fdhCvOT₁ P) rfl rfl
    (dropDead_eq_some_of rfl (fun h => by
        have h' := congrArg Pkg.sites h
        simp [fdhCvG₁With, fdhCvOT₁, fdhCvOT₁A] at h'
        all_goals cases h')
      (by wfB_closed (fdhCvG₁With fdhCvPrims₀ 0 0 (fdhCvOH₁U fdhCvPrims₀) (fdhCvOS₁U fdhCvPrims₀) (fdhCvOT₁A fdhCvPrims₀)) via fdhCvSigMap P, (fun o : FdhCvOrc => o))
      (by wfB_closed (fdhCvG₁With fdhCvPrims₀ 0 0 (fdhCvOH₁U fdhCvPrims₀) (fdhCvOS₁U fdhCvPrims₀) (fdhCvOT₁ fdhCvPrims₀)) via fdhCvSigMap P, (fun o : FdhCvOrc => o)) rfl rfl rfl rfl)

/-- `useVar` reads the name `23` of the call of `hash` in `OT`, at every instance. -/
theorem fdhCvG₁_useVarT (qH qS : ℕ) :
    useVar 23 (fdhCvHashT P) (fdhCvG₁With P qH qS (fdhCvOH₁U P) (fdhCvOS₁U P) (fdhCvOT₁A P)) =
      some (fdhCvG₁With P qH qS (fdhCvOH₁U P) (fdhCvOS₁U P) (fdhCvOT₁U P)) :=
  useVar_eq_some_of (R := fdhCvG₁With P qH qS (fdhCvOH₁U P) (fdhCvOS₁U P) (fdhCvOT₁ P)) rfl
    (inlineLocal_eq_some_of rfl rfl rfl
      (by wfB_closed (fdhCvG₁With fdhCvPrims₀ 0 0 (fdhCvOH₁U fdhCvPrims₀) (fdhCvOS₁U fdhCvPrims₀) (fdhCvOT₁A fdhCvPrims₀)) via fdhCvSigMap P, (fun o : FdhCvOrc => o))
      rfl rfl rfl)
    (inlineLocal_eq_some_of rfl rfl rfl
      (by wfB_closed (fdhCvG₁With fdhCvPrims₀ 0 0 (fdhCvOH₁U fdhCvPrims₀) (fdhCvOS₁U fdhCvPrims₀) (fdhCvOT₁U fdhCvPrims₀)) via fdhCvSigMap P, (fun o : FdhCvOrc => o))
      rfl rfl rfl)

/-- **The context of the `crypto` step `rom(hash)`**: game 1 with the calls of `hash` in `OH` and
`OS` replaced by calls of the operation `O` and the test of `OT` by a call of `Oeq`. -/
noncomputable def fdhCvRomCtx (qH qS : ℕ) :
    CryptoCtx (fdhCvSig P) (fdhCvRomEquiv P) (fdhCvIface P qH qS) where
  init := []
  cells := []
  oracles :=
    .decl FdhCvOrc.Ogen []
      (.sample 1 FdhCvTy.seed
        (.assign 8 (.app FdhCvFn.pkgen [.var 1 []])
          (.assign 4 (.app FdhCvFn.skgen [.var 1 []]) (.ret [.var 8 []] 1))))
  sites :=
    [(1, .par
      (.par
        (.repl 0 0 (.decl FdhCvOrc.OH [(2, FdhCvTy.bitstring)]
          (.call [21] RomOp.O [.var 2 [.idx 0]] (.ret [.var 21 [.idx 0]] 2))))
        (.repl 1 1 (.decl FdhCvOrc.OS [(3, FdhCvTy.bitstring)]
          (.call [22] RomOp.O [.var 3 [.idx 1]]
            (.ret [.app FdhCvFn.invf [.var 4 [], .var 22 [.idx 1]]] 3)))))
      (.decl FdhCvOrc.OT [(5, FdhCvTy.bitstring), (6, FdhCvTy.D)]
        (.call [23] RomOp.Oeq [.var 5 [], .app FdhCvFn.f [.var 8 [], .var 6 []]]
          (.ite (.var 23 [])
            (.find
              (.cons [(7, 1)] [(3, [.var 7 []])]
                (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]]) .yield .nil)
              (.event FdhCvEv.forge [.app FdhCvFn.tuple_unit []] .yield))
            .yield))))]

/-- **`matchCtx` proposes the context** on game 1 with the calls named, at the closed instance,
evaluated by the kernel. -/
theorem fdhCvRomMatch :
    matchCtx (fdhCvRomEquiv fdhCvPrims₀) [.O, .Oeq] (fdhCvG₁Call fdhCvPrims₀ 0 0) =
      some (fdhCvRomCtx fdhCvPrims₀ 0 0) := by
  decide +kernel

/-- Game 1 with the right side of `rom` plugged into the context: a cell holds the table of the
random oracle, which `OH` and `OS` read and extend, and the test of `OT` reads. -/
noncomputable def fdhCvG₁R (qH qS : ℕ) : Game (fdhCvSig P) (fdhCvIface P qH qS) :=
  (fdhCvRomCtx P qH qS).plugPkg ((fdhCvRomEquiv P).rhs 0)

/-- **`crypto` accepts the context** on game 1 with the calls named, at every instance, and
returns the game with the right side of `rom` plugged. -/
theorem fdhCvG₁Call_crypto (qH qS : ℕ) :
    crypto (fdhCvRomEquiv P) (fdhCvRomCtx P qH qS) (fdhCvG₁Call P qH qS) =
      some (fdhCvG₁R P qH qS) := by
  have hplug : (fdhCvRomCtx P qH qS).plugPkg ((fdhCvRomEquiv P).lhs 0) = fdhCvG₁Call P qH qS :=
    by rfl
  unfold crypto cryptoSides
  split_ifs with hc
  · rfl
  · refine absurd ?_ hc
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨by rfl, by rfl⟩, by rfl⟩, by rfl⟩, by rfl⟩, by rfl⟩, by rfl⟩, hplug⟩

/-- The oracles of the FDH games form a finite type. -/
instance fdhCvOrc_fintype : Fintype FdhCvOrc :=
  ⟨{.Ogen, .OH, .OS, .OT}, fun o => by cases o <;> simp⟩

/-- The oracles of the interface of the FDH games form a finite type. -/
instance fdhCvIface_orc_fintype (qH qS : ℕ) : Fintype (fdhCvIface P qH qS).Orc :=
  fdhCvOrc_fintype

/-- The encodings of the interface give each declaration of game 1 with the key drawn first, with
any bodies, its arguments. -/
theorem fdhCvG₁With_argsSized (qH qS : ℕ) (bH bS bT : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))) :
    (fdhCvEnc P qH qS).ArgsSized (fdhCvG₁With P qH qS bH bS bT) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₁With, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- **Game 1 realizes the game with the right side of `rom` plugged**, with the bound of the
`crypto` step at the context `fdhCvRomCtx` (the bound of `fdhCvRomEquiv` at the call bound of the
context and the reduction of the environment): `eagerize` of the key, `insertAssign` and `useVar`
at the three call sites, all with bound `0`, then `crypto`. -/
theorem fdhCvG₁_indist_G₁R (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₁ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁R P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      (cryptoBound ρ (fdhCvEnc P qH qS) (fdhCvRomEquiv P) (fdhCvRomCtx P qH qS)) := by
  have hS := fdhCvG₁With_argsSized P qH qS
  have h₀ := eagerize_sound ρ (fdhCvEnc P qH qS) (fdhCvEnc_idx_nil P qH qS)
    (fdhCvG₁_eagerize P qH qS)
  have h₁ := insertAssign_sound ρ (fdhCvEnc P qH qS) (hS _ _ _) (fdhCvG₁_insertAssignH P qH qS)
  have h₂ := useVar_sound ρ (fdhCvEnc P qH qS) 21 _ (hS _ _ _) (fdhCvG₁_useVarH P qH qS)
  have h₃ := insertAssign_sound ρ (fdhCvEnc P qH qS) (hS _ _ _) (fdhCvG₁_insertAssignS P qH qS)
  have h₄ := useVar_sound ρ (fdhCvEnc P qH qS) 22 _ (hS _ _ _) (fdhCvG₁_useVarS P qH qS)
  have h₅ := insertAssign_sound ρ (fdhCvEnc P qH qS) (hS _ _ _) (fdhCvG₁_insertAssignT P qH qS)
  have h₆ := useVar_sound ρ (fdhCvEnc P qH qS) 23 _ (hS _ _ _) (fdhCvG₁_useVarT P qH qS)
  have h₇ := crypto_sound ρ (fdhCvEnc P qH qS) (fdhCvG₁Call_crypto P qH qS)
  have h := ((((((h₀.trans h₁).trans h₂).trans h₃).trans h₄).trans h₅).trans h₆).trans h₇
  simpa using h

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.DropBranch
public import CatCryptCore.GameLang.Pass.InsertFind
public import CatCryptCore.GameLang.Pass.MergeArrays
public import CatCryptCore.GameLang.Pass.Replace
public import CatCryptCore.GameLang.Seq

/-!
# The certified passes as steps of the checker

The checker of game sequences (`Seq.run`, core `GameLang/Seq.lean`) takes a pass defined above
its module as a certified pass (`PassCert`: the pass, its hypothesis, its bound and its
soundness) through the step `Step.cert`. This module gives the certified passes of the
game language and the steps that carry them:

* `insertFind s p q` and `insertLet s p pat m` (`Pass/InsertFind.lean`), CryptoVerif's `insert`
  of a `find` or of a pattern match whose branches continue alike, at bound `0`;
* `replace R n t M prem h` (`Pass/Replace.lean`), CryptoVerif's `replace`, at bound `0`;
* `mergeArrays x ys` (`Pass/MergeArrays.lean`), CryptoVerif's `merge_arrays`, at bound `0` with
  sized encoded arguments as hypothesis;
* `dropBranch X b₀ j` (`Pass/DropBranch.lean`), CryptoVerif's `merge branches` as the drop of a
  branch of a `find`, at bound `0` with the simulation of the two bodies as hypothesis
  (`DropBranchHyp`).

Each step is `Step.cert` of its certified pass, so `Seq.run`, `Seq.sound`, `Seq.sound_typed`
(`GameLang/SeqTyped.lean`) and the check on codes (`Seq.check`, `GameLang/Check.lean`) cover it
without a further proof; its bound is `0` (`Step.insertFind_bound`, …).

## Main definitions

* `PassCert.insertFind`, `PassCert.insertLet`, `PassCert.replace`, `PassCert.mergeArrays`,
  `PassCert.dropBranch` — the certified passes.
* `Step.insertFind`, `Step.insertLet`, `Step.replace`, `Step.mergeArrays`, `Step.dropBranch` —
  the steps.

## Main results

* `Step.insertFind_run`, `Step.insertLet_run`, `Step.replace_run`, `Step.mergeArrays_run`,
  `Step.dropBranch_run` — the checker at the steps.
* `Step.insertFind_bound`, `Step.insertLet_bound`, `Step.replace_bound`,
  `Step.mergeArrays_bound`, `Step.dropBranch_bound` — the bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {I : CvIface}

/-! ## Certified passes -/

/-- The certified pass of `insertFind s p q`: hypothesis `True`, bound `0`
(`insertFind_sound`). -/
def PassCert.insertFind (s : Option Site) (p : Path) (q : FindQ S) : PassCert S I where
  pass := GameLang.insertFind s p q
  Hyp _ _ _ := True
  bound _ _ _ _ _ := 0
  sound ρ enc _ _ _ _ h := insertFind_sound ρ enc h

/-- The certified pass of `insertLet s p pat m`: hypothesis `True`, bound `0`
(`insertLet_sound`). -/
def PassCert.insertLet (s : Option Site) (p : Path) (pat : Pat S) (m : Exp S) : PassCert S I where
  pass := GameLang.insertLet s p pat m
  Hyp _ _ _ := True
  bound _ _ _ _ _ := 0
  sound ρ enc _ _ _ _ h := insertLet_sound ρ enc h

/-- The certified pass of `replace R n t M prem h`: hypothesis `True`, bound `0`
(`replace_sound`). -/
def PassCert.replace (R : RuleSet S) (n : ℕ) (t M : Exp S) (prem : PathFacts S)
    (h : SimpHints) : PassCert S I where
  pass := GameLang.replace R n t M prem h
  Hyp _ _ _ := True
  bound _ _ _ _ _ := 0
  sound ρ enc _ _ _ _ hs := replace_sound ρ enc hs

/-- The certified pass of `mergeArrays x ys`: hypothesis the sized encoded arguments, bound `0`
(`mergeArrays_sound`). -/
def PassCert.mergeArrays (x : Var) (ys : List Var) : PassCert S I where
  pass := GameLang.mergeArrays x ys
  Hyp _ enc G := enc.ArgsSized G
  bound _ _ _ _ _ := 0
  sound ρ enc _ _ _ hH h := mergeArrays_sound ρ enc hH h

/-- The certified pass of `dropBranch X b₀ j`: hypothesis `DropBranchHyp`, bound `0`
(`dropBranch_sound`). -/
def PassCert.dropBranch (X : List Var) (b₀ : Body S (ImpSig.empty S)) (j : ℕ) :
    PassCert S I where
  pass := GameLang.dropBranch X b₀ j
  Hyp ρ enc G := DropBranchHyp ρ enc X b₀ j G
  bound _ _ _ _ _ := 0
  sound ρ enc _ _ _ hH h := dropBranch_sound ρ enc hH h

/-! ## Steps -/

namespace Step

variable {Sd : Exp S → Exp S → PathFacts S → Prop}

/-- **The step `insertFind s p q`**: CryptoVerif's `insert` of a `find` over the branch
conditions `q` at the path `p` of the site `s`. -/
def insertFind (s : Option Site) (p : Path) (q : FindQ S) : Step S I Sd :=
  .cert (.insertFind s p q)

/-- **The step `insertLet s p pat m`**: CryptoVerif's `insert` of a pattern match at the path `p`
of the site `s`. -/
def insertLet (s : Option Site) (p : Path) (pat : Pat S) (m : Exp S) : Step S I Sd :=
  .cert (.insertLet s p pat m)

/-- **The step `replace R n t M prem h`**: CryptoVerif's `replace` of `t` by `M` under the
premises `prem`, checked by equal normal forms under `R`. -/
def replace (R : RuleSet S) (n : ℕ) (t M : Exp S) (prem : PathFacts S) (h : SimpHints) :
    Step S I Sd :=
  .cert (.replace R n t M prem h)

/-- **The step `mergeArrays x ys`**: CryptoVerif's `merge_arrays` of the arrays `ys` into `x`. -/
def mergeArrays (x : Var) (ys : List Var) : Step S I Sd :=
  .cert (.mergeArrays x ys)

/-- **The step `dropBranch X b₀ j`**: CryptoVerif's `merge branches`, the branch `j` of the
`find` `b₀` dropped, compared through the games erasing `X`. -/
def dropBranch (X : List Var) (b₀ : Body S (ImpSig.empty S)) (j : ℕ) : Step S I Sd :=
  .cert (.dropBranch X b₀ j)

/-- The checker at the step `mergeArrays`. -/
theorem mergeArrays_run (x : Var) (ys : List Var) (G : Game S I) :
    (mergeArrays (Sd := Sd) x ys).run G =
      (GameLang.mergeArrays x ys G).bind fun G' => if G'.wfB then some G' else none :=
  rfl

/-- The checker at the step `dropBranch`. -/
theorem dropBranch_run (X : List Var) (b₀ : Body S (ImpSig.empty S)) (j : ℕ) (G : Game S I) :
    (dropBranch (Sd := Sd) X b₀ j).run G =
      (GameLang.dropBranch X b₀ j G).bind fun G' => if G'.wfB then some G' else none :=
  rfl

/-- The checker at the step `insertFind`. -/
theorem insertFind_run (s : Option Site) (p : Path) (q : FindQ S) (G : Game S I) :
    (insertFind (Sd := Sd) s p q).run G =
      (GameLang.insertFind s p q G).bind fun G' => if G'.wfB then some G' else none :=
  rfl

/-- The checker at the step `insertLet`. -/
theorem insertLet_run (s : Option Site) (p : Path) (pat : Pat S) (m : Exp S) (G : Game S I) :
    (insertLet (Sd := Sd) s p pat m).run G =
      (GameLang.insertLet s p pat m G).bind fun G' => if G'.wfB then some G' else none :=
  rfl

/-- The checker at the step `replace`. -/
theorem replace_run (R : RuleSet S) (n : ℕ) (t M : Exp S) (prem : PathFacts S) (h : SimpHints)
    (G : Game S I) :
    (replace (Sd := Sd) R n t M prem h).run G =
      (GameLang.replace R n t M prem h G).bind fun G' => if G'.wfB then some G' else none :=
  rfl

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- The bound of the step `insertFind` is `0`. -/
theorem insertFind_bound (s : Option Site) (p : Path) (q : FindQ S) (G : Game S I) :
    (insertFind (Sd := Sd) s p q).bound ρ enc G = fun _ _ => 0 :=
  rfl

/-- The bound of the step `insertLet` is `0`. -/
theorem insertLet_bound (s : Option Site) (p : Path) (pat : Pat S) (m : Exp S) (G : Game S I) :
    (insertLet (Sd := Sd) s p pat m).bound ρ enc G = fun _ _ => 0 :=
  rfl

/-- The bound of the step `replace` is `0`. -/
theorem replace_bound (R : RuleSet S) (n : ℕ) (t M : Exp S) (prem : PathFacts S)
    (h : SimpHints) (G : Game S I) :
    (replace (Sd := Sd) R n t M prem h).bound ρ enc G = fun _ _ => 0 :=
  rfl

/-- The bound of the step `mergeArrays` is `0`. -/
theorem mergeArrays_bound (x : Var) (ys : List Var) (G : Game S I) :
    (mergeArrays (Sd := Sd) x ys).bound ρ enc G = fun _ _ => 0 :=
  rfl

/-- The bound of the step `dropBranch` is `0`. -/
theorem dropBranch_bound (X : List Var) (b₀ : Body S (ImpSig.empty S)) (j : ℕ) (G : Game S I) :
    (dropBranch (Sd := Sd) X b₀ j).bound ρ enc G = fun _ _ => 0 :=
  rfl

end Step

end CatCrypt.GameLang

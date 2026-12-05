/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Runs
public import CatCryptCore.GameLang.RunsSiteIdx

/-!
# The check of call-local variables

The check that the variables of a list `X` are *call-local*: read, in the body that defines
them, only at the current replication indices after their definition on the same path. The check
of a package runs each oracle set under the replication indices of its site (`Pkg.siteIdx`),
which need no well-formedness check.

## Main results

* `locRd`, `Exp.locOk`, `FindBr.locOk`, `Body.locB`, `Branches.locB`, `OSet.locB`, `Pkg.locB` —
  the check that the variables of `X` are call-local.
* `guardOffX` — the side condition that no guard reads a variable of `X`.
* `Branches.locB_query`, `OSet.locB_inst?` — the branch conditions and the bodies of instances
  of checked branches and oracle sets pass the check.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-- Whether a read `x[Ĩ]`, or its definedness test, is allowed for the call-local variables `X`
under the replication indices `cur`, after the definitions `L` of the path: `x` is not in `X`,
or it is defined on the path and read at the current indices. -/
def locRd (X : List Var) (cur : List RepIdx) (L : List Var) (x : Var) (ix : List (Exp S)) :
    Bool :=
  !X.contains x || (L.contains x && ix == cur.map .idx)

mutual

/-- Whether every read of a term is allowed by `locRd`. -/
def Exp.locOk (X : List Var) (cur : List RepIdx) (L : List Var) : Exp S → Bool
  | .var x ix => locRd X cur L x ix && Exp.locOkList X cur L ix
  | .idx _ => true
  | .cell _ => true
  | .isDef x ix => locRd X cur L x ix && Exp.locOkList X cur L ix
  | .app _ args => Exp.locOkList X cur L args

/-- `Exp.locOk` on every term of a list. -/
def Exp.locOkList (X : List Var) (cur : List RepIdx) (L : List Var) : List (Exp S) → Bool
  | [] => true
  | m :: ms => m.locOk X cur L && Exp.locOkList X cur L ms

end

/-- Whether no variable of `X` occurs in a pattern. -/
def Pat.offX (X : List Var) (p : Pat S) : Bool := X.all fun x => !p.occurs x

/-- Whether the `defined` conditions and the condition of a `find` branch read only as
`locRd` allows, with the index variables of the branch defined: the `find` writes them at the
current indices before it evaluates the condition. -/
def FindBr.locOk (X : List Var) (cur : List RepIdx) (L : List Var) (br : FindBr S) : Bool :=
  br.2.1.all (fun d => locRd X cur (br.1.map Prod.fst ++ L) d.1 d.2 &&
      Exp.locOkList X cur (br.1.map Prod.fst ++ L) d.2) &&
    br.2.2.locOk X cur (br.1.map Prod.fst ++ L)

mutual

/-- **The check of call-local variables in a body**, under the replication indices `cur` and
the variables `L` defined on the path: every term reads the variables of `X` only after their
definition on the path and at the current indices, and no pattern reads a variable of `X`. -/
def Body.locB (X : List Var) (cur : List RepIdx) (L : List Var) : Body S Imp → Bool
  | .ret ms _ => Exp.locOkList X cur L ms
  | .yield => true
  | .abort _ => true
  | .sample x _ k => k.locB X cur (x :: L)
  | .assign x m k => m.locOk X cur L && k.locB X cur (x :: L)
  | .letPat p m k₁ k₂ => m.locOk X cur L && p.offX X && k₁.locB X cur L && k₂.locB X cur L
  | .setCell _ m k => m.locOk X cur L && k.locB X cur L
  | .ite c k₁ k₂ => c.locOk X cur L && k₁.locB X cur L && k₂.locB X cur L
  | .find bs k => Branches.locB X cur L bs && k.locB X cur L
  | .event _ ms k => Exp.locOkList X cur L ms && k.locB X cur L
  | .insert _ ms k => Exp.locOkList X cur L ms && k.locB X cur L
  | .get _ ps c k₁ k₂ =>
    ps.all (Pat.offX X) && c.locOk X cur L && k₁.locB X cur L && k₂.locB X cur L
  | .call _ _ ms k => Exp.locOkList X cur L ms && k.locB X cur L
  | .hybrid _ _ b₁ b₀ => b₁.locB X cur L && b₀.locB X cur L

/-- The check of call-local variables in the branches of a `find`: the body of a branch is
checked with the index variables of the branch defined, since the `find` writes them at the
current indices. -/
def Branches.locB (X : List Var) (cur : List RepIdx) (L : List Var) : Branches S Imp → Bool
  | .nil => true
  | .cons us defd c k rest =>
    FindBr.locOk X cur L (us, defd, c) && k.locB X cur (us.map Prod.fst ++ L) &&
      Branches.locB X cur L rest

end

/-- The branch conditions of branches passing the check pass `FindBr.locOk`. -/
theorem Branches.locB_query (X : List Var) (cur : List RepIdx) (L : List Var) :
    ∀ bs : Branches S Imp, Branches.locB X cur L bs = true →
      ∀ br ∈ bs.query, FindBr.locOk X cur L br = true
  | .nil, _, br, hbr => by simp [Branches.query] at hbr
  | .cons us defd c k rest, h, br, hbr => by
    simp only [Branches.locB, Bool.and_eq_true] at h
    simp only [Branches.query, List.mem_cons] at hbr
    rcases hbr with rfl | hbr
    · exact h.1.1
    · exact Branches.locB_query X cur L rest h.2 br hbr

/-- The check of call-local variables in the declarations of an oracle set under the
replication indices `cur`: each body passes `Body.locB` with its arguments defined. -/
def OSet.locB (X : List Var) (cur : List RepIdx) : OSet S Imp I → Bool
  | .nil => true
  | .par Q₁ Q₂ => Q₁.locB X cur && Q₂.locB X cur
  | .repl i _ Q => Q.locB X (cur ++ [i])
  | .decl _ xs b _ => b.locB X cur (xs.map Prod.fst)

/-- **The check of call-local variables in a package**: the initial oracle set under no
replication index, and the oracle set of each site under the replication indices of the site. -/
def Pkg.locB (X : List Var) (P : Pkg S Imp I) : Bool :=
  P.oracles.locB X [] && P.sites.all fun e => match P.siteIdx e.1 with
    | some cur => e.2.locB X cur
    | none => true

/-- The side condition of erasing `X` on a declaration: no term of its guard reads a variable
of `X`. -/
def guardOffX (X : List Var) (_ : List (Var × S.Ty)) (_ : Body S Imp) (g : List (Exp S)) :
    Bool :=
  g.all fun c => X.all fun y => !c.occurs y

section Inst

variable (ρ : ParamVal)

/-- The body of an instance of an oracle set passing the check, at the indices of the instance,
passes `Body.locB` with its arguments defined. -/
theorem OSet.locB_inst? (X : List Var) : ∀ (Q : OSet S Imp I) (ιo : IdxEnv) (o : I.Orc)
    (ĩ : List ℕ) (ι : IdxEnv) (xs : List (Var × S.Ty)) (b : Body S Imp),
    Q.locB X (ιo.map Prod.fst) = true → Q.inst? ρ ιo o ĩ = some (ι, xs, b) →
    b.locB X (ι.map Prod.fst) (xs.map Prod.fst) = true
  | .nil, _, _, _, _, _, _, _, h => by simp [OSet.inst?] at h
  | .par Q₁ Q₂, ιo, o, ĩ, ι, xs, b, hc, h => by
    simp only [OSet.locB, Bool.and_eq_true] at hc
    simp only [OSet.inst?] at h
    cases h₁ : Q₁.inst? ρ ιo o ĩ with
    | some v =>
      rw [h₁, Option.some_or] at h
      cases h
      exact OSet.locB_inst? X Q₁ ιo o ĩ ι xs b hc.1 h₁
    | none =>
      rw [h₁, Option.none_or] at h
      exact OSet.locB_inst? X Q₂ ιo o ĩ ι xs b hc.2 h
  | .repl i n Q, ιo, o, [], _, _, _, _, h => by simp [OSet.inst?] at h
  | .repl i n Q, ιo, o, v :: ĩ, ι, xs, b, hc, h => by
    simp only [OSet.inst?] at h
    split_ifs at h
    exact OSet.locB_inst? X Q (ιo ++ [(i, v)]) o ĩ ι xs b (by simpa [OSet.locB] using hc) h
  | .decl o' xs' b' g, ιo, o, ĩ, ι, xs, b, hc, h => by
    simp only [OSet.inst?] at h
    split_ifs at h
    cases h
    exact hc

end Inst

end CatCrypt.GameLang

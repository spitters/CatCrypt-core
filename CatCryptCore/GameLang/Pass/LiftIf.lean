/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Local
public import CatCryptCore.GameLang.Pass.Swap

/-!
# Lifting a conditional out of a term

The `if_fun` case of CryptoVerif's `expand`, as a pass of the game language. A function symbol
whose interpretation is a conditional on a Boolean (`IfSym`) is lifted out of the term of an
assignment: `x <- C[ifF(b, t₁, t₂)]; k` becomes `if b then x <- C[t₁]; k else x <- C[t₂]; k`,
with the continuation duplicated. Terms are total and deterministic, so the two bodies have equal
runs (`Body.LEq`) and the pass is exact.

## Main results

* `IfSym` — a function symbol interpreted as a conditional.
* `Exp.firstApp`, `Exp.eval_replT` — the first application of a symbol to three terms in a term,
  and the value of a term with a subterm replaced by a term of equal value.
* `Body.liftIfNode`, `Body.leq_liftIfNode`, `Body.liftIfAt`, `liftIf`, `liftIf_sound`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-- A function symbol of arity three interpreted as a conditional on its first argument.

The field `interp_ite` returns an argument at every triple of values, including branches whose
type is not the result type of `fn`. A signature that coerces ill-typed arguments to a default
value, such as `PrimSig.toCvSigTot`, interprets `fn` at a result of the type `S.cod fn` only, so
the record has no instance there and none at the four CryptoVerif imports; the pass `liftIf` is
therefore not available at those imports until the law is stated at typed branches. -/
structure IfSym (S : CvSig) where
  /-- The symbol. -/
  fn : S.Fn
  /-- Its interpretation: the second argument when the first is true, else the third. -/
  interp_ite : ∀ v v₁ v₂ : Val S,
    S.interp fn [v, v₁, v₂] = if v = S.boolVal true then v₁ else v₂

mutual

/-- The arguments of the first application of `f` to three terms in a term, in prefix order. -/
def Exp.firstApp (f : S.Fn) : Exp S → Option (Exp S × Exp S × Exp S)
  | .var _ ix => Exp.firstAppList f ix
  | .idx _ => none
  | .cell _ => none
  | .isDef _ ix => Exp.firstAppList f ix
  | .app g args =>
    match args with
    | [b, t₁, t₂] => if g = f then some (b, t₁, t₂) else Exp.firstAppList f args
    | _ => Exp.firstAppList f args

/-- `Exp.firstApp` in a list of terms. -/
def Exp.firstAppList (f : S.Fn) : List (Exp S) → Option (Exp S × Exp S × Exp S)
  | [] => none
  | m :: ms => (m.firstApp f).or (Exp.firstAppList f ms)

end

section ReplT

variable {A t : Exp S} {e : ExpEnv S}

mutual

/-- Replacing a subterm by a term of equal value keeps the value of a term. -/
theorem Exp.eval_replT (h : t.eval e = A.eval e) :
    ∀ m : Exp S, (Exp.replT A t m).eval e = m.eval e
  | .var y ix => by
    rw [Exp.replT, Exp.replHead]
    split_ifs with hA
    · rw [h, hA]
    · rw [Exp.eval, Exp.eval, Exp.evalList_replT h ix]
  | .idx i => by
    rw [Exp.replT, Exp.replHead]
    split_ifs with hA
    · rw [h, hA]
    · rfl
  | .cell c => by
    rw [Exp.replT, Exp.replHead]
    split_ifs with hA
    · rw [h, hA]
    · rfl
  | .isDef y ix => by
    rw [Exp.replT, Exp.replHead]
    split_ifs with hA
    · rw [h, hA]
    · rw [Exp.eval, Exp.eval, Exp.evalList_replT h ix]
  | .app f args => by
    rw [Exp.replT, Exp.replHead]
    split_ifs with hA
    · rw [h, hA]
    · rw [Exp.eval, Exp.eval, Exp.evalList_replT h args]

/-- `Exp.eval_replT` on lists of terms. -/
theorem Exp.evalList_replT (h : t.eval e = A.eval e) :
    ∀ ms : List (Exp S), Exp.evalList e (Exp.replTList A t ms) = Exp.evalList e ms
  | [] => rfl
  | m :: ms => by
    rw [Exp.replTList, Exp.evalList, Exp.evalList, Exp.eval_replT h m, Exp.evalList_replT h ms]

end

end ReplT

/-- The node map of `liftIf`: an assignment whose term contains an application of `F.fn` becomes
an `if` on its first argument, with the application replaced by the second argument in the then
branch and by the third in the else branch, and the continuation duplicated. -/
def Body.liftIfNode (F : IfSym S) : Body S Imp → Option (Body S Imp)
  | .assign x m k =>
    match m.firstApp F.fn with
    | some (b, t₁, t₂) =>
      some (.ite b (.assign x (Exp.replT (.app F.fn [b, t₁, t₂]) t₁ m) k)
        (.assign x (Exp.replT (.app F.fn [b, t₁, t₂]) t₂ m) k))
    | none => none
  | _ => none

section LiftSound

variable {ρ : ParamVal}

/-- Unfolding lemma of `Body.lower` at an assignment: its run is the run of the write of the
value of its term. -/
theorem Body.runL_assign (ι : IdxEnv) (x : Var) (m : Exp S) (k : Body S (ImpSig.empty S))
    (s : HSt S) : runL ρ ((Body.assign x m k).lower ρ ι) s =
      runL ρ (.liftBind (CvOp.write ι.vals [(x, m.eval (s.1.env ι))]) fun _ => k.lower ρ ι) s :=
  rfl

/-- An assignment and its image under `Body.liftIfNode` have equal runs. -/
theorem Body.leq_liftIfNode (F : IfSym S) {b b' : Body S (ImpSig.empty S)}
    (h : b.liftIfNode F = some b') : Body.LEq ρ b b' := by
  cases b with
  | assign x m k =>
    simp only [Body.liftIfNode] at h
    split at h
    · rename_i c t₁ t₂ _
      cases h
      intro ι s
      have hA : (Exp.app F.fn [c, t₁, t₂]).eval (s.1.env ι) =
          if c.eval (s.1.env ι) = S.boolVal true then t₁.eval (s.1.env ι)
          else t₂.eval (s.1.env ι) := by
        simp [Exp.eval, Exp.evalList, F.interp_ite]
      have h2 : runL ρ ((Body.ite c (.assign x (Exp.replT (.app F.fn [c, t₁, t₂]) t₁ m) k)
          (.assign x (Exp.replT (.app F.fn [c, t₁, t₂]) t₂ m) k)).lower ρ ι) s =
          runL ρ (if c.eval (s.1.env ι) = S.boolVal true then
            (Body.assign x (Exp.replT (.app F.fn [c, t₁, t₂]) t₁ m) k).lower ρ ι
            else (Body.assign x (Exp.replT (.app F.fn [c, t₁, t₂]) t₂ m) k).lower ρ ι) s := rfl
      rw [h2, Body.runL_assign]
      split_ifs with hc
      · rw [Body.runL_assign, Exp.eval_replT (by simp [hA, hc])]
      · rw [Body.runL_assign, Exp.eval_replT (by simp [hA, hc])]
    · cases h
  | _ => simp [Body.liftIfNode] at h

end LiftSound

/-- The body with `Body.liftIfNode` applied at the path `p`; the body itself when the path leads
nowhere or the node is refused. -/
def Body.liftIfAt (F : IfSym S) : Path → Body S Imp → Body S Imp
  | [], b => tryNode (Body.liftIfNode F) b
  | n :: p, b => match b.child? n with
    | some c => b.setChild n (Body.liftIfAt F p c)
    | none => b

/-- A lift at a path keeps the runs. -/
theorem Body.leq_liftIfAt {ρ : ParamVal} (F : IfSym S) :
    ∀ (p : Path) (b : Body S (ImpSig.empty S)), Body.LEq ρ b (b.liftIfAt F p)
  | [], b => tryNode_leq (fun _ _ h => Body.leq_liftIfNode F h) b
  | n :: p, b => by
    rw [Body.liftIfAt]
    split
    · rename_i c hc
      exact Body.leq_setChild b n c _ hc (Body.leq_liftIfAt F p c)
    · exact Body.LEq.refl ρ b

/-- **CryptoVerif's `if_fun` expansion.** The conditional `F` lifted out of the assignment at the
body path `p` of every declaration; `none` when no body changes. -/
def liftIf (F : IfSym S) (p : Path) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  if P.mapBody (Body.liftIfAt F p) = P then none else some (P.mapBody (Body.liftIfAt F p))

/-- **Soundness of `liftIf`.** A game and the game `liftIf F p` returns are indistinguishable with
bound `0`. -/
theorem liftIf_sound (ρ : ParamVal) (enc : ExportEnc S I) {G G' : Game S I} (F : IfSym S)
    (p : Path) (h : liftIf F p G = some G') :
    Indist (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold liftIf at h
  split_ifs at h
  cases h
  exact Pkg.indist_of_leq ρ enc G _ (Body.leq_liftIfAt F p)

end CatCrypt.GameLang

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Swap

/-!
# Insertion of a test

CryptoVerif's `insert` of a test, as a pass of the game language. `insertTest s p c` replaces the
body `b` at the path `p` of the oracle set of the site `s` by `if c then b else b`, with the body
duplicated in both branches. The branches then carry the truth value of `c` as a branch fact for
later passes. A test whose branches are equal has the runs of its branch (`Body.LEq`), so the pass
is exact.

The pass is checked by its inverse: the bottom-up rewrite by `Body.iteSame c`, which replaces each
test `if c then k else k` by `k`, maps the result back to the game.

## Main results

* `Body.leq_ite_self` — a test with equal branches has the runs of its branch.
* `Body.iteSame`, `Body.leq_iteSame` — the node map of the inverse and its soundness.
* `insertTest`, `insertTest_sound`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-- The node map of the inverse of `insertTest`: a test on `c` with equal branches becomes its
branch. -/
def Body.iteSame (c : Exp S) : Body S Imp → Option (Body S Imp)
  | .ite c' k₁ k₂ => if c' = c ∧ k₁ = k₂ then some k₁ else none
  | _ => none

section InsertSound

variable {ρ : ParamVal}

/-- A test with equal branches has the runs of its branch. -/
theorem Body.leq_ite_self (c : Exp S) (k : Body S (ImpSig.empty S)) :
    Body.LEq ρ (.ite c k k) k := by
  intro ι s
  have h : runL ρ ((Body.ite c k k).lower ρ ι) s =
      runL ρ (if c.eval (s.1.env ι) = S.boolVal true then k.lower ρ ι else k.lower ρ ι) s := rfl
  rw [h, ite_self]

/-- A test and its image under `Body.iteSame` have equal runs. -/
theorem Body.leq_iteSame (c : Exp S) {b b' : Body S (ImpSig.empty S)}
    (h : b.iteSame c = some b') : Body.LEq ρ b b' := by
  cases b with
  | ite c' k₁ k₂ =>
    simp only [Body.iteSame] at h
    split_ifs at h with hc
    cases h
    obtain ⟨-, rfl⟩ := hc
    exact Body.leq_ite_self c' _
  | _ => simp [Body.iteSame] at h

end InsertSound

/-- **Insertion of a test.** The body `b` at the path `p` of the oracle set of the site `s`
replaced by `if c then b else b`, when the rewrite by `Body.iteSame c` maps the result back to the
package; `none` otherwise. -/
def insertTest (s : Option Site) (p : Path) (c : Exp S) (P : Pkg S Imp I) :
    Option (Pkg S Imp I) :=
  match P.at? s p with
  | none => none
  | some b =>
    if (P.replace s p (.ite c b b)).mapBody (Body.rw (Body.iteSame c)) = P then
      some (P.replace s p (.ite c b b))
    else none

/-- **Soundness of `insertTest`.** A game and the game `insertTest` returns are indistinguishable
with bound `0`. -/
theorem insertTest_sound (ρ : ParamVal) (enc : ExportEnc S I) {G G' : Game S I}
    (s : Option Site) (p : Path) (c : Exp S) (h : insertTest s p c G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold insertTest at h
  split at h
  · cases h
  · rename_i b _
    split_ifs at h with hd
    cases h
    have hr := Pkg.realizes_of_leq ρ enc (G.replace s p (.ite c b b)) (Body.rw (Body.iteSame c))
      (Body.leq_rw fun _ _ h => Body.leq_iteSame c h)
    rw [hd] at hr
    exact fun ζ => (hr ζ).symm

end CatCrypt.GameLang

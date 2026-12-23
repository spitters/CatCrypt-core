/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Rule

/-!
# The deduction procedure of `sq_crypto`

Boolean checks of the side conditions of the syntactic criterion `SimProto.deduces_of_proj`
that do not depend on the game state, with their soundness theorems, and the forms of the
`crypto` rule that `sq_crypto` applies. On a simulator whose terms are concrete up to the
offsets and indices at the leaves, each check reduces to `true` by evaluation, so the kernel
checks the proof `rfl`.

## Main results

* `DTm.allFin`, `DTm.prevFreeB`, `DTm.simNamesB` — the conjunction over `Fin n`, the check
  that a term has no `prev` node, and the check that it samples no owned name.
* `DTm.prevFree_of_prevFreeB`, `DTm.simNames_of_simNamesB` — their soundness.
* `SimProto.stepPre_of_forall` — against a side whose oracle computes its template at every
  state, every activation meets the precondition.
* `SimProto.deduces_of_check` — the criterion with the Boolean checks and the trivial
  invariant: the soundness theorem of the procedure.
* `crypto_rule_le` — the `crypto` rule with a bound that dominates the advantage of the
  reduction.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N}

namespace DTm

/-- The conjunction of `p 0, …, p (n - 1)`. -/
def allFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p 0 && allFin n fun j => p j.succ

/-- Every conjunct of a true `allFin` is true. -/
theorem allFin_spec : ∀ (n : ℕ) (p : Fin n → Bool), allFin n p = true → ∀ j, p j = true
  | 0, _, _, j => j.elim0
  | n + 1, p, h, j => by
    simp only [allFin, Bool.and_eq_true] at h
    refine Fin.cases h.1 (fun k => allFin_spec n (fun j => p j.succ) h.2 k) j

variable {I : GameIface N F} {A : ActSig}

/-- Whether a term has no `prev` node. -/
def prevFreeB : DTm I A → Bool
  | name _ _ => true
  | cst _ => true
  | bool _ => true
  | input => true
  | fn _ t => t.prevFreeB
  | hash _ t k => t.prevFreeB && k.prevFreeB
  | pair t u => t.prevFreeB && u.prevFreeB
  | fst t => t.prevFreeB
  | snd t => t.prevFreeB
  | eq t u => t.prevFreeB && u.prevFreeB
  | ite c t e => c.prevFreeB && t.prevFreeB && e.prevFreeB
  | call _ _ args => allFin _ fun j => (args j).prevFreeB
  | letv d body => d.prevFreeB && body.prevFreeB
  | slot _ => true
  | prev _ _ => false

/-- **Soundness of `prevFreeB`.** -/
theorem prevFree_of_prevFreeB (d : DTm I A) (h : d.prevFreeB = true) : d.PrevFree := by
  induction d with
  | call o ix args ih => exact fun j => ih j (allFin_spec _ _ h j)
  | _ => simp_all [prevFreeB, PrevFree]

/-- Whether a term samples no name that `owns` marks. -/
def simNamesB (owns : (s : N.Sym) → N.Idx s → Bool) : DTm I A → Bool
  | name s i => !owns s i
  | cst _ => true
  | bool _ => true
  | input => true
  | fn _ t => t.simNamesB owns
  | hash _ t k => t.simNamesB owns && k.simNamesB owns
  | pair t u => t.simNamesB owns && u.simNamesB owns
  | fst t => t.simNamesB owns
  | snd t => t.simNamesB owns
  | eq t u => t.simNamesB owns && u.simNamesB owns
  | ite c t e => c.simNamesB owns && t.simNamesB owns && e.simNamesB owns
  | call _ _ args => allFin _ fun j => (args j).simNamesB owns
  | letv d body => d.simNamesB owns && body.simNamesB owns
  | slot _ => true
  | prev _ _ => true

/-- **Soundness of `simNamesB`.** A term that samples no name the lens of the side `S` owns
satisfies `SimNames`. -/
theorem simNames_of_simNamesB (S : EquivSide I) (d : DTm I A)
    (h : d.simNamesB S.lens.owns = true) : d.SimNames S := by
  induction d with
  | call o ix args ih => exact fun j => ih j (allFin_spec _ _ h j)
  | _ => simp_all [simNamesB, SimNames]

end DTm

namespace SimProto

variable {I : GameIface N F} {A : ActSig}

/-- Against a side whose oracle computes its template at every key, state and call, every
activation of a simulator meets the precondition. -/
theorem stepPre_of_forall (S : EquivSide I) (hS : ∀ k s o ix args, S.pre k s o ix args)
    (D : SimProto I A) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) :
    D.StepPre S ν h e :=
  ⟨DTm.pre_of_forall S hS _ _ _ _ _ _, fun _ => DTm.pre_of_forall S hS _ _ _ _ _ _⟩

/-- **Soundness of the deduction procedure.** A simulator deduces `P` against the side `S`
under the trivial invariant when the templates of `S` do not read the input, the checks
`prevFreeB` and `simNamesB` hold at every instance, its protocol terms on `S` are the terms of
`P`, it has the dependencies of `P`, and every enabled activation meets the precondition. -/
theorem deduces_of_check (S : EquivSide I) (D : SimProto I A) (P : SqProto N F A)
    (hS : DTm.TmplInputFree S)
    (hfree : ∀ a i, ((D.cond a i).prevFreeB && (D.out a i).prevFreeB) = true)
    (hc : ∀ a i, (D.cond a i).proj S [] = P.cond a i)
    (ho : ∀ a i, (D.out a i).proj S [] = P.out a i)
    (hdep : D.dep = P.dep)
    (hnames : ∀ a i, ((D.cond a i).simNamesB S.lens.owns &&
      (D.out a i).simNamesB S.lens.owns) = true)
    (hpre : ∀ ν h e, P.Enabled h e.act e.ix → D.StepPre S ν h e) :
    D.Deduces S P fun _ _ => True := by
  refine deduces_of_proj S D P _ hS (fun a i => ?_) hc ho hdep (fun a i => ?_)
    (fun _ => trivial) (fun _ _ _ _ => trivial) (fun ν h e _ hen => hpre ν h e hen)
  · have h := hfree a i
    simp only [Bool.and_eq_true] at h
    exact ⟨DTm.prevFree_of_prevFreeB _ h.1, DTm.prevFree_of_prevFreeB _ h.2⟩
  · have h := hnames a i
    simp only [Bool.and_eq_true] at h
    exact ⟨DTm.simNames_of_simNamesB S _ h.1, DTm.simNames_of_simNamesB S _ h.2⟩

end SimProto

open SimProto in
/-- **The `crypto` rule with a dominating bound.** If one simulator `D` deduces `P` against the
left side of `E` and `Q` against its right side, and `ε` dominates the advantage of the
reduction `D.oprot.reduction Z` at every environment `Z`, then `P` and `Q` are equivalent with
bound `ε`. -/
theorem crypto_rule_le {A : ActSig} (E : GameEquiv N F) (P Q : SqProto N F A)
    (D : SimProto E.I A) {InvL InvR : NameVal N → SqHist F A → Prop}
    (hL : D.Deduces E.L P InvL) (hR : D.Deduces E.R Q InvR) {ε : SqBound F A}
    (hε : ∀ ζ Z, E.adv (D.oprot.reduction Z) ≤ ε ζ Z) : Indist P.sys Q.sys ε :=
  fun ζ => DistC.mono (crypto_rule E P Q D hL hR ζ) (hε ζ)

end CatCrypt.Crypto.SquirrelLogic

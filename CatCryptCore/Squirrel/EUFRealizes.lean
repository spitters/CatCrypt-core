/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.EUF
public import CatCryptCore.Squirrel.State.Reach

/-!
# From the `euf` rule to an equivalence of protocols

Two protocols whose steps agree at every executed instance that satisfies a local formula over
the history, read at the entry that the step of the first protocol appends, are equivalent with
the error of that formula. With the formula `SqProto.eufFml` of the `euf` rule this turns
`euf_rule` into an equivalence step: a protocol that accepts a MAC check only at a point revealed
before it is equivalent to the protocol with that check replaced, with the bound of `euf_rule`.

## Main results

* `SqProtoS.indist_of_holds_entry_agree` — equivalence of two protocols with cells from a local
  formula over the history and the entry appended, and agreement of the steps where it holds at
  a reachable history.
* `SqProto.stepEntry`, `SqProto.toS_stepEntry` — the entry appended by an enabled step of a
  protocol without cells.
* `SqProto.indist_of_holdsH_agree` — the same rule for protocols without cells, with the formula
  given as `SqHoldsH`.
* `SqProto.indist_of_euf` — the `euf` rule as an equivalence: under the hypotheses of
  `euf_rule` and agreement of the steps where `eufFml` holds, `Indist P.sys Q.sys` with the
  bound `t * c * EUF_CMA_Adv (hashMAC G) (eufRed P k enc Z (t * c))`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform CatCrypt.Crypto.SecurityDefs
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

open Classical in
/-- **Agreement up to a formula over the appended entry.** If the steps of `P` and `Q` agree at
every enabled event of a reachable history whose appended entry satisfies `φ`, at the store of
the history, and `φ` holds in `P` with error `δ`, then `P` and `Q` are equivalent with bound
`δ`. -/
theorem SqProtoS.indist_of_holds_entry_agree {P Q : SqProtoS N F A C} {δ : SqBound F A}
    (φ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool) (hd : P.dep = Q.dep)
    (hag : ∀ ν h e, P.Reach ν h → P.Enabled h e.act e.ix →
      φ ν h (P.stepEntry ν (h, P.storeOf ν h) e) = true →
      P.condVal ν (P.storeOf ν h) e.act e.ix e.inp = Q.condVal ν (P.storeOf ν h) e.act e.ix e.inp ∧
      P.outVal ν (P.storeOf ν h) e.act e.ix e.inp = Q.outVal ν (P.storeOf ν h) e.act e.ix e.inp ∧
      P.updStore ν (P.storeOf ν h) e.act e.ix e.inp = Q.updStore ν (P.storeOf ν h) e.act e.ix e.inp)
    (h : SqHoldsHS P φ δ) : Indist P.sysS Q.sysS δ := by
  refine SqProtoS.indist_of_holds_agree
    (fun ν h e => decide (P.Reach ν h ∧ P.Enabled h e.act e.ix ∧
      φ ν h (P.stepEntry ν (h, P.storeOf ν h) e) = true)) hd
    (fun ν h e he => ?_) (h.weaken_reach fun ν pre x hR hφ => ?_)
  · obtain ⟨h1, h2, h3⟩ := of_decide_eq_true he
    exact hag ν h e h1 h2 h3
  · obtain ⟨hpre, hE, hx⟩ := hR.cons_inv x pre rfl
    refine decide_eq_true ⟨hpre, hE, ?_⟩
    rw [← hx]
    exact hφ

namespace SqProto

/-- The entry that an enabled step of the instance `e` appends to the history `h` at the
valuation `ν`: the executed flag after the condition, and the output when it holds. -/
noncomputable def stepEntry (P : SqProto N F A) (ν : NameVal N) (h : SqHist F A)
    (e : SqEv F A) : Entry A (SqMsg F) :=
  ⟨e.act, e.ix, e.inp, histExec h && P.condVal ν e.act e.ix e.inp,
    if histExec h && P.condVal ν e.act e.ix e.inp then P.outVal ν e.act e.ix e.inp else .empty⟩

/-- The condition of the embedding of a protocol without cells is its condition. -/
@[simp] theorem toS_condVal (P : SqProto N F A) (ν : NameVal N) (w : SqStore F CellSig.empty)
    (a : A.Act) (i : A.Ix a) (inp : SqMsg F) :
    P.toS.condVal ν w a i inp = P.condVal ν a i inp := by
  have hρ : ∀ (inp : SqMsg F) (ρ : CRef CellSig.empty → SqMsg F),
      (fun x : Empty => (Empty.elim x : STm N F (CRef CellSig.empty)).eval ν inp ρ) =
        Empty.elim := fun _ _ => funext fun x => x.elim
  simp only [SqProtoS.condVal, SqProto.condVal, SqProto.toS, STm.eval_bind, hρ]

/-- The output of the embedding of a protocol without cells is its output. -/
@[simp] theorem toS_outVal (P : SqProto N F A) (ν : NameVal N) (w : SqStore F CellSig.empty)
    (a : A.Act) (i : A.Ix a) (inp : SqMsg F) :
    P.toS.outVal ν w a i inp = P.outVal ν a i inp := by
  have hρ : ∀ (inp : SqMsg F) (ρ : CRef CellSig.empty → SqMsg F),
      (fun x : Empty => (Empty.elim x : STm N F (CRef CellSig.empty)).eval ν inp ρ) =
        Empty.elim := fun _ _ => funext fun x => x.elim
  simp only [SqProtoS.outVal, SqProto.outVal, SqProto.toS, STm.eval_bind, hρ]

/-- The entry appended by a step of the embedding is the entry appended by the step of the
protocol. -/
@[simp] theorem toS_stepEntry (P : SqProto N F A) (ν : NameVal N) (h : SqHist F A)
    (w : SqStore F CellSig.empty) (e : SqEv F A) :
    P.toS.stepEntry ν (h, w) e = P.stepEntry ν h e := by
  simp [SqProtoS.stepEntry, stepEntry]

/-- **Agreement up to a formula over the history, without cells.** If the conditions and
outputs of `P` and `Q` agree at every enabled event of a reachable history whose appended entry
satisfies `φ`, and `φ` holds in `P` with error `δ`, then `P` and `Q` are equivalent with bound
`δ`. -/
theorem indist_of_holdsH_agree {P Q : SqProto N F A} {δ : SqBound F A}
    (φ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool) (hd : P.dep = Q.dep)
    (hag : ∀ ν h e, P.toS.Reach ν h → P.Enabled h e.act e.ix →
      φ ν h (P.stepEntry ν h e) = true →
      P.condVal ν e.act e.ix e.inp = Q.condVal ν e.act e.ix e.inp ∧
      P.outVal ν e.act e.ix e.inp = Q.outVal ν e.act e.ix e.inp)
    (h : SqHoldsH P φ δ) : Indist P.sys Q.sys δ :=
  SqProtoS.indist_of_holds_entry_agree (P := P.toS) (Q := Q.toS) φ hd
    (fun ν h e hR hE hφ => by
      rw [toS_stepEntry] at hφ
      obtain ⟨hc, ho⟩ := hag ν h e hR hE hφ
      exact ⟨by rw [toS_condVal, toS_condVal, hc], by rw [toS_outVal, toS_outVal, ho],
        Subsingleton.elim _ _⟩) h

open Classical in
/-- **The `euf` rule as an equivalence.** Under the hypotheses of `euf_rule` (the name symbol
`k` occurs in `P` only as the key of the hash `h₀`, `h₀(m, k[κ i]) = enc (G κ (i, m))` for an
injective `enc`, at most `c` check sites per action), if `P` and `Q` have the same dependencies
and their conditions and outputs agree at every enabled event of a reachable history whose
appended entry satisfies `eufFml` (every successful check is at a point revealed before it),
then `P` and `Q` are equivalent with bound `t * c` times the EUF-CMA advantage of `eufRed`
against the MAC `G`, `t` the number of activations of the environment. -/
theorem indist_of_euf [DecidableEq F.Hs] {R : Type} [Fintype R] [Nonempty R] [DecidableEq R]
    (P Q : SqProto N F A) (k : N.Sym) [Nonempty (N.Idx k)] (h₀ : F.Hs) (hP : P.KeyPos k h₀)
    (enc : R → SqMsg F) (henc : Function.Injective enc)
    (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) (c : ℕ)
    (hc : ∀ a i, (P.cond a i).chkCount k + (P.out a i).chkCount k ≤ c) (hd : P.dep = Q.dep)
    (hag : ∀ ν h e, P.toS.Reach ν h → P.Enabled h e.act e.ix →
      P.eufFml k ν h (P.stepEntry ν h e) = true →
      P.condVal ν e.act e.ix e.inp = Q.condVal ν e.act e.ix e.inp ∧
      P.outVal ν e.act e.ix e.inp = Q.outVal ν e.act e.ix e.inp) :
    Indist P.sys Q.sys fun _ Z =>
      ((Z.input.rounds * c : ℕ) : ℝ≥0∞) *
        EUF_CMA_Adv (hashMAC G) (eufRed P k enc Z (Z.input.rounds * c)) :=
  indist_of_holdsH_agree (P.eufFml k) hd hag (euf_rule P k h₀ hP enc henc G hG c hc)

end SqProto

namespace Examples

variable {k m : ℕ} {V R : Type} [Fintype V] [Nonempty V] [Fintype R] [Nonempty R]

open Classical in
/-- The hypotheses of `SqProto.indist_of_euf` are met by the reader of BasicHash at the key
symbol, with the protocol itself on the right. -/
example [NeZero k] [DecidableEq R] (H : V → Msg (bhNames k m V) R → R) :
    Indist (basicHash (bhFun k m V R H) ()).sys (basicHash (bhFun k m V R H) ()).sys
      fun _ Z => ((Z.input.rounds * (k * m) : ℕ) : ℝ≥0∞) *
        EUF_CMA_Adv (hashMAC fun (κ : Fin k → V)
            (q : HQuery (bhFun k m V R H) BHSym.key) => H (κ q.1) q.2)
          (eufRed (basicHash (bhFun k m V R H) ()) BHSym.key Msg.dat Z
            (Z.input.rounds * (k * m))) :=
  SqProto.indist_of_euf (basicHash (bhFun k m V R H) ()) (basicHash (bhFun k m V R H) ())
    BHSym.key () (basicHash_keyPos H) Msg.dat
    (fun _ _ h => Msg.dat.inj h)
    (fun (κ : Fin k → V) (q : HQuery (bhFun k m V R H) BHSym.key) => H (κ q.1) q.2)
    (fun _ _ _ => rfl) (k * m) (basicHash_chkCount H) rfl (fun _ _ _ _ _ _ => ⟨rfl, rfl⟩)

end Examples

end CatCrypt.Crypto.SquirrelLogic

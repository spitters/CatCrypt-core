/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Side
public import CatCryptCore.Squirrel.CryptoRule.Rule
public import CatCryptCore.Crypto.UCOracleGamePotential

/-!
# The call budget of a simulator

An activation of a simulator runs only at an enabled instance, which is not in the history, and
an enabled activation enters the history. The calls of a whole run are therefore bounded by the
budget of the simulator, the sum over all action instances of the calls of their condition and
output terms (`SimProto.budget`), at any number of rounds. The proof is the potential form of the
query bound of a reduction (`OProt.isQueryBound_reduce_pot`) at the potential "calls of the
instances not in the history" (`histPot`).

Against the side of a slot specification (`EquivSide.ofTmpl`) whose call bounds are at least
the budget, the counter part and the reachability part of the side's precondition hold at every
call of a simulator: before an enabled activation, the counters of the side sum to at most the
calls of the instances in the history. What remains of the precondition is the user part
`SlotSpec.preU` (the admitted arguments and the slot's condition), stated over the simulator
terms by `DTm.PreP`.

## Main results

* `OracleAdv.isQueryBoundByRet_bind` — composition of a cost bound with continuations bounded with
  a potential.
* `histPot`, `histPot_cons` — the calls of the instances not in a history.
* `SimProto.budget`, `SimProto.isQueryBound_reduction_budget` — the budget of a simulator bounds
  the queries of its reduction at every environment.
* `DTm.PreP`, `DTm.pre_lift` — the precondition of a term at a predicate in place of the side's
  `pre`, and the side's precondition from it under a state invariant and a counter.
* `SimProto.deduces_of_proj_pot` — the syntactic criterion with the counter part of the
  precondition discharged by the budget.
* `SlotSpec.Reach`, `SlotSpec.reach_next`, `SlotSpec.cntSum_next_le` — the reachability facts of
  a replicated slot package and their preservation by a call.
* `SimProto.deduces_of_proj_budget` — the criterion against the side of a slot specification.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

namespace OracleAdv

variable {D R α β : Type}

/-- A cost bound with a potential is monotone in the bound. -/
theorem IsQueryBoundByRet.mono {cost : D → ℕ} {Φ : α → ℕ} {A : OracleAdv D R α} {m n : ℕ}
    (h : A.IsQueryBoundByRet cost Φ m) (hmn : m ≤ n) : A.IsQueryBoundByRet cost Φ n := by
  induction A generalizing m n with
  | ret a => exact le_trans h hmn
  | rand p k ih => exact fun b => ih b (h b) hmn
  | query d k ih => exact ⟨h.1.trans hmn, fun r => ih r (h.2 r) (by omega)⟩

/-- A program with cost at most `m ≤ n`, followed by continuations bounded with the potential
by `n - m`, is bounded with the potential by `n`. -/
theorem isQueryBoundByRet_bind {cost : D → ℕ} {Φ : β → ℕ} {A : OracleAdv D R α}
    {f : α → OracleAdv D R β} {m n : ℕ} (hA : A.IsQueryBoundBy cost m) (hmn : m ≤ n)
    (hf : ∀ a, (f a).IsQueryBoundByRet cost Φ (n - m)) : (A.bind f).IsQueryBoundByRet cost Φ n := by
  induction A generalizing m n with
  | ret a => exact (hf a).mono (Nat.sub_le n m)
  | rand p k ih => exact fun b => ih b (hA b) hmn hf
  | query d k ih =>
    obtain ⟨hle, hk⟩ := hA
    refine ⟨hle.trans hmn, fun r => ih r (hk r) (by omega) fun a => ?_⟩
    rw [show n - cost d - (m - cost d) = n - m by omega]
    exact hf a

/-- A bound with the potential `Φ ∘ g` bounds the program followed by the return of `g` with
the potential `Φ`. -/
theorem IsQueryBoundByRet.bind_ret {cost : D → ℕ} {Φ : β → ℕ} {g : α → β}
    {A : OracleAdv D R α} {n : ℕ} (h : A.IsQueryBoundByRet cost (fun a => Φ (g a)) n) :
    (A.bind fun a => ret (g a)).IsQueryBoundByRet cost Φ n := by
  induction A generalizing n with
  | ret a => exact h
  | rand p k ih => exact fun b => ih b (h b)
  | query d k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

end OracleAdv

namespace SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic
open scoped ENNReal

variable {N : NameSig} {F : FunSig N}

/-! ### The potential of a history -/

section HistPot

variable {A : ActSig}

/-- **The potential of a history**: the sum of `c` over the action instances not in the
history. -/
def histPot (c : (a : A.Act) × A.Ix a → ℕ) (h : SqHist F A) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x => x ∉ h.map Entry.key), c x

/-- The potential of the empty history is the sum over all instances. -/
theorem histPot_nil (c : (a : A.Act) × A.Ix a → ℕ) : histPot (F := F) c [] = ∑ x, c x := by
  simp [histPot]

/-- An entry of an instance not in the history spends that instance from the potential. -/
theorem histPot_cons (c : (a : A.Act) × A.Ix a → ℕ) (y : Entry A (SqMsg F)) (h : SqHist F A)
    (hy : y.key ∉ h.map Entry.key) : histPot c (y :: h) + c y.key = histPot c h := by
  have hs : Finset.univ.filter (fun x => x ∉ (y :: h).map Entry.key) =
      (Finset.univ.filter fun x => x ∉ h.map Entry.key).erase y.key := by
    ext x
    by_cases hx : x = y.key <;> simp [hx]
  rw [histPot, hs, Finset.sum_erase_add _ _ (by simpa using hy)]
  rfl

/-- An instance not in the history counts in its potential. -/
theorem le_histPot (c : (a : A.Act) × A.Ix a → ℕ) (h : SqHist F A) (x : (a : A.Act) × A.Ix a)
    (hx : x ∉ h.map Entry.key) : c x ≤ histPot c h :=
  Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (by simpa using hx)

end HistPot

/-! ### The budget of a simulator -/

namespace SimProto

variable {I : GameIface N F} {A : ActSig}

/-- The calls of the condition and the output term of an action instance. -/
def instCalls (D : SimProto I A) (x : (a : A.Act) × A.Ix a) : ℕ :=
  (D.cond x.1 x.2).calls + (D.out x.1 x.2).calls

/-- **The budget of a simulator**: the calls of all its action instances. -/
def budget (D : SimProto I A) : ℕ := ∑ x, D.instCalls x

/-- One activation asks queries plus the potential of the new history at most the potential of
the history. -/
theorem isQueryBoundByRet_prog (D : SimProto I A) (ν : NameVal N) (h : SqHist F A)
    (e : SqEv F A) :
    (D.prog ν h e).IsQueryBoundByRet (fun _ => 1) (fun p => histPot D.instCalls p.1)
      (histPot D.instCalls h) := by
  unfold prog
  split
  · rename_i hen
    have hx : histPot D.instCalls (⟨e.act, e.ix, e.inp, true, .empty⟩ :: h) +
        ((D.cond e.act e.ix).calls + (D.out e.act e.ix).calls) = histPot D.instCalls h :=
      histPot_cons D.instCalls ⟨e.act, e.ix, e.inp, true, .empty⟩ h hen.1
    have hk : ∀ b o, histPot D.instCalls (⟨e.act, e.ix, e.inp, b, o⟩ :: h) =
        histPot D.instCalls (⟨e.act, e.ix, e.inp, true, .empty⟩ :: h) := fun _ _ => rfl
    refine OracleAdv.isQueryBoundByRet_bind
      (OracleAdv.isQueryBoundBy_of_isQueryBound (fun _ => le_rfl)
        (DTm.isQueryBound_sim ν h e.inp _ [])) (m := (D.cond e.act e.ix).calls) (by
          change _ = _ at hx; omega) fun c => ?_
    split
    · refine OracleAdv.isQueryBoundByRet_bind
        (OracleAdv.isQueryBoundBy_of_isQueryBound (fun _ => le_rfl)
          (DTm.isQueryBound_sim ν h e.inp _ [])) (m := (D.out e.act e.ix).calls) (by
            change _ = _ at hx; omega) fun o => ?_
      change histPot D.instCalls (_ :: h) ≤ _
      rw [hk]
      change _ = _ at hx
      omega
    · change histPot D.instCalls (_ :: h) ≤ _
      rw [hk]
      change _ = _ at hx
      omega
  · exact le_rfl

/-- **Queries of the reduction within the budget.** The reduction of every environment against
the simulator asks at most `D.budget` queries, at every number of rounds. -/
theorem isQueryBound_reduction_budget (D : SimProto I A) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    (D.oprot.reduction Z).IsQueryBound D.budget := by
  have hb : ∀ (ν : NameVal N) (h : SqHist F A) (e : SqEv F A),
      ((D.prog ν h e).bind fun p => OracleAdv.ret ((some ν, p.1), p.2)).IsQueryBoundByRet
        (fun _ => 1) (fun p : (Option (NameVal N) × SqHist F A) × SqOut F =>
          histPot D.instCalls p.1.2) (histPot D.instCalls h) := fun ν h e =>
    OracleAdv.IsQueryBoundByRet.bind_ret (D.isQueryBoundByRet_prog ν h e)
  have h := OProt.isQueryBound_reduce_pot D.oprot Z (fun t => histPot D.instCalls t.2) (by
    rintro ⟨_ | ν, h⟩ e
    · exact fun ν => hb ν h e
    · exact hb ν h e)
  have e : histPot D.instCalls D.oprot.init.2 = D.budget := histPot_nil _
  rwa [e] at h

end SimProto

/-! ### Preconditions at a predicate -/

namespace DTm

variable {I : GameIface N F} {A : ActSig} (S : EquivSide I)

/-- The precondition of a term against the side `S` at the predicate `p` in place of `S.pre`:
every call it makes, at the state its earlier calls reach, satisfies `p`. -/
def PreP (p : S.game.Key → S.game.State → (o : I.Orc) → I.Ix o →
      (Fin (I.arity o) → SqMsg F) → Prop) (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F) :
    List (SqMsg F) → DTm I A → S.game.State → Prop
  | _, name _ _, _ => True
  | _, cst _, _ => True
  | _, bool _, _ => True
  | _, input, _ => True
  | env, fn _ t, s => PreP p ν h inp env t s
  | env, hash _ t k, s => PreP p ν h inp env t s ∧ PreP p ν h inp env k (post S ν h inp env t s)
  | env, pair t u, s => PreP p ν h inp env t s ∧ PreP p ν h inp env u (post S ν h inp env t s)
  | env, fst t, s => PreP p ν h inp env t s
  | env, snd t, s => PreP p ν h inp env t s
  | env, eq t u, s => PreP p ν h inp env t s ∧ PreP p ν h inp env u (post S ν h inp env t s)
  | env, ite c t e, s => PreP p ν h inp env c s ∧
      if (val S ν h inp env c).isTrue then PreP p ν h inp env t (post S ν h inp env c s)
      else PreP p ν h inp env e (post S ν h inp env c s)
  | env, call o ix args, s =>
      preSeq _ (fun j => PreP p ν h inp env (args j)) (fun j => post S ν h inp env (args j)) s ∧
        p (S.lens.get ν) (postSeq _ (fun j => post S ν h inp env (args j)) s) o ix
          fun j => val S ν h inp env (args j)
  | env, letv d body, s => PreP p ν h inp env d s ∧
      PreP p ν h inp (val S ν h inp env d :: env) body (post S ν h inp env d s)
  | _, slot _, _ => True
  | _, prev _ _, _ => True

/-- A counter raised by at most `c j` at each step is raised by at most their sum. -/
theorem postSeq_le {σ : Type} (μ : σ → ℕ) :
    ∀ (n : ℕ) (g : Fin n → σ → σ) (c : Fin n → ℕ), (∀ j s, μ (g j s) ≤ μ s + c j) →
      ∀ s, μ (postSeq n g s) ≤ μ s + ∑ j, c j
  | 0, _, _, _, s => by simp [postSeq]
  | n + 1, g, c, hg, s => by
    have h1 := postSeq_le μ n (fun j => g j.succ) (fun j => c j.succ) (fun j => hg j.succ) (g 0 s)
    have h0 := hg 0 s
    simp only [postSeq, Fin.sum_univ_succ]
    omega

/-- Preconditions in order, lifted under a state invariant and a counter bounded by `B`. -/
theorem preSeq_lift {σ : Type} (Rs : σ → Prop) (μ : σ → ℕ) (B : ℕ) :
    ∀ (n : ℕ) (p q : Fin n → σ → Prop) (g : Fin n → σ → σ) (c : Fin n → ℕ),
      (∀ j s, μ (g j s) ≤ μ s + c j) →
      (∀ j s, Rs s → μ s + c j ≤ B → p j s → q j s ∧ Rs (g j s)) →
      ∀ s, Rs s → μ s + ∑ j, c j ≤ B → preSeq n p g s → preSeq n q g s ∧ Rs (postSeq n g s)
  | 0, _, _, _, _, _, _, _, hR, _, _ => ⟨trivial, hR⟩
  | n + 1, p, q, g, c, hg, hpq, s, hR, hB, hp => by
    rw [Fin.sum_univ_succ] at hB
    obtain ⟨h0, hR0⟩ := hpq 0 s hR (by omega) hp.1
    have hg0 := hg 0 s
    obtain ⟨h1, hR1⟩ := preSeq_lift Rs μ B n (fun j => p j.succ) (fun j => q j.succ)
      (fun j => g j.succ) (fun j => c j.succ) (fun j => hg j.succ) (fun j => hpq j.succ)
      (g 0 s) hR0 (by omega) hp.2
    exact ⟨⟨h0, h1⟩, hR1⟩

variable (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F)

/-- A term raises a counter raised by at most one at each call by at most its calls. -/
theorem post_le (μ : S.game.State → ℕ)
    (hμ : ∀ s o ix args, μ (S.next (S.lens.get ν) s o ix args) ≤ μ s + 1) (d : DTm I A) :
    ∀ env s, μ (d.post S ν h inp env s) ≤ μ s + d.calls := by
  induction d with
  | call o ix args ih =>
    intro env s
    have h1 := postSeq_le μ _ (fun j => post S ν h inp env (args j)) (fun j => (args j).calls)
      (fun j s => ih j env s) s
    have h2 := hμ (postSeq _ (fun j => post S ν h inp env (args j)) s) o ix
      (fun j => val S ν h inp env (args j))
    simp only [post, calls]
    omega
  | ite c t e ihc iht ihe =>
    intro env s
    have hc := ihc env s
    have ht := iht env (post S ν h inp env c s)
    have he := ihe env (post S ν h inp env c s)
    simp only [post, calls]
    split <;> omega
  | letv d body ihd ihb =>
    intro env s
    have h1 := ihd env s
    have h2 := ihb (val S ν h inp env d :: env) (post S ν h inp env d s)
    simp only [post, calls]
    omega
  | hash g t k iht ihk =>
    intro env s
    have h1 := iht env s
    have h2 := ihk env (post S ν h inp env t s)
    simp only [post, calls]
    omega
  | pair t u iht ihu =>
    intro env s
    have h1 := iht env s
    have h2 := ihu env (post S ν h inp env t s)
    simp only [post, calls]
    omega
  | eq t u iht ihu =>
    intro env s
    have h1 := iht env s
    have h2 := ihu env (post S ν h inp env t s)
    simp only [post, calls]
    omega
  | fn f t ih => intro env s; simpa only [post, calls] using ih env s
  | fst t ih => intro env s; simpa only [post, calls] using ih env s
  | snd t ih => intro env s; simpa only [post, calls] using ih env s
  | _ => intro env s; simp [post]

/-- **The side's precondition from a predicate.** If `p`, at a state of the invariant `Rs` whose
counter is below `B`, implies the side's `pre`, a call under `pre` keeps `Rs`, and a call raises
the counter by at most one, then a term with `PreP p` from a state of `Rs` whose counter plus the
calls of the term is at most `B` satisfies `Pre`, and its final state is in `Rs`. -/
theorem pre_lift (p : S.game.Key → S.game.State → (o : I.Orc) → I.Ix o →
      (Fin (I.arity o) → SqMsg F) → Prop)
    (Rs : S.game.State → Prop) (μ : S.game.State → ℕ) (B : ℕ)
    (hp : ∀ s o ix args, Rs s → μ s < B → p (S.lens.get ν) s o ix args →
      S.pre (S.lens.get ν) s o ix args)
    (hR : ∀ s o ix args, S.pre (S.lens.get ν) s o ix args → Rs s →
      Rs (S.next (S.lens.get ν) s o ix args))
    (hμ : ∀ s o ix args, μ (S.next (S.lens.get ν) s o ix args) ≤ μ s + 1) (d : DTm I A) :
    ∀ env s, Rs s → μ s + d.calls ≤ B → d.PreP S p ν h inp env s →
      d.Pre S ν h inp env s ∧ Rs (d.post S ν h inp env s) := by
  induction d with
  | call o ix args ih =>
    intro env s hRs hB hP
    simp only [calls] at hB
    simp only [PreP] at hP
    have h1 := postSeq_le μ _ (fun j => post S ν h inp env (args j)) (fun j => (args j).calls)
      (fun j s => post_le S ν h inp μ hμ (args j) env s) s
    obtain ⟨hseq, hRseq⟩ := preSeq_lift Rs μ B _ _ _ (fun j => post S ν h inp env (args j))
      (fun j => (args j).calls) (fun j s => post_le S ν h inp μ hμ (args j) env s)
      (fun j s => ih j env s) s hRs (by omega) hP.1
    have hpre := hp _ o ix _ hRseq (by omega) hP.2
    exact ⟨⟨hseq, hpre⟩, hR _ o ix _ hpre hRseq⟩
  | ite c t e ihc iht ihe =>
    intro env s hRs hB hP
    simp only [calls] at hB
    simp only [PreP] at hP
    have hc := post_le S ν h inp μ hμ c env s
    obtain ⟨hpc, hRc⟩ := ihc env s hRs (by omega) hP.1
    simp only [Pre, post]
    split
    · rename_i hv
      simp only [hv, ↓reduceIte] at hP
      obtain ⟨hpt, hRt⟩ := iht env _ hRc (by have := le_max_left t.calls e.calls; omega) hP.2
      exact ⟨⟨hpc, hpt⟩, hRt⟩
    · rename_i hv
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hP
      obtain ⟨hpe, hRe⟩ := ihe env _ hRc (by have := le_max_right t.calls e.calls; omega) hP.2
      exact ⟨⟨hpc, hpe⟩, hRe⟩
  | letv d body ihd ihb =>
    intro env s hRs hB hP
    simp only [calls] at hB
    have hd := post_le S ν h inp μ hμ d env s
    obtain ⟨hpd, hRd⟩ := ihd env s hRs (by omega) hP.1
    obtain ⟨hpb, hRb⟩ := ihb _ _ hRd (by omega) hP.2
    exact ⟨⟨hpd, hpb⟩, hRb⟩
  | hash g t k iht ihk =>
    intro env s hRs hB hP
    simp only [calls] at hB
    have ht := post_le S ν h inp μ hμ t env s
    obtain ⟨hpt, hRt⟩ := iht env s hRs (by omega) hP.1
    obtain ⟨hpk, hRk⟩ := ihk env _ hRt (by omega) hP.2
    exact ⟨⟨hpt, hpk⟩, hRk⟩
  | pair t u iht ihu =>
    intro env s hRs hB hP
    simp only [calls] at hB
    have ht := post_le S ν h inp μ hμ t env s
    obtain ⟨hpt, hRt⟩ := iht env s hRs (by omega) hP.1
    obtain ⟨hpu, hRu⟩ := ihu env _ hRt (by omega) hP.2
    exact ⟨⟨hpt, hpu⟩, hRu⟩
  | eq t u iht ihu =>
    intro env s hRs hB hP
    simp only [calls] at hB
    have ht := post_le S ν h inp μ hμ t env s
    obtain ⟨hpt, hRt⟩ := iht env s hRs (by omega) hP.1
    obtain ⟨hpu, hRu⟩ := ihu env _ hRt (by omega) hP.2
    exact ⟨⟨hpt, hpu⟩, hRu⟩
  | fn f t ih => intro env s hRs hB hP; exact ih env s hRs hB hP
  | fst t ih => intro env s hRs hB hP; exact ih env s hRs hB hP
  | snd t ih => intro env s hRs hB hP; exact ih env s hRs hB hP
  | _ => intro env s hRs _ _; exact ⟨trivial, hRs⟩

end DTm

/-! ### The criterion with the budget -/

namespace SimProto

variable {I : GameIface N F} {A : ActSig} (S : EquivSide I)

/-- The precondition of one activation at the predicate `p`, from the replayed state. -/
def StepPreP (D : SimProto I A)
    (p : S.game.Key → S.game.State → (o : I.Orc) → I.Ix o →
      (Fin (I.arity o) → SqMsg F) → Prop) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) :
    Prop :=
  (D.cond e.act e.ix).PreP S p ν h e.inp [] (D.replay S ν h) ∧
    ((histExec h && ((D.cond e.act e.ix).val S ν h e.inp []).isTrue) = true →
      (D.out e.act e.ix).PreP S p ν h e.inp []
        ((D.cond e.act e.ix).post S ν h e.inp [] (D.replay S ν h)))

/-- The invariant of the budget criterion: the invariant `Inv`, the counter of the replayed state
plus the potential of the history at most `B`, and the state invariant `Rs` at the replayed
state. -/
def budgetInv (D : SimProto I A) (Rs : NameVal N → S.game.State → Prop)
    (μ : S.game.State → ℕ) (B : ℕ) (Inv : NameVal N → SqHist F A → Prop)
    (ν : NameVal N) (h : SqHist F A) : Prop :=
  Inv ν h ∧ μ (D.replay S ν h) + histPot D.instCalls h ≤ B ∧ Rs ν (D.replay S ν h)

/-- One enabled activation from a replayed state of the invariant: the side's precondition, the
state invariant after it, and the counter raised by at most the calls of the instance. -/
theorem stepPre_lift (D : SimProto I A)
    (p : S.game.Key → S.game.State → (o : I.Orc) → I.Ix o →
      (Fin (I.arity o) → SqMsg F) → Prop)
    (Rs : NameVal N → S.game.State → Prop) (μ : S.game.State → ℕ) (B : ℕ)
    (hp : ∀ ν s o ix args, Rs ν s → μ s < B → p (S.lens.get ν) s o ix args →
      S.pre (S.lens.get ν) s o ix args)
    (hR : ∀ ν s o ix args, S.pre (S.lens.get ν) s o ix args → Rs ν s →
      Rs ν (S.next (S.lens.get ν) s o ix args))
    (hμ : ∀ ν s o ix args, μ (S.next (S.lens.get ν) s o ix args) ≤ μ s + 1)
    (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) (hRs : Rs ν (D.replay S ν h))
    (hB : μ (D.replay S ν h) + D.instCalls ⟨e.act, e.ix⟩ ≤ B) (hP : D.StepPreP S p ν h e) :
    D.StepPre S ν h e ∧ Rs ν (D.stepPost S ν h e (D.replay S ν h)) ∧
      μ (D.stepPost S ν h e (D.replay S ν h)) ≤
        μ (D.replay S ν h) + D.instCalls ⟨e.act, e.ix⟩ := by
  have hc : D.instCalls ⟨e.act, e.ix⟩ = (D.cond e.act e.ix).calls + (D.out e.act e.ix).calls :=
    rfl
  have hμc := DTm.post_le S ν h e.inp μ (hμ ν) (D.cond e.act e.ix) [] (D.replay S ν h)
  obtain ⟨hpc, hRc⟩ := DTm.pre_lift S ν h e.inp p (Rs ν) μ B (hp ν) (hR ν) (hμ ν)
    (D.cond e.act e.ix) [] _ hRs (by omega) hP.1
  by_cases hx : (histExec h && ((D.cond e.act e.ix).val S ν h e.inp []).isTrue) = true
  · have hμo := DTm.post_le S ν h e.inp μ (hμ ν) (D.out e.act e.ix) []
      ((D.cond e.act e.ix).post S ν h e.inp [] (D.replay S ν h))
    obtain ⟨hpo, hRo⟩ := DTm.pre_lift S ν h e.inp p (Rs ν) μ B (hp ν) (hR ν) (hμ ν)
      (D.out e.act e.ix) [] _ hRc (by omega) (hP.2 hx)
    refine ⟨⟨hpc, fun _ => hpo⟩, ?_, ?_⟩
    · simpa only [stepPost, hx, ↓reduceIte] using hRo
    · simp only [stepPost, hx, ↓reduceIte]
      omega
  · refine ⟨⟨hpc, fun h' => absurd h' hx⟩, ?_, ?_⟩
    · simpa only [stepPost, hx, Bool.false_eq_true, ↓reduceIte] using hRc
    · simp only [stepPost, hx, Bool.false_eq_true, ↓reduceIte]
      omega

/-- **The syntactic criterion with a budget.** Against a side `S` with a state invariant `Rs`
and a counter `μ` raised by at most one at each call, a simulator without `prev` nodes deduces
`P` when its protocol terms on `S` are the terms of `P`, the templates of `S` do not read the
input, it samples no name `S` owns, the initial counter plus the budget is at most `B`, the
predicate `p` implies `pre` at the states of `Rs` with counter below `B`, and under the invariant
every enabled activation meets `p`. The invariant of the deduction is `budgetInv`. -/
theorem deduces_of_proj_pot (D : SimProto I A) (P : SqProto N F A)
    (p : S.game.Key → S.game.State → (o : I.Orc) → I.Ix o →
      (Fin (I.arity o) → SqMsg F) → Prop)
    (Rs : NameVal N → S.game.State → Prop) (μ : S.game.State → ℕ) (B : ℕ)
    (hp : ∀ ν s o ix args, Rs ν s → μ s < B → p (S.lens.get ν) s o ix args →
      S.pre (S.lens.get ν) s o ix args)
    (hR : ∀ ν s o ix args, S.pre (S.lens.get ν) s o ix args → Rs ν s →
      Rs ν (S.next (S.lens.get ν) s o ix args))
    (hμ : ∀ ν s o ix args, μ (S.next (S.lens.get ν) s o ix args) ≤ μ s + 1)
    (hR0 : ∀ ν, Rs ν S.game.init) (hμ0 : μ S.game.init + D.budget ≤ B)
    (Inv : NameVal N → SqHist F A → Prop) (hS : DTm.TmplInputFree S)
    (hfree : ∀ a i, (D.cond a i).PrevFree ∧ (D.out a i).PrevFree)
    (hc : ∀ a i, (D.cond a i).proj S [] = P.cond a i)
    (ho : ∀ a i, (D.out a i).proj S [] = P.out a i)
    (hdep : D.dep = P.dep) (hnames : ∀ a i, (D.cond a i).SimNames S ∧ (D.out a i).SimNames S)
    (hinit : ∀ ν, Inv ν []) (hpres : ∀ ν h e, Inv ν h → Inv ν (P.stepK ν h e).1)
    (hpre : ∀ ν h e, Inv ν h → P.Enabled h e.act e.ix → D.StepPreP S p ν h e) :
    D.Deduces S P (D.budgetInv S Rs μ B Inv) := by
  have hstep : ∀ ν h e, D.budgetInv S Rs μ B Inv ν h → P.Enabled h e.act e.ix →
      D.StepPre S ν h e ∧ Rs ν (D.stepPost S ν h e (D.replay S ν h)) ∧
        μ (D.stepPost S ν h e (D.replay S ν h)) ≤
          μ (D.replay S ν h) + D.instCalls ⟨e.act, e.ix⟩ := by
    intro ν h e hI hen
    have hle := le_histPot D.instCalls h ⟨e.act, e.ix⟩ hen.1
    exact D.stepPre_lift S p Rs μ B hp hR hμ ν h e hI.2.2 (by have := hI.2.1; omega)
      (hpre ν h e hI.1 hen)
  refine D.deduces_of_proj S P _ hS hfree hc ho hdep hnames ?_ ?_
    fun ν h e hI hen => (hstep ν h e hI hen).1
  · intro ν
    refine ⟨hinit ν, ?_, hR0 ν⟩
    change μ S.game.init + histPot D.instCalls [] ≤ B
    rw [histPot_nil]
    exact hμ0
  · intro ν h e hI
    by_cases hen : P.Enabled h e.act e.ix
    · obtain ⟨-, hRs, hμs⟩ := hstep ν h e hI hen
      have hstepK : (P.stepK ν h e).1 =
          ⟨e.act, e.ix, e.inp, histExec h && P.condVal ν e.act e.ix e.inp,
            if histExec h && P.condVal ν e.act e.ix e.inp then P.outVal ν e.act e.ix e.inp
            else .empty⟩ :: h := by
        simp only [SqProto.stepK, hen, ↓reduceIte]
      have hx : histPot D.instCalls
          (⟨e.act, e.ix, e.inp, histExec h && P.condVal ν e.act e.ix e.inp,
            if histExec h && P.condVal ν e.act e.ix e.inp then P.outVal ν e.act e.ix e.inp
            else .empty⟩ :: h) + D.instCalls ⟨e.act, e.ix⟩ = histPot D.instCalls h :=
        histPot_cons D.instCalls _ h hen.1
      have hI1 := hpres ν h e hI.1
      have hB := hI.2.1
      rw [hstepK] at hI1 ⊢
      refine ⟨hI1, ?_, hRs⟩
      change μ (D.stepPost S ν h e (D.replay S ν h)) + histPot D.instCalls (_ :: h) ≤ B
      omega
    · simp only [SqProto.stepK, hen, ↓reduceIte]
      exact hI

end SimProto

/-! ### The reachability facts of a replicated slot package -/

namespace SlotSpec

variable {X : SqExt N F} {Orc : Type} {arity : Orc → ℕ} {Ix : Orc → Type}
  (T : SlotSpec X Orc arity Ix) [DecidableEq Orc] [∀ o, DecidableEq (Ix o)]
  (ρ : ParamVal) (nq : ((o : Orc) × Ix o) → ParamId)

/-- The sum of the counters of the slots. -/
def cntSum (s : T.St ρ nq) : ℕ := ∑ op ∈ T.ops.toFinset, s.1 op

/-- **The reachability facts** of a state with the key `k`: not stopped, every used instance
below the counter of its slot, the initial oracle set available, and the memory holding the
key. -/
def Reach (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) (s : T.St ρ nq) : Prop :=
  s.2.stopped = false ∧ (∀ op (j : Fin (T.q op.1)), s.2.used op j = true → (j : ℕ) < s.1 op) ∧
    s.2.st.1.avail none [] = some [] ∧
    ∀ y, (s.2.st.1.fixKey (nameKeys X 0 T.names) k.toList).mem.arr y [] = (T.keyMem k).arr y []

/-- **The user part of the precondition**: the arguments are admitted and the condition of the
slot holds. -/
def preU (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) (s : T.St ρ nq) (o : Orc) (ix : Ix o)
    (args : Fin (arity o) → SqMsg F) : Prop :=
  T.argOk o ix args ∧
    (T.cond o ix).eval ((T.callMem k s.2.st.1 (s.1 ⟨o, ix⟩) args).env [(0, s.1 ⟨o, ix⟩)]) =
      (sqSigX N F X).boolVal true

/-- The counter of a slot is at most the sum of the counters. -/
theorem cnt_le_cntSum (s : T.St ρ nq) (op : (o : Orc) × Ix o) : s.1 op ≤ T.cntSum ρ nq s :=
  Finset.single_le_sum (f := s.1) (fun _ _ => Nat.zero_le _) (List.mem_toFinset.2 (T.mem_ops op))

/-- The precondition from the reachability facts, a counter below the bound and the user
part. -/
theorem pre_of_preU (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) (s : T.St ρ nq) (o : Orc)
    (ix : Ix o) (args : Fin (arity o) → SqMsg F) (hR : T.Reach ρ nq k s)
    (hlt : s.1 ⟨o, ix⟩ < T.q o) (hU : T.preU ρ nq k s o ix args) : T.pre ρ nq k s o ix args :=
  ⟨hlt, hR.1, Bool.eq_false_iff.2 fun hu => absurd (hR.2.1 _ _ hu) (lt_irrefl _), hR.2.2.1,
    hR.2.2.2, hU.1, hU.2⟩

/-- A call raises the sum of the counters by at most one. -/
theorem cntSum_next_le (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) (s : T.St ρ nq)
    (o : Orc) (ix : Ix o) (args : Fin (arity o) → SqMsg F) :
    T.cntSum ρ nq (T.next ρ nq k s o ix args) ≤ T.cntSum ρ nq s + 1 := by
  have hpt : ∀ op, (T.next ρ nq k s o ix args).1 op ≤
      s.1 op + if op = ⟨o, ix⟩ then 1 else 0 := by
    intro op
    unfold next
    split
    · split
      · by_cases hop : op = ⟨o, ix⟩
        · subst hop
          simp
        · simp [hop]
      · simp
    · simp
  calc T.cntSum ρ nq (T.next ρ nq k s o ix args)
      ≤ ∑ op ∈ T.ops.toFinset, (s.1 op + if op = ⟨o, ix⟩ then 1 else 0) :=
        Finset.sum_le_sum fun op _ => hpt op
    _ = T.cntSum ρ nq s + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp [cntSum, T.mem_ops]

/-- **A call keeps the reachability facts.** Under the precondition, the state after a call is
not stopped, its used instances are below their counters, the initial oracle set is available
and the memory holds the key. -/
theorem reach_next (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) (s : T.St ρ nq) (o : Orc)
    (ix : Ix o) (args : Fin (arity o) → SqMsg F) (hpre : T.pre ρ nq k s o ix args)
    (hR : T.Reach ρ nq k s) : T.Reach ρ nq k (T.next ρ nq k s o ix args) := by
  obtain ⟨cnt, c⟩ := s
  obtain ⟨h, hst, hused, hav, hkey, -, hcond⟩ := hpre
  obtain ⟨-, hR1, -, -⟩ := hR
  dsimp only at h hst hused hav hkey hcond hR1
  obtain ⟨M', hM', hdet⟩ := T.detRun_body ρ o ix [(0, cnt ⟨o, ix⟩)]
    (T.callMem k c.st.1 (cnt ⟨o, ix⟩) args) [] hcond
  simp only [next, h, ↓reduceDIte, hdet]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Pkg.ansOf, CvGame.ans, CvGame.next, hst, CvRet.isAbort, CvRet.map]
  · intro op j hj
    simp only [Pkg.ansOf, CvGame.ans, CvGame.next] at hj ⊢
    by_cases hop : op = ⟨o, ix⟩
    · subst hop
      simp only [Function.update_self] at hj ⊢
      by_cases hjj : j = ⟨cnt ⟨o, ix⟩, h⟩
      · subst hjj
        simp
      · rw [Function.update_of_ne hjj] at hj
        have := hR1 _ j hj
        omega
    · rw [Function.update_of_ne hop] at hj ⊢
      exact hR1 op j hj
  · simp only [Pkg.ansOf, CvGame.ans, CvGame.next, DenSt.after]
    rw [Function.update_of_ne (by simp)]
    exact (congrFun (congrFun (DenSt.fixKey_avail _ _ _) none) []).trans hav
  · intro y
    simp only [Pkg.ansOf, CvGame.ans, CvGame.next, DenSt.after, DenSt.fixKey]
    simp only [↓reduceIte]
    rw [hM']
    exact (T.callMem_key k c.st.1 _ args y).trans (hkey y)

/-- The initial state of the replicated package satisfies the reachability facts. -/
theorem reach_init (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) :
    T.Reach ρ nq k ((T.pkg nq).repl ρ []).init := by
  refine ⟨rfl, fun _ _ hu => absurd hu Bool.false_ne_true, ?_, fun y => ?_⟩
  · rfl
  · exact Mem.write_arr_eq_of _ _ _ _ _ _ (Or.inl rfl)

/-- The counters of the initial state are zero. -/
theorem cntSum_init : T.cntSum ρ nq ((T.pkg nq).repl ρ []).init = 0 :=
  Finset.sum_eq_zero fun _ _ => rfl

end SlotSpec

namespace SimProto

variable {X : SqExt N F} {Orc : Type} {arity : Orc → ℕ} {Ix : Orc → Type}
  [DecidableEq Orc] [∀ o, DecidableEq (Ix o)] {A : ActSig}

/-- **The syntactic criterion against the side of a slot specification.** If the call bound of
every oracle is at least the budget of the simulator, the counter and reachability parts of the
side's precondition hold at every call; what remains is the user part `SlotSpec.preU` at every
enabled activation under the invariant. The invariant of the deduction is `Inv` with the counters
of the replayed state plus the potential of the history at most the budget and the reachability
facts of the replayed state. -/
theorem deduces_of_proj_budget (T : SlotSpec X Orc arity Ix) (ρ : ParamVal)
    (nq : ((o : Orc) × Ix o) → ParamId) (hρ : ∀ op, T.q op.1 ≤ ρ (nq op))
    (D : SimProto (GameIface.raw X Orc arity Ix) A) (P : SqProto N F A)
    (Inv : NameVal N → SqHist F A → Prop) (hq : ∀ o, D.budget ≤ T.q o)
    (hS : DTm.TmplInputFree (EquivSide.ofTmpl T ρ nq hρ))
    (hfree : ∀ a i, (D.cond a i).PrevFree ∧ (D.out a i).PrevFree)
    (hc : ∀ a i, (D.cond a i).proj (EquivSide.ofTmpl T ρ nq hρ) [] = P.cond a i)
    (ho : ∀ a i, (D.out a i).proj (EquivSide.ofTmpl T ρ nq hρ) [] = P.out a i)
    (hdep : D.dep = P.dep)
    (hnames : ∀ a i, (D.cond a i).SimNames (EquivSide.ofTmpl T ρ nq hρ) ∧
      (D.out a i).SimNames (EquivSide.ofTmpl T ρ nq hρ))
    (hinit : ∀ ν, Inv ν []) (hpres : ∀ ν h e, Inv ν h → Inv ν (P.stepK ν h e).1)
    (hpre : ∀ ν h e, Inv ν h → P.Enabled h e.act e.ix →
      D.StepPreP (EquivSide.ofTmpl T ρ nq hρ) (T.preU ρ nq) ν h e) :
    D.Deduces (EquivSide.ofTmpl T ρ nq hρ) P
      (D.budgetInv (EquivSide.ofTmpl T ρ nq hρ) (fun ν => T.Reach ρ nq (T.lens.get ν))
        (T.cntSum ρ nq) D.budget Inv) :=
  D.deduces_of_proj_pot _ P (T.preU ρ nq) (fun ν => T.Reach ρ nq (T.lens.get ν)) (T.cntSum ρ nq)
    D.budget
    (fun _ s o ix args hRs hlt hU => T.pre_of_preU ρ nq _ s o ix args hRs
      ((T.cnt_le_cntSum ρ nq s ⟨o, ix⟩).trans_lt (hlt.trans_le (hq o))) hU)
    (fun _ s o ix args hpre hRs => T.reach_next ρ nq _ s o ix args hpre hRs)
    (fun _ s o ix args => T.cntSum_next_le ρ nq _ s o ix args)
    (fun _ => T.reach_init ρ nq _)
    ((congrArg (· + D.budget) (T.cntSum_init ρ nq)).trans_le (by simp)) Inv hS hfree hc
    ho hdep hnames hinit hpres hpre

end SimProto

end SquirrelLogic

end CatCrypt.Crypto

/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.TypedAdv
public import CatCryptCore.GameLang.TypeSound

/-!
# The reduction of a well-typed context is a typed adversary

A context of an equivalence (`CryptoCtx S E I`) imports the operations of the equivalence through
the slot signature (`slotImp`), whose answers are arbitrary lists of values: an import answer of
another type than the result type of its operation makes the memory of the context ill typed
(`Pkg.den_wellTyped` asks typed imports, `ImpSig.Typed`), and an answer of another length leaves
a result variable undefined (`Pkg.den_readsDefd` asks sized imports, `ImpSig.WellSized`). Along
the paths whose answers are typed both hold: the run of a well-formed, well-typed body from a
well-typed memory where the facts of the body hold calls every operation at values of its
argument types (`Body.lower_safeT`), and so does the denotation of a well-formed, well-typed
package with typed arguments of its exports (`Pkg.den_body_safeQ`). The reduction of every
environment against the protocol of such a context is therefore a typed adversary
(`Pkg.typed_reduction`), and a `crypto` step with an equivalence against typed adversaries at a
well-typed context has the bound of the equivalence (`crypto_sound_typed_of_wellTyped`).

The facts over array reads of the sites (`Ctx.arr`) hold only along a system that consumes the
instances it calls (core `Pkg.DenArrKept`); the reduction runs the denotation of the context, for
which this is not proved, so these theorems ask a context without such facts (`Pkg.ArrNil`).

## Main results

* `CvOp.AnsTyped`, `CvOp.CallTyped`, `Prog.SafeT` — typed answers and calls of an effect, and the
  safety of a run along typed answers.
* `Prog.SafeT.bind`, `Prog.Safe.toSafeT`, `Prog.safeQ_run_of_safeT` — sequencing, safety along
  every answer, and the queries of the run of a program safe along typed answers.
* `Body.lower_safeT`, `Branches.lowerAt_safeT` — runs of well-formed, well-typed bodies call at
  typed values along typed answers, and keep memories well typed.
* `Pkg.den_body_safeQ` — the denotation of a well-formed, well-typed context.
* `Pkg.typed_reduction` — the reduction of an environment against a well-typed context is a
  typed adversary.
* `crypto_sound_typed_of_wellTyped`, `cryptoBound_typed` — the `crypto` step at a well-typed
  context and its bound.
* `OracleAdv.SafeQ.and_returns`, `OProt.safeQ_reduce` — safe adversaries with their possible
  outputs, and the safety of the queries of `reduce` from an invariant.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.OracleAdv

variable {D R α : Type} {Pq : D → Prop} {Pa : D → R → Prop}

/-- A safe adversary is safe with its outputs among its possible outputs. -/
theorem SafeQ.and_returns {post : α → Prop} :
    ∀ {A : OracleAdv D R α}, A.SafeQ Pq Pa post → A.SafeQ Pq Pa fun a => post a ∧ A.Returns a
  | ret a, h => ⟨h, .ret a⟩
  | rand p k, h => fun b hb => SafeQ.mono (fun _ h' => ⟨h'.1, .rand p k b _ hb h'.2⟩)
      (SafeQ.and_returns (h b hb))
  | query d k, h => ⟨h.1, fun r hr => SafeQ.mono (fun _ h' => ⟨h'.1, .query d k r _ h'.2⟩)
      (SafeQ.and_returns (h.2 r hr))⟩

end CatCrypt.Crypto.OracleAdv

namespace CatCrypt.Crypto.UCTransparent.OProt

variable {τ E O Q A ζ : Type}

/-- **Safety of the queries of `reduce`.** If every activation of `P` from a state of the
invariant `Inv` is safe and reaches states of `Inv`, `reduce` from a state of `Inv` is safe, at
every number of activations. -/
theorem safeQ_reduce (P : OProt τ E O Q A) (Z : Strat ζ E O)
    (dist : ζ → CatCrypt.Core.SPComp Bool)
    {Pq : Q → Prop} {Pa : Q → A → Prop} (Inv : τ → Prop)
    (hP : ∀ t e, Inv t → (P.step t e).SafeQ Pq Pa fun p => Inv p.1) :
    ∀ (n : ℕ) (z : ζ) (t : τ) (h : CatCrypt.Core.Heap), Inv t →
      (P.reduce Z dist n z t h).SafeQ Pq Pa fun _ => True := by
  intro n
  induction n with
  | zero => intro z t h _ o _; rcases o with _ | _ <;> trivial
  | succ n ih =>
    intro z t h ht o _
    rcases o with _ | ⟨⟨z₁, e⟩, h₁⟩
    · trivial
    · refine OracleAdv.SafeQ.bind (fun p hp => ?_) (hP t e ht)
      intro o' _
      rcases o' with _ | ⟨z₂, h₂⟩
      · trivial
      · exact ih z₂ p.1 h₂ hp

end CatCrypt.Crypto.UCTransparent.OProt

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Safety along typed answers -/

/-- The typed answers of an effect: an answer of a call of an imported operation has the result
types of the operation; every answer of another effect is typed. -/
def CvOp.AnsTyped : (op : CvOp S Imp) → op.Res → Prop
  | .call q _, r => r.map Sigma.fst = Imp.resTy q
  | _, _ => True

/-- Typed calls: a call of an imported operation has values of the argument types of the
operation; every other effect is a typed call. -/
def CvOp.CallTyped : CvOp S Imp → Prop
  | .call q vs => vs.map Sigma.fst = Imp.argTy q
  | _ => True

/-- **Safety of a run along typed answers.** `Prog.Safe` against the memory handler, with the
continuation after an effect asked only at its typed answers. -/
def Prog.SafeT (ρ : ParamVal) (P : CvOp S Imp → HSt S → Prop) {α : Type}
    (post : α → HSt S → Prop) : Prog S Imp α → HSt S → Prop
  | .pure a, s => post a s
  | .liftBind op k, s => P op s ∧ ∀ r, (memH ρ op s).Returns r → op.AnsTyped r.1 →
      Prog.SafeT ρ P post (k r.1) r.2

variable {ρ : ParamVal}

/-- A program followed by a continuation is safe along typed answers when the program is safe
with a postcondition from which the continuation is safe. -/
theorem Prog.SafeT.bind {P : CvOp S Imp → HSt S → Prop} {α β : Type} {mid : α → HSt S → Prop}
    {post : β → HSt S → Prop} (prog : Prog S Imp α) (f : α → Prog S Imp β) (s : HSt S)
    (hs : Prog.SafeT ρ P mid prog s) (hf : ∀ a s', mid a s' → Prog.SafeT ρ P post (f a) s') :
    Prog.SafeT ρ P post (PFunctor.FreeM.bind prog f) s := by
  induction prog generalizing s with
  | pure x => exact hf _ _ hs
  | liftBind op k ih => exact ⟨hs.1, fun r hr ha => ih r.1 r.2 (hs.2 r hr ha)⟩

/-- Safety along every answer is safety along typed answers. -/
theorem Prog.Safe.toSafeT {P : CvOp S Imp → HSt S → Prop} {α : Type} {post : α → HSt S → Prop}
    (prog : Prog S Imp α) (s : HSt S) (hs : Prog.Safe (memH ρ) P post prog s) :
    Prog.SafeT ρ P post prog s := by
  induction prog generalizing s with
  | pure x => exact hs
  | liftBind op k ih => exact ⟨hs.1, fun r hr _ => ih r.1 r.2 (hs.2 r hr)⟩

/-! ## Runs of well-formed, well-typed bodies -/

section Lower

variable (ρ) (T : TyEnv S) (sc : Site → Option (Ctx S)) (ι : IdxEnv)

mutual

/-- **Runs of well-formed, well-typed bodies along typed answers.** In a run of a well-formed body
well typed under `T`, from a well-typed memory where its facts hold, every call of an imported
operation along typed answers has values of the argument types of the operation, and every
outcome along typed answers has a well-typed memory and, at a `return`, the facts of its site. -/
theorem Body.lower_safeT (TS : S.Typed) (hι : (ι.map Prod.fst).Nodup) :
    ∀ (b : Body S Imp) (F : Facts S) (s : HSt S), b.WF T sc (ι.map Prod.fst) F →
    b.WellTyped T → Facts.IsIdx F → Facts.Hold s.1 ι F → s.1.WellTyped T →
    Prog.SafeT ρ (fun op _ => op.CallTyped) (fun o s' => SiteHolds sc ι o s' ∧ s'.1.WellTyped T)
      (b.lower ρ ι) s
  | .ret ms n, F, s, hw, _, _, hF, hs => by
    refine ⟨trivial, fun r hr _ => ?_⟩
    obtain rfl := memH_read_eq ρ hr
    refine ⟨fun n' hn' => ?_, hs⟩
    cases hn'
    obtain ⟨c, hc, hcur, hsub⟩ := hw.2.2
    exact ⟨c, hc, hcur, hF.mono hsub⟩
  | .yield, _, _, _, _, _, _, hs => ⟨fun n h => by simp at h, hs⟩
  | .abort _, _, _, _, _, _, _, hs =>
    ⟨trivial, fun r hr _ => by
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
      exact ⟨fun n h => by simp at h, hs⟩⟩
  | .sample x t k, F, s, hw, ht, hI, hF, hs =>
    ⟨trivial, fun r hr _ => ⟨trivial, fun r' hr' _ => by
      have e₁ := memH_sample_eq ρ hr
      have e₂ := memH_write_eq ρ hr'
      refine Body.lower_safeT TS hι k _ r'.2 hw.2.2 ht.2
        (Facts.isIdx_append (Facts.isIdx_varFacts _ [x]) hI) ?_ ?_
      · rw [e₂, e₁]
        exact Facts.hold_write_varFacts hι hF _ [x] (by simp) (by simpa using hw.2.1)
      · rw [e₂, e₁]
        refine Mem.write_wellTyped _ _ hs fun b hb t' ht' => ?_
        simp only [List.mem_singleton] at hb
        subst hb
        rw [ht.1, Option.some.injEq] at ht'
        exact ht'⟩⟩
  | .assign x m k, F, s, hw, ht, hI, hF, hs =>
    ⟨trivial, fun r hr _ => ⟨trivial, fun r' hr' _ => by
      obtain rfl := memH_read_eq ρ hr
      have e₂ := memH_write_eq ρ hr'
      refine Body.lower_safeT TS hι k _ r'.2 hw.2.2.2.2 ht.2
        (Facts.isIdx_append (Facts.isIdx_varFacts _ [x]) hI) ?_ ?_
      · rw [e₂]
        exact Facts.hold_write_varFacts hι hF _ [x] (by simp) (by simpa using hw.2.2.2.1)
      · rw [e₂]
        obtain ⟨t, hm, hx⟩ := ht.1
        refine Mem.write_wellTyped _ _ hs fun b hb t' ht' => ?_
        simp only [List.mem_singleton] at hb
        subst hb
        rw [hx, Option.some.injEq] at ht'
        subst ht'
        exact Exp.eval_hasTy TS (Mem.env_wellTyped hs ι) m t hm
          (Exp.defd_of_rdOk _ hF m hw.1)⟩⟩
  | .letPat p m k₁ k₂, F, s, hw, ht, hI, hF, hs =>
    ⟨trivial, fun r hr _ => ⟨trivial, fun r' hr' _ => by
      obtain rfl := memH_read_eq ρ hr
      obtain rfl := memH_matchPat_eq ρ hr'
      obtain ⟨t, hp, -⟩ := ht.1
      dsimp only
      split
      · rename_i bs hbs
        refine ⟨trivial, fun r'' hr'' _ => ?_⟩
        have e₃ := memH_write_eq ρ hr''
        have hv := Pat.matchIn_vars _ p _ bs hbs
        refine Body.lower_safeT TS hι k₁ _ r''.2 hw.2.2.2.2.2.2.1 ht.2.1
          (Facts.isIdx_append (Facts.isIdx_varFacts _ _) hI) ?_ ?_
        · rw [e₃]
          exact Facts.hold_write_varFacts hι hF bs p.vars (fun x hx => by rw [hv]; exact hx)
            (fun b hb => hw.2.2.2.2.2.1 b.1 (by rw [← hv]; exact List.mem_map_of_mem hb))
        · rw [e₃]
          exact Mem.write_wellTyped _ _ hs (Pat.matchIn_typed _ p t hp _ bs hbs)
      · exact Body.lower_safeT TS hι k₂ F _ hw.2.2.2.2.2.2.2 ht.2.2 hI hF hs⟩⟩
  | .setCell c m k, F, s, hw, ht, hI, hF, hs =>
    ⟨trivial, fun r hr _ => ⟨trivial, fun r' hr' _ => by
      obtain rfl := memH_read_eq ρ hr
      have ha := memH_arr_eq_of_unit ρ (by intros; simp) hr'
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      refine Body.lower_safeT TS hι k F _ hw.2.2.2 ht.2 hI (hF.of_arr_eq hI ha) ?_
      obtain ⟨t, hm, hc⟩ := ht.1
      refine Mem.setCell_wellTyped hs c _ fun t' ht' => ?_
      rw [hc, Option.some.injEq] at ht'
      subst ht'
      exact Exp.eval_hasTy TS (Mem.env_wellTyped hs ι) m t hm (Exp.defd_of_rdOk _ hF m hw.1)⟩⟩
  | .ite c k₁ k₂, F, s, hw, ht, hI, hF, hs =>
    ⟨trivial, fun r hr _ => by
      obtain rfl := memH_read_eq ρ hr
      dsimp only
      split
      · exact Body.lower_safeT TS hι k₁ F s hw.2.2.1 ht.2.1 hI hF hs
      · exact Body.lower_safeT TS hι k₂ F s hw.2.2.2 ht.2.2 hI hF hs⟩
  | .find bs k, F, s, hw, ht, hI, hF, hs =>
    ⟨trivial, fun r hr _ => by
      obtain ⟨o, ho, rfl⟩ := memH_find_eq ρ hr
      rcases o with _ | jv
      · exact Body.lower_safeT TS hι k F s hw.2 ht.2 hI hF hs
      · refine ⟨trivial, fun r' hr' _ => ?_⟩
        rw [memH_write_eq ρ hr']
        obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ ho
        obtain ⟨br', hbr', hlen⟩ := FindQ.length_of_mem_support ρ _ _ _ _ ho
        rw [hbr] at hbr'
        cases hbr'
        have hv : bs.vars jv.1 = br.1 := by simp [Branches.vars, hbr]
        have hty := Mem.write_wellTyped (T := T) ι.vals _ hs
          (bindsTyped_findBind _ (Branches.vars_typed bs ht.1 jv.1) jv.2)
        rw [hv] at hty ⊢
        exact Branches.lowerAt_safeT TS hι bs F jv.1 br jv.2 s hw.1 ht.1 hI hbr hlen hh hF hty⟩
  | .event _ ms k, F, s, hw, ht, hI, hF, hs =>
    ⟨trivial, fun r hr _ => ⟨trivial, fun r' hr' _ => by
      obtain rfl := memH_read_eq ρ hr
      have ha := memH_arr_eq_of_unit ρ (by intros; simp) hr'
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      exact Body.lower_safeT TS hι k F _ hw.2.2 ht.2 hI (hF.of_arr_eq hI ha) hs⟩⟩
  | .insert _ ms k, F, s, hw, ht, hI, hF, hs =>
    ⟨trivial, fun r hr _ => ⟨trivial, fun r' hr' _ => by
      obtain rfl := memH_read_eq ρ hr
      have ha := memH_arr_eq_of_unit ρ (by intros; simp) hr'
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      exact Body.lower_safeT TS hι k F _ hw.2.2 ht.2 hI (hF.of_arr_eq hI ha) ⟨hs.arr, hs.cell⟩⟩⟩
  | .get t ps c k₁ k₂, F, s, hw, ht, hI, hF, hs =>
    ⟨trivial, fun r hr _ => by
      obtain ⟨o, ho, rfl⟩ := memH_get_eq ρ hr
      rcases o with _ | bs
      · exact Body.lower_safeT TS hι k₂ F s hw.2.2.2.2.2.2.2 ht.2.2.2 hI hF hs
      · refine ⟨trivial, fun r' hr' _ => ?_⟩
        rw [memH_write_eq ρ hr']
        obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ ho
        have hv := Pat.matchList_vars _ ps ent bs hm
        exact Body.lower_safeT TS hι k₁ _ _ hw.2.2.2.2.2.2.1 ht.2.2.1
          (Facts.isIdx_append (Facts.isIdx_varFacts _ _) hI)
          (Facts.hold_write_varFacts hι hF bs _ (fun x hx => by rw [hv]; exact hx)
            (fun b hb => hw.2.2.2.1 b.1 (by rw [← hv]; exact List.mem_map_of_mem hb)))
          (Mem.write_wellTyped _ _ hs (Pat.matchList_typed _ ps _ ht.1 ent bs hm))⟩
  | .call xs q ms k, F, s, hw, ht, hI, hF, hs =>
    ⟨trivial, fun r hr _ => by
      obtain rfl := memH_read_eq ρ hr
      refine ⟨Exp.evalList_hasTyList TS (Mem.env_wellTyped hs ι) ms _ ht.1
        (Exp.defdList_of_rdOk _ hF ms hw.1), fun r' hr' ha => ⟨trivial, fun r'' hr'' _ => ?_⟩⟩
      obtain ⟨a, rfl⟩ := memH_call_eq ρ hr'
      have e₃ := memH_write_eq ρ hr''
      have hlen : xs.length ≤ (Imp.answer q a).length := by
        have h₁ := congrArg List.length hw.2.2.1
        have h₂ := congrArg List.length ha
        simp only [List.length_map] at h₁ h₂
        omega
      have hfst : (xs.zip (Imp.answer q a)).map Prod.fst = xs := List.map_fst_zip hlen
      refine Body.lower_safeT TS hι k _ r''.2 hw.2.2.2.2.2 ht.2.2
        (Facts.isIdx_append (Facts.isIdx_varFacts _ _) hI) ?_ ?_
      · rw [e₃]
        exact Facts.hold_write_varFacts hι hF _ xs (fun x hx => by rw [hfst]; exact hx)
          (fun b hb => hw.2.2.2.2.1 b.1 (by rw [← hfst]; exact List.mem_map_of_mem hb))
      · rw [e₃]
        exact Mem.write_wellTyped _ _ hs (bindsTyped_zip xs _ _ ht.2.1 ha)⟩
  | .hybrid i n b₁ b₀, F, s, hw, ht, hI, hF, hs => by
    simp only [Body.lower]
    split
    · exact Body.lower_safeT TS hι b₁ F s hw.2.1 ht.1 hI hF hs
    · exact Body.lower_safeT TS hι b₀ F s hw.2.2 ht.2 hI hF hs

/-- **Runs of the branch of a well-formed, well-typed `find` along typed answers**, chosen with
index values at which its condition holds. -/
theorem Branches.lowerAt_safeT (TS : S.Typed) (hι : (ι.map Prod.fst).Nodup) :
    ∀ (bs : Branches S Imp) (F : Facts S) (j : ℕ) (br : FindBr S) (vs : List ℕ) (s : HSt S),
    bs.WF T sc (ι.map Prod.fst) F → bs.WellTyped T → Facts.IsIdx F → bs.query[j]? = some br →
    vs.length = br.1.length → br.holds s.1 ι vs = true → Facts.Hold s.1 ι F →
    (s.1.write ι.vals (findBind br.1 vs)).WellTyped T →
    Prog.SafeT ρ (fun op _ => op.CallTyped) (fun o s' => SiteHolds sc ι o s' ∧ s'.1.WellTyped T)
      (Branches.lowerAt ρ ι bs j) (s.1.write ι.vals (findBind br.1 vs), s.2)
  | .nil, _, _, _, _, _, _, _, _, hq, _, _, _, _ => by simp [Branches.query] at hq
  | .cons us defd c k rest, F, 0, br, vs, s, hw, ht, hI, hq, hlen, hh, hF, hs => by
    simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hq
    subst hq
    simp only [FindBr.holds, Bool.and_eq_true, List.all_eq_true] at hh
    have hus : Facts.Hold (s.1.write ι.vals (findBind us vs)) ι
        (usFacts (ι.map Prod.fst) us ++ F) := by
      rw [← varFacts_map_fst]
      refine Facts.hold_write_varFacts hι hF _ _ (by rw [findBind_fst us vs hlen]; exact
        fun x hx => hx) fun b hb => ?_
      obtain ⟨u, hu, e⟩ := mem_findBind hb
      rw [e]
      exact (hw.1 u hu).2
    have key : ∀ f, f ∈ defd ++ usFacts (ι.map Prod.fst) us ++ F ↔
        f ∈ defd ∨ f ∈ usFacts (ι.map Prod.fst) us ++ F := by
      intro f
      simp only [List.mem_append, or_assoc]
    refine Body.lower_safeT TS hι k _ _ hw.2.2.2.2.2.1 ht.2.2.2.1 (fun f hf => ?_) (fun f hf => ?_) hs
    · rcases (key f).1 hf with h | h
      · exact (hw.2.2.1 f h).1
      · rw [← varFacts_map_fst] at h
        exact Facts.isIdx_append (Facts.isIdx_varFacts _ _) hI f h
    · rcases (key f).1 hf with h | h
      · exact hh.1 f h
      · exact hus f h
  | .cons _ _ _ _ rest, F, j + 1, br, vs, s, hw, ht, hI, hq, hlen, hh, hF, hs => by
    simp only [Branches.query, List.getElem?_cons_succ] at hq
    exact Branches.lowerAt_safeT TS hι rest F j br vs s hw.2.2.2.2.2.2 ht.2.2.2.2 hI hq hlen hh hF hs

end

end Lower

/-- Safety along typed answers is monotone. -/
theorem Prog.SafeT.mono {P P' : CvOp S Imp → HSt S → Prop} {α : Type}
    {post post' : α → HSt S → Prop} (hP : ∀ op s, P op s → P' op s)
    (hpost : ∀ a s, post a s → post' a s) (prog : Prog S Imp α) (s : HSt S)
    (hs : Prog.SafeT ρ P post prog s) : Prog.SafeT ρ P' post' prog s := by
  induction prog generalizing s with
  | pure x => exact hpost _ _ hs
  | liftBind op k ih => exact ⟨hP _ _ hs.1, fun r hr ha => ih r.1 r.2 (hs.2 r hr ha)⟩

/-- Two safety statements along typed answers of one run. -/
theorem Prog.SafeT.and {P P' : CvOp S Imp → HSt S → Prop} {α : Type}
    {post post' : α → HSt S → Prop} (prog : Prog S Imp α) (s : HSt S)
    (h₁ : Prog.SafeT ρ P post prog s) (h₂ : Prog.SafeT ρ P' post' prog s) :
    Prog.SafeT ρ (fun op s => P op s ∧ P' op s) (fun a s => post a s ∧ post' a s) prog s := by
  induction prog generalizing s with
  | pure x => exact ⟨h₁, h₂⟩
  | liftBind op k ih =>
    exact ⟨⟨h₁.1, h₂.1⟩, fun r hr ha => ih r.1 r.2 (h₁.2 r hr ha) (h₂.2 r hr ha)⟩

/-- The draws of the first activation of a package call no imported operation. -/
theorem Pkg.initProg_callTyped (P : Pkg S Imp I) (s : HSt S) :
    Prog.Safe (memH ρ) (fun op _ => op.CallTyped) (fun _ _ => True) P.initProg s := by
  unfold Pkg.initProg initFold
  generalize P.init = l
  induction l generalizing s with
  | nil => trivial
  | cons y l ih => exact ⟨trivial, fun r _ => ⟨trivial, fun r' _ => ih r'.2⟩⟩

section Slot

variable {Op : Type} [DecidableEq Op] {argTy resTy : Op → List S.Ty}

/-- **The queries of a run safe along typed answers.** When the effects of a program over the
slot signature are typed calls, the run of the program asks queries of the argument types along
the answers of the result types, and its outputs along them satisfy the postcondition. -/
theorem Prog.safeQ_run_of_safeT {P : CvOp S (slotImp S Op argTy resTy) → HSt S → Prop}
    (hP : ∀ op s, P op s → op.CallTyped) {α : Type} {post : α → HSt S → Prop} :
    ∀ (prog : Prog S (slotImp S Op argTy resTy) α) (s : HSt S), Prog.SafeT ρ P post prog s →
      (Prog.run (memH ρ) prog s).SafeQ (fun d => d.2.map Sigma.fst = argTy d.1)
        (fun d r => r.map Sigma.fst = resTy d.1) fun r => post r.1 r.2
  | .pure a, s, hs => hs
  | .liftBind op k, s, hs => by
    refine OracleAdv.SafeQ.bind (A := memH ρ op s)
      (f := fun r => Prog.run (memH ρ) (k r.1) r.2)
      (mid := fun r => (memH ρ op s).Returns r ∧ op.AnsTyped r.1)
      (fun r hr => Prog.safeQ_run_of_safeT hP (k r.1) r.2 (hs.2 r hr.1 hr.2)) ?_
    have hc := hP op s hs.1
    cases op with
    | call q vs =>
      refine ⟨hc, fun a ha => ?_⟩
      exact ⟨OracleAdv.Returns.query _ _ a _ (OracleAdv.Returns.ret _), ha⟩
    | sample t =>
      intro v _
      exact ⟨OracleAdv.Returns.rand _ _ v _ (by assumption) (OracleAdv.Returns.ret _), trivial⟩
    | find q ι =>
      intro v _
      exact ⟨OracleAdv.Returns.rand _ _ v _ (by assumption) (OracleAdv.Returns.ret _), trivial⟩
    | get t ps c ι =>
      intro v _
      exact ⟨OracleAdv.Returns.rand _ _ v _ (by assumption) (OracleAdv.Returns.ret _), trivial⟩
    | read => exact ⟨OracleAdv.Returns.ret _, trivial⟩
    | write => exact ⟨OracleAdv.Returns.ret _, trivial⟩
    | setCell => exact ⟨OracleAdv.Returns.ret _, trivial⟩
    | event => exact ⟨OracleAdv.Returns.ret _, trivial⟩
    | matchPat => exact ⟨OracleAdv.Returns.ret _, trivial⟩
    | insert => exact ⟨OracleAdv.Returns.ret _, trivial⟩

/-- **The denotation of a well-formed, well-typed context along typed answers.** A call of an
instance from a state satisfying the invariant of the denotation and its facts over array reads
(`Pkg.DenArrInv`), with a well-typed memory, of a
well-formed package over the slot signature with typed arguments of its exports, asks queries of
the argument types along the answers of the result types, and every outcome along them satisfies
the invariant and has a well-typed memory. -/
theorem Pkg.den_body_safeQ (TS : S.Typed) {C : Pkg S (slotImp S Op argTy resTy) I} (hC : C.WF)
    {enc : ExportEnc S I} (henc : enc.ArgsSized C) (hencT : enc.ArgsTyped C) {st : DenSt S}
    (hst : C.DenInv st) (hA : C.DenArrInv st) (hm : st.mem.WellTyped C.tyEnv) (o : I.Orc)
    (i : I.Idx o) (a : I.Arg o) :
    ((C.den ρ enc).body st o i a).SafeQ (fun d => d.2.map Sigma.fst = argTy d.1)
      (fun d r => r.map Sigma.fst = resTy d.1)
      fun r => C.DenInv r.1 ∧ r.1.mem.WellTyped C.tyEnv := by
  simp only [Pkg.den]
  split
  · exact ⟨hst, hm⟩
  · rename_i ι xs b h
    obtain ⟨F₀, hn, hdec, hI, hok, hw, hstart, hfresh⟩ := Pkg.inst?_entry_hold ρ hC hst hA h
    have hT := Pkg.wellTyped_of_wf hC
    obtain ⟨hxs, hb⟩ := hT.decl _ hdec
    have hsafe : Prog.SafeT ρ (fun op _ => op.CallTyped ∧ True)
        (fun out s' => (SiteHolds C.siteCtx ι out s' ∧ s'.1.WellTyped C.tyEnv) ∧ C.InitDef s')
        (C.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, []) := by
      unfold Pkg.callProg
      refine Prog.SafeT.bind _ _ _ (mid := fun _ s' => Facts.Hold s'.1 ι F₀ ∧ C.InitDef s' ∧
        s'.1.WellTyped C.tyEnv) ?_ ?_
      · cases hs : st.started
        · simp only [Bool.false_eq_true, ↓reduceIte]
          obtain rfl := hfresh hs
          refine Prog.SafeT.mono (fun _ _ h => ⟨h.1, trivial⟩) (fun _ s' h => ?_) _ _
            (Prog.Safe.toSafeT _ _
              (Prog.Safe.and _ _ (Pkg.initProg_callTyped C _)
                (Prog.Safe.and _ _ (Pkg.initProg_safe ρ C _)
                  (Pkg.initProg_wellTyped ρ hT.init _ hm))))
          obtain ⟨-, ⟨-, hd⟩, hty⟩ := h
          exact ⟨(C.hold_initFacts_iff _ _).2 hd, hd, hty⟩
        · simp only [↓reduceIte]
          exact ⟨hstart hs, hst.init hs, hm⟩
      · rintro _ s' ⟨hF, hinit, hty⟩
        refine ⟨⟨trivial, trivial⟩, fun r hr _ => ?_⟩
        rw [memH_write_eq ρ hr]
        have hlen := henc o xs b hdec a
        have hfst : ((xs.map Prod.fst).zip (enc.arg o a)).map Prod.fst = xs.map Prod.fst :=
          List.map_fst_zip (by simpa using hlen)
        have hF' : Facts.Hold (s'.1.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a))) ι
            (varFacts (ι.map Prod.fst) (xs.map Prod.fst) ++ F₀) :=
          Facts.hold_write_varFacts hn hF _ _ (fun x hx => by rw [hfst]; exact hx)
            fun b' hb' => by
              obtain ⟨x, hx, e⟩ := List.mem_map.1 (hfst ▸ List.mem_map_of_mem hb')
              rw [← e]
              exact hok x hx
        have hty' : (s'.1.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a))).WellTyped
            C.tyEnv := by
          refine Mem.write_wellTyped _ _ hty fun bnd hbnd t ht => ?_
          rw [List.zip_map_left, List.mem_map] at hbnd
          obtain ⟨p, hp, rfl⟩ := hbnd
          simp only [Prod.map_fst] at ht
          rw [hxs p.1 (List.of_mem_zip hp).1, Option.some.injEq] at ht
          exact (hencT o xs b hdec a p hp).trans ht
        exact Prog.SafeT.and _ _ (Body.lower_safeT ρ C.tyEnv C.siteCtx ι TS hn b _ _ hw hb
          (Facts.isIdx_append (Facts.isIdx_varFacts _ _) hI) hF' hty')
          (Prog.Safe.toSafeT _ _ (Prog.safe_grow ρ C.InitDef
            (fun _ _ hg h y hy => hg _ _ (h y hy)) _ _
            fun y hy => Mem.write_isSome _ _ _ _ _ (hinit y hy)))
    have hq := Prog.safeQ_run_of_safeT (fun _ _ h => h.1) _ _ hsafe
    refine OracleAdv.SafeQ.bind (fun r hr => ?_) (OracleAdv.SafeQ.and_returns hq)
    obtain ⟨⟨⟨hsite, hty⟩, hinit⟩, hx⟩ := hr
    refine ⟨?_, hty⟩
    obtain ⟨out, s'⟩ := r
    have hg := Prog.run_isSome ρ _ _ hx
    have old : ∀ n pre ι', st.avail (some n) pre = some ι' →
        ∃ c, C.siteCtx n = some c ∧ ι'.map Prod.fst = c.cur ∧ Facts.Hold s'.1 ι' c.facts := by
      intro n pre ι' h0
      obtain ⟨c, hc, hcur, hF⟩ := hst.site n pre ι' h0
      refine ⟨c, hc, hcur, ?_⟩
      have := hF.of_repIn (ext := []) (hcur ▸ C.siteCtx_repIn n c hc) hg
      simpa using this
    refine ⟨fun pre ι' h' => hst.initAvail pre ι' ?_, fun _ => hinit, fun h => by
      simp [DenSt.after] at h, fun n pre ι' h' => ?_⟩
    · rcases hs : out.2 with _ | s0 <;> simp_all [DenSt.after]
    · rcases hs : out.2 with _ | s0
      · simp only [DenSt.after, hs] at h'
        exact old n pre ι' h'
      · by_cases hn : n = s0
        · subst hn
          by_cases hp : pre = ι.vals
          · subst hp
            simp only [DenSt.after, hs, Function.update_self, Option.some.injEq] at h'
            subst h'
            obtain ⟨c, hc, hcur, hF⟩ := hsite n hs
            exact ⟨c, hc, hcur.symm, fun f hf => hF f (List.mem_append_left _ hf)⟩
          · simp only [DenSt.after, hs, Function.update_self, Function.update_of_ne hp] at h'
            exact old n pre ι' h'
        · have hne : (some n : Option Site) ≠ some s0 := by simpa using hn
          simp only [DenSt.after, hs, Function.update_of_ne hne] at h'
          exact old n pre ι' h'

/-- **The reduction of an environment against a well-formed, well-typed context is a typed
adversary.** For a well-formed package over the slot signature, whose initial values of the cells
are typed without cells, whose exports have sized and typed arguments and whose sites carry no
facts over array reads (`Pkg.ArrNil`, closed by `rfl` when omitted), the reduction of every environment
against the protocol of its denotation asks queries of the argument types of their operations
along the answers of the result types. -/
theorem Pkg.typed_reduction (TS : S.Typed) {C : Pkg S (slotImp S Op argTy resTy) I} (hC : C.WF)
    (hcells : ∀ c ∈ C.cells, Exp.HasTy ⟨C.tyEnv.var, []⟩ c.2.2 c.2.1) {enc : ExportEnc S I}
    (henc : enc.ArgsSized C) (hencT : enc.ArgsTyped C) {ζ : Type}
    (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ) (hA : C.ArrNil := by rfl) :
    OracleAdv.Typed argTy resTy ((C.den ρ enc).prot.reduction Z) := by
  refine OProt.safeQ_reduce _ Z.input Z.dist
    (fun c : CvConf (C.den ρ enc).skel => C.DenInv c.st ∧ c.st.mem.WellTyped C.tyEnv)
    (fun c a hc => ?_) Z.input.rounds Z.input.init (C.den ρ enc).prot.init Z.heap
    ⟨Pkg.denInv_initSt C, Pkg.initMem_wellTyped TS hC (Pkg.wellTyped_of_wf hC) hcells⟩
  simp only [CvCtx.prot]
  split
  · exact hc
  · exact OracleAdv.SafeQ.bind (fun r hr => hr)
      (Pkg.den_body_safeQ TS hC henc hencT hc.1 (Pkg.denArrInv_of_arrNil hA hc.1) hc.2 a.1 a.2.1
        a.2.2)

end Slot

/-! ## The `crypto` step at a well-typed context -/

/-- **Soundness of the `crypto` step with an equivalence against typed adversaries at a
well-typed context.** When the bound of `E` is `typedBound b` and the context `C` is well formed,
with initial values of its cells typed without cells and sized and typed arguments of its exports,
the game `G` realizes `crypto E C G` with the bound `b` at the call bound of the context and the
reduction. -/
theorem crypto_sound_typed_of_wellTyped (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc]
    (TS : S.Typed) {E : CvEquiv S}
    {b : (E.Op → ℕ) → OracleAdv (E.Op × List (Val S)) (List (Val S)) Bool → ℝ≥0∞}
    (hb : E.bound = typedBound E.argTy E.resTy b) {C : CryptoCtx S E I} {G G' : Game S I}
    (h : crypto E C G = some G') (hC : C.WF)
    (hcells : ∀ c ∈ C.cells, Exp.HasTy ⟨C.tyEnv.var, []⟩ c.2.2 c.2.1)
    (henc : enc.ArgsSized C) (hencT : enc.ArgsTyped C) (hA : C.ArrNil) :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys
      fun _ Z => b (C.callBound ρ enc) ((C.den ρ enc).prot.reduction Z) :=
  crypto_sound_typed ρ enc hb h fun _ Z => Pkg.typed_reduction TS hC hcells henc hencT Z hA

/-- **The bound of a `crypto` step at a well-typed context** with an equivalence against typed
adversaries is the bound `b` of the equivalence at the call bound of the context and the
reduction. -/
theorem cryptoBound_typed (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc] (TS : S.Typed)
    {E : CvEquiv S}
    {b : (E.Op → ℕ) → OracleAdv (E.Op × List (Val S)) (List (Val S)) Bool → ℝ≥0∞}
    (hb : E.bound = typedBound E.argTy E.resTy b) {C : CryptoCtx S E I} (hC : C.WF)
    (hcells : ∀ c ∈ C.cells, Exp.HasTy ⟨C.tyEnv.var, []⟩ c.2.2 c.2.1)
    (henc : enc.ArgsSized C) (hencT : enc.ArgsTyped C) (hA : C.ArrNil) {ζ : Type}
    (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ) :
    cryptoBound ρ enc E C ζ Z = b (C.callBound ρ enc) ((C.den ρ enc).prot.reduction Z) := by
  simp only [cryptoBound, hb]
  exact typedBound_of_typed (b := b) _ (Pkg.typed_reduction TS hC hcells henc hencT Z hA)

end CatCrypt.GameLang

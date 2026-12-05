/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Typing

/-!
# Type soundness of the denotation of the game language

Under a typed interpretation of the signature (`CvSig.Typed`), a well-typed term evaluates to a
value of its type at an environment whose defined reads and typed cells have the types of the
context, when the reads of the term are defined (`Exp.eval_hasTy`). An undefined read gives the
default value of the Boolean type, so definedness is part of the hypothesis; in a well-formed
package every read of a run is defined (`Body.lower_readsDefd`, `Pkg.den_readsDefd` of
`GameLang/WF.lean`).

A memory is well typed when its defined arrays and its typed cells hold values of their types
(`Mem.WellTyped`); its evaluation environment is then well typed (`Mem.env_wellTyped`). A run of a
well-typed body from a well-typed memory, in which every read is defined, writes only values of
the types of their variables (`Body.lower_wellTyped`): draws, assignments, pattern matches,
`find` index variables, table lookups and imported calls whose answers have the result types of
their operations (`ImpSig.Typed`). The denotation of a well-formed, well-typed package therefore
keeps memories well typed (`Pkg.den_wellTyped`), from a well-typed initial memory
(`Pkg.initMem_wellTyped`), when the encoded arguments of every call have the types of the
declared arguments (`ExportEnc.ArgsTyped`).

## Main results

* `ExpEnv.WellTyped`, `Exp.eval_hasTy`, `Exp.evalList_hasTyList` — well-typed environments and
  the type of the value of a well-typed term.
* `Mem.WellTyped`, `Mem.env_wellTyped`, `Mem.write_wellTyped` — well-typed memories.
* `Pat.matchIn_typed`, `Pat.matchList_typed` — the bindings of a well-typed pattern match.
* `ImpSig.Typed`, `ImpSig.empty_typed`, `ExportEnc.ArgsTyped` — typed answers of the imports
  (vacuous for a game) and typed arguments of the exports.
* `Prog.Safe.bind_of` — safety of a bind from safety of its prefix and of the whole program
  against another predicate.
* `Body.lower_wellTyped`, `Branches.lowerAt_wellTyped` — runs of well-typed bodies keep memories
  well typed.
* `Pkg.initMem_wellTyped`, `Pkg.initProg_wellTyped`, `Pkg.den_wellTyped` — the denotation of a
  well-typed package keeps memories well typed.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Values of well-typed terms -/

/-- **A well-typed environment** under the types `T`: a defined read of a typed array has the type
of the array, and a typed cell has the type of the cell. -/
structure ExpEnv.WellTyped (T : TyEnv S) (e : ExpEnv S) : Prop where
  /-- Defined reads of typed arrays have their types. -/
  read : ∀ x vs t, T.var.lookup x = some t → e.defd x vs = true → (e.read x vs).1 = t
  /-- Typed cells have their types. -/
  cell : ∀ c t, T.cell.lookup c = some t → (e.cell c).1 = t

section Eval

mutual

/-- **Type soundness of terms.** A well-typed term whose reads are defined evaluates at a
well-typed environment to a value of its type. -/
theorem Exp.eval_hasTy (TS : S.Typed) {T : TyEnv S} {e : ExpEnv S} (he : e.WellTyped T) :
    ∀ (m : Exp S) (t : S.Ty), Exp.HasTy T m t → m.Defd e → (m.eval e).1 = t
  | .var x ix, t, h, hd => by
    cases h with
    | var _ hx => exact he.read x _ t hx hd.2
  | .idx _, t, h, _ => by
    cases h
    rfl
  | .cell c, t, h, _ => by
    cases h with
    | cell hc => exact he.cell c t hc
  | .isDef _ _, t, h, _ => by
    cases h
    rfl
  | .app f args, t, h, hd => by
    cases h with
    | app hargs =>
      rw [Exp.eval]
      exact TS.interp_fst f _ (Exp.evalList_hasTyList TS he args _ hargs hd)

/-- **Type soundness of lists of terms.** -/
theorem Exp.evalList_hasTyList (TS : S.Typed) {T : TyEnv S} {e : ExpEnv S}
    (he : e.WellTyped T) : ∀ (ms : List (Exp S)) (ts : List S.Ty),
    Exp.HasTyList T ms ts → Exp.DefdList e ms → (Exp.evalList e ms).map Sigma.fst = ts
  | [], [], _, _ => rfl
  | m :: ms, t :: ts, h, hd => by
    cases h with
    | cons hm hms =>
      simp only [Exp.evalList, List.map_cons, Exp.eval_hasTy TS he m t hm hd.1,
        Exp.evalList_hasTyList TS he ms ts hms hd.2]
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h

end

end Eval

/-! ## Well-typed memories -/

/-- **A well-typed memory** under the types `T`: its defined arrays and its typed cells hold
values of their types. -/
structure Mem.WellTyped (T : TyEnv S) (m : Mem S) : Prop where
  /-- Defined arrays hold values of their types. -/
  arr : ∀ x ĩ v t, m.arr x ĩ = some v → T.var.lookup x = some t → v.1 = t
  /-- Typed cells hold values of their types. -/
  cell : ∀ c t, T.cell.lookup c = some t → (m.cell c).1 = t

variable {T : TyEnv S}

/-- The evaluation environment of a well-typed memory is well typed. -/
theorem Mem.env_wellTyped {m : Mem S} (hm : m.WellTyped T) (ι : IdxEnv) :
    (m.env ι).WellTyped T where
  read x vs t hx hd := by
    simp only [Mem.env, Option.isSome_iff_exists] at hd ⊢
    obtain ⟨v, hv⟩ := hd
    rw [hv, Option.getD_some]
    exact hm.arr x _ v t hv hx
  cell c t hc := hm.cell c t hc

/-- Bindings whose values have the types of their variables. -/
def BindsTyped (T : TyEnv S) (bs : List (Var × Val S)) : Prop :=
  ∀ b ∈ bs, ∀ t, T.var.lookup b.1 = some t → b.2.1 = t

/-- **Writes of typed values keep a memory well typed.** -/
theorem Mem.write_wellTyped (ĩ : List ℕ) :
    ∀ (bs : List (Var × Val S)) {m : Mem S}, m.WellTyped T → BindsTyped T bs →
      (m.write ĩ bs).WellTyped T
  | [], _, hm, _ => hm
  | b :: bs, m, hm, hbs => by
    rw [Mem.write]
    refine Mem.write_wellTyped ĩ bs ⟨fun x w v t hv hx => ?_, hm.cell⟩
      fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')
    by_cases hxb : x = b.1
    · subst hxb
      by_cases hw : w = ĩ
      · subst hw
        simp only [Function.update_self, Option.some.injEq] at hv
        subst hv
        exact hbs b List.mem_cons_self t hx
      · simp only [Function.update_self, Function.update_of_ne hw] at hv
        exact hm.arr _ w v t hv hx
    · simp only [Function.update_of_ne hxb] at hv
      exact hm.arr x w v t hv hx

/-- An update of a cell with a value of its type keeps a memory well typed. -/
theorem Mem.setCell_wellTyped {m : Mem S} (hm : m.WellTyped T) (c : CellId) (v : Val S)
    (hv : ∀ t, T.cell.lookup c = some t → v.1 = t) :
    ({ m with cell := Function.update m.cell c v } : Mem S).WellTyped T where
  arr := hm.arr
  cell c' t hc' := by
    by_cases h : c' = c
    · subst h
      simp only [Function.update_self]
      exact hv t hc'
    · simp only [Function.update_of_ne h]
      exact hm.cell c' t hc'

/-! ## Bindings of pattern matches -/

section Match

variable (e : ExpEnv S)

mutual

/-- **The bindings of a well-typed pattern match are typed**: a variable of a pattern binds only
values of its type. -/
theorem Pat.matchIn_typed : ∀ (p : Pat S) (t : S.Ty), Pat.HasTy T p t → ∀ (v : Val S)
    (bs : List (Var × Val S)), Pat.matchIn e p v = some bs → BindsTyped T bs
  | .var x u, t, h, v, bs, hm => by
    cases h with
    | var hx =>
      rw [Pat.matchIn] at hm
      split_ifs at hm with hv
      cases hm
      intro b hb t' ht'
      simp only [List.mem_singleton] at hb
      subst hb
      rw [hx, Option.some.injEq] at ht'
      exact hv.trans ht'
  | .eq m, t, _, v, bs, hm => by
    rw [Pat.matchIn] at hm
    split_ifs at hm
    cases hm
    intro b hb
    cases hb
  | .app f ps, t, h, v, bs, hm => by
    cases h with
    | app hps =>
      rw [Pat.matchIn] at hm
      split at hm
      · exact Pat.matchList_typed ps _ hps _ bs hm
      · cases hm

/-- **The bindings of a well-typed match of a list of patterns are typed.** -/
theorem Pat.matchList_typed : ∀ (ps : List (Pat S)) (ts : List S.Ty), Pat.HasTyList T ps ts →
    ∀ (vs : List (Val S)) (bs : List (Var × Val S)), Pat.matchList e ps vs = some bs →
      BindsTyped T bs
  | [], _, _, [], bs, hm => by
    rw [Pat.matchList, Option.some.injEq] at hm
    subst hm
    intro b hb
    cases hb
  | [], _, _, _ :: _, _, hm => by simp [Pat.matchList] at hm
  | _ :: _, _, _, [], _, hm => by simp [Pat.matchList] at hm
  | p :: ps, ts, h, v :: vs, bs, hm => by
    cases h with
    | cons hp hps =>
      rw [Pat.matchList] at hm
      split at hm
      · rename_i b₁ b₂ h₁ h₂
        cases hm
        intro b hb
        rcases List.mem_append.1 hb with hb | hb
        · exact Pat.matchIn_typed p _ hp v b₁ h₁ b hb
        · exact Pat.matchList_typed ps _ hps vs b₂ h₂ b hb
      · cases hm

end

end Match

/-! ## Typed imports and exports -/

/-- **Typed imports**: the answers of the imported operations have their result types. -/
def ImpSig.Typed (Imp : ImpSig S) : Prop :=
  ∀ q a, (Imp.answer q a).map Sigma.fst = Imp.resTy q

/-- A game has typed imports: it has none. -/
theorem ImpSig.empty_typed : (ImpSig.empty S).Typed := fun q => q.elim

/-- **Typed arguments of the exports**: the encoded arguments of every call of an oracle have the
types of the arguments of each declaration of the oracle, componentwise. -/
def ExportEnc.ArgsTyped (enc : ExportEnc S I) (P : Pkg S Imp I) : Prop :=
  ∀ o xs b, (o, xs, b) ∈ P.decls → ∀ a, ∀ p ∈ xs.zip (enc.arg o a), p.2.1 = p.1.2

/-- Variables of the types `ts` zipped with values of the types `ts` are typed bindings. -/
theorem bindsTyped_zip : ∀ (xs : List Var) (vs : List (Val S)) (ts : List S.Ty),
    xs.map (fun x => T.var.lookup x) = ts.map some → vs.map Sigma.fst = ts →
      BindsTyped T (xs.zip vs)
  | [], _, _, _, _ => fun b hb => by cases hb
  | _ :: _, [], _, _, _ => fun b hb => by cases hb
  | x :: xs, v :: vs, [], hx, _ => by simp at hx
  | x :: xs, v :: vs, t :: ts, hx, hv => by
    simp only [List.map_cons, List.cons.injEq] at hx hv
    intro b hb t' ht'
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [hx.1, Option.some.injEq] at ht'
      exact hv.1.trans ht'
    · exact bindsTyped_zip xs vs ts hx.2 hv.2 b hb t' ht'

/-! ## Safety of binds -/

/-- **Safety of a bind against two predicates.** A bind is safe with trivial effects and the
postcondition `post` when its prefix is safe with the postcondition `mid`, the whole bind is safe
against `P'` and `post'`, and each continuation from a state of `mid` that is safe against `P'`
and `post'` is safe with `post`. -/
theorem Prog.Safe.bind_of {σ D R : Type} {h : (op : CvOp S Imp) → σ → OracleAdv D R (op.Res × σ)}
    {P' : CvOp S Imp → σ → Prop} {α β : Type} {mid : α → σ → Prop} {post post' : β → σ → Prop}
    (prog : Prog S Imp α) (f : α → Prog S Imp β) (s : σ)
    (hs : Prog.Safe h (fun _ _ => True) mid prog s)
    (hs' : Prog.Safe h P' post' (PFunctor.FreeM.bind prog f) s)
    (hf : ∀ a s', mid a s' → Prog.Safe h P' post' (f a) s' →
      Prog.Safe h (fun _ _ => True) post (f a) s') :
    Prog.Safe h (fun _ _ => True) post (PFunctor.FreeM.bind prog f) s := by
  induction prog generalizing s with
  | pure x => exact hf x s hs hs'
  | liftBind op k ih => exact ⟨trivial, fun r hr => ih r.1 r.2 (hs.2 r hr) (hs'.2 r hr)⟩

/-! ## Runs of well-typed bodies -/

/-- The index variables of each branch of a well-typed `find` have the index type. -/
theorem Branches.vars_typed : ∀ (bs : Branches S Imp), bs.WellTyped T → ∀ (j : ℕ),
    ∀ u ∈ bs.vars j, T.var.lookup u.1 = some S.idxTy
  | .nil, _, j, u, hu => by simp [Branches.vars, Branches.query] at hu
  | .cons us _ _ _ _, hw, 0, u, hu => by
    simp only [Branches.vars, Branches.query, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some] at hu
    exact hw.1 u hu
  | .cons _ _ _ _ rest, hw, j + 1, u, hu => by
    have hu' : u ∈ rest.vars j := by simpa [Branches.vars, Branches.query] using hu
    exact Branches.vars_typed rest hw.2.2.2.2 j u hu'

/-- The bindings of the index variables of a `find` to index values are typed. -/
theorem bindsTyped_findBind (us : List (Var × ParamId)) (hus : ∀ u ∈ us,
    T.var.lookup u.1 = some S.idxTy) (vs : List ℕ) : BindsTyped T (findBind (S := S) us vs) := by
  intro b hb t ht
  obtain ⟨u, hu, e⟩ := mem_findBind hb
  rw [e, hus u hu, Option.some.injEq] at ht
  unfold findBind at hb
  obtain ⟨uv, -, rfl⟩ := List.mem_map.1 hb
  exact ht

section Lower

variable (ρ : ParamVal) (ι : IdxEnv)

mutual

/-- **Runs of well-typed bodies keep memories well typed.** In a run of a well-typed body from a
well-typed memory in which every read is defined (`CvOp.ReadsDefd`), every outcome has a
well-typed memory. -/
theorem Body.lower_wellTyped (TS : S.Typed) (hImp : Imp.Typed) :
    ∀ (b : Body S Imp), b.WellTyped T →
    ∀ {post : Out S → HSt S → Prop} (s : HSt S), s.1.WellTyped T →
    Prog.Safe (memH ρ) CvOp.ReadsDefd post (b.lower ρ ι) s →
    Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => s'.1.WellTyped T) (b.lower ρ ι) s
  | .ret ms n, _, _, s, hs, _ =>
    ⟨trivial, fun r hr => by obtain rfl := memH_read_eq ρ hr; exact hs⟩
  | .yield, _, _, _, hs, _ => hs
  | .abort _, _, _, _, hs, _ =>
    ⟨trivial, fun r hr => by obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr; exact hs⟩
  | .sample x t k, hw, _, s, hs, hS =>
    ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => by
      have e₁ := memH_sample_eq ρ hr
      have e₂ := memH_write_eq ρ hr'
      refine Body.lower_wellTyped TS hImp k hw.2 r'.2 ?_ ((hS.2 r hr).2 r' hr')
      rw [e₂, e₁]
      refine Mem.write_wellTyped _ _ hs fun b hb t' ht' => ?_
      simp only [List.mem_singleton] at hb
      subst hb
      rw [hw.1, Option.some.injEq] at ht'
      exact ht'⟩⟩
  | .assign x m k, hw, _, s, hs, hS =>
    ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => by
      have hd := hS.1
      obtain rfl := memH_read_eq ρ hr
      have e₂ := memH_write_eq ρ hr'
      refine Body.lower_wellTyped TS hImp k hw.2 r'.2 ?_ ((hS.2 _ hr).2 r' hr')
      rw [e₂]
      obtain ⟨t, hm, hx⟩ := hw.1
      refine Mem.write_wellTyped _ _ hs fun b hb t' ht' => ?_
      simp only [List.mem_singleton] at hb
      subst hb
      rw [hx, Option.some.injEq] at ht'
      subst ht'
      exact Exp.eval_hasTy TS (Mem.env_wellTyped hs ι) m t hm hd.1⟩⟩
  | .letPat p m k₁ k₂, hw, _, s, hs, hS =>
    ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => by
      obtain rfl := memH_read_eq ρ hr
      obtain rfl := memH_matchPat_eq ρ hr'
      have hS' := (hS.2 _ hr).2 _ hr'
      obtain ⟨t, hp, -⟩ := hw.1
      dsimp only at hS' ⊢
      split
      · rename_i bs hbs
        simp only [hbs] at hS'
        refine ⟨trivial, fun r'' hr'' => ?_⟩
        have e₃ := memH_write_eq ρ hr''
        refine Body.lower_wellTyped TS hImp k₁ hw.2.1 r''.2 ?_ (hS'.2 r'' hr'')
        rw [e₃]
        exact Mem.write_wellTyped _ _ hs (Pat.matchIn_typed _ p t hp _ bs hbs)
      · rename_i hbs
        simp only [hbs] at hS'
        exact Body.lower_wellTyped TS hImp k₂ hw.2.2 _ hs hS'⟩⟩
  | .setCell c m k, hw, _, s, hs, hS =>
    ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => by
      have hd := hS.1
      obtain rfl := memH_read_eq ρ hr
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      refine Body.lower_wellTyped TS hImp k hw.2 _ ?_ ((hS.2 _ hr).2 _ hr')
      obtain ⟨t, hm, hc⟩ := hw.1
      refine Mem.setCell_wellTyped hs c _ fun t' ht' => ?_
      rw [hc, Option.some.injEq] at ht'
      subst ht'
      exact Exp.eval_hasTy TS (Mem.env_wellTyped hs ι) m t hm hd.1⟩⟩
  | .ite c k₁ k₂, hw, _, s, hs, hS =>
    ⟨trivial, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      have hS' := hS.2 _ hr
      dsimp only at hS' ⊢
      split
      · rename_i hc
        simp only [hc, ↓reduceIte] at hS'
        exact Body.lower_wellTyped TS hImp k₁ hw.2.1 _ hs hS'
      · rename_i hc
        simp only [hc, ↓reduceIte] at hS'
        exact Body.lower_wellTyped TS hImp k₂ hw.2.2 _ hs hS'⟩
  | .find bs k, hw, _, s, hs, hS =>
    ⟨trivial, fun r hr => by
      obtain ⟨o, -, rfl⟩ := memH_find_eq ρ hr
      have hS' := hS.2 _ hr
      dsimp only at hS' ⊢
      rcases o with _ | jv
      · exact Body.lower_wellTyped TS hImp k hw.2 _ hs hS'
      · refine ⟨trivial, fun r' hr' => ?_⟩
        have e₂ := memH_write_eq ρ hr'
        refine Branches.lowerAt_wellTyped TS hImp bs hw.1 jv.1 r'.2 ?_ (hS'.2 r' hr')
        rw [e₂]
        exact Mem.write_wellTyped _ _ hs
          (bindsTyped_findBind _ (Branches.vars_typed bs hw.1 jv.1) _)⟩
  | .event _ ms k, hw, _, s, hs, hS =>
    ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => by
      obtain rfl := memH_read_eq ρ hr
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      exact Body.lower_wellTyped TS hImp k hw.2 _ hs ((hS.2 _ hr).2 _ hr')⟩⟩
  | .insert _ ms k, hw, _, s, hs, hS =>
    ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => by
      obtain rfl := memH_read_eq ρ hr
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      exact Body.lower_wellTyped TS hImp k hw.2 _ ⟨hs.arr, hs.cell⟩ ((hS.2 _ hr).2 _ hr')⟩⟩
  | .get t ps c k₁ k₂, hw, _, s, hs, hS =>
    ⟨trivial, fun r hr => by
      obtain ⟨o, ho, rfl⟩ := memH_get_eq ρ hr
      have hS' := hS.2 _ hr
      dsimp only at hS' ⊢
      rcases o with _ | bs
      · exact Body.lower_wellTyped TS hImp k₂ hw.2.2.2 _ hs hS'
      · refine ⟨trivial, fun r' hr' => ?_⟩
        have e₂ := memH_write_eq ρ hr'
        refine Body.lower_wellTyped TS hImp k₁ hw.2.2.1 r'.2 ?_ (hS'.2 r' hr')
        rw [e₂]
        obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ ho
        exact Mem.write_wellTyped _ _ hs (Pat.matchList_typed _ ps _ hw.1 ent bs hm)⟩
  | .call xs q ms k, hw, _, s, hs, hS =>
    ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => ⟨trivial, fun r'' hr'' => by
      obtain rfl := memH_read_eq ρ hr
      obtain ⟨a, rfl⟩ := memH_call_eq ρ hr'
      have e₃ := memH_write_eq ρ hr''
      refine Body.lower_wellTyped TS hImp k hw.2.2 r''.2 ?_ (((hS.2 _ hr).2 _ hr').2 r'' hr'')
      rw [e₃]
      exact Mem.write_wellTyped _ _ hs (bindsTyped_zip xs _ _ hw.2.1 (hImp q a))⟩⟩⟩
  | .hybrid i n b₁ b₀, hw, _, s, hs, hS => by
    simp only [Body.lower] at hS ⊢
    split
    · rename_i hi
      simp only [hi, ↓reduceIte] at hS
      exact Body.lower_wellTyped TS hImp b₁ hw.1 s hs hS
    · rename_i hi
      simp only [hi, ↓reduceIte] at hS
      exact Body.lower_wellTyped TS hImp b₀ hw.2 s hs hS

/-- **Runs of the branches of a well-typed `find` keep memories well typed.** -/
theorem Branches.lowerAt_wellTyped (TS : S.Typed) (hImp : Imp.Typed) :
    ∀ (bs : Branches S Imp), bs.WellTyped T → ∀ (j : ℕ)
    {post : Out S → HSt S → Prop} (s : HSt S), s.1.WellTyped T →
    Prog.Safe (memH ρ) CvOp.ReadsDefd post (Branches.lowerAt ρ ι bs j) s →
    Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => s'.1.WellTyped T)
      (Branches.lowerAt ρ ι bs j) s
  | .nil, _, _, _, _, hs, _ => hs
  | .cons _ _ _ k _, hw, 0, _, s, hs, hS => Body.lower_wellTyped TS hImp k hw.2.2.2.1 s hs hS
  | .cons _ _ _ _ rest, hw, j + 1, _, s, hs, hS =>
    Branches.lowerAt_wellTyped TS hImp rest hw.2.2.2.2 j s hs hS

end

end Lower

/-! ## The denotation keeps memories well typed -/

/-- A declaration of a well-typed oracle set has typed arguments and a well-typed body. -/
theorem OSet.wellTyped_decl : ∀ (Q : OSet S Imp I), Q.WellTyped T →
    ∀ d ∈ Q.decls, (∀ x ∈ d.2.1, T.var.lookup x.1 = some x.2) ∧ d.2.2.WellTyped T
  | .nil, _, _, hd => by cases hd
  | .par Q₁ Q₂, hw, d, hd => by
    rcases List.mem_append.1 hd with hd | hd
    · exact OSet.wellTyped_decl Q₁ hw.1 d hd
    · exact OSet.wellTyped_decl Q₂ hw.2 d hd
  | .repl _ _ Q, hw, d, hd => OSet.wellTyped_decl Q hw d hd
  | .decl _ _ _ _, hw, d, hd => by
    simp only [OSet.decls, List.mem_singleton] at hd
    subst hd
    exact ⟨hw.1, hw.2.1⟩

/-- A declaration of a well-typed package has typed arguments and a well-typed body. -/
theorem Pkg.WellTyped.decl {P : Pkg S Imp I} (hT : P.WellTyped T) :
    ∀ d ∈ P.decls, (∀ x ∈ d.2.1, T.var.lookup x.1 = some x.2) ∧ d.2.2.WellTyped T := by
  intro d hd
  rcases List.mem_append.1 hd with hd | hd
  · exact OSet.wellTyped_decl _ hT.oracles d hd
  · obtain ⟨e, he, hd⟩ := List.mem_flatMap.1 hd
    exact OSet.wellTyped_decl _ (hT.sites e he) d hd

/-- **The initial memory of a well-formed, well-typed package is well typed**, when the initial
values of its cells are typed without cells: they are evaluated against the empty memory, whose
cells hold the default value. -/
theorem Pkg.initMem_wellTyped (TS : S.Typed) {P : Pkg S Imp I} (hP : P.WF)
    (hT : P.WellTyped T) (hcells : ∀ c ∈ P.cells, Exp.HasTy ⟨T.var, []⟩ c.2.2 c.2.1) :
    P.initMem.WellTyped T where
  arr x ĩ v t hv := by simp [Pkg.initMem] at hv
  cell c t hc := by
    rw [hT.cellTys c] at hc
    simp only [Pkg.initMem]
    cases hf : P.cells.find? (·.1 == c) with
    | none => simp [hf] at hc
    | some e =>
      simp only [hf, Option.map_some, Option.some.injEq] at hc
      have he := List.mem_of_find?_eq_some hf
      have hd : e.2.2.Defd ((Mem.empty S).env []) :=
        Exp.defd_of_rdOk (m := Mem.empty S) (ι := []) (F := []) [] (fun _ h => by cases h) _
          (hP.cells e he).1
      have henv : ((Mem.empty S).env []).WellTyped ⟨T.var, []⟩ :=
        Mem.env_wellTyped ⟨fun _ _ _ _ h => by simp [Mem.empty] at h, fun _ _ h => by simp at h⟩ []
      simp only
      rw [← hc]
      exact Exp.eval_hasTy TS henv _ _ (hcells e he) hd

/-- The draws of the first activation of a well-typed package keep memories well typed. -/
theorem Pkg.initProg_wellTyped (ρ : ParamVal) {P : Pkg S Imp I}
    (hinit : ∀ x ∈ P.init, T.var.lookup x.1 = some x.2) :
    ∀ s : HSt S, s.1.WellTyped T →
      Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => s'.1.WellTyped T) P.initProg s := by
  unfold Pkg.initProg initFold
  generalize P.init = l at hinit
  induction l with
  | nil => exact fun s hs => hs
  | cons y l ih =>
    intro s hs
    refine ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => ?_⟩⟩
    have e₁ := memH_sample_eq ρ hr
    have e₂ := memH_write_eq ρ hr'
    refine ih (fun x hx => hinit x (List.mem_cons_of_mem _ hx)) r'.2 ?_
    rw [e₂, e₁]
    refine Mem.write_wellTyped _ _ hs fun b hb t' ht' => ?_
    simp only [List.mem_singleton] at hb
    subst hb
    rw [hinit y List.mem_cons_self, Option.some.injEq] at ht'
    exact ht'

/-- **The denotation keeps memories well typed.** In a well-formed package well typed under `T`,
with typed imports and typed arguments of the exports, every outcome of a call from a state that
satisfies the invariant of the denotation and its facts over array reads (`Pkg.DenArrInv`) and has
a well-typed memory has a well-typed memory. -/
theorem Pkg.den_wellTyped (ρ : ParamVal) (TS : S.Typed) {P : Pkg S Imp I} (hP : P.WF)
    (hT : P.WellTyped T) (hImp : Imp.WellSized) (hImpT : Imp.Typed) {enc : ExportEnc S I}
    (henc : enc.ArgsSized P) (hencT : enc.ArgsTyped P) {st : DenSt S} (hst : P.DenInv st)
    (hA : P.DenArrInv st) (hm : st.mem.WellTyped T) (o : I.Orc) (i : I.Idx o) (a : I.Arg o)
    (r : DenSt S × CvRet (I.Res o) × List I.Ev)
    (hr : ((P.den ρ enc).body st o i a).Returns r) : r.1.mem.WellTyped T := by
  simp only [Pkg.den] at hr
  split at hr
  · obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    exact hm
  · rename_i ι xs b h
    obtain ⟨⟨out, s'⟩, hx, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
    obtain ⟨-, -, hdec, -⟩ := Pkg.inst?_entry ρ hP hst h
    obtain ⟨hxs, hb⟩ := hT.decl _ hdec
    have hsafe : Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s'' => s''.1.WellTyped T)
        (P.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, []) := by
      unfold Pkg.callProg
      refine Prog.Safe.bind_of _ _ _ (mid := fun _ s'' => s''.1.WellTyped T) ?_
        (Pkg.den_readsDefd ρ hP hImp henc hst hA a h) ?_
      · cases st.started
        · exact Pkg.initProg_wellTyped ρ hT.init _ hm
        · exact hm
      · intro _ s'' hs'' hR
        refine ⟨trivial, fun r' hr' => ?_⟩
        have e := memH_write_eq ρ hr'
        refine Body.lower_wellTyped ρ ι TS hImpT b hb r'.2 ?_ (hR.2 r' hr')
        rw [e]
        refine Mem.write_wellTyped _ _ hs'' fun bnd hbnd t ht => ?_
        rw [List.zip_map_left, List.mem_map] at hbnd
        obtain ⟨p, hp, rfl⟩ := hbnd
        simp only [Prod.map_fst] at ht
        rw [hxs p.1 (List.of_mem_zip hp).1, Option.some.injEq] at ht
        exact (hencT o xs b hdec a p hp).trans ht
    exact Prog.returns_of_safe _ _ hsafe hx

end CatCrypt.GameLang

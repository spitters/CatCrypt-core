/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.OdhS
public import CatCryptCore.Squirrel.CryptoRule.Games.ODHmm

/-!
# The mmPRF-ODH equivalence over protocols with cells

The `crypto` rule for protocols with cells (`crypto_ruleS`) at the mmPRF-ODH equivalence
`odhMMEquiv`. A protocol assigns to one cell `r₀`, at one action instance `(a₀, i₀)`, the key
`prf(g^(ab), ℓ)`, written `hprf(ℓ, hexp(g^b, a))`. Elsewhere the exponents `a`, `b` occur in the
public values `g^a`, `g^b` and as exponents of Diffie-Hellman values under the PRF, at any number
of instances: `hprf(m, hexp(S, a))` and `hprf(m, hexp(T, b))` for group elements `S`, `T` and
labels `m` that are terms of the same kind. That protocol is equivalent to the protocol that
assigns the fresh key `femb(c)` to `r₀` at `(a₀, i₀)`, with bound the mmPRF-ODH advantage of
the reduction `SqProtoS.odhMMRedS` of the environment.

The simulator `odhMMSimS` asks `gu`, `gv` for the public values, `ODHu(S, m)` for
`hprf(m, hexp(S, a))`, `ODHv(T, m)` for `hprf(m, hexp(T, b))`, and the challenge once, at the
instance `(a₀, i₀)`. The game answers `ODHu(S, m)` when `S ≠ g^b` and `ODHv(T, m)` when
`T ≠ g^a`; the guard `SqProtoS.OdhMMGuardAt` states this of the evaluated arguments at every
store, along the branches the terms take. The deduction is the criterion with a potential
`SimProtoS.deduces_of_projS_pot`, at the reachability facts of the side.

## Main results

* `odhMMTm`, `STm.OdhMMSep`, `STm.OdhMMGuard` — a term over cells as a simulator term of the
  mmPRF-ODH interface, the condition under which it samples no name of the game, and the
  condition under which the game answers its calls.
* `odhMMSimS` — the simulator.
* `odhMMSimS_deducesS` — the bi-deduction of the raw form of `odhMMSimS` against either side of
  `odhMMEquiv` at a call bound of at least its budget.
* `SqProtoS.odhMMRedS`, `odhMM_ruleS` — the reduction and the rule.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N}

/-! ## Terms over cells with the oracles as calls -/

section Tm

variable {K : Type} (d : OdhSpot N F) (kMsg : K → SqMsg F) {A : ActSig} {C : CellSig}

open Classical in
/-- A term over the cells `C` as a simulator term of the mmPRF-ODH interface: the public values
`fexp(a[ia])` and `fexp(b[ib])` are the calls `gu` and `gv`, `hprf(m, hexp(S, a[ia]))` is the
call `ODHu(S, m)`, `hprf(m, hexp(T, b[ib]))` is the call `ODHv(T, m)`, and every cell is its
slot. -/
noncomputable def odhMMTm : STm N F (CRef C) → DTm (odhMMIface (N := N) kMsg) A
  | .name s i => .name s i
  | .cst c => .cst c
  | .bool b => .bool b
  | .fn f t =>
    if f = d.fexp ∧ t = .name d.a d.ia then .call OdhMMOrc.gu () Fin.elim0
    else if f = d.fexp ∧ t = .name d.b d.ib then .call OdhMMOrc.gv () Fin.elim0
    else .fn f (odhMMTm t)
  | .hash h m (.hash h' S (.name s j)) =>
    if h = d.hprf ∧ h' = d.hexp ∧ (⟨s, j⟩ : (s : N.Sym) × N.Idx s) = ⟨d.a, d.ia⟩ then
      .call OdhMMOrc.odhU () ![odhMMTm S, odhMMTm m]
    else if h = d.hprf ∧ h' = d.hexp ∧ (⟨s, j⟩ : (s : N.Sym) × N.Idx s) = ⟨d.b, d.ib⟩ then
      .call OdhMMOrc.odhV () ![odhMMTm S, odhMMTm m]
    else .hash h (odhMMTm m) (.hash h' (odhMMTm S) (.name s j))
  | .hash h t u => .hash h (odhMMTm t) (odhMMTm u)
  | .pair t u => .pair (odhMMTm t) (odhMMTm u)
  | .fst t => .fst (odhMMTm t)
  | .snd t => .snd (odhMMTm t)
  | .ite c t e => .ite (odhMMTm c) (odhMMTm t) (odhMMTm e)
  | .eq t u => .eq (odhMMTm t) (odhMMTm u)
  | .input => .input
  | .var r => SimProtoS.cell C r

/-- The separation condition of a term at the names `own` of the game: a name of `own` occurs
only in the public values `fexp(a[ia])`, `fexp(b[ib])` and as the exponent of
`hprf(m, hexp(S, a[ia]))` or `hprf(m, hexp(T, b[ib]))`. -/
def STm.OdhMMSep (own : (s : N.Sym) → N.Idx s → Bool) {V : Type} : STm N F V → Prop
  | .name s i => own s i = false
  | .cst _ => True
  | .bool _ => True
  | .fn f t => (f = d.fexp ∧ t = .name d.a d.ia) ∨ (f = d.fexp ∧ t = .name d.b d.ib) ∨
      STm.OdhMMSep own t
  | .hash h m (.hash h' S (.name s j)) => STm.OdhMMSep own m ∧ STm.OdhMMSep own S ∧
      ((h = d.hprf ∧ h' = d.hexp ∧ ((⟨s, j⟩ : (s : N.Sym) × N.Idx s) = ⟨d.a, d.ia⟩ ∨
        (⟨s, j⟩ : (s : N.Sym) × N.Idx s) = ⟨d.b, d.ib⟩)) ∨ own s j = false)
  | .hash _ t u => STm.OdhMMSep own t ∧ STm.OdhMMSep own u
  | .pair t u => STm.OdhMMSep own t ∧ STm.OdhMMSep own u
  | .fst t => STm.OdhMMSep own t
  | .snd t => STm.OdhMMSep own t
  | .ite c t e => STm.OdhMMSep own c ∧ STm.OdhMMSep own t ∧ STm.OdhMMSep own e
  | .eq t u => STm.OdhMMSep own t ∧ STm.OdhMMSep own u
  | .input => True
  | .var _ => True

/-- The guard of a term at the valuation `ν`, the input `inp` and the values `ρ` of the cells:
along the branches the term takes, the group element of every `hprf(m, hexp(S, a[ia]))` is not
`g^b`, and that of every `hprf(m, hexp(T, b[ib]))` is not `g^a`. -/
def STm.OdhMMGuard (ν : NameVal N) (inp : SqMsg F) {V : Type} (ρ : V → SqMsg F) :
    STm N F V → Prop
  | .name _ _ => True
  | .cst _ => True
  | .bool _ => True
  | .fn _ t => STm.OdhMMGuard ν inp ρ t
  | .hash h m (.hash h' S (.name s j)) => STm.OdhMMGuard ν inp ρ m ∧ STm.OdhMMGuard ν inp ρ S ∧
      (h = d.hprf → h' = d.hexp → (⟨s, j⟩ : (s : N.Sym) × N.Idx s) = ⟨d.a, d.ia⟩ →
        S.eval ν inp ρ ≠ F.fn d.fexp (.name d.b (ν d.b d.ib))) ∧
      (h = d.hprf → h' = d.hexp → (⟨s, j⟩ : (s : N.Sym) × N.Idx s) = ⟨d.b, d.ib⟩ →
        S.eval ν inp ρ ≠ F.fn d.fexp (.name d.a (ν d.a d.ia)))
  | .hash _ t u => STm.OdhMMGuard ν inp ρ t ∧ STm.OdhMMGuard ν inp ρ u
  | .pair t u => STm.OdhMMGuard ν inp ρ t ∧ STm.OdhMMGuard ν inp ρ u
  | .fst t => STm.OdhMMGuard ν inp ρ t
  | .snd t => STm.OdhMMGuard ν inp ρ t
  | .ite c t e => STm.OdhMMGuard ν inp ρ c ∧
      if (c.eval ν inp ρ).isTrue then STm.OdhMMGuard ν inp ρ t else STm.OdhMMGuard ν inp ρ e
  | .eq t u => STm.OdhMMGuard ν inp ρ t ∧ STm.OdhMMGuard ν inp ρ u
  | .input => True
  | .var _ => True

/-- The raw form of `odhMMTm` has no `prev` node. -/
theorem prevFree_odhMMTm (t : STm N F (CRef C)) :
    ((odhMMTm (A := A) d kMsg t).toRaw SqExt.none).PrevFree := by
  fun_induction odhMMTm d kMsg t <;>
    simp_all [DTm.toRaw, DTm.PrevFree, SimProtoS.cell, Fin.forall_fin_two]

/-- The protocol term of the raw form of `odhMMTm t`, against a raw side whose templates are
those of `odhMMEquiv`, is `t`. -/
theorem proj_odhMMTm (S : EquivSide (odhMMRawIface (N := N) (F := F)))
    (hgu : S.tmpl OdhMMOrc.gu () = d.gaT) (hgv : S.tmpl OdhMMOrc.gv () = d.gbT)
    (hu : S.tmpl OdhMMOrc.odhU () = d.prfT (.var 0) (.var 1))
    (hv : S.tmpl OdhMMOrc.odhV () = d.prfVT (.var 0) (.var 1))
    (t : STm N F (CRef C)) :
    ((odhMMTm (A := A) d kMsg t).toRaw SqExt.none).proj S (C.refs.map STm.var) = t := by
  fun_induction odhMMTm d kMsg t
  case case7 hs ihS ihm =>
    obtain ⟨rfl, rfl, hsj⟩ := hs
    cases hsj
    simp [DTm.toRaw, DTm.proj, hu, OdhSpot.prfT, STm.bind, ihS, ihm]
  case case8 hs ihS ihm =>
    obtain ⟨rfl, rfl, hsj⟩ := hs
    cases hsj
    simp [DTm.toRaw, DTm.proj, hv, OdhSpot.prfVT, STm.bind, ihS, ihm]
  case case17 r => exact SimProtoS.proj_cell S r
  case case4 h =>
    obtain ⟨rfl, rfl⟩ := h
    simp [DTm.toRaw, DTm.proj, hgu, OdhSpot.gaT, STm.bind]
  case case5 h =>
    obtain ⟨rfl, rfl⟩ := h
    simp [DTm.toRaw, DTm.proj, hgv, OdhSpot.gbT, STm.bind]
  all_goals simp_all [DTm.toRaw, DTm.proj]

/-- The raw form of `odhMMTm t` samples no name a raw side owns when `t` is separated at the
side's names. -/
theorem simNames_odhMMTm (S : EquivSide (odhMMRawIface (N := N) (F := F)))
    (t : STm N F (CRef C)) (ht : t.OdhMMSep d S.lens.owns) :
    ((odhMMTm (A := A) d kMsg t).toRaw SqExt.none).SimNames S := by
  fun_induction odhMMTm d kMsg t <;>
    simp_all [STm.OdhMMSep, DTm.toRaw, DTm.SimNames, SimProtoS.cell, Fin.forall_fin_two] <;>
    tauto

end Tm

/-! ## The cells and the preconditions of the calls -/

section Pre

open CatCrypt.GameLang

variable (d : OdhSpot N F) (hab : d.a ≠ d.b) (hca : d.c ≠ d.a) (hcb : d.c ≠ d.b)

/-- A call other than the challenge keeps the cells, within the bound or not. -/
theorem odhMMSpec_cellsOf_next_pub (real : Bool) (q : ℕ)
    (k : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names))
    (s : (odhMMSpec d hab hca hcb real q).St (fun _ => q) (fun _ => 0)) (o : OdhMMOrc)
    (ho : o ≠ .chal) (args : Fin o.arity → SqMsg F) :
    (odhMMSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0)
        ((odhMMSpec d hab hca hcb real q).next (fun _ => q) (fun _ => 0) k s o () args) =
      (odhMMSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s := by
  by_cases hlt : s.1 ⟨o, ()⟩ < (odhMMSpec d hab hca hcb real q).q o
  · by_cases hc : ((odhMMSpec d hab hca hcb real q).cond o ()).eval
        (((odhMMSpec d hab hca hcb real q).callMem k s.2.st.1 (s.1 ⟨o, ()⟩) args).env
          [(0, s.1 ⟨o, ()⟩)]) = (sqSig N F).boolVal true
    · rw [(odhMMSpec d hab hca hcb real q).cellsOf_next_of_cond (fun _ => q) (fun _ => 0) k s _ ()
        args hlt hc]
      have hw : (odhMMSpec d hab hca hcb real q).writes o () = [] := by
        cases o <;> first | exact absurd rfl ho | rfl
      rw [hw]
      exact (odhMMSpec d hab hca hcb real q).callMem_cell k s.2.st.1 (s.1 ⟨_, ()⟩) args
    · exact (odhMMSpec d hab hca hcb real q).cellsOf_next_of_cond_ne (fun _ => q) (fun _ => 0) k
        s o () args hc
  · simp only [SlotSpec.next, hlt, ↓reduceDIte]

/-- Unfolding lemma of `asName` at the value of a name. -/
@[simp] private theorem asName_name_mm (s : N.Sym) (v : N.Val s) :
    asName (F := F) (⟨SqTy.name s, v⟩ : Val (sqSig N F)) = .name s v :=
  rfl

/-- Unfolding lemma of `CvSig.boolVal` at `sqSig`: the value of the message `b`. -/
private theorem boolVal_mm (b : Bool) : (sqSig N F).boolVal b = msgVal (.bool b) :=
  rfl

/-- The condition of `ODHu` holds at a first argument other than `g^b`, whatever the cells hold. -/
theorem OdhSpot.mmCondE_odhU_of_ne (ν : NameVal N)
    (args : Fin (OdhMMOrc.arity .odhU) → SqMsg F) (M : Mem (sqSig N F)) (n : ℕ)
    (hb : M.arr 1 [] = some ⟨SqTy.name d.b, ν d.b d.ib⟩)
    (a0 : M.arr 3 [n] = some (msgVal (args 0)))
    (h : args 0 ≠ F.fn d.fexp (.name d.b (ν d.b d.ib))) :
    (d.mmCondE .odhU).eval (M.env [(0, n)]) = (sqSig N F).boolVal true := by
  simp [OdhSpot.mmCondE, odhMMGuardE, OdhSpot.gbE, Exp.eval, Exp.evalList, Mem.env, IdxEnv.get,
    a0, hb, sqInterp, h, boolVal_mm, Msg.isTrue]

/-- The condition of `ODHv` holds at a first argument other than `g^a`, whatever the cells hold. -/
theorem OdhSpot.mmCondE_odhV_of_ne (ν : NameVal N)
    (args : Fin (OdhMMOrc.arity .odhV) → SqMsg F) (M : Mem (sqSig N F)) (n : ℕ)
    (ha : M.arr 0 [] = some ⟨SqTy.name d.a, ν d.a d.ia⟩)
    (a0 : M.arr 3 [n] = some (msgVal (args 0)))
    (h : args 0 ≠ F.fn d.fexp (.name d.a (ν d.a d.ia))) :
    (d.mmCondE .odhV).eval (M.env [(0, n)]) = (sqSig N F).boolVal true := by
  simp [OdhSpot.mmCondE, odhMMGuardE, OdhSpot.gaE, Exp.eval, Exp.evalList, Mem.env, IdxEnv.get,
    a0, ha, sqInterp, h, boolVal_mm, Msg.isTrue]

/-- At a reachable state, `ODHu` at a first argument other than `g^b` meets the user
precondition. -/
theorem odhMMSpec_preU_odhU (real : Bool) (q : ℕ) (ν : NameVal N)
    (s : (odhMMSpec d hab hca hcb real q).St (fun _ => q) (fun _ => 0))
    (args : Fin (OdhMMOrc.arity .odhU) → SqMsg F)
    (hR : (odhMMSpec d hab hca hcb real q).Reach (fun _ => q) (fun _ => 0)
      ((odhMMSpec d hab hca hcb real q).lens.get ν) s)
    (h : args 0 ≠ F.fn d.fexp (.name d.b (ν d.b d.ib))) :
    (odhMMSpec d hab hca hcb real q).preU (fun _ => q) (fun _ => 0)
      ((odhMMSpec d hab hca hcb real q).lens.get ν) s .odhU () args := by
  have hb := ((odhMMSpec d hab hca hcb real q).callMem_key
    ((odhMMSpec d hab hca hcb real q).lens.get ν) s.2.st.1 (s.1 ⟨.odhU, ()⟩) args 1).trans
    ((hR.2.2.2 1).trans
      ((odhMMSpec d hab hca hcb real q).keyMem_arr ν ⟨1, by simp [odhMMSpec, OdhSpot.names]⟩))
  have a0 := (odhMMSpec d hab hca hcb real q).callMem_arg
    ((odhMMSpec d hab hca hcb real q).lens.get ν) s.2.st.1 (s.1 ⟨.odhU, ()⟩) args 0
  exact ⟨trivial, d.mmCondE_odhU_of_ne ν args _ _ hb a0 h⟩

/-- At a reachable state, `ODHv` at a first argument other than `g^a` meets the user
precondition. -/
theorem odhMMSpec_preU_odhV (real : Bool) (q : ℕ) (ν : NameVal N)
    (s : (odhMMSpec d hab hca hcb real q).St (fun _ => q) (fun _ => 0))
    (args : Fin (OdhMMOrc.arity .odhV) → SqMsg F)
    (hR : (odhMMSpec d hab hca hcb real q).Reach (fun _ => q) (fun _ => 0)
      ((odhMMSpec d hab hca hcb real q).lens.get ν) s)
    (h : args 0 ≠ F.fn d.fexp (.name d.a (ν d.a d.ia))) :
    (odhMMSpec d hab hca hcb real q).preU (fun _ => q) (fun _ => 0)
      ((odhMMSpec d hab hca hcb real q).lens.get ν) s .odhV () args := by
  have ha := ((odhMMSpec d hab hca hcb real q).callMem_key
    ((odhMMSpec d hab hca hcb real q).lens.get ν) s.2.st.1 (s.1 ⟨.odhV, ()⟩) args 0).trans
    ((hR.2.2.2 0).trans
      ((odhMMSpec d hab hca hcb real q).keyMem_arr ν ⟨0, by simp [odhMMSpec, OdhSpot.names]⟩))
  have a0 := (odhMMSpec d hab hca hcb real q).callMem_arg
    ((odhMMSpec d hab hca hcb real q).lens.get ν) s.2.st.1 (s.1 ⟨.odhV, ()⟩) args 0
  exact ⟨trivial, d.mmCondE_odhV_of_ne ν args _ _ ha a0 h⟩

/-- **The user precondition at reachable states**: the predicate of the deduction criterion,
`SlotSpec.preU` under the reachability facts of the state. -/
def odhMMPreR (real : Bool) (q : ℕ) (k : TKey (sqSig N F) (nameKeys SqExt.none 0 d.names))
    (s : (odhMMSpec d hab hca hcb real q).St (fun _ => q) (fun _ => 0)) (o : OdhMMOrc)
    (ix : Unit) (args : Fin o.arity → SqMsg F) : Prop :=
  (odhMMSpec d hab hca hcb real q).Reach (fun _ => q) (fun _ => 0) k s →
    (odhMMSpec d hab hca hcb real q).preU (fun _ => q) (fun _ => 0) k s o ix args

/-- The templates of a side of `odhMMEquiv` do not read the input. -/
theorem tmplInputFree_odhMMSide (real : Bool) (q : ℕ) :
    DTm.TmplInputFree (odhMMSide d hab hca hcb real q) := by
  intro o ix ν inp ρ
  cases o <;> cases real <;> rfl

end Pre

/-! ## Values, cells and preconditions of the simulator terms -/

section TmPre

variable {K : Type} (d : OdhSpot N F) (hab : d.a ≠ d.b) (hca : d.c ≠ d.a) (hcb : d.c ≠ d.b)
  (kMsg : K → SqMsg F) {A : ActSig} {C : CellSig}

/-- The value of the raw form of `odhMMTm t` against a side of `odhMMEquiv`, with the cells at
the values `ρ`, is the value of `t`. -/
theorem val_odhMMTm (real : Bool) (q : ℕ) (t : STm N F (CRef C)) (ν : NameVal N)
    (h : SqHist F A) (inp : SqMsg F) (ρ : CRef C → SqMsg F) :
    ((odhMMTm (A := A) d kMsg t).toRaw SqExt.none).val (odhMMSide d hab hca hcb real q) ν h inp
      (C.refs.map ρ) = t.eval ν inp ρ := by
  have e := DTm.eval_proj (odhMMSide d hab hca hcb real q)
    (tmplInputFree_odhMMSide d hab hca hcb real q) ν h inp ρ _ (prevFree_odhMMTm d kMsg t)
    (C.refs.map STm.var)
  rw [proj_odhMMTm d kMsg _ rfl rfl rfl rfl] at e
  simpa [List.map_map, Function.comp_def, STm.eval] using e.symm

/-- The raw form of `odhMMTm t` keeps the cells of a side of `odhMMEquiv`. -/
theorem cellsOf_post_odhMMTm (real : Bool) (q : ℕ) (t : STm N F (CRef C)) (ν : NameVal N)
    (h : SqHist F A) (inp : SqMsg F) (env : List (SqMsg F))
    (s : (odhMMSide d hab hca hcb real q).game.State) :
    (odhMMSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0)
        (((odhMMTm (A := A) d kMsg t).toRaw SqExt.none).post (odhMMSide d hab hca hcb real q)
          ν h inp env s) =
      (odhMMSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s := by
  fun_induction odhMMTm d kMsg t generalizing s
  case case4 => exact odhMMSpec_cellsOf_next_pub d hab hca hcb real q _ _ _ (by decide) _
  case case5 => exact odhMMSpec_cellsOf_next_pub d hab hca hcb real q _ _ _ (by decide) _
  case case7 ihS ihm =>
    refine (odhMMSpec_cellsOf_next_pub d hab hca hcb real q _ _ _ (by decide) _).trans ?_
    simp only [DTm.postSeq, Matrix.cons_val_zero]
    exact (ihm _).trans (ihS s)
  case case8 ihS ihm =>
    refine (odhMMSpec_cellsOf_next_pub d hab hca hcb real q _ _ _ (by decide) _).trans ?_
    simp only [DTm.postSeq, Matrix.cons_val_zero]
    exact (ihm _).trans (ihS s)
  case case14 ihc iht ihe =>
    simp only [DTm.toRaw, DTm.post]
    split
    · exact (iht _).trans (ihc s)
    · exact (ihe _).trans (ihc s)
  all_goals simp_all [DTm.toRaw, DTm.post, SimProtoS.cell]

/-- Under the guard of `t` at the values `ρ` of the cells, the raw form of `odhMMTm t` meets
`odhMMPreR` from every state of a side of `odhMMEquiv`. -/
theorem preP_odhMMTm (real : Bool) (q : ℕ) (t : STm N F (CRef C)) (ν : NameVal N)
    (h : SqHist F A) (inp : SqMsg F) (ρ : CRef C → SqMsg F) (ht : t.OdhMMGuard d ν inp ρ)
    (s : (odhMMSide d hab hca hcb real q).game.State) :
    ((odhMMTm (A := A) d kMsg t).toRaw SqExt.none).PreP (odhMMSide d hab hca hcb real q)
      (odhMMPreR d hab hca hcb real q) ν h inp (C.refs.map ρ) s := by
  fun_induction odhMMTm d kMsg t generalizing s
  case case4 => exact ⟨trivial, fun _ => ⟨trivial, rfl⟩⟩
  case case5 => exact ⟨trivial, fun _ => ⟨trivial, rfl⟩⟩
  case case7 hs ihS ihm =>
    obtain ⟨rfl, rfl, hsj⟩ := hs
    cases hsj
    simp only [STm.OdhMMGuard] at ht
    refine ⟨⟨ihS ht.2.1 s, ihm ht.1 _, trivial⟩, fun hR =>
      odhMMSpec_preU_odhU d hab hca hcb real q ν _ _ hR ?_⟩
    simpa [val_odhMMTm] using ht.2.2.1 trivial trivial trivial
  case case8 hs ihS ihm =>
    obtain ⟨rfl, rfl, hsj⟩ := hs
    cases hsj
    simp only [STm.OdhMMGuard] at ht
    refine ⟨⟨ihS ht.2.1 s, ihm ht.1 _, trivial⟩, fun hR =>
      odhMMSpec_preU_odhV d hab hca hcb real q ν _ _ hR ?_⟩
    simpa [val_odhMMTm] using ht.2.2.2 trivial trivial trivial
  case case14 ihc iht ihe =>
    simp only [STm.OdhMMGuard] at ht
    obtain ⟨hc, ht2⟩ := ht
    simp only [DTm.toRaw, DTm.PreP]
    refine ⟨ihc hc s, ?_⟩
    rw [val_odhMMTm d hab hca hcb kMsg real q]
    split_ifs at ht2 ⊢
    · exact iht ht2 _
    · exact ihe ht2 _
  all_goals simp_all [STm.OdhMMGuard, DTm.toRaw, DTm.PreP, SimProtoS.cell]

end TmPre

/-! ## The simulator and the rule -/

section Rule

variable {X K : Type} [Fintype X] [Nonempty X] [SampleableType K]
  (d : OdhSpot N F) (hab : d.a ≠ d.b) (hca : d.c ≠ d.a) (hcb : d.c ≠ d.b)
  (ea : X ≃ N.Val d.a) (eb : X ≃ N.Val d.b) (ec : K ≃ N.Val d.c)
  (pub : X → SqMsg F) (odh : X → SqMsg F → SqMsg F → K) (kMsg : K → SqMsg F)
  (hA : ∀ x, F.fn d.fexp (.name d.a (ea x)) = pub x)
  (hB : ∀ y, F.fn d.fexp (.name d.b (eb y)) = pub y)
  (hO : ∀ x S m, F.hash d.hprf m (F.hash d.hexp S (.name d.a (ea x))) = kMsg (odh x S m))
  (hOv : ∀ y T m, F.hash d.hprf m (F.hash d.hexp T (.name d.b (eb y))) = kMsg (odh y T m))
  (hC : ∀ r, F.fn d.femb (.name d.c (ec r)) = kMsg r)
  {A : ActSig} {C : CellSig}

open Classical in
/-- **The simulator of the mmPRF-ODH rule over cells.** The terms of `P` through `odhMMTm`,
except the update of the cell `r₀` at the instance `(a₀, i₀)`, which is the challenge at the
label `ℓ`. -/
noncomputable def odhMMSimS (P : SqProtoS N F A C) (a₀ : A.Act) (i₀ : A.Ix a₀) (r₀ : CRef C)
    (ℓ : STm N F (CRef C)) : SimProtoS (odhMMIface (N := N) kMsg) A C where
  init := P.init
  cond a i := odhMMTm d kMsg (P.cond a i)
  out a i := odhMMTm d kMsg (P.out a i)
  upd a i r :=
    if (⟨a, i⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r = r₀ then
      some (.call OdhMMOrc.chal () ![odhMMTm d kMsg ℓ])
    else (P.upd a i r).map (odhMMTm d kMsg)
  dep := P.dep

open Classical in
/-- **The separation condition of the mmPRF-ODH rule over cells** at the names `own`: the initial
terms read no name of `own`, and the conditions, the outputs, the updates other than that of `r₀`
at `(a₀, i₀)`, and the label `ℓ` are separated. -/
def SqProtoS.OdhMMSepAt (P : SqProtoS N F A C) (own : (s : N.Sym) → N.Idx s → Bool)
    (a₀ : A.Act) (i₀ : A.Ix a₀) (r₀ : CRef C) (ℓ : STm N F (CRef C)) : Prop :=
  (∀ r s j, (P.init r).occurs s j = true → own s j = false) ∧
    (∀ a i, (P.cond a i).OdhMMSep d own ∧ (P.out a i).OdhMMSep d own) ∧
    (∀ a i r t, P.upd a i r = some t →
      ¬((⟨a, i⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r = r₀) → t.OdhMMSep d own) ∧
    ℓ.OdhMMSep d own

open Classical in
/-- **The guard of the mmPRF-ODH rule over cells**: at every valuation, store and event, the
condition is guarded, and when it holds, so are the output, the updates other than that of `r₀`
at `(a₀, i₀)`, and, at `(a₀, i₀)`, the label `ℓ`; the values of the cells are those of the
store. -/
def SqProtoS.OdhMMGuardAt (P : SqProtoS N F A C) (a₀ : A.Act) (i₀ : A.Ix a₀) (r₀ : CRef C)
    (ℓ : STm N F (CRef C)) : Prop :=
  ∀ (ν : NameVal N) (w : SqStore F C) (e : SqEv F A),
    (P.cond e.act e.ix).OdhMMGuard d ν e.inp (P.cellVal ν w) ∧
      (((P.cond e.act e.ix).eval ν e.inp (P.cellVal ν w)).isTrue = true →
        (P.out e.act e.ix).OdhMMGuard d ν e.inp (P.cellVal ν w) ∧
        (∀ r t, P.upd e.act e.ix r = some t →
          ¬((⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r = r₀) →
            t.OdhMMGuard d ν e.inp (P.cellVal ν w)) ∧
        ((⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ →
          ℓ.OdhMMGuard d ν e.inp (P.cellVal ν w)))

omit [Fintype X] [Nonempty X] [SampleableType K] in
/-- The names a side of `odhMMEquiv` owns are those of the lens of the exponents and the key. -/
theorem odhMMSide_owns (real : Bool) (q : ℕ) :
    (odhMMSide d hab hca hcb real q).lens.owns =
      (d.toDH.lensR d.c d.ic hab hca hcb ea eb ec).owns := by
  funext s j
  simp only [odhMMSide, EquivSide.ofTmpl, SlotSpec.lens, nameLens, odhMMSpec, OdhSpot.names,
    OdhSpot.toDH, DHSpot.lensR, DHSpot.lensL, NameLens.prod, NameLens.name, List.mem_cons,
    List.not_mem_nil, or_false, Bool.or_assoc, Bool.decide_or]
  congr

omit [SampleableType K] in
/-- At a reachable state whose label cell holds `false`, the challenge meets the user
precondition. -/
theorem odhMMSpec_preU_chal (real : Bool) (q : ℕ) (ν : NameVal N)
    (s : (odhMMSpec d hab hca hcb real q).St (fun _ => q) (fun _ => 0))
    (args : Fin (OdhMMOrc.arity .chal) → SqMsg F)
    (hR : (odhMMSpec d hab hca hcb real q).Reach (fun _ => q) (fun _ => 0)
      ((odhMMSpec d hab hca hcb real q).lens.get ν) s)
    (h0 : (odhMMSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s 0 =
      msgVal (odhLab none)) :
    (odhMMSpec d hab hca hcb real q).preU (fun _ => q) (fun _ => 0)
      ((odhMMSpec d hab hca hcb real q).lens.get ν) s .chal () args :=
  (odhMMSpec_pre_iff d hab hca hcb real q ν s .chal args none hR h0).2 rfl

omit [SampleableType K] in
open Classical in
/-- Update terms that do not include the challenge update keep the cells. -/
theorem updCells_odhMMSimS (real : Bool) (q : ℕ) (P : SqProtoS N F A C) (a₀ : A.Act)
    (i₀ : A.Ix a₀) (r₀ : CRef C) (ℓ : STm N F (CRef C)) (ν : NameVal N) (h : SqHist F A)
    (e : SqEv F A) (env : List (SqMsg F)) :
    ∀ (rs : List (CRef C)) (s : (odhMMSide d hab hca hcb real q).game.State),
      ¬((⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r₀ ∈ rs) →
        (odhMMSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0)
            (((odhMMSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).updPost
              (odhMMSide d hab hca hcb real q) ν h e env rs s) =
          (odhMMSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s
  | [], _, _ => rfl
  | r :: rs, s, hn => by
    have hn' : ¬((⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r₀ ∈ rs) :=
      fun H => hn ⟨H.1, List.mem_cons_of_mem _ H.2⟩
    have ih := updCells_odhMMSimS real q P a₀ i₀ r₀ ℓ ν h e env rs
    have hsp : ¬((⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r = r₀) :=
      fun H => hn ⟨H.1, H.2 ▸ List.mem_cons_self⟩
    have hu : ((odhMMSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).upd e.act e.ix r =
        ((P.upd e.act e.ix r).map (odhMMTm d kMsg)).map (DTm.toRaw SqExt.none) := by
      simp only [SimProtoS.toRaw, odhMMSimS, hsp, ite_false]
    simp only [SimProtoS.updPost]
    rw [hu]
    cases P.upd e.act e.ix r with
    | none => exact ih s hn'
    | some t =>
      exact (ih _ hn').trans (cellsOf_post_odhMMTm d hab hca hcb kMsg real q t ν h e.inp env s)

omit [SampleableType K] in
open Classical in
/-- Under the guards of the updates, the raw updates of the simulator meet `odhMMPreR` from a
state whose label cell holds `false` when the challenge update of `r₀` at `(a₀, i₀)` is among
them. -/
theorem updPre_odhMMSimS (real : Bool) (q : ℕ) (P : SqProtoS N F A C) (a₀ : A.Act)
    (i₀ : A.Ix a₀) (r₀ : CRef C) (ℓ : STm N F (CRef C)) (ν : NameVal N) (h : SqHist F A)
    (e : SqEv F A) (ρ : CRef C → SqMsg F)
    (hg : ∀ r t, P.upd e.act e.ix r = some t →
      ¬((⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r = r₀) →
        t.OdhMMGuard d ν e.inp ρ)
    (hgℓ : (⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ → ℓ.OdhMMGuard d ν e.inp ρ) :
    ∀ rs : List (CRef C), rs.Nodup →
      ∀ s : (odhMMSide d hab hca hcb real q).game.State,
        (((⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r₀ ∈ rs) →
          (odhMMSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s 0 =
            msgVal (odhLab none)) →
        ((odhMMSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).UpdPreP
            (odhMMSide d hab hca hcb real q) (odhMMPreR d hab hca hcb real q) ν h e
            (C.refs.map ρ) rs s
  | [], _, s, _ => trivial
  | r :: rs, hnd, s, hs => by
    obtain ⟨hr, hnd'⟩ := List.nodup_cons.mp hnd
    have ih := updPre_odhMMSimS real q P a₀ i₀ r₀ ℓ ν h e ρ hg hgℓ rs hnd'
    simp only [SimProtoS.UpdPreP]
    by_cases hsp : (⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r = r₀
    · have hu : ((odhMMSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).upd e.act e.ix r =
          some ((DTm.call OdhMMOrc.chal () ![odhMMTm d kMsg ℓ]).toRaw SqExt.none) := by
        simp only [SimProtoS.toRaw, odhMMSimS, hsp, and_self, ite_true, Option.map_some]
      obtain ⟨hsp1, rfl⟩ := hsp
      rw [hu]
      have hc := cellsOf_post_odhMMTm d hab hca hcb kMsg real q ℓ ν h e.inp (C.refs.map ρ) s
      have hs0 := hs ⟨hsp1, List.mem_cons_self⟩
      refine ⟨⟨⟨preP_odhMMTm d hab hca hcb kMsg real q ℓ ν h e.inp ρ (hgℓ hsp1) s, trivial⟩,
        fun hR => odhMMSpec_preU_chal d hab hca hcb real q ν _ _ hR
          ((congrFun hc 0).trans hs0)⟩, ih _ fun H => absurd H.2 hr⟩
    · have hu : ((odhMMSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).upd e.act e.ix r =
          ((P.upd e.act e.ix r).map (odhMMTm d kMsg)).map (DTm.toRaw SqExt.none) := by
        simp only [SimProtoS.toRaw, odhMMSimS, hsp, ite_false]
      rw [hu]
      have hs' : ((⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r₀ ∈ rs) →
          (odhMMSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0) s 0 =
            msgVal (odhLab none) :=
        fun H => hs ⟨H.1, List.mem_cons_of_mem _ H.2⟩
      cases hP : P.upd e.act e.ix r with
      | none => exact ih s hs'
      | some t =>
        have hc := cellsOf_post_odhMMTm d hab hca hcb kMsg real q t ν h e.inp (C.refs.map ρ) s
        exact ⟨preP_odhMMTm d hab hca hcb kMsg real q t ν h e.inp ρ (hg r t hP hsp) s,
          ih _ fun H => (congrFun hc 0).trans (hs' H)⟩

omit [SampleableType K] in
open Classical in
/-- Before the instance `(a₀, i₀)`, the replayed state of the raw form of the simulator holds
the initial cells. -/
theorem replayS_odhMMSimS (real : Bool) (q : ℕ) (P : SqProtoS N F A C) (a₀ : A.Act)
    (i₀ : A.Ix a₀) (r₀ : CRef C) (ℓ : STm N F (CRef C)) (ν : NameVal N)
    (store : SqHist F A → SqStore F C) :
    ∀ h : SqHist F A, (⟨a₀, i₀⟩ : (a : A.Act) × A.Ix a) ∉ h.map Entry.key →
      (odhMMSpec d hab hca hcb real q).cellsOf (fun _ => q) (fun _ => 0)
          (((odhMMSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).replayS
            (odhMMSide d hab hca hcb real q) ν store h) =
        ((odhMMSpec d hab hca hcb real q).pkg (fun _ => 0)).initMem.cell
  | [], _ => rfl
  | x :: h, hx => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    have ih := replayS_odhMMSimS real q P a₀ i₀ r₀ ℓ ν store h hx.2
    have hne : ¬((⟨x.act, x.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧
        r₀ ∈ (C.refs : List (CRef C))) := fun H => hx.1 (by simp [Entry.key, H.1])
    rw [SimProtoS.replayS]
    unfold SimProtoS.stepPostS
    have hc := cellsOf_post_odhMMTm d hab hca hcb kMsg real q (P.cond x.act x.ix) ν h x.inp
      (((odhMMSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).env ν (store h))
      (((odhMMSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).replayS
        (odhMMSide d hab hca hcb real q) ν store h)
    split_ifs
    · exact (updCells_odhMMSimS d hab hca hcb kMsg real q P a₀ i₀ r₀ ℓ ν h
        ⟨x.act, x.ix, x.inp⟩ _ C.refs _ hne).trans
        ((cellsOf_post_odhMMTm d hab hca hcb kMsg real q (P.out x.act x.ix) ν h x.inp _ _).trans
          (hc.trans ih))
    · exact hc.trans ih

omit [SampleableType K] in
open Classical in
/-- **Bi-deduction at the mmPRF-ODH equivalence over cells.** At a call bound `q` of at least
the budget of `odhMMSimS`, and under the guard of `P`, the raw form of `odhMMSimS` deduces,
against the side `real` of `odhMMEquiv`, every protocol `Q` with the terms of `P` except at the
update of `r₀` at `(a₀, i₀)`, which is the challenge template of the side at the label `ℓ`. -/
theorem odhMMSimS_deducesS (real : Bool) (q : ℕ) (P Q : SqProtoS N F A C) (a₀ : A.Act)
    (i₀ : A.Ix a₀) (r₀ : CRef C) (ℓ : STm N F (CRef C))
    (hq : (odhMMSimS d kMsg P a₀ i₀ r₀ ℓ).budget ≤ q)
    (hsep : P.OdhMMSepAt d (odhMMSide d hab hca hcb real q).lens.owns a₀ i₀ r₀ ℓ)
    (hg : P.OdhMMGuardAt d a₀ i₀ r₀ ℓ)
    (hQi : Q.init = P.init) (hQc : Q.cond = P.cond) (hQo : Q.out = P.out) (hQd : Q.dep = P.dep)
    (hQu : ∀ a i r, Q.upd a i r =
      if (⟨a, i⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r = r₀ then
        some ((d.mmTmpl real OdhMMOrc.chal).bind ![ℓ])
      else P.upd a i r) :
    ∃ Inv σ, ((odhMMSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).DeducesS
      (odhMMSide d hab hca hcb real q) Q Inv σ := by
  obtain ⟨hinitN, hct, hut, hℓ⟩ := hsep
  have hq' : ∀ o, ((odhMMSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).budget ≤
      (odhMMSpec d hab hca hcb real q).q o :=
    fun _ => (SimProtoS.budget_toRaw _ _).trans_le hq
  refine ⟨_, _, SimProtoS.deduces_of_projS_pot (odhMMSide d hab hca hcb real q) _ Q
    (tmplInputFree_odhMMSide d hab hca hcb real q) ?_ hQi.symm ?_ ?_ ?_ hQd.symm ?_
    (by rw [hQi]; exact hinitN) (odhMMPreR d hab hca hcb real q)
    (fun ν => (odhMMSpec d hab hca hcb real q).Reach (fun _ => q) (fun _ => 0)
      ((odhMMSpec d hab hca hcb real q).lens.get ν))
    ((odhMMSpec d hab hca hcb real q).cntSum (fun _ => q) (fun _ => 0))
    ((odhMMSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).budget
    (fun _ s o ix args hRs hlt hU => (odhMMSpec d hab hca hcb real q).pre_of_preU _ _ _ s o ix
      args hRs (((odhMMSpec d hab hca hcb real q).cnt_le_cntSum _ _ s ⟨o, ix⟩).trans_lt
        (hlt.trans_le (hq' o))) (hU hRs))
    (fun _ s o ix args hpre hRs =>
      (odhMMSpec d hab hca hcb real q).reach_next _ _ _ s o ix args hpre hRs)
    (fun _ s o ix args => (odhMMSpec d hab hca hcb real q).cntSum_next_le _ _ _ s o ix args)
    (fun _ => (odhMMSpec d hab hca hcb real q).reach_init _ _ _)
    ((congrArg (· + _) ((odhMMSpec d hab hca hcb real q).cntSum_init _ _)).trans_le (by simp))
    (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ => trivial) ?_⟩
  · intro a i
    refine ⟨prevFree_odhMMTm d kMsg _, prevFree_odhMMTm d kMsg _, fun r t ht => ?_⟩
    simp only [SimProtoS.toRaw, odhMMSimS] at ht
    split_ifs at ht
    · cases ht
      intro j
      fin_cases j
      exact prevFree_odhMMTm d kMsg ℓ
    · simp only [Option.map_map, Option.map_eq_some_iff] at ht
      obtain ⟨u, -, rfl⟩ := ht
      exact prevFree_odhMMTm d kMsg u
  · intro a i
    rw [hQc]
    exact proj_odhMMTm d kMsg _ rfl rfl rfl rfl _
  · intro a i
    rw [hQo]
    exact proj_odhMMTm d kMsg _ rfl rfl rfl rfl _
  · intro a i r
    rw [hQu]
    simp only [SimProtoS.toRaw, odhMMSimS]
    split_ifs
    · simp only [Option.map_some, DTm.toRaw, DTm.proj, Option.some.injEq]
      congr 1
      funext j
      fin_cases j
      exact proj_odhMMTm d kMsg _ rfl rfl rfl rfl ℓ
    · cases P.upd a i r with
      | none => rfl
      | some t => exact congrArg some (proj_odhMMTm d kMsg _ rfl rfl rfl rfl t)
  · intro a i
    refine ⟨simNames_odhMMTm d kMsg _ _ (hct a i).1, simNames_odhMMTm d kMsg _ _ (hct a i).2,
      fun r t ht => ?_⟩
    simp only [SimProtoS.toRaw, odhMMSimS] at ht
    split_ifs at ht with hsp
    · cases ht
      intro j
      fin_cases j
      exact simNames_odhMMTm d kMsg _ ℓ hℓ
    · simp only [Option.map_map, Option.map_eq_some_iff] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      exact simNames_odhMMTm d kMsg _ u (hut a i r u hu hsp)
  · intro ν h e _ hen
    obtain ⟨hgc, hgo⟩ := hg ν (Q.storeOf ν h) e
    refine ⟨preP_odhMMTm d hab hca hcb kMsg real q _ ν h e.inp _ hgc _, fun hx => ?_⟩
    have hx' : ((P.cond e.act e.ix).eval ν e.inp (P.cellVal ν (Q.storeOf ν h))).isTrue = true := by
      rw [Bool.and_eq_true] at hx
      exact (val_odhMMTm d hab hca hcb kMsg real q (P.cond e.act e.ix) ν h e.inp _).symm ▸ hx.2
    obtain ⟨hgo, hgu, hgl⟩ := hgo hx'
    refine ⟨preP_odhMMTm d hab hca hcb kMsg real q _ ν h e.inp _ hgo _,
      updPre_odhMMSimS d hab hca hcb kMsg real q P a₀ i₀ r₀ ℓ ν h e _ hgu hgl C.refs
        C.nodup_refs _ fun H => ?_⟩
    have hnot : (⟨a₀, i₀⟩ : (a : A.Act) × A.Ix a) ∉ h.map Entry.key := H.1 ▸ hen.1
    have hr := replayS_odhMMSimS d hab hca hcb kMsg real q P a₀ i₀ r₀ ℓ ν (Q.storeOf ν) h hnot
    exact (congrFun ((cellsOf_post_odhMMTm d hab hca hcb kMsg real q (P.out e.act e.ix) ν h e.inp
      _ _).trans ((cellsOf_post_odhMMTm d hab hca hcb kMsg real q (P.cond e.act e.ix) ν h e.inp
        _ _).trans hr)) 0).trans rfl

/-- **The reduction of the mmPRF-ODH rule over cells**: on the public values `pu`, `pv`,
`mmPrfOdhRed` of the reduction of the environment `Z` against `odhMMSimS`. -/
noncomputable def SqProtoS.odhMMRedS (P : SqProtoS N F A C) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (r₀ : CRef C) (ℓ : STm N F (CRef C)) {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    MmPrfOdhAdversary (SqMsg F) (SqMsg F) K :=
  fun pu pv => mmPrfOdhRed pu pv ((odhMMSimS d kMsg P a₀ i₀ r₀ ℓ).oprot.reduction Z)

include hab hca hcb ea eb ec hA hB hO hOv hC in
open Classical in
/-- **The mmPRF-ODH rule over cells.** A protocol that assigns `prf(g^(ab), ℓ)` to the cell `r₀`
at the instance `(a₀, i₀)`, is separated elsewhere, and is guarded, is equivalent to the protocol
that assigns the fresh key `femb(c[ic])` there, with bound at the environment `Z` the mmPRF-ODH
advantage of `SqProtoS.odhMMRedS` at `Z`. -/
theorem odhMM_ruleS (P : SqProtoS N F A C) (a₀ : A.Act) (i₀ : A.Ix a₀) (r₀ : CRef C)
    (ℓ : STm N F (CRef C)) (hℓ : P.upd a₀ i₀ r₀ = some (d.prfT d.gbT ℓ))
    (hsep : P.OdhMMSepAt d (d.toDH.lensR d.c d.ic hab hca hcb ea eb ec).owns a₀ i₀ r₀ ℓ)
    (hg : P.OdhMMGuardAt d a₀ i₀ r₀ ℓ) :
    Indist P.sysS (P.odhAt d a₀ i₀ r₀).sysS fun _ Z =>
      mmPrfOdhAdvantage pub odh (P.odhMMRedS d kMsg a₀ i₀ r₀ ℓ Z) := by
  have hsep' : ∀ real, P.OdhMMSepAt d
      (odhMMSide d hab hca hcb real (odhMMSimS d kMsg P a₀ i₀ r₀ ℓ).budget).lens.owns
        a₀ i₀ r₀ ℓ :=
    fun real => (odhMMSide_owns d hab hca hcb ea eb ec real _).symm ▸ hsep
  obtain ⟨_, _, hL⟩ := odhMMSimS_deducesS d hab hca hcb kMsg true _ P P a₀ i₀ r₀ ℓ le_rfl
    (hsep' true) hg rfl rfl rfl rfl fun a i r => by
      split_ifs with hsp
      · obtain ⟨hsp1, rfl⟩ := hsp
        cases hsp1
        rw [hℓ]
        rfl
      · rfl
  obtain ⟨_, _, hR⟩ := odhMMSimS_deducesS d hab hca hcb kMsg false _ P (P.odhAt d a₀ i₀ r₀) a₀
    i₀ r₀ ℓ le_rfl (hsep' false) hg rfl rfl rfl rfl fun _ _ _ => rfl
  have h := crypto_ruleS (odhMMEquiv d hab hca hcb (odhMMSimS d kMsg P a₀ i₀ r₀ ℓ).budget) P
    (P.odhAt d a₀ i₀ r₀) _ hL hR
  have hc : ∀ (o : OdhMMOrc) (ix : Unit) (ms : Fin o.arity → SqMsg F),
      (fun x => if wfSlot (SqExt.none (N := N) (F := F)) OdhMMOrc.arity
        (Ix := fun _ => Unit) x = none then 1 else 0)
        ((odhMMRawIface (N := N) (F := F)).query o ix ms) = 0 := by
    intro o ix ms
    have := wfSlot_argVals (SqExt.none (N := N) (F := F)) OdhMMOrc.arity
      (⟨o, ix⟩ : (_ : OdhMMOrc) × Unit) ms
    change (if wfSlot (SqExt.none (N := N) (F := F)) OdhMMOrc.arity
      ((⟨o, ix⟩ : (_ : OdhMMOrc) × Unit), SlotSpec.argVals SqExt.none ms) = none
      then 1 else 0) = 0
    erw [this]
    rfl
  intro ζ
  refine DistC.mono (h ζ) fun Z => le_of_eq ((odhMMEquiv_adv d hab hca hcb ea eb ec pub odh kMsg
    hA hB hO hOv hC _ _
    (((odhMMSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw SqExt.none).isQueryBoundBy_reduction_zero _ hc Z)
    (by simpa using ((odhMMSimS d kMsg P a₀ i₀ r₀ ℓ).toRaw
      SqExt.none).isQueryBound_reduction_budget Z)).trans ?_)
  unfold SqProtoS.odhMMRedS
  beta_reduce
  rw [SimProtoS.reduction_toRaw_enc SqExt.none (odhMMSimS d kMsg P a₀ i₀ r₀ ℓ) (odhEnc kMsg)
    (ansMsg_odhEnc kMsg) Z]

end Rule

end CatCrypt.Crypto.SquirrelLogic
